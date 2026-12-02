package org.opentaint.dataflow.configuration.go.serialized

import com.charleskorn.kaml.YamlList
import com.charleskorn.kaml.YamlMap
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.YamlNull
import com.charleskorn.kaml.YamlScalar
import org.opentaint.dataflow.configuration.ConfigurationLoader
import org.opentaint.dataflow.configuration.EmptyProperty
import org.opentaint.dataflow.configuration.InvalidModelValueException
import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.dataflow.configuration.LoadedModels
import org.opentaint.dataflow.configuration.MissingProperty
import org.opentaint.dataflow.configuration.UnexpectedValue
import org.opentaint.dataflow.configuration.UnexpectedValueKind
import org.opentaint.dataflow.configuration.UnknownProperty
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBaseWithModifiers
import org.opentaint.dataflow.configuration.jvm.serialized.PositionModifier

class GoConfigurationLoader : ConfigurationLoader<GoSerializedTaintConfig> {
    override val language: String get() = "go"

    override val properties: Set<String> =
        setOf("language", "globalSource", "fieldSource", "source", "sink", "passThrough", "cleaner")

    override fun load(node: YamlNode): GoSerializedTaintConfig = loadModels(node).config

    override fun loadModels(node: YamlNode): LoadedModels<GoSerializedTaintConfig> {
        val problems = mutableListOf<LoadProblem>()
        val entries = parsePassRules(node) { problems += it }
        return LoadedModels(GoSerializedTaintConfig(passThrough = entries.flatten()), entries.size, problems)
    }

    override fun join(config: List<GoSerializedTaintConfig>) = GoSerializedTaintConfig(
        globalSource = config.flatMap { it.globalSource },
        fieldSource = config.flatMap { it.fieldSource },
        source = config.flatMap { it.source },
        sink = config.flatMap { it.sink },
        passThrough = config.flatMap { it.passThrough },
        cleaner = config.flatMap { it.cleaner },
    )

    private fun parsePassRules(
        node: YamlNode,
        report: (LoadProblem) -> Unit,
    ): List<List<GoSerializedRule.PassThrough>> {
        val map = node as? YamlMap ?: return emptyList()
        val passNode = when (val value = map.field("passThrough")) {
            null -> return emptyList()
            is YamlList -> value
            else -> throw InvalidModelValueException(UnexpectedValueKind(value, "a list"), value.path)
        }
        return passNode.items.mapNotNull { it.toPassThroughRules(report) }
    }

    private fun YamlNode.toPassThroughRules(report: (LoadProblem) -> Unit): List<GoSerializedRule.PassThrough>? {
        fun drop(problem: LoadProblem): Nothing? {
            report(problem)
            return null
        }

        val map = this as? YamlMap ?: return drop(notAMap())
        map.unknownProperty(modelProperties)?.let { return drop(it) }
        val functionMap = when (val node = map.field("function")) {
            null -> return drop(map.missing("function"))
            is YamlMap -> node
            else -> return drop(node.notAMap())
        }
        val function = functionMap.toGoFunction(::drop) ?: return null

        val copyList = when (val node = map.field("copy")) {
            null -> return drop(map.missing("copy"))
            is YamlList -> node
            else -> return drop(node.unexpectedKind("a list"))
        }
        if (copyList.items.isEmpty()) {
            return drop(EmptyProperty("${map.path.toHumanReadableString()}.copy").toProblem(map.keyOf("copy").location))
        }
        val skippedActions = mutableListOf<LoadProblem>()
        val actions = copyList.items.mapNotNull { item -> item.toPassAction { skippedActions += it } }
        if (actions.isEmpty()) {
            skippedActions.forEach(report)
            return null
        }

        // For receiver methods the engine's qualified name is `($recvType).$method`,
        // where `$recvType` is the call-site displayName — includes a leading `*`
        // for pointer receivers and omits it for value receivers. Emit both forms
        // so the rule fires regardless of how the call site spells the receiver.
        val pkgNames = if (function.receiver) {
            val typeName = function.type ?: return drop(functionMap.missing("type", requiredWith = "`receiver: true`"))
            listOf(
                "(${function.`package`}.${typeName})",
                "(*${function.`package`}.${typeName})",
            )
        } else if (function.`package` == BUILTIN_PACKAGE) {
            listOf("")
        } else {
            listOf(function.`package`)
        }

        skippedActions.forEach(report)
        return pkgNames.map { pkgName ->
            GoSerializedRule.PassThrough(
                pkg = GoNameMatcher.Simple(pkgName),
                function = GoNameMatcher.Simple(function.name),
                copy = actions,
            )
        }
    }

    private data class GoConfigFunction(
        val `package`: String,
        val type: String?,
        val name: String,
        val receiver: Boolean,
    )

    private fun YamlMap.toGoFunction(drop: (LoadProblem) -> Nothing?): GoConfigFunction? {
        unknownProperty(functionProperties)?.let { return drop(it) }
        fun string(name: String): String? = when (val node = field(name)) {
            null -> drop(missing(name))
            is YamlScalar -> node.content
            else -> drop(node.unexpectedKind("a string"))
        }

        val pkg = string("package") ?: return null
        val name = string("name") ?: return null
        val type = (field("type") as? YamlScalar)?.content
        val receiver = (field("receiver") as? YamlScalar)?.let { node ->
            runCatching { node.toBoolean() }.getOrNull()
                ?: return drop(UnexpectedValue(node.path, "`true` or `false`").toProblem(node.location))
        } ?: false
        return GoConfigFunction(pkg, type, name, receiver)
    }

    private fun YamlNode.toPassAction(skip: (LoadProblem) -> Unit): GoSerializedPassAction? {
        fun drop(problem: LoadProblem): Nothing? {
            skip(problem)
            return null
        }

        val map = this as? YamlMap ?: return drop(notAMap())
        map.unknownProperty(copyProperties)?.let { return drop(it) }
        fun position(name: String): PositionBaseWithModifiers? {
            val node = map.field(name) ?: return drop(map.missing(name))
            val position = try {
                node.toPositionBaseWithModifiers()
            } catch (e: InvalidModelValueException) {
                return drop(e.problem.toProblem(node.location))
            }
            return position ?: drop(UnexpectedValue(node.path, "a position or a list").toProblem(node.location))
        }

        val from = position("from") ?: return null
        val to = position("to") ?: return null
        val taintKind = when (val node = map.field("taintKind")) {
            null -> null
            is YamlScalar -> node.content
            else -> return drop(node.unexpectedKind("a string"))
        }
        return GoSerializedPassAction(taintKind = taintKind, from = from, to = to)
    }

    private fun YamlNode.toPositionBaseWithModifiers(): PositionBaseWithModifiers? = when (this) {
        is YamlScalar -> {
            val (base, tupleSlot) = resolveResultPositionBase(content)
            createPosition(base, listOfNotNull(tupleSlot))
        }

        is YamlList -> {
            val strings = items.mapNotNull { (it as? YamlScalar)?.content }
            if (strings.size != items.size || strings.isEmpty()) {
                null
            } else {
                val (base, tupleSlot) = resolveResultPositionBase(strings.first())
                val parsed = strings.drop(1).flatMap { parseGoPositionModifier(it) }
                val mods = listOfNotNull(tupleSlot) + parsed
                createPosition(base, mods)
            }
        }

        else -> null
    }

    private fun createPosition(base: PositionBase, modifiers: List<PositionModifier>): PositionBaseWithModifiers {
        if (modifiers.isEmpty()) {
            return PositionBaseWithModifiers.BaseOnly(base)
        }
        return PositionBaseWithModifiers.WithModifiers(base, modifiers)
    }

    private fun parseGoPositionModifier(str: String): List<PositionModifier> {
        val fieldParts = fieldPattern.matchEntire(str)
            ?: return listOf(PositionModifier.deserialize(str))

        val (_, member) = fieldParts.destructured
        if (member == "<deref>") {
            // `<pointer>#<deref>` is the identity accessor: the deref carries the
            // whole-value fact, so there is no accessor to apply. Drop it without
            // failing the position.
            return emptyList()
        }
        if (member in elementMembers) {
            // Element selectors collapse to the engine's single element accessor;
            // the type/class component is intentionally ignored for element selectors.
            return listOf(PositionModifier.ArrayElement)
        }

        val fieldWithType = "$str#?"
        return listOf(PositionModifier.deserialize(fieldWithType))
    }

    private fun resolveResultPositionBase(str: String): Pair<PositionBase, PositionModifier.Field?> {
        val match = resultSlotPattern.matchEntire(str)
        if (match != null) {
            val slot = match.groupValues[1].toInt()
            return PositionBase.Result to PositionModifier.Field("tuple", "\$$slot", "?")
        }
        val normalised = if (str == "result(*)") "result" else str
        return PositionBase.deserialize(normalised) to null
    }

    companion object {
        private const val BUILTIN_PACKAGE = "<builtin>"

        // The built-in Go models have `taintCopyOnly`, which the Go engine does not use.
        private val modelProperties = setOf("function", "copy", "taintCopyOnly")
        private val functionProperties = setOf("package", "name", "type", "receiver")
        private val copyProperties = setOf("from", "to", "taintKind")
        private val resultSlotPattern = Regex("""result\(([0-9]+)\)""")

        private val fieldPattern = Regex("""\.([^#]+)#([^#]+)""")

        // Pseudo-field "members" that are container element selectors rather than real
        // struct fields; all collapse to the engine's single element accessor.
        private val elementMembers = setOf("<element>", "<value>", "<key>")
    }
}

private fun YamlMap.field(name: String): YamlNode? =
    entries.entries.firstOrNull { it.key.content == name }?.value?.takeUnless { it is YamlNull }

private fun YamlMap.keyOf(name: String): YamlScalar = entries.keys.first { it.content == name }

/** The first unknown property, which drops the map as an unknown property of a Java model fails its file. */
private fun YamlMap.unknownProperty(validNames: Set<String>): LoadProblem? =
    entries.keys.firstOrNull { it.content !in validNames }?.let { UnknownProperty(it.content, validNames).toProblem(it.location) }

private fun YamlNode.unexpectedKind(expected: String) = UnexpectedValueKind(this, expected).toProblem(location)

private fun YamlNode.notAMap() = unexpectedKind("an object")

private fun YamlMap.missing(name: String, requiredWith: String? = null) =
    MissingProperty(name, path, requiredWith).toProblem(location)
