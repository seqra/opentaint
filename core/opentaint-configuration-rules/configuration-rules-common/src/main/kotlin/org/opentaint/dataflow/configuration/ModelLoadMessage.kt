package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.Location
import com.charleskorn.kaml.YamlList
import com.charleskorn.kaml.YamlMap
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.YamlNull
import com.charleskorn.kaml.YamlPath
import com.charleskorn.kaml.YamlScalar
import com.charleskorn.kaml.YamlTaggedNode

/**
 * A problem of a pass-through model file; the YAML ones are of rules files too. The loader decides
 * whether it is an error or a warning.
 */
sealed class ModelLoadMessage(val message: String, val causes: List<String> = emptyList()) {
    fun toProblem(location: Location? = null): LoadProblem =
        LoadProblem(message + location?.let { " at line ${it.line}, column ${it.column}" }.orEmpty(), causes)
}

object PathDoesNotExist : ModelLoadMessage("The path does not exist")

class UnsupportedFileExtension(extension: String) :
    ModelLoadMessage("Unsupported file extension `.$extension`, use .yaml or .yml")

object EmptyFile : ModelLoadMessage("The file is empty")

object FileIsNotAMap : ModelLoadMessage("The file is not a map")

class InvalidYaml(parserProblem: String?) : ModelLoadMessage("Invalid YAML", foreignCauses(parserProblem))

class FailedToLoad(subject: String, error: String?) : ModelLoadMessage("Failed to load the $subject", foreignCauses(error))

class UnsupportedLanguage(language: String, supported: List<String>) :
    ModelLoadMessage("Unsupported language `$language`, use ${supported.joinWithOr { it }}")

/** [requiredWith] is the property that requires it, such as "`receiver: true`". */
class MissingProperty(name: String, parent: YamlPath? = null, requiredWith: String? = null) : ModelLoadMessage(
    "Missing the property `$name`${parent?.inProperty().orEmpty()}",
    listOfNotNull(requiredWith?.let { "required with $it" }),
)

class MissingProperties(names: List<String>, parent: YamlPath?) :
    ModelLoadMessage("Missing the properties ${names.joinWithAnd { "`$it`" }}${parent?.inProperty().orEmpty()}")

class EmptyProperty(property: String) : ModelLoadMessage("The property `$property` is empty")

class DuplicateProperty(name: String) : ModelLoadMessage("Duplicate property `$name`")

class UnknownProperty(name: String, validNames: Collection<String>) :
    ModelLoadMessage("Unknown property `$name`", listOfNotNull(validNamesCause(name, validNames, "properties")))

/** A property of a model file that the loader does not read: [validNames] are the ones it reads or ignores. */
class IgnoredProperty(name: String, validNames: Collection<String>) : ModelLoadMessage(
    if (name in validNames) "Ignored the property `$name`" else "Ignored the unknown property `$name`",
    if (name in validNames) emptyList() else listOfNotNull(validNamesCause(name, validNames, "properties")),
)

/** An invalid value that kaml found, with its [error]. */
class InvalidValue(path: YamlPath, error: String?) : ModelLoadMessage("Invalid value${path.ofProperty()}", foreignCauses(error))

/** A value at [path] of a shape that the loader does not accept, such as "a string or a map". */
class UnexpectedValue(path: YamlPath, expected: String) :
    ModelLoadMessage("Invalid value${path.ofProperty()}", listOf("expected $expected"))

/** A value of the Go loader: the cause is capitalized like kaml's text for the same problem in a Java file. */
class UnexpectedValueKind(node: YamlNode, expected: String) :
    ModelLoadMessage("Invalid value${node.path.ofProperty()}", listOf("Expected $expected, but got ${node.kind()}"))

class InvalidPosition(position: String) : ModelLoadMessage("Invalid position `$position`")

class InvalidAccessPathModifier(modifier: String) : ModelLoadMessage("Invalid access-path modifier `$modifier`")

class InvalidSignature(signature: String) : ModelLoadMessage("Invalid signature `$signature`")

class UnknownCondition(name: String, validNames: Collection<String>) :
    ModelLoadMessage("Unknown condition `$name`", listOfNotNull(validNamesCause(name, validNames, "conditions")))

private const val MAX_LISTED_NAMES = 5

/**
 * The cause for an unknown [name] of [kind]: the closest valid name when one is close, else the
 * valid names when there are few of them, else null.
 */
fun validNamesCause(name: String, validNames: Collection<String>, kind: String): String? {
    val closest = closestName(name, validNames)
    return when {
        closest != null -> "did you mean `$closest`?"
        validNames.size <= MAX_LISTED_NAMES -> "valid $kind are ${validNames.sorted().joinWithAnd { "`$it`" }}"
        else -> null
    }
}

internal fun YamlPath.humanReadableOrNull(): String? = toHumanReadableString().takeUnless { it == "<root>" }

private fun YamlPath.inProperty(): String = humanReadableOrNull()?.let { " in `$it`" }.orEmpty()

private fun YamlPath.ofProperty(): String = humanReadableOrNull()?.let { " of `$it`" }.orEmpty()

private fun YamlNode.kind(): String = when (this) {
    is YamlMap -> "a map"
    is YamlList -> "a list"
    is YamlScalar -> "a scalar value"
    is YamlNull -> "null"
    is YamlTaggedNode -> "a tagged value"
}
