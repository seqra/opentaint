package org.opentaint.common.sast.rules

import com.charleskorn.kaml.DuplicateKeyException
import com.charleskorn.kaml.EmptyYamlDocumentException
import com.charleskorn.kaml.MalformedYamlException
import com.charleskorn.kaml.MissingRequiredPropertyException
import com.charleskorn.kaml.UnknownPropertyException
import com.charleskorn.kaml.YamlException
import com.charleskorn.kaml.YamlMap
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.YamlPath
import com.charleskorn.kaml.YamlScalar
import com.charleskorn.kaml.parseToYamlNode
import kotlinx.serialization.Serializable
import mu.KLogging
import org.opentaint.common.sast.CommonAnalysisOptions
import org.opentaint.dataflow.configuration.ConfigurationLoader
import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.dataflow.configuration.InvalidModelValueException
import org.opentaint.dataflow.configuration.joinWithOr
import org.opentaint.dataflow.configuration.toSyntaxProblem
import org.opentaint.dataflow.configuration.validNamesCause
import org.opentaint.dataflow.configuration.validPropertiesCause
import java.nio.file.Path
import kotlin.io.path.absolutePathString
import kotlin.io.path.exists
import kotlin.io.path.extension
import kotlin.io.path.readText

private val logger = object : KLogging() {}.logger

val MODEL_FILE_EXTENSIONS = setOf("yaml", "yml")

class PassThroughModels(private val configs: Map<String, List<Any?>>) {
    @Suppress("UNCHECKED_CAST")
    fun <Rules> of(loader: ConfigurationLoader<Rules>): List<Rules> =
        configs[loader.language].orEmpty() as List<Rules>
}

@Serializable
data class PassThroughModelLoadReport(val files: List<File>) {
    @Serializable
    data class File(
        val path: String,
        val language: String? = null,
        val models: Int,
        val errors: List<LoadProblem> = emptyList(),
        val warnings: List<LoadProblem> = emptyList(),
    )
}

fun CommonAnalysisOptions.loadPassThroughModels(
    loaders: List<ConfigurationLoader<*>>,
    projectLanguages: Set<String>,
): PassThroughModels {
    val configs = linkedMapOf<String, MutableList<Any?>>()
    val files = customApproximationConfig.map { path ->
        loadModelFile(path, loaders, projectLanguages) { language, config ->
            configs.getOrPut(language) { mutableListOf() } += config
        }.also { it.log() }
    }

    if (files.isNotEmpty()) {
        logger.info {
            "Loaded ${files.sumOf { it.models }} custom pass-through models " +
                "from ${files.size} files (${files.count { it.errors.isNotEmpty() }} with errors)"
        }
    }
    passthroughApproximationLoadReport?.let {
        writeJson(it, PassThroughModelLoadReport.serializer(), PassThroughModelLoadReport(files), "pass-through model load report")
    }
    return PassThroughModels(configs)
}

private fun loadModelFile(
    path: Path,
    loaders: List<ConfigurationLoader<*>>,
    projectLanguages: Set<String>,
    addConfig: (String, Any?) -> Unit,
): PassThroughModelLoadReport.File {
    val file = PassThroughModelLoadReport.File(path.absolutePathString(), models = 0)
    if (!path.exists()) return file.copy(errors = listOf(LoadProblem("The path does not exist")))
    if (path.extension !in MODEL_FILE_EXTENSIONS) {
        return file.copy(errors = listOf(LoadProblem("Unsupported file extension `.${path.extension}`, use .yaml or .yml")))
    }

    var text = ""
    var language: String? = null
    return try {
        text = path.readText()
        val root = ConfigurationLoader.yaml.parseToYamlNode(text) as? YamlMap
            ?: return file.copy(errors = listOf(LoadProblem("The file is not a map")))
        language = root.getScalar("language")?.content
            ?: return file.copy(errors = listOf(LoadProblem("Missing the property `language`")))
        val loader = loaders.find { it.language == language }
            ?: return file.copy(
                language = language,
                errors = listOf(
                    LoadProblem("Unsupported language `$language`, use ${loaders.map { it.language }.joinWithOr { it }}"),
                ),
            )
        if (language !in projectLanguages) return file.copy(language = language)

        val loaded = loader.loadModels(root)
        val otherProperties = root.entries.keys.filter { it.content != "language" && it.content != "passThrough" }
        if (loaded.count == 0) {
            val errors = otherProperties.filter { it.content !in loader.properties }
                .map { LoadProblem("Unknown property `${it.content}` ${it.at()}", it.validPropertiesCause(loader)) } +
                loaded.problems
            return file.copy(language = language, errors = errors.ifEmpty { listOf(root.noModels()) })
        }

        addConfig(language, loaded.config)
        val ignoredProperties = otherProperties.map { key ->
            if (key.content in loader.properties) {
                LoadProblem("Ignored the property `${key.content}` ${key.at()}")
            } else {
                val message = "Ignored the unknown property `${key.content}` ${key.at()}"
                LoadProblem(message, key.validPropertiesCause(loader))
            }
        }
        val warnings = ignoredProperties + loaded.problems
        file.copy(language = language, models = loaded.count, warnings = warnings)
    } catch (e: Exception) {
        file.copy(language = language, errors = listOf(e.toLoadProblem(text)))
    }
}

private fun YamlNode.at(): String = "at line ${location.line}, column ${location.column}"

private fun YamlScalar.validPropertiesCause(loader: ConfigurationLoader<*>): List<String> =
    listOfNotNull(validNamesCause(content, loader.properties, "properties"))

/** Why a file loads no model when it has no unknown property and no dropped model. */
private fun YamlMap.noModels(): LoadProblem {
    val key = entries.keys.firstOrNull { it.content == "passThrough" }
        ?: return LoadProblem("Missing the property `passThrough`")
    return LoadProblem("The property `passThrough` is empty ${key.at()}")
}

private fun Exception.toLoadProblem(text: String): LoadProblem {
    val invalidValue = generateSequence<Throwable>(this) { it.cause }.firstNotNullOfOrNull { it as? InvalidModelValueException }
    return when {
        invalidValue != null -> invalidValue.toLoadProblem()
        this is MalformedYamlException -> toSyntaxProblem(text)
        this is YamlException -> innermost().toLoadProblem()
        else -> LoadProblem.withForeignCauses("Failed to load the models", listOf(message ?: toString()))
    }
}

private fun InvalidModelValueException.toLoadProblem(): LoadProblem {
    val location = path?.endLocation?.let { " at line ${it.line}, column ${it.column}" }.orEmpty()
    return LoadProblem("$message$location", causes)
}

private fun YamlException.toLoadProblem(): LoadProblem {
    val location = "at line $line, column $column"
    return when (this) {
        // kaml quotes the key: 'language'
        is DuplicateKeyException -> LoadProblem("Duplicate property `${key.removeSurrounding("'")}` $location")
        is EmptyYamlDocumentException -> LoadProblem("The file is empty")
        is UnknownPropertyException -> LoadProblem(
            "Unknown property `$propertyName` $location",
            listOfNotNull(validPropertiesCause()),
        )
        is MissingRequiredPropertyException -> LoadProblem("Missing the property `$propertyName`${path.inProperty()} $location")
        else -> LoadProblem.withForeignCauses("Invalid value${path.ofProperty()} $location", listOf(message))
    }
}

private fun YamlPath.humanReadableOrNull(): String? = toHumanReadableString().takeUnless { it == "<root>" }

private fun YamlPath.inProperty(): String = humanReadableOrNull()?.let { " in `$it`" }.orEmpty()

private fun YamlPath.ofProperty(): String = humanReadableOrNull()?.let { " of `$it`" }.orEmpty()

private tailrec fun YamlException.innermost(): YamlException {
    val cause = cause as? YamlException ?: return this
    return cause.innermost()
}

private fun PassThroughModelLoadReport.File.log() {
    (errors + warnings).forEach { problem ->
        logger.warn { (listOf("Pass-through model file $path", problem.message) + problem.causes).joinToString(": ") }
    }
}
