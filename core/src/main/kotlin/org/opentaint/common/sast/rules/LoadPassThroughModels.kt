package org.opentaint.common.sast.rules

import com.charleskorn.kaml.DuplicateKeyException
import com.charleskorn.kaml.EmptyYamlDocumentException
import com.charleskorn.kaml.MalformedYamlException
import com.charleskorn.kaml.MissingRequiredPropertyException
import com.charleskorn.kaml.UnknownPropertyException
import com.charleskorn.kaml.YamlException
import com.charleskorn.kaml.YamlMap
import com.charleskorn.kaml.parseToYamlNode
import kotlinx.serialization.Serializable
import mu.KLogging
import org.opentaint.common.sast.CommonAnalysisOptions
import org.opentaint.dataflow.configuration.ConfigurationLoader
import org.opentaint.dataflow.configuration.DuplicateProperty
import org.opentaint.dataflow.configuration.EmptyFile
import org.opentaint.dataflow.configuration.EmptyProperty
import org.opentaint.dataflow.configuration.FailedToLoad
import org.opentaint.dataflow.configuration.FileIsNotAMap
import org.opentaint.dataflow.configuration.IgnoredProperty
import org.opentaint.dataflow.configuration.InvalidModelValueException
import org.opentaint.dataflow.configuration.InvalidValue
import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.dataflow.configuration.MissingProperty
import org.opentaint.dataflow.configuration.PathDoesNotExist
import org.opentaint.dataflow.configuration.UnknownProperty
import org.opentaint.dataflow.configuration.UnsupportedFileExtension
import org.opentaint.dataflow.configuration.UnsupportedLanguage
import org.opentaint.dataflow.configuration.jvm.serialized.SerializedItem
import org.opentaint.dataflow.configuration.toSyntaxProblem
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
    if (!path.exists()) return file.copy(errors = listOf(PathDoesNotExist.toProblem()))
    if (path.extension !in MODEL_FILE_EXTENSIONS) {
        return file.copy(errors = listOf(UnsupportedFileExtension(path.extension).toProblem()))
    }

    var text = ""
    var language: String? = null
    return try {
        text = path.readText()
        val root = ConfigurationLoader.yaml.parseToYamlNode(text) as? YamlMap
            ?: return file.copy(errors = listOf(FileIsNotAMap.toProblem()))
        language = root.getScalar("language")?.content
            ?: return file.copy(errors = listOf(MissingProperty("language").toProblem()))
        val loader = loaders.find { it.language == language }
            ?: return file.copy(
                language = language,
                errors = listOf(UnsupportedLanguage(language, loaders.map { it.language }).toProblem()),
            )
        if (language !in projectLanguages) return file.copy(language = language)

        val loaded = loader.loadModels(root)
        val otherProperties = root.entries.keys.filter { it.content != "language" && it.content != "passThrough" }
        if (loaded.count == 0) {
            val errors = otherProperties.filter { it.content !in loader.properties }
                .map { UnknownProperty(it.content, loader.properties).toProblem(it.location) } +
                loaded.problems
            return file.copy(language = language, errors = errors.ifEmpty { listOf(root.noModels()) })
        }

        addConfig(language, loaded.config)
        val ignoredProperties = otherProperties.map { IgnoredProperty(it.content, loader.properties).toProblem(it.location) }
        val warnings = ignoredProperties + loaded.problems
        file.copy(language = language, models = loaded.count, warnings = warnings)
    } catch (e: Exception) {
        file.copy(language = language, errors = listOf(e.toLoadProblem(text)))
    }
}

/** Why a file loads no model when it has no unknown property and no dropped model. */
private fun YamlMap.noModels(): LoadProblem {
    val key = entries.keys.firstOrNull { it.content == "passThrough" }
        ?: return MissingProperty("passThrough").toProblem()
    return EmptyProperty("passThrough").toProblem(key.location)
}

private fun Exception.toLoadProblem(text: String): LoadProblem {
    val invalidValue = generateSequence<Throwable>(this) { it.cause }.firstNotNullOfOrNull { it as? InvalidModelValueException }
    return when {
        invalidValue != null -> invalidValue.problem.toProblem(invalidValue.path?.endLocation)
        this is MalformedYamlException -> toSyntaxProblem(text)
        this is YamlException -> innermost().toLoadProblem()
        else -> FailedToLoad("models", message ?: toString()).toProblem()
    }
}

private fun YamlException.toLoadProblem(): LoadProblem = when (this) {
    // kaml quotes the key: 'language'
    is DuplicateKeyException -> DuplicateProperty(key.removeSurrounding("'")).toProblem(location)
    is EmptyYamlDocumentException -> EmptyFile.toProblem()
    is UnknownPropertyException -> {
        // kaml's text lists the engine properties too; the report leaves them out.
        logger.info { message }
        UnknownProperty(propertyName, validPropertyNames - SerializedItem.engineProperties).toProblem(location)
    }
    is MissingRequiredPropertyException -> MissingProperty(propertyName, path).toProblem(location)
    else -> InvalidValue(path, message).toProblem(location)
}

private tailrec fun YamlException.innermost(): YamlException {
    val cause = cause as? YamlException ?: return this
    return cause.innermost()
}

private fun PassThroughModelLoadReport.File.log() {
    (errors + warnings).forEach { problem ->
        logger.warn { (listOf("Pass-through model file $path", problem.message) + problem.causes).joinToString(": ") }
    }
}
