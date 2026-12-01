package org.opentaint.common.sast.rules

import com.charleskorn.kaml.YamlMap
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.YamlScalar
import com.charleskorn.kaml.parseToYamlNode
import kotlinx.serialization.Serializable
import mu.KLogging
import org.opentaint.common.sast.CommonAnalysisOptions
import org.opentaint.dataflow.configuration.ConfigurationLoader
import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.dataflow.configuration.fileIsNotAMap
import org.opentaint.dataflow.configuration.joinWithOr
import org.opentaint.dataflow.configuration.toYamlProblem
import org.opentaint.dataflow.configuration.validNamesCause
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
            ?: return file.copy(errors = listOf(fileIsNotAMap))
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
        file.copy(language = language, errors = listOf(e.toYamlProblem(text, "Failed to load the models")))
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

private fun PassThroughModelLoadReport.File.log() {
    (errors + warnings).forEach { problem ->
        logger.warn { (listOf("Pass-through model file $path", problem.message) + problem.causes).joinToString(": ") }
    }
}
