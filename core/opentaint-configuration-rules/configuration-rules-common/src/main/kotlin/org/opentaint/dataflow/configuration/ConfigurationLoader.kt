package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.Yaml
import com.charleskorn.kaml.YamlConfiguration
import com.charleskorn.kaml.YamlMap
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.parseToYamlNode
import java.io.InputStream

/**
 * [problems] are of the models and of their parts that the loader dropped: the warnings of a file
 * that loads other models, the errors of a file that loads none.
 */
class LoadedModels<Rules>(
    val config: Rules,
    val count: Int,
    val problems: List<LoadProblem> = emptyList(),
)

interface ConfigurationLoader<Rules> {
    val language: String

    /** The top-level properties of a model file, used or not. */
    val properties: Set<String>

    fun load(node: YamlNode): Rules

    /** [LoadedModels.count] counts the loaded passThrough entries, not the rules produced from them. */
    fun loadModels(node: YamlNode): LoadedModels<Rules>

    fun join(config: List<Rules>): Rules

    fun load(stream: InputStream): Rules? {
        val node = yaml.parseToYamlNode(stream) as? YamlMap ?: return null
        val configLanguage = node.getScalar("language") ?: return null
        if (configLanguage.content != language) return null
        return load(node)
    }

    companion object {
        val yaml = Yaml(configuration = YamlConfiguration(codePointLimit = Int.MAX_VALUE))
    }
}
