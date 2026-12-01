package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.YamlInput
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.YamlPath
import kotlinx.serialization.SerializationException
import kotlinx.serialization.encoding.Decoder

/**
 * An invalid value in a model file. [message] is one sentence for the author of the file,
 * [path] locates the value when it is known, and [causes] are short lowercase phrases.
 */
class InvalidModelValueException(
    override val message: String,
    val path: YamlPath? = null,
    val causes: List<String> = emptyList(),
) : SerializationException(message)

/** An [InvalidModelValueException] for a value at [node] of a shape that the loader does not accept. */
fun invalidValueShape(node: YamlNode, expected: String): InvalidModelValueException =
    InvalidModelValueException("Invalid value of `${node.path.toHumanReadableString()}`", node.path, listOf(expected))

/** Runs [parse] and gives an [InvalidModelValueException] without a location the location of [node]. */
inline fun <T> YamlNode.locateInvalidValue(parse: () -> T): T = locateInvalidValue(path, parse)

/** Runs [parse] and gives an [InvalidModelValueException] without a location the location of the value being decoded. */
inline fun <T> Decoder.locateInvalidValue(parse: () -> T): T = locateInvalidValue((this as? YamlInput)?.getCurrentPath(), parse)

@PublishedApi
internal inline fun <T> locateInvalidValue(path: YamlPath?, parse: () -> T): T = try {
    parse()
} catch (e: InvalidModelValueException) {
    if (e.path != null || path == null) throw e
    throw InvalidModelValueException(e.message, path, e.causes)
}
