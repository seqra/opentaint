package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.YamlInput
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.YamlPath
import kotlinx.serialization.SerializationException
import kotlinx.serialization.encoding.Decoder

/** An invalid value in a model file, located by [path] when it is known. */
class InvalidModelValueException(val problem: ModelLoadMessage, val path: YamlPath? = null) :
    SerializationException(problem.message)

/** Runs [parse] and gives an [InvalidModelValueException] without a location the location of [node]. */
inline fun <T> YamlNode.locateInvalidValue(parse: () -> T): T = locateInvalidValue(path, parse)

/** Runs [parse] and gives an [InvalidModelValueException] without a location the location of the value being decoded. */
inline fun <T> Decoder.locateInvalidValue(parse: () -> T): T = locateInvalidValue((this as? YamlInput)?.getCurrentPath(), parse)

@PublishedApi
internal inline fun <T> locateInvalidValue(path: YamlPath?, parse: () -> T): T = try {
    parse()
} catch (e: InvalidModelValueException) {
    if (e.path != null || path == null) throw e
    throw InvalidModelValueException(e.problem, path)
}
