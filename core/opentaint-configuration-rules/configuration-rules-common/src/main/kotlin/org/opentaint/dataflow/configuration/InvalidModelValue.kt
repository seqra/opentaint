package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.YamlInput
import com.charleskorn.kaml.YamlPath
import kotlinx.serialization.SerializationException
import kotlinx.serialization.encoding.Decoder

/** An invalid value in a model file, located by [path] when it is known. */
class InvalidModelValueException(val problem: ModelLoadMessage, val path: YamlPath? = null) :
    SerializationException(problem.message)

/** Runs [parse] and gives an [InvalidModelValueException] that has no path the path of the value being decoded. */
inline fun <T> Decoder.locateInvalidValue(parse: () -> T): T {
    val path = (this as? YamlInput)?.getCurrentPath()
    return try {
        parse()
    } catch (e: InvalidModelValueException) {
        if (e.path != null || path == null) throw e
        throw InvalidModelValueException(e.problem, path)
    }
}
