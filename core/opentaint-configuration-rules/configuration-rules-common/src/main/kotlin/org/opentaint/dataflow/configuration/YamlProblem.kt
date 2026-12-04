package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.DuplicateKeyException
import com.charleskorn.kaml.EmptyYamlDocumentException
import com.charleskorn.kaml.IncorrectTypeException
import com.charleskorn.kaml.MalformedYamlException
import com.charleskorn.kaml.MissingRequiredPropertyException
import com.charleskorn.kaml.UnknownPropertyException
import com.charleskorn.kaml.YamlException
import com.charleskorn.kaml.YamlNode
import kotlinx.serialization.ExperimentalSerializationApi
import kotlinx.serialization.MissingFieldException

/**
 * The error of decoding [text] with kaml as a problem, or a failure to load the [subject] with the
 * text of an error of another kind. kaml locates a missing property only when it is the only one:
 * [parentOfMissing] finds the map that lacks the several properties that it gets. [hiddenProperties]
 * are accepted but not written by the author of a file, so they are left out of the valid names.
 */
@OptIn(ExperimentalSerializationApi::class)
fun Throwable.toYamlProblem(
    text: String,
    subject: String,
    hiddenProperties: Set<String> = emptySet(),
    parentOfMissing: (List<String>) -> YamlNode? = { null },
): LoadProblem {
    val invalidValue = generateSequence(this) { it.cause }.firstNotNullOfOrNull { it as? InvalidModelValueException }
    return when {
        invalidValue != null -> invalidValue.problem.toProblem(invalidValue.path?.endLocation)
        this is MalformedYamlException -> toSyntaxProblem(text)
        this is YamlException -> innermost().toLocatedProblem(hiddenProperties)
        this is MissingFieldException -> {
            val parent = parentOfMissing(missingFields)
            MissingProperties(missingFields, parent?.path).toProblem(parent?.location)
        }
        else -> FailedToLoad(subject, message ?: toString()).toProblem()
    }
}

private fun YamlException.toLocatedProblem(hiddenProperties: Set<String>): LoadProblem {
    if (this is IncorrectTypeException && path.humanReadableOrNull() == null) return FileIsNotAMap.toProblem()
    return when (this) {
        // kaml quotes the key: 'language'
        is DuplicateKeyException -> DuplicateProperty(key.removeSurrounding("'")).toProblem(location)
        is EmptyYamlDocumentException -> EmptyFile.toProblem()
        is UnknownPropertyException -> UnknownProperty(propertyName, validPropertyNames - hiddenProperties).toProblem(location)
        is MissingRequiredPropertyException -> MissingProperty(propertyName, path).toProblem(location)
        else -> InvalidValue(path, message).toProblem(location)
    }
}

private tailrec fun YamlException.innermost(): YamlException {
    val cause = cause as? YamlException ?: return this
    return cause.innermost()
}
