package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.DuplicateKeyException
import com.charleskorn.kaml.EmptyYamlDocumentException
import com.charleskorn.kaml.IncorrectTypeException
import com.charleskorn.kaml.MalformedYamlException
import com.charleskorn.kaml.MissingRequiredPropertyException
import com.charleskorn.kaml.UnknownPropertyException
import com.charleskorn.kaml.YamlException
import com.charleskorn.kaml.YamlNode
import com.charleskorn.kaml.YamlPath
import kotlinx.serialization.ExperimentalSerializationApi
import kotlinx.serialization.MissingFieldException

/**
 * The error of decoding [text] with kaml as a problem, or [otherMessage] with the text of an
 * error of another kind. kaml locates a missing property only when it is the only one:
 * [parentOfMissing] finds the map that lacks the several properties that it gets.
 */
@OptIn(ExperimentalSerializationApi::class)
fun Throwable.toYamlProblem(
    text: String,
    otherMessage: String,
    parentOfMissing: (List<String>) -> YamlNode? = { null },
): LoadProblem {
    val invalidValue = generateSequence(this) { it.cause }.firstNotNullOfOrNull { it as? InvalidModelValueException }
    return when {
        invalidValue != null -> invalidValue.toLocatedProblem()
        this is MalformedYamlException -> toSyntaxProblem(text)
        this is YamlException -> innermost().toLocatedProblem()
        this is MissingFieldException -> {
            val parent = parentOfMissing(missingFields)
            val location = parent?.let { "${it.path.inProperty()} at line ${it.location.line}, column ${it.location.column}" }
            LoadProblem("Missing the properties ${missingFields.joinWithAnd { "`$it`" }}${location.orEmpty()}")
        }
        else -> LoadProblem(otherMessage, foreignCauses(message ?: toString()))
    }
}

private fun InvalidModelValueException.toLocatedProblem(): LoadProblem {
    val location = path?.endLocation?.let { " at line ${it.line}, column ${it.column}" }.orEmpty()
    return LoadProblem("$message$location", causes)
}

private fun YamlException.toLocatedProblem(): LoadProblem {
    if (this is IncorrectTypeException && path.humanReadableOrNull() == null) return fileIsNotAMap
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
        else -> LoadProblem("Invalid value${path.ofProperty()} $location", foreignCauses(message))
    }
}

/** A rules or a model file whose top level is a list or a value. */
val fileIsNotAMap = LoadProblem("The file is not a map")

private fun YamlPath.humanReadableOrNull(): String? = toHumanReadableString().takeUnless { it == "<root>" }

private fun YamlPath.inProperty(): String = humanReadableOrNull()?.let { " in `$it`" }.orEmpty()

private fun YamlPath.ofProperty(): String = humanReadableOrNull()?.let { " of `$it`" }.orEmpty()

private tailrec fun YamlException.innermost(): YamlException {
    val cause = cause as? YamlException ?: return this
    return cause.innermost()
}
