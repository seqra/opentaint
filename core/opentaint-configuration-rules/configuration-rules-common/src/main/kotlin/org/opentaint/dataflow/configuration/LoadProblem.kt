package org.opentaint.dataflow.configuration

import kotlinx.serialization.EncodeDefault
import kotlinx.serialization.ExperimentalSerializationApi
import kotlinx.serialization.Serializable

/**
 * A problem in a rule or a model file, for its author. A report lists it under what it is about:
 * the run, a file, a rule, or a model. An error means that the thing it is listed under was not
 * loaded or used, a warning that the thing was loaded and a part of it was dropped or ignored.
 * [causes] are the underlying errors, one short line each; the text of another library is kept as
 * it is, see [foreignCauses]. [unknownName] is there for a problem about a name that is not valid in
 * its place.
 */
@OptIn(ExperimentalSerializationApi::class)
@Serializable
data class LoadProblem(
    val message: String,
    @EncodeDefault(EncodeDefault.Mode.NEVER)
    val causes: List<String> = emptyList(),
    @EncodeDefault(EncodeDefault.Mode.NEVER)
    val unknownName: UnknownName? = null,
)

/** A [name] and all the names valid in its place, sorted, so that a reader can suggest the one meant. */
@Serializable
data class UnknownName(val name: String, val validNames: List<String>)

/** The text of an error from another library or of an exception as the causes: on one short line, none when it is blank. */
fun foreignCauses(text: String?): List<String> =
    listOfNotNull(text?.oneLine()?.ifEmpty { null }?.shortened(MAX_CAUSE_LENGTH))

private const val MAX_CAUSE_LENGTH = 160

fun String.shortened(maxLength: Int): String =
    if (length <= maxLength) this else take(maxLength - 1).trimEnd() + "…"

private val whitespace = Regex("""\s+""")

/** The text with every run of whitespace, line breaks included, as one space. */
fun String.oneLine(): String = trim().replace(whitespace, " ")

fun List<String>.joinWithAnd(transform: (String) -> String): String = joinWith("and", transform)

fun List<String>.joinWithOr(transform: (String) -> String): String = joinWith("or", transform)

private fun List<String>.joinWith(conjunction: String, transform: (String) -> String): String {
    val items = map(transform)
    return when (items.size) {
        1 -> items.single()
        2 -> "${items[0]} $conjunction ${items[1]}"
        else -> items.dropLast(1).joinToString(", ", postfix = ", $conjunction ") + items.last()
    }
}
