package org.opentaint.dataflow.configuration

import kotlinx.serialization.EncodeDefault
import kotlinx.serialization.ExperimentalSerializationApi
import kotlinx.serialization.Serializable

/**
 * A problem in a rule or a model file. [message] is one sentence for the author of the file,
 * [causes] are the texts of the underlying errors as they are.
 * Own causes are lowercase, but Go's `Expected …, but got …` is capitalized like kaml's text for Java.
 */
@OptIn(ExperimentalSerializationApi::class)
@Serializable
data class LoadProblem(
    val message: String,
    @EncodeDefault(EncodeDefault.Mode.NEVER)
    val causes: List<String> = emptyList(),
) {
    companion object {
        /** A problem with the texts of errors from other libraries as [causes], each on one short line. */
        fun withForeignCauses(message: String, causes: List<String?>): LoadProblem =
            LoadProblem(message, causes.mapNotNull { it?.oneLine()?.ifEmpty { null }?.shortened() })
    }
}

private const val MAX_CAUSE_LENGTH = 160

private fun String.shortened(): String =
    if (length <= MAX_CAUSE_LENGTH) this else take(MAX_CAUSE_LENGTH - 1).trimEnd() + "…"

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
