package org.opentaint.dataflow.configuration

import kotlinx.serialization.EncodeDefault
import kotlinx.serialization.ExperimentalSerializationApi
import kotlinx.serialization.Serializable

/**
 * A problem in a rule or a model file, for its author. A report lists it under the thing that it
 * is about: the run, a file, a rule, or a model. The CLI prints it as it is, so it follows the
 * CLI style guide:
 * - an error means that the thing it is listed under was not loaded or used. It says what is
 *   wrong, not what follows from it ("the rule will be skipped"). A thing with an error has only
 *   errors under it, the reasons why it was not used
 * - a warning means that the thing was loaded and a part of it was dropped or ignored
 * - a problem with a part, such as an alternative, a source, a sink, a propagator, a sanitizer,
 *   or a model, has the same message under either label, in the form of an error, and the label
 *   tells whether the thing was used: "Failed to parse the pattern `foo(`"
 * - any other warning says what the loader did or found, in the past tense: "Skipped …" for a
 *   whole thing that is left out, such as a second rule with the same ID, "Ignored …" for a
 *   property, a constraint, or an override when the thing that has it stays, "Found …"
 * - [message] is one short sentence in the words of the author of the file, not of the code. It
 *   starts with a capital and has no final period, no semicolon, and no `": "` outside backticks.
 *   A value from the file goes in backticks as the author wrote it, in double backticks when it
 *   has a backtick: a property, a rule ID, a metavariable, a pattern. A location reads "at line L,
 *   column C". The valid values follow a wrong one, plain after "use": "Unsupported mode
 *   `extract`, use search, taint, or join"
 * - no advice, no consequences, and no terms of the engine. The terms are: rule, rule ID,
 *   pattern, operator (such as `pattern-inside`), alternative (a branch of a `pattern-either`),
 *   alias, reference, source, sink, propagator, sanitizer, property, model, parse for a pattern
 *   that is not valid code, and load for every other step of reading a rule
 * - a message names a rule by its full rule ID, such as `java/a.yaml:sqli`, even when the author
 *   wrote `sqli`, because the ID says where the rule is. The report lists a rule under its file by
 *   the `id` that the file gives it
 * - [causes] are the underlying errors, one short line each: a hint ("did you mean `x`?") and a
 *   long list of what is supported go there too. The text of another library or of an exception
 *   is kept as it is, see [foreignCauses]. A cause of our own is in the words of the author,
 *   lowercase, with no final period, and does not repeat the message. Only the Go model loader's
 *   `Expected …, but got …` is capitalized, like kaml's text for the same problem in a Java file
 */
@OptIn(ExperimentalSerializationApi::class)
@Serializable
data class LoadProblem(
    val message: String,
    @EncodeDefault(EncodeDefault.Mode.NEVER)
    val causes: List<String> = emptyList(),
)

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
