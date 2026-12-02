package org.opentaint.common.sast

import org.opentaint.common.sast.rules.RuleLoadReport
import org.opentaint.dataflow.configuration.LoadProblem
import kotlin.test.assertEquals

private const val MAX_LENGTH = 160

/**
 * The verbs that only a warning starts with: it tells what the loader did or found. A problem of a
 * part that the loader dropped is not such a warning: it has the form of an error under either label.
 */
private val warningVerbs = setOf("Skipped", "Ignored", "Found", "Treated")

private val forbiddenWords = Regex(
    """\b(will be|should|please|may|try|automata|edges?|action lists?|placeholders?|variants?|cleaners?|sections?|build|built|convert\w*)\b""",
    RegexOption.IGNORE_CASE,
)
private val singleQuoted = Regex("""(^|\W)'[^']+'""")
private val doubleQuoted = Regex(""""[^"]+"""")
private val secondSentence = Regex("""\. [A-Z]""")

/**
 * The text of [message] outside its code spans, or null when a span is not closed. A span opens
 * with a run of backticks and closes with a run of the same length, so a value with a backtick
 * goes in double backticks.
 */
fun textOutsideBackticks(message: String): String? {
    val outside = StringBuilder()
    var i = 0
    while (i < message.length) {
        if (message[i] != '`') {
            outside.append(message[i++])
            continue
        }
        val run = message.substring(i).takeWhile { it == '`' }
        val close = Regex("(?<!`)${Regex.escape(run)}(?!`)").find(message, i + run.length) ?: return null
        outside.append("``")
        i = close.range.last + 1
    }
    return outside.toString()
}

/**
 * The rules of [LoadProblem.message] that a test can check. [startsWithVerb] tells whether the
 * message is a warning that starts with one of the [warningVerbs] or has the form of an error,
 * and is null for a warning of a report, which is either.
 */
fun messageFormViolations(message: String, startsWithVerb: Boolean?): List<String> {
    val outside = textOutsideBackticks(message)
    val startsWithWarningVerb = message.substringBefore(' ') in warningVerbs
    return listOfNotNull(
        "has an unpaired backtick".takeIf { outside == null },
        "does not start with a capital".takeIf { !message.first().isUpperCase() },
        "ends with a period".takeIf { message.endsWith(".") },
        "has several lines".takeIf { '\n' in message },
        "is longer than $MAX_LENGTH characters".takeIf { message.length > MAX_LENGTH },
        "does not start with ${warningVerbs.joinToString("/")}".takeIf { startsWithVerb == true && !startsWithWarningVerb },
        "has the form of an error and starts with a verb of a warning".takeIf { startsWithVerb == false && startsWithWarningVerb },
    ) + if (outside == null) emptyList() else listOfNotNull(
        "has a semicolon".takeIf { ';' in outside },
        "has a colon outside backticks".takeIf { ": " in outside || outside.endsWith(":") },
        "has a single-quoted value".takeIf { singleQuoted.containsMatchIn(outside) },
        "has a double-quoted value".takeIf { doubleQuoted.containsMatchIn(outside) },
        "has several sentences".takeIf { secondSentence.containsMatchIn(outside) },
        forbiddenWords.find(outside)?.let { "has the word `${it.value}`" },
    )
}

/**
 * The rules of [LoadProblem.causes]: one short line each. [ownCauses] are the causes in the words
 * of the analyzer, not texts of other libraries: lowercase and with no final period.
 */
fun causeFormViolations(causes: List<String>, ownCauses: Boolean): List<String> = causes.flatMap { cause ->
    listOfNotNull(
        "has a blank cause".takeIf { cause.isBlank() },
        "has a cause of several lines".takeIf { '\n' in cause },
        "has a cause longer than $MAX_LENGTH characters".takeIf { cause.length > MAX_LENGTH },
        "has a cause that starts with a capital".takeIf { ownCauses && cause.first().isUpperCase() },
        "has a cause that ends with a period".takeIf { ownCauses && cause.endsWith(".") },
    )
}

/** A report does not tell the own causes from the texts of other libraries, so only their common rules are checked. */
fun assertMessageForm(problem: LoadProblem, isWarning: Boolean) =
    assertEquals(
        emptyList(),
        messageFormViolations(problem.message, startsWithVerb = if (isWarning) null else false) +
            causeFormViolations(problem.causes, ownCauses = false),
        problem.toString(),
    )

fun RuleLoadReport.assertForm() {
    val levels = listOf(errors to false, warnings to true) + files.flatMap { file ->
        listOf(file.errors to false, file.warnings to true) + file.rules.flatMap { listOf(it.errors to false, it.warnings to true) }
    }
    levels.forEach { (problems, isWarning) -> problems.forEach { assertMessageForm(it, isWarning) } }
}
