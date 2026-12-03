package org.opentaint.semgrep.pattern.conversion

import org.opentaint.semgrep.pattern.backtickedPattern

/** A pattern of a rule made into [T], or the reason it cannot be used. */
sealed interface PatternResult<out T : Any> {
    data class Ok<T : Any>(val value: T) : PatternResult<T>

    /**
     * The pattern failed to parse or uses what the analyzer does not support. [causes] are lowercase
     * phrases in the words of the rule author or the texts of other libraries.
     */
    data class Failure(val isSyntaxError: Boolean, val causes: List<String> = emptyList()) : PatternResult<Nothing>
}

fun <T : Any> PatternResult<T>.valueOrNull(): T? = (this as? PatternResult.Ok)?.value

private val antlrError = Regex("""^line (\d+):(\d+) (.*)$""")

/**
 * The ANTLR [errors] of [pattern] as causes. A message shows the pattern on one line, so a
 * position is a column of a one-line pattern or a line of the pattern as the author wrote it.
 */
fun syntaxErrorCauses(pattern: String, errors: List<String>): List<String> {
    val isOneLine = pattern.trim().lines().size == 1
    return errors.map { error ->
        val match = antlrError.matchEntire(error.trim()) ?: return@map error
        val (line, column, text) = match.destructured
        val position = if (isOneLine) "at column ${column.toInt() + 1}" else "at line $line of the pattern"
        "$text $position"
    }.distinct()
}

/** The cause for an unsupported [element] of [pattern], or none when the element is the whole pattern. */
fun unsupportedElementCauses(pattern: String, element: String): List<String> {
    val isWholePattern = element.filterNot(Char::isWhitespace) == pattern.filterNot(Char::isWhitespace)
    return if (isWholePattern) emptyList() else listOf("${backtickedPattern(element)} is not supported")
}
