package org.opentaint.semgrep.pattern.conversion

import org.opentaint.dataflow.configuration.foreignCauses
import org.opentaint.semgrep.pattern.ControlFlowStatementNotSupported
import org.opentaint.semgrep.pattern.SemgrepJavaPattern
import org.opentaint.semgrep.pattern.SemgrepJavaPatternParser
import org.opentaint.semgrep.pattern.SemgrepJavaPatternParsingResult
import java.util.concurrent.ConcurrentHashMap

interface SemgrepPatternParser<P : Any> {
    fun parse(pattern: String): PatternResult<P>

    fun cached(): SemgrepPatternParser<P> = CachedSemgrepPatternParser(this)

    companion object {
        fun createJava(): SemgrepPatternParser<SemgrepJavaPattern> = DefaultSemgrepPatternParser()
    }
}

class DefaultSemgrepPatternParser(
    private val parser: SemgrepJavaPatternParser = SemgrepJavaPatternParser()
) : SemgrepPatternParser<SemgrepJavaPattern> {
    override fun parse(pattern: String): PatternResult<SemgrepJavaPattern> =
        when (val result = parser.parseSemgrepJavaPattern(pattern)) {
            is SemgrepJavaPatternParsingResult.Ok -> PatternResult.Ok(result.pattern)

            is SemgrepJavaPatternParsingResult.FailedASTParsing ->
                PatternResult.Failure(isSyntaxError = true, syntaxErrorCauses(pattern, result.errorMessages))

            is SemgrepJavaPatternParsingResult.ParserFailure -> {
                val causes = when (val exception = result.exception) {
                    is ControlFlowStatementNotSupported -> listOf("control flow statements are not supported")
                    else -> unsupportedElementCauses(pattern, exception.element.text)
                }
                PatternResult.Failure(isSyntaxError = false, causes)
            }

            is SemgrepJavaPatternParsingResult.OtherFailure ->
                PatternResult.Failure(isSyntaxError = false, foreignCauses(result.exception.message))
        }
}

class CachedSemgrepPatternParser<P : Any>(
    private val parser: SemgrepPatternParser<P>,
) : SemgrepPatternParser<P> {
    private val cache = ConcurrentHashMap<String, PatternResult<P>>()

    override fun parse(pattern: String): PatternResult<P> = cache.computeIfAbsent(pattern, parser::parse)
}
