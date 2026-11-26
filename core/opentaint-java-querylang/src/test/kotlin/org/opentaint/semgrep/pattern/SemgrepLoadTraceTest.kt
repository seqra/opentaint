package org.opentaint.semgrep.pattern

import org.opentaint.semgrep.pattern.SemgrepTraceEntry.Step
import kotlin.test.Test
import kotlin.test.assertEquals

class SemgrepLoadTraceTest {
    @Test
    fun `error entry keeps the plain message`() {
        val trace = SemgrepLoadTrace()
        val fileTrace = trace.fileTrace("rules/java/a.yaml")

        fileTrace.error(Step.LOAD_RULESET, UnknownProperty("pattern-foo"))
        fileTrace.ruleTrace("java.a", "a").stepTrace(Step.BUILD_PARSE_SEMGREP_RULE).error(NotImplementedRegex("eval"))

        assertEquals(
            listOf(
                SemgrepErrorEntry(
                    Step.LOAD_RULESET,
                    "Unknown YAML property 'pattern-foo'; it will be ignored during parsing",
                    SemgrepErrorEntry.Category.RULE_ISSUE,
                    SemgrepErrorEntry.Severity.NON_BLOCKING,
                ),
                SemgrepErrorEntry(
                    Step.BUILD_PARSE_SEMGREP_RULE,
                    "'pattern-regex: eval' is not yet supported",
                    SemgrepErrorEntry.Category.UNSUPPORTED_FEATURE,
                    SemgrepErrorEntry.Severity.BLOCKING,
                ),
            ),
            trace.errorEntries(),
        )
    }
}
