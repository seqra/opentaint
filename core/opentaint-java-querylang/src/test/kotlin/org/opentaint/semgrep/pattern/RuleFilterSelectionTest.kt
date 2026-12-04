package org.opentaint.semgrep.pattern

import org.opentaint.dataflow.configuration.CommonTaintConfigurationSinkMeta.Severity
import org.opentaint.semgrep.pattern.conversion.JavaLanguageStrategy
import kotlin.io.path.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class RuleFilterSelectionTest {
    private val rules = """
        rules:
          - id: keep-me
            severity: ERROR
            message: x
            languages: [java]
            mode: taint
            pattern-sources:
              - pattern: source(...)
            pattern-sinks:
              - pattern: sink(...)
    """.trimIndent()

    private val skippedRules = """
        rules:
          - id: note-rule
            severity: INFO
            message: x
            languages: [java]
            pattern: noteSink(...)
          - id: lib-rule
            options: { lib: true }
            severity: ERROR
            message: x
            languages: [java]
            pattern: libSink(...)
          - id: disabled-rule
            options: { disabled: true }
            severity: ERROR
            message: x
            languages: [java]
            pattern: disabledSink(...)
          - id: base
            severity: ERROR
            message: x
            languages: [java]
            pattern: baseSink(...)
          - id: replacement
            options: { overrides: base }
            severity: ERROR
            message: x
            languages: [java]
            pattern: replacementSink(...)
          - id: joined
            severity: ERROR
            message: x
            languages: [java]
            mode: join
            join:
              rules:
                - id: inner
                  severity: ERROR
                  message: x
                  languages: [java]
                  pattern: inner(${'$'}X)
              refs:
                - rule: inner
                  as: a
              on:
                - 'a.${'$'}X -> a.${'$'}X'
    """.trimIndent()

    private fun load(
        ruleSet: String = rules,
        severity: List<Severity> = emptyList(),
        ruleIdFilter: List<String> = emptyList(),
        ruleIdExclude: List<String> = emptyList(),
        semgrepStyleRuleIdFilter: List<String> = emptyList(),
        semgrepStyleRuleIdExclude: List<String> = emptyList(),
    ): Pair<SemgrepRuleLoader.RuleLoadResult, SemgrepLoadTrace> {
        val loader = SemgrepRuleLoader(listOf(JavaLanguageStrategy()))
        val trace = SemgrepLoadTrace()
        loader.registerRuleSet(ruleSet, Path("java/t.yaml"), Path("."), trace)
        val result = loader.loadRules(
            severity = severity,
            ruleIdFilter = ruleIdFilter,
            ruleIdExclude = ruleIdExclude,
            semgrepStyleRuleIdFilter = semgrepStyleRuleIdFilter,
            semgrepStyleRuleIdExclude = semgrepStyleRuleIdExclude,
            trace = trace,
        )
        return result to trace
    }

    private fun SemgrepLoadTrace.runEntries(severity: SemgrepErrorEntry.Severity) =
        entries.filterIsInstance<SemgrepErrorEntry>().filter { it.severity == severity }.map { it.message }

    @Test
    fun `every filter value that matches no rule gets a warning`() {
        val (result, trace) = load(
            ruleIdFilter = listOf("java/t.yaml:keep-me", "java/t.yaml:no-include"),
            ruleIdExclude = listOf("java/t.yaml:no-exclude"),
            semgrepStyleRuleIdFilter = listOf("java.keep-me", "java.no-style-include"),
            semgrepStyleRuleIdExclude = listOf("java.no-style-exclude"),
        )

        assertEquals(listOf("keep-me"), result.rulesWithMeta.map { it.second.shortRuleId })
        assertFalse(result.noRuleSelected)
        assertEquals(
            listOf("java/t.yaml:no-include", "java/t.yaml:no-exclude", "java.no-style-include", "java.no-style-exclude")
                .map { "Found no rule with the rule ID `$it`" },
            trace.runEntries(SemgrepErrorEntry.Severity.NON_BLOCKING),
        )
        assertTrue(trace.runEntries(SemgrepErrorEntry.Severity.BLOCKING).isEmpty())
    }

    @Test
    fun `a run with no rule to run reports an error with or without filters`() {
        val brokenRules = """
            rules:
              - id: broken
                severity: ERROR
                message: x
                languages: [java]
                mode: unknown
        """.trimIndent()

        listOf(
            load(semgrepStyleRuleIdFilter = listOf("java.no-such")),
            load(ruleIdExclude = listOf("java/t.yaml:keep-me")),
            load(severity = listOf(Severity.Note)),
            load(ruleSet = brokenRules),
        ).forEach { (result, trace) ->
            assertTrue(result.rulesWithMeta.isEmpty())
            assertTrue(result.noRuleSelected)
            assertEquals(listOf("No rule is left to run"), trace.runEntries(SemgrepErrorEntry.Severity.BLOCKING))
        }
    }

    @Test
    fun `a selected rule that does not run gets a warning with the reason`() {
        val (_, trace) = load(
            ruleSet = skippedRules,
            severity = listOf(Severity.Warning, Severity.Error),
            ruleIdFilter = listOf("java/t.yaml:note-rule", "java/t.yaml:lib-rule", "java/t.yaml:base", "java/t.yaml:inner"),
            semgrepStyleRuleIdFilter = listOf("java.disabled-rule", "java.note-rule"),
        )

        assertEquals(
            listOf(
                "Skipped the rule `java/t.yaml:note-rule` of the severity note",
                "Skipped the library rule `java/t.yaml:lib-rule`",
                "Skipped the rule `java/t.yaml:base` because the rule `java/t.yaml:replacement` overrides it",
                "Skipped the rule `java/t.yaml:inner` that is only used inside the join `java/t.yaml:joined`",
                "Skipped the disabled rule `java/t.yaml:disabled-rule`",
            ),
            trace.runEntries(SemgrepErrorEntry.Severity.NON_BLOCKING),
        )
    }

    @Test
    fun `no filter, a selected rule that is loaded, and an excluded rule get no warning`() {
        listOf(
            load() to listOf("keep-me"),
            load(
                ruleSet = skippedRules,
                ruleIdFilter = listOf("java/t.yaml:note-rule", "java/t.yaml:lib-rule"),
                ruleIdExclude = listOf("java/t.yaml:lib-rule"),
            ) to listOf("note-rule"),
        ).forEach { (run, loaded) ->
            val (result, trace) = run
            assertEquals(loaded, result.rulesWithMeta.map { it.second.shortRuleId })
            assertTrue(trace.entries.isEmpty(), trace.entries.toString())
        }
    }
}
