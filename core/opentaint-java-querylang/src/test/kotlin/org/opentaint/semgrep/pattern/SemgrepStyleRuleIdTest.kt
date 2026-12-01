package org.opentaint.semgrep.pattern

import org.opentaint.semgrep.pattern.conversion.JavaLanguageStrategy
import kotlin.io.path.Path
import kotlin.test.Test
import kotlin.test.assertEquals

class SemgrepStyleRuleIdTest {
    private fun taintRules(vararg ids: String) = ids.joinToString("\n", prefix = "rules:\n") { id ->
        """
          - id: $id
            severity: ERROR
            message: x
            languages: [java]
            mode: taint
            pattern-sources:
              - pattern: source(...)
            pattern-sinks:
              - pattern: sink(...)
        """.trimIndent().prependIndent("  ")
    }

    private val ruleSets = mapOf(
        "java/security/a.yaml" to taintRules("keep-me", "drop-me", "dup"),
        "java/security/b.yaml" to taintRules("dup"),
    )

    private fun load(
        ruleSets: Map<String, String> = this.ruleSets,
        ruleIdFilter: List<String> = emptyList(),
        semgrepStyleRuleIdFilter: List<String> = emptyList(),
        semgrepStyleRuleIdExclude: List<String> = emptyList(),
        useSemgrepStyleRuleId: Boolean = false,
    ): Pair<Set<String>, SemgrepLoadTrace> {
        val loader = SemgrepRuleLoader(listOf(JavaLanguageStrategy()))
        val trace = SemgrepLoadTrace()
        ruleSets.forEach { (path, text) -> loader.registerRuleSet(text, Path(path), Path("."), trace) }
        val result = loader.loadRules(
            ruleIdFilter = ruleIdFilter,
            semgrepStyleRuleIdFilter = semgrepStyleRuleIdFilter,
            semgrepStyleRuleIdExclude = semgrepStyleRuleIdExclude,
            useSemgrepStyleRuleId = useSemgrepStyleRuleId,
        )
        return result.rulesWithMeta.mapTo(hashSetOf()) { it.second.ruleId } to trace
    }

    @Test
    fun `semgrep-style id selects and excludes every rule that shares it`() {
        assertEquals(
            listOf(
                setOf("java/security/a.yaml:keep-me"),
                setOf("java/security/a.yaml:dup", "java/security/b.yaml:dup"),
                setOf("java/security/a.yaml:keep-me", "java/security/a.yaml:drop-me"),
                setOf("java/security/a.yaml:keep-me", "java/security/a.yaml:drop-me"),
            ),
            listOf(
                load(semgrepStyleRuleIdFilter = listOf("java.security.keep-me")),
                load(semgrepStyleRuleIdFilter = listOf("java.security.dup")),
                load(ruleIdFilter = listOf("java/security/a.yaml:keep-me"), semgrepStyleRuleIdFilter = listOf("java.security.drop-me")),
                load(semgrepStyleRuleIdExclude = listOf("java.security.dup")),
            ).map { it.first },
        )
    }

    private fun SemgrepLoadTrace.collisionWarnings(): Map<String, List<Pair<String, List<String>>>> =
        fileTraces.flatMap { file -> file.ruleTraces }.associate { rule ->
            rule.ruleId to rule.steps.flatMap { it.entries }.filterIsInstance<SemgrepErrorEntry>()
                .filter { "Semgrep-style rule ID" in it.message }
                .onEach { assertEquals(SemgrepErrorEntry.Severity.NON_BLOCKING, it.severity) }
                .map { it.message to it.causes }
        }.filterValues { it.isNotEmpty() }

    @Test
    fun `rules that share a semgrep-style id get a warning naming each other only when semgrep-style ids are in use`() {
        val collision = mapOf(
            "java/security/a.yaml:dup" to listOf(
                "Found the rule `java/security/b.yaml:dup` with the same Semgrep-style rule ID `java.security.dup`" to emptyList<String>(),
            ),
            "java/security/b.yaml:dup" to listOf(
                "Found the rule `java/security/a.yaml:dup` with the same Semgrep-style rule ID `java.security.dup`" to emptyList(),
            ),
        )
        val libRules = """
            rules:
              - id: dup
                options: { lib: true }
                severity: NOTE
                message: m
                languages: [java]
                pattern: libSink(...)
              - id: dup-disabled
                options: { disabled: true }
                severity: ERROR
                message: m
                languages: [java]
                pattern: disabledSink(...)
        """.trimIndent()

        assertEquals(
            listOf(collision, collision, collision, emptyMap(), emptyMap(), emptyMap()),
            listOf(
                load(useSemgrepStyleRuleId = true),
                load(semgrepStyleRuleIdFilter = listOf("java.security.keep-me")),
                load(semgrepStyleRuleIdExclude = listOf("java.security.keep-me")),
                load(),
                load(ruleIdFilter = listOf("java/security/a.yaml:dup")),
                load(
                    mapOf("java/security/a.yaml" to taintRules("dup", "dup-disabled"), "java/security/lib.yaml" to libRules),
                    useSemgrepStyleRuleId = true,
                ),
            ).map { it.second.collisionWarnings() },
        )
    }

    @Test
    fun `a rule that shares a semgrep-style id with several others names them in the causes`() {
        val warnings = load(ruleSets + ("java/security/c.yaml" to taintRules("dup")), useSemgrepStyleRuleId = true)
            .second.collisionWarnings()

        assertEquals(
            listOf(
                "Found 2 other rules with the same Semgrep-style rule ID `java.security.dup`" to
                    listOf("`java/security/b.yaml:dup`", "`java/security/c.yaml:dup`"),
            ),
            warnings.getValue("java/security/a.yaml:dup"),
        )
    }
}
