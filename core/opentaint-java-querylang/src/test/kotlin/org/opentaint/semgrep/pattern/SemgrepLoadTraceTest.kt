package org.opentaint.semgrep.pattern

import org.opentaint.dataflow.configuration.CommonTaintConfigurationSinkMeta
import org.opentaint.dataflow.configuration.UnknownName
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Severity
import org.opentaint.semgrep.pattern.SemgrepTraceEntry.Step
import org.opentaint.semgrep.pattern.conversion.JavaLanguageStrategy
import org.opentaint.semgrep.pattern.conversion.syntaxErrorCauses
import kotlin.io.path.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SemgrepLoadTraceTest {
    @Test
    fun `error entry keeps the plain message and the causes`() {
        val trace = SemgrepLoadTrace()
        val fileTrace = trace.fileTrace("rules/java/a.yaml")

        fileTrace.error(Step.LOAD_RULESET, UnknownProperty("pattern-foo", 3, 5, listOf("pattern")))
        fileTrace.ruleTrace("java.a", "a").stepTrace(Step.BUILD_PARSE_SEMGREP_RULE).error(UnsupportedMode("extract"))

        assertEquals(
            listOf(
                listOf(
                    Step.LOAD_RULESET,
                    Severity.NON_BLOCKING,
                    "Ignored the unknown property `pattern-foo` at line 3, column 5",
                    emptyList<String>(),
                ),
                listOf(
                    Step.BUILD_PARSE_SEMGREP_RULE,
                    Severity.BLOCKING,
                    "Unsupported mode `extract`, use search, taint, or join",
                    emptyList<String>(),
                ),
            ),
            trace.errorEntries().map { listOf(it.step, it.severity, it.message, it.causes) },
        )
    }

    @Test
    fun `yaml problem of a rules file is reported at its location`() {
        val rule = "  - id: a\n    message: m\n    severity: ERROR\n"
        mapOf(
            "rules:\n  - id: broken\n    message: [x\n    pattern: a()\n" to
                listOf("Invalid YAML at line 4, column 12" to listOf("expected ',' or ']', but got :")),
            "rules:\n  - message: m\n    severity: ERROR\n    pattern: a()\n" to
                listOf("Missing the property `id` in `rules[0]` at line 2, column 5" to emptyList()),
            "rules:\n$rule  - message: m\n    pattern: a()\n" to
                listOf("Missing the properties `id` and `severity` in `rules[1]` at line 5, column 5" to emptyList()),
            "rules:\n$rule    patern: a()\n    pattern: a()\n" to
                listOf("Ignored the unknown property `patern` at line 5, column 5" to emptyList()),
            "rules:\n$rule    mode: taint\n    pattern-sources: a()\n" to listOf(
                "Invalid value of `rules[0].pattern-sources` at line 6, column 22" to listOf("Expected a list, but got a scalar value"),
            ),
            "" to listOf("The file is empty" to emptyList()),
        ).forEach { (yaml, expected) ->
            val trace = SemgrepLoadTrace()
            parseSemgrepYaml(yaml, trace.fileTrace("a.yaml"))
            assertEquals(expected, trace.errorEntries().map { it.message to it.causes }, yaml)
        }

        val trace = SemgrepLoadTrace()
        parseSemgrepYaml("rules:\n$rule    mode: taint\n    pattern-sources:\n      - patern: a()\n", trace.fileTrace("a.yaml"))
        val unknownName = trace.errorEntries().first().problem.unknownName
        assertEquals("patern", unknownName?.name)
        assertTrue("pattern" in unknownName!!.validNames && "pattern-sources" !in unknownName.validNames, "$unknownName")
    }

    private fun rule(id: String, body: String) = """
        |  - id: $id
        |    severity: ERROR
        |    message: m
        |    languages: [java]
        |${body.trimIndent().prependIndent("    ")}
    """.trimMargin()

    private fun load(vararg rules: String, ruleIds: List<String> = emptyList()): Pair<SemgrepLoadTrace, Set<String>> {
        val trace = SemgrepLoadTrace()
        val loader = SemgrepRuleLoader(listOf(JavaLanguageStrategy()))
        loader.registerRuleSet("rules:\n" + rules.joinToString("\n"), Path("java/t.yaml"), Path("/rules"), trace)
        val loaded = loader.loadRules(ruleIdFilter = ruleIds, trace = trace).rulesWithMeta.mapTo(hashSetOf()) { it.second.shortRuleId }
        return trace to loaded
    }

    /** The problems that the report lists under each rule that has some. */
    private fun SemgrepLoadTrace.problemsByRule(): Map<String, List<Pair<Severity, String>>> =
        fileTraces.flatMap { it.ruleTraces }.groupBy { it.ruleIdInFile }.mapValues { (_, traces) ->
            traces.reportedProblems().map { it.severity to it.message }.distinct()
        }.filterValues { it.isNotEmpty() }

    private fun error(message: String) = Severity.BLOCKING to message

    private fun warning(message: String) = Severity.NON_BLOCKING to message

    private fun inlineRule(id: String, body: String) = """
        |    - id: $id
        |      languages: [java]
        |      severity: NOTE
        |      message: m
        |${body.trimIndent().prependIndent("      ")}
    """.trimMargin()

    private fun join(id: String, rules: List<String>, refs: List<Pair<String, String>>, on: List<String>) = rule(
        id,
        "mode: join\njoin:\n  rules:\n" + rules.joinToString("\n") + "\n  refs:\n" +
            refs.joinToString("\n") { (rule, alias) -> "    - rule: $rule\n      as: $alias" } + "\n  on:\n" +
            on.joinToString("\n") { "    - '$it'" },
    )

    private val sources = "mode: taint\npattern-sources:\n  - label: ${'$'}X\n    pattern: src()\n  - label: ${'$'}X\n    pattern: other("

    private val sink = "patterns:\n  - pattern: sink(${'$'}X);"

    @Test
    fun `every rule of an override cycle has an error and a selected rule of it has no selection warning`() {
        val (trace, loaded) = load(
            rule("loop-a", "options: { overrides: loop-b }\npattern: a()"),
            rule("loop-b", "options: { overrides: loop-a }\npattern: b()"),
            rule("self", "options: { overrides: self }\npattern: c()"),
            rule("cyc-a", "options: { overrides: cyc-c }\npattern: a()"),
            rule("cyc-b", "options: { overrides: cyc-a }\npattern: b()"),
            rule("cyc-c", "options: { overrides: cyc-b }\npattern: c()"),
            rule("join", "mode: join\njoin:\n  refs:\n    - rule: loop-a\n      as: a\n    - rule: loop-b\n      as: b\n  on:\n    - 'a.\$X -> b.\$X'"),
            ruleIds = listOf("loop-a", "loop-b", "self", "cyc-a", "cyc-b", "cyc-c", "join").map { "java/t.yaml:$it" },
        )

        val cycle = error("The overrides of the rules `java/t.yaml:loop-a` and `java/t.yaml:loop-b` form a cycle")
        val cycleOfThree = error("The overrides of 3 rules form a cycle")
        assertEquals(
            mapOf(
                "loop-a" to listOf(cycle), "loop-b" to listOf(cycle), "self" to listOf(error("The rule overrides itself")),
                "cyc-a" to listOf(cycleOfThree), "cyc-b" to listOf(cycleOfThree), "cyc-c" to listOf(cycleOfThree),
                "join" to listOf(error("The referenced rule `java/t.yaml:loop-a` failed to load")),
            ),
            trace.problemsByRule(),
        )
        assertEquals(
            listOf("java/t.yaml:cyc-a", "java/t.yaml:cyc-b", "java/t.yaml:cyc-c"),
            trace.errorEntries().first { it.message == cycleOfThree.second }.causes,
        )
        assertEquals(listOf("No rule is left to run"), trace.entries.problems().map { it.message })
        assertEquals(emptySet(), loaded)
    }

    @Test
    fun `override of a rule that is not loaded is ignored and a rule replaced by an override that failed to load has an error`() {
        val (trace, loaded) = load(
            rule("unknown", "options: { overrides: nothing }\npattern: a()"),
            rule("disabled-target", "options: { disabled: true }\npattern: b()"),
            rule("disabled", "options: { overrides: disabled-target }\npattern: c()"),
            rule("broken-target", "mode: foo\npattern: d()"),
            rule("broken", "options: { overrides: broken-target }\npattern: e()"),
            rule("base", "pattern: f()"),
            rule("override", "options: { overrides: base }\npattern: f("),
            rule("twice-overridden", "pattern: g()"),
            rule("override-x", "options: { overrides: twice-overridden }\npattern: h()"),
            rule("override-y", "options: { overrides: twice-overridden }\npattern: i()"),
        )

        assertEquals(
            mapOf(
                "unknown" to listOf(warning("Ignored the override of the unknown rule `java/t.yaml:nothing`")),
                "disabled" to listOf(warning("Ignored the override of the disabled rule `java/t.yaml:disabled-target`")),
                "broken-target" to listOf(error("Unsupported mode `foo`, use search, taint, or join")),
                "broken" to listOf(warning("Ignored the override of the rule `java/t.yaml:broken-target`, which failed to load")),
                "base" to listOf(error("The overriding rule `java/t.yaml:override` failed to load")),
                "override" to listOf(error("Failed to parse the pattern `f(`")),
                "override-x" to listOf(
                    warning("Ignored the override of the rule `java/t.yaml:twice-overridden` because the rule `java/t.yaml:override-y` overrides it too"),
                ),
            ),
            trace.problemsByRule(),
        )
        assertEquals(setOf("unknown", "disabled", "broken", "override-x", "override-y"), loaded)
        assertEquals(
            UnknownName(
                "java/t.yaml:nothing",
                listOf(
                    "base", "broken", "broken-target", "disabled", "disabled-target", "override", "override-x", "override-y",
                    "twice-overridden", "unknown",
                ).map { "java/t.yaml:$it" },
            ),
            trace.errorEntries().single { it.message.startsWith("Ignored the override of the unknown rule") }.problem.unknownName,
        )
    }

    @Test
    fun `unknown severity is a warning with the known ones and makes the rule a note`() {
        val trace = SemgrepLoadTrace()
        val loader = SemgrepRuleLoader(listOf(JavaLanguageStrategy()))
        val rules = "rules:\n" + rule("typo", "pattern: a()").replace("severity: ERROR", "severity: EROR")
        loader.registerRuleSet(rules, Path("java/t.yaml"), Path("/rules"), trace)
        val loaded = loader.loadRules(trace = trace).rulesWithMeta.single().second

        assertEquals(CommonTaintConfigurationSinkMeta.Severity.Note, loaded.severity)
        val warning = trace.errorEntries().single()
        assertEquals(Severity.NON_BLOCKING to "Treated the unknown severity `EROR` as note", warning.severity to warning.message)
        assertEquals(
            UnknownName("EROR", listOf("CRITICAL", "ERROR", "HIGH", "INFO", "LOW", "MEDIUM", "NOTE", "WARNING")),
            warning.problem.unknownName,
        )
    }

    @Test
    fun `rule without languages is an error and a rule of another language is silent`() {
        val trace = SemgrepLoadTrace()
        val loader = SemgrepRuleLoader(listOf(JavaLanguageStrategy()))
        val rules = """
            rules:
              - id: no-language
                severity: ERROR
                message: m
                pattern: a()
              - id: empty-languages
                severity: ERROR
                message: m
                languages: []
                pattern: a()
              - id: python
                severity: ERROR
                message: m
                languages: [python]
                pattern: a()
        """.trimIndent()
        loader.registerRuleSet(rules, Path("java/t.yaml"), Path("/rules"), trace)
        loader.loadRules(trace = trace)

        assertEquals(
            mapOf(
                "no-language" to listOf(error("Missing the property `languages`")),
                "empty-languages" to listOf(error("The property `languages` is empty")),
            ),
            trace.problemsByRule(),
        )
    }

    @Test
    fun `a rule that is not used lists the reasons why as its errors`() {
        val (trace, loaded) = load(
            rule("broken", "pattern: a("),
            rule("both-broken", "pattern-either:\n  - pattern: a(\n  - pattern-regex: eval\\("),
            rule("match-anything", "pattern: \$F(...)"),
            rule("negated-regex", "patterns:\n  - pattern: a(...)\n  - pattern-not-regex: eval"),
            rule("top-regex", "pattern-regex: eval\\("),
            rule("regex-in-patterns", "patterns:\n  - pattern-regex: eval\\("),
            rule("no-pattern", ""),
            rule("comparison", "patterns:\n  - pattern: a(\$X)\n  - metavariable-comparison:\n      metavariable: \$X\n      comparison: \$X > 1"),
            rule("negated-focus", "patterns:\n  - pattern: a(\$X)\n  - pattern-not:\n      focus-metavariable: \$X"),
            rule(
                "complex-metavariable-pattern",
                "patterns:\n  - pattern: a(\$X)\n  - metavariable-pattern:\n      metavariable: \$X\n      patterns:\n" +
                    "        - pattern-inside: foo(...)\n        - pattern: \$Y",
            ),
            rule(
                "metavariable-pattern",
                "patterns:\n  - pattern: a(\$X)\n  - metavariable-pattern:\n      metavariable: \$X\n      pattern: foo(...)",
            ),
            rule(
                "inside-not-leaf",
                "patterns:\n  - pattern: a(...)\n  - pattern-inside:\n      pattern-either:\n" +
                    "        - pattern: void \$M() { ... }\n        - pattern: String \$M() { ... }",
            ),
            rule(
                "not-inside-not-leaf",
                "patterns:\n  - pattern: a(...)\n  - pattern-not-inside:\n      patterns:\n" +
                    "        - pattern: void \$M() { ... }\n        - pattern-not: void flow() { ... }",
            ),
            rule("unsupported-construct", "pattern: for (;;) { a(\$X); }"),
            rule("never-matches", "patterns:\n  - pattern: a(\$X)\n  - pattern-not: a(\$X)"),
            rule("item-without-operator", "patterns:\n  - pattern: a(...)\n  - pattern-whatever: x"),
            rule("action-list-failure", "pattern: a.\$...M()"),
            rule("no-sources", "mode: taint\npattern-sinks:\n  - pattern: sink(...)"),
            rule("no-sinks", "mode: taint\npattern-sources:\n  - pattern: src()"),
            rule("sinks-dropped", "mode: taint\npattern-sources:\n  - pattern: src()\npattern-sinks:\n  - pattern: sink(\n  - pattern-regex: sink"),
            rule(
                "sources-dropped",
                "mode: taint\npattern-sources:\n  - pattern: src(\n  - pattern-regex: src\npattern-sinks:\n  - pattern: sink(\n  - pattern: sink(...)",
            ),
            rule("lib-broken", "options: { lib: true }\npatterns:\n  - pattern: sink("),
            rule("lib-src", "options: { lib: true }\npatterns:\n  - pattern: \$X = src();"),
            rule("lib-sources-broken", "options: { lib: true }\nmode: taint\npattern-sources:\n  - pattern: src(\n    label: X"),
            rule("lib-no-sources", "options: { lib: true }\nmode: taint\npattern-sanitizers:\n  - pattern: src()"),
            rule("join", "mode: join\njoin:\n  refs:\n    - rule: lib-src\n      as: a\n    - rule: lib-broken\n      as: b\n  on:\n    - 'a.\$X -> b.\$X'"),
            rule("join-on-broken", "mode: join\njoin:\n  refs:\n    - rule: lib-src\n      as: a\n    - rule: broken\n      as: b\n  on:\n    - 'a.\$X -> b.\$X'"),
            rule("join-no-sources", "mode: join\njoin:\n  refs:\n    - rule: lib-no-sources\n      as: a\n    - rule: lib-src\n      as: b\n  on:\n    - 'a.\$X -> b.\$X'"),
            rule("join-no-section", "mode: join"),
            join(
                "join-broken",
                listOf(
                    inlineRule("left-ok", sources),
                    inlineRule("left-broken", "mode: taint\npattern-sources:\n  - label: ${'$'}X\n    pattern: src("),
                    inlineRule("right", sink),
                ),
                listOf("left-ok" to "a", "left-broken" to "c", "right" to "b"),
                listOf("a.${'$'}X -> b.${'$'}X", "c.${'$'}X -> b.${'$'}X"),
            ),
            rule("join-no-on", "mode: join\njoin:\n  refs:\n    - rule: x\n      as: a"),
        )

        assertEquals(
            mapOf(
                "broken" to listOf(error("Failed to parse the pattern `a(`")),
                "both-broken" to listOf(error("Unsupported `pattern-regex: eval\\(`"), error("Failed to parse the pattern `a(`")),
                "match-anything" to listOf(error("The rule matches any call with no condition")),
                "negated-regex" to listOf(error("Unsupported `pattern-not-regex: eval`")),
                "top-regex" to listOf(error("Unsupported `pattern-regex: eval\\(`")),
                "regex-in-patterns" to listOf(error("Unsupported `pattern-regex: eval\\(`")),
                "no-pattern" to listOf(error("Missing the property `pattern`, `patterns`, or `pattern-either`")),
                "comparison" to listOf(error("Unsupported `metavariable-comparison` on `\$X`")),
                "negated-focus" to listOf(error("Unsupported negated `focus-metavariable: \$X`")),
                "complex-metavariable-pattern" to listOf(error("Unsupported operator in the `metavariable-pattern` on `\$X`")),
                "metavariable-pattern" to listOf(error("Unsupported pattern `foo(...)` in the `metavariable-pattern` on `\$X`")),
                "inside-not-leaf" to listOf(error("Unsupported `pattern-inside` that is not a single pattern")),
                "not-inside-not-leaf" to listOf(error("Unsupported `pattern-not-inside` that is not a single pattern")),
                "unsupported-construct" to listOf(error("Unsupported pattern `for (;;) { a(\$X); }`")),
                "never-matches" to listOf(error("The patterns of the rule can never match together")),
                "item-without-operator" to listOf(error("An item of `patterns` has no supported operator")),
                "action-list-failure" to listOf(error("Failed to parse the pattern `a.\$...M()`")),
                "no-sources" to listOf(error("Missing the property `pattern-sources`")),
                "no-sinks" to listOf(error("Missing the property `pattern-sinks`")),
                "sinks-dropped" to listOf(
                    error("Unsupported `pattern-regex: sink` in a sink"),
                    error("Failed to parse the pattern `sink(` in a sink"),
                ),
                "sources-dropped" to listOf(
                    error("Unsupported `pattern-regex: src` in a source"),
                    error("Failed to parse the pattern `src(` in a source"),
                ),
                "lib-broken" to listOf(error("Failed to parse the pattern `sink(`")),
                "lib-sources-broken" to listOf(error("Failed to parse the pattern `src(` in a source")),
                "join" to listOf(error("The referenced rule `java/t.yaml:lib-broken` failed to load")),
                "join-on-broken" to listOf(error("The referenced rule `java/t.yaml:broken` failed to load")),
                "join-no-sources" to listOf(error("Missing the property `pattern-sources` in the rule joined as `a` on the left of `->`")),
                "join-no-section" to listOf(error("Missing the property `join` for `mode: join`")),
                "join-broken" to listOf(error("Failed to parse the pattern `src(` in a source of the rule joined as `c`")),
                "join-no-on" to listOf(error("Missing the property `on` in `join`")),
            ),
            trace.problemsByRule(),
        )
        assertEquals(
            listOf("Ignored the unknown property `pattern-whatever`"),
            trace.fileTraces.single().entries.problems().map { it.message.substringBefore(" at line") },
        )
        assertEquals(emptySet(), loaded)
    }

    @Test
    fun `a rule that loads lists the problems of the parts it dropped or ignored as its warnings`() {
        val (trace, loaded) = load(
            rule("first", "pattern-either:\n  - pattern: a(\n  - pattern: b()"),
            rule("second", "pattern-either:\n  - pattern: a(\n  - pattern: c()"),
            rule("either", "pattern-either:\n  - pattern: \$F(...)\n  - pattern: a()"),
            rule("only-negative", "pattern-either:\n  - pattern: a()\n  - patterns:\n      - pattern-not: b()"),
            rule(
                "metavariable-either",
                """
                patterns:
                  - pattern: a(${'$'}X)
                  - metavariable-pattern:
                      metavariable: ${'$'}X
                      pattern-either:
                        - pattern: foo(...)
                        - pattern: "bar"
                """,
            ),
            rule("source-dropped", "mode: taint\npattern-sources:\n  - pattern: src(\n  - pattern: src()\npattern-sinks:\n  - pattern: sink(...)"),
            rule(
                "item",
                """
                mode: taint
                pattern-sources:
                  - pattern: src()
                    label: A
                pattern-sinks:
                  - pattern: sink(...)
                  - requires: A
                pattern-sanitizers:
                  - patterns:
                      - pattern: clean(...)
                      - {}
                """,
            ),
            rule(
                "constraint",
                """
                mode: taint
                pattern-sources:
                  - pattern: src()
                pattern-sinks:
                  - patterns:
                      - pattern: sink(${'$'}X)
                      - focus-metavariable: ${'$'}X
                      - metavariable-regex:
                          metavariable: ${'$'}X
                          regex: abc
                """,
            ),
            rule(
                "requires",
                """
                mode: taint
                pattern-sources:
                  - pattern: src()
                    label: A
                pattern-sinks:
                  - pattern: sink(...)
                    requires: A and
                """,
            ),
            rule(
                "requires-list",
                "mode: taint\npattern-sources:\n  - pattern: src()\n    label: A\npattern-sinks:\n  - patterns:\n" +
                    "      - pattern: sink(\$X)\n    requires:\n      - \$X: A",
            ),
            rule(
                "sanitizers",
                "mode: taint\npattern-sources:\n  - pattern: src()\npattern-sanitizers:\n  - pattern: void \$M(String \$P) { ... }\n" +
                    "  - pattern: return \$X;\npattern-sinks:\n  - pattern: sink(...)",
            ),
            rule("dup", "pattern: a()"),
            rule("dup", "pattern: b()"),
            join(
                "join",
                listOf(inlineRule("left", sources), inlineRule("right", sink)),
                listOf("left" to "a", "right" to "b"),
                listOf("a.${'$'}X -> b.${'$'}X"),
            ),
        )

        val brokenA = warning("Failed to parse the pattern `a(`")
        assertEquals(
            mapOf(
                "first" to listOf(brokenA),
                "second" to listOf(brokenA),
                "either" to listOf(warning("An alternative of the rule matches any call with no condition")),
                "only-negative" to listOf(warning("An alternative of the rule has no positive pattern")),
                "metavariable-either" to listOf(
                    warning("Unsupported pattern `foo(...)` in a `pattern-either` of the `metavariable-pattern` on `\$X`"),
                ),
                "source-dropped" to listOf(warning("Failed to parse the pattern `src(` in a source")),
                "item" to listOf(
                    warning("A sink has no supported operator"),
                    warning("An item of `patterns` in a sanitizer has no supported operator"),
                ),
                "constraint" to listOf(warning("Ignored the constraints on the metavariable `\$X`")),
                "requires" to listOf(warning("Ignored the invalid `requires: A and` in a sink")),
                "requires-list" to listOf(warning("Ignored the unsupported `requires` list in a sink")),
                "sanitizers" to listOf(
                    warning("Unsupported pattern `void \$M(String \$P) { ... }` in a sanitizer"),
                    warning("A sanitizer is not a call"),
                ),
                "dup" to listOf(warning("Skipped a second rule with the rule ID `java/t.yaml:dup`")),
                "join" to listOf(warning("Failed to parse the pattern `other(` in a source of the rule joined as `a`")),
            ),
            trace.problemsByRule(),
        )
        assertEquals(trace.problemsByRule().keys, loaded)
    }

    @Test
    fun `syntax error causes are all the errors of the parser with the column of a one-line pattern or the line of a longer one`() {
        val (trace, _) = load(rule("broken", "pattern: a(b c)"))
        val manyTokens = "{'a', 'b', 'c', 'd', 'e'}"

        assertEquals(
            listOf("mismatched input '<EOF>' expecting {'throws', '{'} at column 7"),
            trace.errorEntries().first { it.message.startsWith("Failed to parse") }.causes,
        )
        assertEquals(
            (2..5).map { "mismatched input '<EOF>' expecting $manyTokens at column $it" },
            syntaxErrorCauses("a(", (1..4).map { "line 1:$it mismatched input '<EOF>' expecting $manyTokens" }),
        )
        assertEquals(
            listOf("mismatched input '<EOF>' expecting ')' at column 3"),
            syntaxErrorCauses("a(\n", listOf("line 2:0 mismatched input '<EOF>' expecting ')'")),
        )
        assertEquals(
            listOf("extraneous input ')' expecting {';', ','} at line 2 of the pattern"),
            syntaxErrorCauses("a(\n  b))", listOf("line 2:3 extraneous input ')' expecting {';', ','}")),
        )
    }

    @Test
    fun `a problem of a part is an error in place of the error that nothing of the part is left`() {
        val ruleTrace = SemgrepRuleLoadTrace("java/t.yaml:a", "a")
        ruleTrace.stepTrace(Step.AUTOMATA_TO_TAINT_RULE).apply {
            error(FailedToLoadPart(RulePart.SOURCE, "Unexpected state"))
            error(FailedToLoadPart(RulePart.SANITIZER, "Unexpected state"))
            error(NothingToMatch(RulePart.SOURCE))
        }

        assertEquals(
            listOf(Triple(Severity.BLOCKING, "Failed to load a source", listOf("Unexpected state"))),
            listOf(ruleTrace).reportedProblems().map { Triple(it.severity, it.message, it.causes) },
        )
    }

    @Test
    fun `a problem of a part has one message that names the dropped part under a warning and the rule under an error`() {
        fun messages(problem: PatternProblem, joinedAs: String? = null) =
            listOf(false, true).map { ReportedPatternProblem(problem, isError = it, joinedAs).message }

        val broken = PatternParsingFailure(RulePart.RULE, "a(", emptyList())
        val brokenSource = PatternParsingFailure(RulePart.SOURCE, "a(", emptyList())
        assertEquals(List(2) { "Failed to parse the pattern `a(`" }, messages(broken))
        assertEquals(List(2) { "Failed to parse the pattern `a(` in a source" }, messages(brokenSource))
        assertEquals(List(2) { "Failed to parse the pattern `a(` in the rule joined as `c`" }, messages(broken, joinedAs = "c"))
        assertEquals(
            List(2) { "Failed to parse the pattern `a(` in a source of the rule joined as `c`" },
            messages(brokenSource, joinedAs = "c"),
        )
        assertEquals(
            listOf("An alternative of the rule has no positive pattern", "The rule has no positive pattern"),
            messages(RuleHasNoPatterns(RulePart.RULE)),
        )
        assertEquals(
            listOf("An alternative of the rule joined as `c` can never match", "The rule joined as `c` can never match"),
            messages(EmptyAutomataAfterGeneratedEdgeElimination(RulePart.RULE), joinedAs = "c"),
        )
        assertEquals(List(2) { "A sink has no positive pattern" }, messages(RuleHasNoPatterns(RulePart.SINK)))
        assertEquals(
            List(2) { "A sink of the rule joined as `c` has no positive pattern" },
            messages(RuleHasNoPatterns(RulePart.SINK), joinedAs = "c"),
        )
        assertEquals("An alternative of the rule has no positive pattern", RuleHasNoPatterns(RulePart.RULE).message)
    }
}
