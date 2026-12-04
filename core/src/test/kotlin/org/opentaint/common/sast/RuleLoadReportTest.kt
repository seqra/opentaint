package org.opentaint.common.sast

import kotlinx.serialization.json.Json
import org.opentaint.common.sast.rules.RuleLoadReport
import org.opentaint.common.sast.rules.RuleLoadReport.File
import org.opentaint.common.sast.rules.RuleLoadReport.Rule
import org.opentaint.common.sast.rules.loadSemgrepRules
import org.opentaint.common.sast.rules.toReport
import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.semgrep.pattern.AutomataBuildIssues
import org.opentaint.semgrep.pattern.DuplicateRule
import org.opentaint.semgrep.pattern.NoRuleSelected
import org.opentaint.semgrep.pattern.NotImplementedRegex
import org.opentaint.semgrep.pattern.NothingToMatch
import org.opentaint.semgrep.pattern.ReportedPatternProblem
import org.opentaint.semgrep.pattern.RulePart
import org.opentaint.semgrep.pattern.SemgrepLoadTrace
import org.opentaint.semgrep.pattern.SemgrepRuleLoadErrorMessage
import org.opentaint.semgrep.pattern.SemgrepTraceEntry.Step
import org.opentaint.semgrep.pattern.UnknownProperty
import org.opentaint.semgrep.pattern.UnknownRuleIdFilter
import org.opentaint.semgrep.pattern.UnsupportedPattern
import org.opentaint.semgrep.pattern.conversion.JavaLanguageStrategy
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals

class RuleLoadReportTest {
    private val tmp: Path = Files.createTempDirectory("rule-load-report-test")
    private val reportFile = tmp.resolve("report.json")

    private fun rule(id: String, mode: String = "taint") = """
          - id: $id
            severity: ERROR
            message: m
            languages: [java]
            mode: $mode
            pattern-sources:
              - pattern: source(...)
            pattern-sinks:
              - pattern: sink(...)
    """.trimIndent()

    private fun rules(vararg rules: String) = "rules:\n" + rules.joinToString("\n") { it.prependIndent("  ") }

    private fun load(vararg ruleSet: Path, ruleIds: List<String> = emptyList()): RuleLoadReport {
        CommonAnalysisOptions(semgrepRuleSet = ruleSet.toList(), semgrepRuleId = ruleIds, semgrepRuleLoadReport = reportFile)
            .loadSemgrepRules(listOf(JavaLanguageStrategy()))
        val report = Json.decodeFromString<RuleLoadReport>(reportFile.readText())
        report.assertForm()
        return report
    }

    private fun SemgrepRuleLoadErrorMessage.problem() = LoadProblem(message, causes, unknownName)

    @Test
    fun `report has the problems of the run, the files, and the rules, and nothing else`() {
        val unknownProperty = UnknownProperty("pattern-foo", line = 3, column = 5, validProperties = listOf("pattern"))
        val regex = NotImplementedRegex(RulePart.RULE, "eval", negated = false)
        val trace = SemgrepLoadTrace()
        trace.error(Step.LOAD_RULESET, UnknownRuleIdFilter("java/a.yaml:x", listOf("java/a.yaml:a")))
        trace.error(Step.LOAD_RULESET, NoRuleSelected())
        trace.fileTrace("/rules/java/clean.yaml").ruleTrace("java/clean.yaml:b", "b").info("Skip disabled rule")
        val fileA = trace.fileTrace("/rules/java/a.yaml")
        fileA.info("Found 2 supported rules")
        fileA.error(Step.LOAD_RULESET, unknownProperty)
        val ruleA = fileA.ruleTrace("java/a.yaml:a", "a")
        ruleA.stepTrace(Step.BUILD_CONVERT_TO_RAW_RULE).error(regex)
        ruleA.stepTrace(Step.BUILD_CONVERT_TO_RAW_RULE).error(regex)
        ruleA.stepTrace(Step.BUILD).error(AutomataBuildIssues())
        ruleA.stepTrace(Step.BUILD).error(NothingToMatch(RulePart.RULE))
        fileA.ruleTrace("java/a.yaml:a", "a").stepTrace(Step.LOAD_RULESET).error(DuplicateRule("java/a.yaml:a"))
        fileA.ruleTrace("java/a.yaml:warned", "warned").stepTrace(Step.BUILD_CONVERT_TO_RAW_RULE).error(regex)
        fileA.ruleTrace("java/a.yaml:clean", "clean").stepTrace(Step.BUILD).error(AutomataBuildIssues())

        assertEquals(
            RuleLoadReport(
                errors = listOf(NoRuleSelected().problem()),
                warnings = listOf(UnknownRuleIdFilter("java/a.yaml:x", listOf("java/a.yaml:a")).problem()),
                files = listOf(
                    File(
                        "/rules/java/a.yaml",
                        warnings = listOf(unknownProperty.problem()),
                        rules = listOf(
                            Rule("a", errors = listOf(ReportedPatternProblem(regex, isError = true).problem())),
                            Rule("warned", warnings = listOf(regex.problem())),
                        ),
                    ),
                ),
            ),
            trace.toReport(),
        )
    }

    @Test
    fun `files are sorted by path`() {
        val trace = SemgrepLoadTrace()
        listOf("/rules/java/c.yaml", "/rules/java/a.yaml", "/rules/java/b.yaml").forEach {
            trace.fileTrace(it).error(Step.LOAD_RULESET, UnsupportedPattern())
        }

        assertEquals(listOf("/rules/java/a.yaml", "/rules/java/b.yaml", "/rules/java/c.yaml"), trace.toReport().files.map { it.path })
    }

    @Test
    fun `file path is absolute and a rule is reported under its id in the file`() {
        val root = tmp.resolve("rules")
        root.resolve("java").createDirectories().resolve("a.yaml").writeText(rules(rule("good"), rule("bad", mode = "foo")))
        root.resolve("java").resolve("b.yaml").writeText(rules(rule("good")))

        val report = load(root)

        assertEquals(
            listOf(root.resolve("java").resolve("a.yaml").toAbsolutePath().toString() to listOf("bad")),
            report.files.map { file -> file.path to file.rules.map { it.id } },
        )
    }

    @Test
    fun `ruleset given as a single file is reported at the path of that file`() {
        val ruleFile = tmp.resolve("single.yaml").also { it.writeText(rules(rule("bad", mode = "foo"))) }

        assertEquals(listOf(ruleFile.toAbsolutePath().toString()), load(ruleFile).files.map { it.path })
    }

    @Test
    fun `with rule ID filters the report has the problems of the run, the files, and the selected rules`() {
        val root = tmp.resolve("rules")
        val java = root.resolve("java").createDirectories()
        val otherTaint = rule("other-taint").replace("source(...)", "source(")
        java.resolve("a.yaml").writeText(rules(rule("good"), rule("bad", mode = "foo"), rule("other", mode = "foo"), otherTaint))
        java.resolve("b.yaml").writeText("rules: a\n")

        val report = load(root, ruleIds = listOf("java/a.yaml:good", "java/a.yaml:bad", "java/a.yaml:missing"))

        assertEquals(emptyList(), report.errors)
        val ruleIds = listOf("bad", "good", "other", "other-taint").map { "java/a.yaml:$it" }
        assertEquals(listOf(UnknownRuleIdFilter("java/a.yaml:missing", ruleIds).problem()), report.warnings)
        assertEquals(
            listOf(java.resolve("a.yaml") to listOf("bad"), java.resolve("b.yaml") to emptyList()),
            report.files.map { file -> Path.of(file.path) to file.rules.map { it.id } },
        )
    }
}
