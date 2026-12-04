package org.opentaint.common.sast

import kotlinx.serialization.json.Json
import org.opentaint.common.sast.rules.RuleLoadReport
import org.opentaint.common.sast.rules.loadSemgrepRules
import org.opentaint.go.sast.project.GoProjectAnalysisOptions
import org.opentaint.jvm.sast.project.ProjectAnalysisOptions
import org.opentaint.project.GoProject
import org.opentaint.project.JavaProject
import org.opentaint.project.Project
import org.opentaint.semgrep.go.pattern.conversion.GoLanguageStrategy
import org.opentaint.semgrep.pattern.SemgrepRuleLoader
import org.opentaint.semgrep.pattern.conversion.JavaLanguageStrategy
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.readText
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals

class MixedLanguageRuleLoadTest {
    private val tmp: Path = Files.createTempDirectory("mixed-language-rule-load-test")
    private val rulesRoot = tmp.resolve("rules").also { root ->
        root.resolve("java").createDirectories().resolve("rules.yaml").writeText(rule("java-rule", "java"))
        root.resolve("go").createDirectories().resolve("rules.yaml").writeText(rule("go-rule", "go"))
        root.resolve("shared").createDirectories().resolve("rules.yaml").writeText(rule("both-rule", "go, java"))
    }

    private fun root(language: String): Path = rulesRoot.resolve(language).toAbsolutePath()

    private fun rule(id: String, language: String, mode: String = "taint") = """
        rules:
          - id: $id
            severity: ERROR
            message: m
            languages: [$language]
            mode: $mode
            pattern-sources:
              - pattern: source(...)
            pattern-sinks:
              - pattern: sink(...)
    """.trimIndent()

    @Test
    fun `each language gets its own rules and the rules that list it`() {
        val rules = CommonAnalysisOptions(semgrepRuleSet = listOf(rulesRoot))
            .loadSemgrepRules(listOf(JavaLanguageStrategy(), GoLanguageStrategy()))

        assertEquals(setOf("java/rules.yaml:java-rule", "shared/rules.yaml:both-rule"), rules.forLanguage("java").ruleIds())
        assertEquals(setOf("go/rules.yaml:go-rule", "shared/rules.yaml:both-rule"), rules.forLanguage("go").ruleIds())
    }

    @Test
    fun `mixed run writes one report with the rules of every language`() {
        root("java").resolve("broken.yaml").writeText(rule("java-broken", "java", mode = "foo"))
        root("go").resolve("broken.yaml").writeText(rule("go-broken", "go", mode = "foo"))
        val reportFile = tmp.resolve("report.json")
        val options = object : CommonProjectAnalyzer.OptionProvider {
            override fun commonOptions() = CommonAnalysisOptions(
                semgrepRuleSet = listOf(rulesRoot),
                semgrepRuleLoadReport = reportFile,
            )
            override fun javaOptions() = ProjectAnalysisOptions(common = commonOptions())
            override fun goOptions() = GoProjectAnalysisOptions(common = commonOptions())
        }
        val project = Project(
            javaProjects = listOf(JavaProject()),
            goProjects = listOf(GoProject(tmp.resolve("missing"))),
        )

        val status = CommonProjectAnalyzer(project, tmp.resolve("out"), runInTestMode = false, options).run()

        assertEquals(ProjectAnalysisStatus.OK, status)
        val report = Json.decodeFromString<RuleLoadReport>(reportFile.readText())
        assertEquals(
            mapOf(
                root("java").resolve("broken.yaml").toString() to listOf("java-broken"),
                root("go").resolve("broken.yaml").toString() to listOf("go-broken"),
            ),
            report.files.associate { file -> file.path to file.rules.map { it.id } },
        )
    }

    private fun SemgrepRuleLoader.RuleLoadResult.ruleIds() =
        rulesWithMeta.map { it.second.ruleId }.toSet()
}
