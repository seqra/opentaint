package org.opentaint.common.sast

import kotlinx.serialization.json.Json
import org.opentaint.common.sast.rules.RuleLoadReport
import org.opentaint.common.sast.rules.loadSemgrepRules
import org.opentaint.semgrep.pattern.SemgrepFileLoadTrace
import org.opentaint.semgrep.pattern.SemgrepYamlRule
import org.opentaint.semgrep.pattern.getBoolKeyOrFalse
import org.opentaint.semgrep.pattern.SemgrepRuleUtils
import org.opentaint.semgrep.pattern.parseSemgrepYaml
import org.opentaint.semgrep.pattern.conversion.JavaLanguageStrategy
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.Path
import kotlin.io.path.extension
import kotlin.io.path.readText
import kotlin.io.path.relativeTo
import kotlin.io.path.walk
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * The report tells the truth about a set of broken rules, with and without a rule ID filter: an
 * error is on what did not load, and only on it.
 */
class RuleLoadInvariantTest {
    private val root: Path = Path.of(javaClass.getResource("/rule-load-report")!!.toURI())
    private val reportFile: Path = Files.createTempDirectory("rule-load-invariant-test").resolve("report.json")

    /** The rules of the resource by their IDs. */
    private val yamlRules: Map<String, SemgrepYamlRule> = root.walk().filter { it.extension == "yaml" }.flatMap { file ->
        val ruleSetName = file.relativeTo(root).toString()
        parseSemgrepYaml(file.readText(), SemgrepFileLoadTrace(ruleSetName))?.rules.orEmpty()
            .map { SemgrepRuleUtils.getRuleId(ruleSetName, it.id) to it }
    }.toMap()

    /** The library rules, the rules that other rules override, and the rules of other languages. */
    private val notMeantToRun: Set<String> = run {
        val overridden = yamlRules.mapNotNullTo(hashSetOf()) { (ruleId, rule) ->
            rule.options?.getScalar("overrides")?.content?.let { ruleId.substringBefore(':') + ":" + it }
        }
        yamlRules.filterTo(hashMapOf()) { (ruleId, rule) ->
            rule.options?.getBoolKeyOrFalse("lib") == true || ruleId in overridden || rule.languages.orEmpty().none { it == "java" }
        }.keys
    }

    private inner class Run(ruleIds: List<String>) {
        val report: RuleLoadReport
        val loaded: Set<String>
        val notSelected: Set<String> = if (ruleIds.isEmpty()) emptySet() else yamlRules.keys - ruleIds.toSet()

        init {
            val result = CommonAnalysisOptions(semgrepRuleSet = listOf(root), semgrepRuleId = ruleIds, semgrepRuleLoadReport = reportFile)
                .loadSemgrepRules(listOf(JavaLanguageStrategy()))
            report = Json.decodeFromString(reportFile.readText())
            loaded = result.rulesWithMeta.mapTo(hashSetOf()) { it.second.ruleId }
        }

        val RuleLoadReport.File.ruleSetName: String get() = Path(path).relativeTo(root).toString()

        fun rules(filter: (RuleLoadReport.Rule) -> Boolean): Set<String> = report.files.flatMapTo(hashSetOf()) { file ->
            file.rules.filter(filter).map { SemgrepRuleUtils.getRuleId(file.ruleSetName, it.id) }
        }
    }

    private val runs = listOf(
        Run(emptyList()),
        Run(listOf("java/rules.yaml:skips-an-alternative", "java/rules.yaml:no-source-left", "java/rules.yaml:join-on-broken")),
    )

    @Test
    fun `a rule with an error is not loaded`() = runs.forEach { run ->
        assertEquals(emptySet(), run.rules { it.errors.isNotEmpty() } intersect run.loaded)
    }

    @Test
    fun `a rules file with an error loads no rule`() = runs.forEach { run ->
        val filesWithErrors = with(run) { report.files.filter { it.errors.isNotEmpty() }.map { "${it.ruleSetName}:" } }
        assertTrue(filesWithErrors.isNotEmpty())
        assertEquals(emptyList(), run.loaded.filter { ruleId -> filesWithErrors.any { ruleId.startsWith(it) } })
    }

    @Test
    fun `a rule that is not loaded has an error unless it is not meant to run or not selected`() = runs.forEach { run ->
        assertEquals(emptySet(), yamlRules.keys - run.loaded - run.rules { it.errors.isNotEmpty() } - notMeantToRun - run.notSelected)
    }

    @Test
    fun `a rule or a file with an error has no warning`() = runs.forEach { run ->
        val filesWithBoth = run.report.files.filter { it.errors.isNotEmpty() && it.warnings.isNotEmpty() }.map { it.path }
        assertEquals(emptyList(), filesWithBoth + run.rules { it.errors.isNotEmpty() && it.warnings.isNotEmpty() })
    }

    /** The generic errors such as "The rule has no pattern that can be matched" are left only for no other reason. */
    @Test
    fun `every rule that is not used says why`() = runs.forEach { run ->
        assertEquals(emptySet(), run.rules { rule -> rule.errors.any { it.message.endsWith("that can be matched") } })
    }

    @Test
    fun `a rule with only warnings is loaded`() = runs.forEach { run ->
        val withOnlyWarnings = run.rules { it.errors.isEmpty() && it.warnings.isNotEmpty() }
        assertTrue(withOnlyWarnings.isNotEmpty())
        assertEquals(emptySet(), withOnlyWarnings - run.loaded - notMeantToRun)
    }

    @Test
    fun `every problem has the form of its severity`() = runs.forEach { it.report.assertForm() }
}
