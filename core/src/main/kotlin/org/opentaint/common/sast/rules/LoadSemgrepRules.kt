package org.opentaint.common.sast.rules

import kotlinx.serialization.Serializable
import mu.KLogging
import org.opentaint.common.sast.CommonAnalysisOptions
import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.semgrep.pattern.SemgrepErrorEntry
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Category
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Severity
import org.opentaint.semgrep.pattern.SemgrepLoadTrace
import org.opentaint.semgrep.pattern.SemgrepRuleLoader
import org.opentaint.semgrep.pattern.SemgrepTraceEntry
import org.opentaint.semgrep.pattern.conversion.LanguageStrategy
import kotlin.io.path.extension
import kotlin.io.path.readText
import kotlin.io.path.relativeTo
import kotlin.io.path.walk

private val logger = object : KLogging() {}.logger

/** The run-level problems are the ones of the rule selection. */
@Serializable
data class RuleLoadReport(
    val errors: List<LoadProblem> = emptyList(),
    val warnings: List<LoadProblem> = emptyList(),
    val files: List<File> = emptyList(),
) {
    @Serializable
    data class File(
        val path: String,
        val errors: List<LoadProblem> = emptyList(),
        val warnings: List<LoadProblem> = emptyList(),
        val rules: List<Rule> = emptyList(),
    )

    @Serializable
    data class Rule(
        val id: String,
        val errors: List<LoadProblem> = emptyList(),
        val warnings: List<LoadProblem> = emptyList(),
    )
}

fun CommonAnalysisOptions.loadSemgrepRules(
    strategies: List<LanguageStrategy<*, *>>,
): SemgrepRuleLoader.RuleLoadResult {
    val trace = SemgrepLoadTrace()
    val rules = parseSemgrepRules(strategies, trace)
    semgrepRuleLoadReport?.let { writeJson(it, RuleLoadReport.serializer(), trace.toReport(), "rule load report") }
    return rules
}

/**
 * The files are sorted by path. The traces of two rules with one ID, such as a rule and its
 * duplicate, make one rule of the report, and a problem that repeats is listed once.
 */
fun SemgrepLoadTrace.toReport(): RuleLoadReport {
    val files = fileTraces.sortedBy { it.path }.mapNotNull { file ->
        val rules = file.ruleTraces.groupBy { it.ruleIdInFile }.mapNotNull { (ruleId, traces) ->
            val entries = traces.flatMap { rule -> rule.entries + rule.steps.flatMap { it.entries } }
            RuleLoadReport.Rule(ruleId, entries.problems(Severity.BLOCKING), entries.problems(Severity.NON_BLOCKING))
                .takeIf { it.errors.isNotEmpty() || it.warnings.isNotEmpty() }
        }
        RuleLoadReport.File(file.path, file.entries.problems(Severity.BLOCKING), file.entries.problems(Severity.NON_BLOCKING), rules)
            .takeIf { it.errors.isNotEmpty() || it.warnings.isNotEmpty() || it.rules.isNotEmpty() }
    }
    return RuleLoadReport(entries.problems(Severity.BLOCKING), entries.problems(Severity.NON_BLOCKING), files)
}

private fun List<SemgrepTraceEntry>.problems(severity: Severity): List<LoadProblem> =
    filterIsInstance<SemgrepErrorEntry>()
        .filter { it.severity == severity && !(severity == Severity.NON_BLOCKING && it.category == Category.INTERNAL_WARNING) }
        .map { LoadProblem(it.message, it.causes) }
        .distinct()

private fun CommonAnalysisOptions.parseSemgrepRules(
    strategies: List<LanguageStrategy<*, *>>,
    semgrepTrace: SemgrepLoadTrace,
): SemgrepRuleLoader.RuleLoadResult {
    val loader = SemgrepRuleLoader(strategies)
    val ruleExt = arrayOf("yaml", "yml")
    for (rulesRoot in semgrepRuleSet) {
        rulesRoot.walk().filter { it.extension in ruleExt }.forEach { rulePath ->
            val rel = rulePath.relativeTo(rulesRoot)
            loader.registerRuleSet(rulePath.readText(), rel, rulesRoot, semgrepTrace)
        }
    }
    val loaded = loader.loadRules(
        semgrepSeverity, semgrepRuleId, semgrepRuleIdExclude, semgrepStyleRuleId, semgrepStyleRuleIdExclude,
        useSemgrepStyleRuleId = sarifGenerationOptions.useSemgrepStyleId,
        trace = semgrepTrace,
    )
    logger.info { "Total loaded ${loaded.rulesWithMeta.sumOf { it.first.size }} rules" }
    return loaded
}
