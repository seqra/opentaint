package org.opentaint.semgrep.pattern

import mu.KLogging
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Category
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Severity
import org.opentaint.semgrep.pattern.SemgrepTraceEntry.Step

data class SemgrepLoadTrace(
    val fileTraces: MutableList<SemgrepFileLoadTrace> = mutableListOf(),
    val entries: MutableList<SemgrepTraceEntry> = mutableListOf(),
) : SemgrepTraceLogger {
    override val logMessagePrefix: String
        get() = "rule selection"

    override fun addEntry(entry: SemgrepTraceEntry) {
        entries += entry
    }

    fun fileTrace(path: String): SemgrepFileLoadTrace =
        SemgrepFileLoadTrace(path).also { fileTraces.add(it) }
}

sealed interface SemgrepTraceLogger {
    fun addEntry(entry: SemgrepTraceEntry)

    val logMessagePrefix: String

    /** The level word, the message, and the causes. */
    fun format(message: SemgrepRuleLoadErrorMessage): String {
        val level = when {
            message.category == SemgrepErrorEntry.Category.INTERNAL_WARNING -> "Internal warning"
            message.severity == SemgrepErrorEntry.Severity.BLOCKING -> "Error"
            else -> "Warning"
        }
        return (listOf("$level: ${message.message}") + message.causes).joinToString(": ")
    }

    fun info(message: String) {
        addEntry(SemgrepInfoEntry(message))
        logger.info { "$logMessagePrefix | $message" }
    }

    fun error(
        step: Step,
        message: SemgrepRuleLoadErrorMessage,
    ) {
        val location = logMessagePrefix
        val enrichedMessage = format(message)

        addEntry(SemgrepErrorEntry(step, message))

        when {
            message.category == SemgrepErrorEntry.Category.INTERNAL_WARNING -> logger.warn { "$location | $enrichedMessage" }
            message.severity == SemgrepErrorEntry.Severity.BLOCKING -> logger.error { "$location | $enrichedMessage" }
            else -> logger.warn { "$location | $enrichedMessage" }
        }
    }

    companion object {
        private val logger = object : KLogging() {}.logger
    }
}

data class SemgrepFileLoadTrace(
    val path: String,
    val ruleTraces: MutableList<SemgrepRuleLoadTrace> = mutableListOf(),
    val entries: MutableList<SemgrepTraceEntry> = mutableListOf(),
) : SemgrepTraceLogger {
    override val logMessagePrefix: String
        get() = path.substringAfterLast('/')

    override fun addEntry(entry: SemgrepTraceEntry) {
        entries += entry
    }

    fun ruleTrace(ruleId: String, ruleIdInFile: String): SemgrepRuleLoadTrace =
        SemgrepRuleLoadTrace(ruleId, ruleIdInFile, logMessagePrefix).also { ruleTraces.add(it) }
}

/**
 * [joinedRuleTraces] are the traces of the rules defined in the join, each with the alias that
 * the join gives it as [joinedAs]: the report lists their problems under the join.
 */
data class SemgrepRuleLoadTrace(
    val ruleId: String,
    val ruleIdInFile: String,
    val parentLogMessagePrefix: String = "",
    val steps: MutableList<SemgrepRuleLoadStepTrace> = mutableListOf(),
    val entries: MutableList<SemgrepTraceEntry> = mutableListOf(),
    val joinedAs: String? = null,
    val joinedRuleTraces: MutableList<SemgrepRuleLoadTrace> = mutableListOf(),
) : SemgrepTraceLogger {
    override val logMessagePrefix: String
        get() = "$parentLogMessagePrefix/$ruleIdInFile"

    override fun addEntry(entry: SemgrepTraceEntry) {
        entries += entry
    }

    fun stepTrace(step: Step): SemgrepRuleLoadStepTrace =
        SemgrepRuleLoadStepTrace(step, logMessagePrefix).also { steps.add(it) }

    fun joinedRuleTrace(ruleId: String, ruleIdInFile: String, alias: String): SemgrepRuleLoadTrace =
        SemgrepRuleLoadTrace(ruleId, ruleIdInFile, logMessagePrefix, joinedAs = alias).also { joinedRuleTraces.add(it) }
}

data class SemgrepRuleLoadStepTrace(
    val step: Step,
    val parentLogMessagePrefix: String = "",
    val entries: MutableList<SemgrepTraceEntry> = mutableListOf(),
) : SemgrepTraceLogger {
    override val logMessagePrefix: String
        get() = "$parentLogMessagePrefix/${step.name.lowercase().replace('_', '-')}"

    override fun addEntry(entry: SemgrepTraceEntry) {
        entries += entry
    }

    fun error(message: SemgrepRuleLoadErrorMessage) = super.error(step, message)
}

sealed class SemgrepTraceEntry {
    enum class Step {
        LOAD_RULESET,
        BUILD,
        BUILD_CONVERT_TO_RAW_RULE,
        BUILD_PARSE_SEMGREP_RULE,
        BUILD_META_VAR_RESOLVING,
        BUILD_ACTION_LIST_CONVERSION,
        BUILD_TRANSFORM_TO_AUTOMATA,
        BUILD_TAINT_AUTOMATA,
        AUTOMATA_TO_TAINT_RULE,
    }
}

data class SemgrepInfoEntry(
    val message: String,
) : SemgrepTraceEntry()

data class SemgrepErrorEntry(
    val step: Step,
    val problem: SemgrepRuleLoadErrorMessage,
) : SemgrepTraceEntry() {
    val message: String get() = problem.message
    val category: Category get() = problem.category
    val severity: Severity get() = problem.severity
    val causes: List<String> get() = problem.causes

    enum class Category {
        RULE_ISSUE,
        UNSUPPORTED_FEATURE,
        INTERNAL_WARNING,
    }

    enum class Severity {
        BLOCKING,
        NON_BLOCKING,
    }
}

/** The problems of the entries without the internal warnings, which go only to the log. */
fun List<SemgrepTraceEntry>.problems(): List<SemgrepRuleLoadErrorMessage> =
    filterIsInstance<SemgrepErrorEntry>().map { it.problem }.filter { it.category != Category.INTERNAL_WARNING }

/**
 * The problems that the report lists under a file or a rule, or under a join for the rule joined
 * as [joinedAs]: only the errors of a thing with an error, the reasons why it is not used. A
 * [PatternProblem] of a part that a [NothingToMatch] error says nothing is left of is an error in
 * place of it. The warnings of a thing with an error stay in the log.
 */
fun List<SemgrepTraceEntry>.reportedProblems(joinedAs: String? = null): List<SemgrepRuleLoadErrorMessage> {
    val problems = problems()
    val errors = problems.filter { it.severity == Severity.BLOCKING }
    if (errors.isEmpty()) {
        return problems.map { if (it is PatternProblem) ReportedPatternProblem(it, isError = false, joinedAs) else it }
    }

    val goneParts = errors.filterIsInstance<NothingToMatch>().mapTo(hashSetOf()) { it.gonePart }
    val reasons = problems.filterIsInstance<PatternProblem>().filter { it.part in goneParts }
    val explainedParts = reasons.mapTo(hashSetOf()) { it.part }
    return errors.filterNot { it is NothingToMatch && it.gonePart in explainedParts } +
        reasons.map { ReportedPatternProblem(it, isError = true, joinedAs) }
}

/** The problems that the report lists under a rule: of its [traces] and of the rules defined in its join. */
fun List<SemgrepRuleLoadTrace>.reportedProblems(): List<SemgrepRuleLoadErrorMessage> {
    val all = flatMap { it.allEntries }.reportedProblems() +
        flatMap { it.joinedRuleTraces }.flatMap { it.allEntries.reportedProblems(it.joinedAs) }
    return all.filter { it.severity == Severity.BLOCKING }.ifEmpty { all }
}

val SemgrepRuleLoadTrace.allEntries: List<SemgrepTraceEntry>
    get() = entries + steps.flatMap { it.entries }

val SemgrepRuleLoadTrace.hasErrors: Boolean
    get() = allEntries.any { it is SemgrepErrorEntry && it.severity == Severity.BLOCKING }
