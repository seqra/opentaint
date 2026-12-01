package org.opentaint.semgrep.pattern.conversion

import org.opentaint.semgrep.pattern.ActionListSemgrepRule
import org.opentaint.semgrep.pattern.Formula
import org.opentaint.semgrep.pattern.MetaVarConstraint
import org.opentaint.semgrep.pattern.MetaVarConstraints
import org.opentaint.semgrep.pattern.NormalizedSemgrepRule
import org.opentaint.semgrep.pattern.RawMetaVarConstraint
import org.opentaint.semgrep.pattern.RawMetaVarInfo
import org.opentaint.semgrep.pattern.RawSemgrepRule
import org.opentaint.semgrep.pattern.ResolvedMetaVarInfo
import org.opentaint.semgrep.pattern.RuleWithMetaVars
import org.opentaint.semgrep.pattern.EmptyAcceptingState
import org.opentaint.semgrep.pattern.EmptyPatternsAfterConvertToRawRule
import org.opentaint.semgrep.pattern.FailedParseNormalizedRule
import org.opentaint.semgrep.pattern.FailedResolveMetaVar
import org.opentaint.semgrep.pattern.FailedToConvertToActionList
import org.opentaint.semgrep.pattern.FailedToLoadPart
import org.opentaint.semgrep.pattern.MetavarConstraintParsingFailure
import org.opentaint.semgrep.pattern.MetavarConstraintPatternSkipped
import org.opentaint.semgrep.pattern.PatternNotSupported
import org.opentaint.semgrep.pattern.PatternParsingFailure
import org.opentaint.semgrep.pattern.RulePart
import org.opentaint.semgrep.pattern.RuleContainsIncompatiblePatterns
import org.opentaint.semgrep.pattern.SemgrepMatchingRule
import org.opentaint.semgrep.pattern.SemgrepRule
import org.opentaint.semgrep.pattern.SemgrepRuleLoadStepTrace
import org.opentaint.semgrep.pattern.SemgrepRuleLoadTrace
import org.opentaint.semgrep.pattern.SemgrepTaintRule
import org.opentaint.semgrep.pattern.SemgrepTraceEntry.Step
import org.opentaint.semgrep.pattern.conversion.automata.SemgrepRuleAutomata
import org.opentaint.semgrep.pattern.conversion.automata.operations.containsAcceptState
import org.opentaint.semgrep.pattern.conversion.automata.transformSemgrepRuleToAutomata
import org.opentaint.semgrep.pattern.convertToRawRule
import org.opentaint.semgrep.pattern.transformOrIgnore
import kotlin.time.Duration.Companion.seconds

class SemgrepRuleAutomataBuilder<P : Any>(
    private val strategy: LanguageStrategy<P, *>,
) {
    data class Stats(
        var ruleParsingFailure: Int = 0,
        var ruleWithoutPattern: Int = 0,
        var metaVarResolvingFailure: Int = 0,
        var actionListConversionFailure: Int = 0,
        var emptyAutomata: Int = 0,
    ) {
        val isFailure: Boolean
            get() = (ruleParsingFailure + ruleWithoutPattern + metaVarResolvingFailure + actionListConversionFailure + emptyAutomata) > 0
    }

    val stats = Stats()

    fun build(
        semgrepRule: SemgrepRule<Formula>,
        semgrepRuleTrace: SemgrepRuleLoadTrace
    ): SemgrepRule<RuleWithMetaVars<SemgrepRuleAutomata, ResolvedMetaVarInfo>> {
        val c2rrTrace = semgrepRuleTrace.stepTrace(Step.BUILD_CONVERT_TO_RAW_RULE)
        val rawRules = convertToRawRule(semgrepRule, c2rrTrace)

        var ruleWithoutPattern = 0
        val normalRules = rawRules.fFlatMap { _, r ->
            if (r.patterns.isNotEmpty()) {
                listOf(r)
            } else {
                ruleWithoutPattern++
                emptyList()
            }
        }
        stats.ruleWithoutPattern += ruleWithoutPattern
        c2rrTrace.phaseError(ruleWithoutPattern) {
            error(EmptyPatternsAfterConvertToRawRule(ruleWithoutPattern))
        }

        val psrTrace = semgrepRuleTrace.stepTrace(Step.BUILD_PARSE_SEMGREP_RULE)
        var ruleParsingFailure = 0
        val parsedRules = normalRules.fFlatMap { part, r ->
            parseSemgrepRule(r, part, psrTrace)
                ?.let { listOf(r to it) }
                ?: run {
                    ruleParsingFailure++
                    emptyList()
                }
        }
        stats.ruleParsingFailure += ruleParsingFailure
        psrTrace.phaseError(ruleParsingFailure) {
            error(FailedParseNormalizedRule(ruleParsingFailure))
        }

        val mvrTrace = semgrepRuleTrace.stepTrace(Step.BUILD_META_VAR_RESOLVING)
        var metaVarResolvingFailure = 0
        val rulesWithResolvedMetaVar = parsedRules.flatMap { part, r ->
            r.resolveMetaVarInfo(part, mvrTrace)
                ?.let { listOf(it) }
                ?: run {
                    metaVarResolvingFailure++
                    emptyList()
                }
        }
        stats.metaVarResolvingFailure += metaVarResolvingFailure
        mvrTrace.phaseError(metaVarResolvingFailure) {
            error(FailedResolveMetaVar())
        }

        val ruleAfterRewrite = rulesWithResolvedMetaVar.flatMap { _, r ->
            val (raw, normalized) = r.rule
            strategy.rewriter.rewrite(RuleWithMetaVars(normalized, r.metaVarInfo))
                .map { rewritten -> rewritten.map { raw to it } }
        }

        val alcTrace = semgrepRuleTrace.stepTrace(Step.BUILD_ACTION_LIST_CONVERSION)
        var actionListConversionFailure = 0
        val ruleActionList = ruleAfterRewrite.fFlatMap { part, (raw, r) ->
            convertToActionList(raw, r, part, alcTrace)
                ?.let { listOf(it) }
                ?: run {
                    actionListConversionFailure++
                    emptyList()
                }
        }
        stats.actionListConversionFailure += actionListConversionFailure
        alcTrace.phaseError(actionListConversionFailure) {
            error(FailedToConvertToActionList())
        }

        val ruleActionListWithoutDuplicates = ruleActionList.removeDuplicateRules()

        val t2aTrace = semgrepRuleTrace.stepTrace(Step.BUILD_TRANSFORM_TO_AUTOMATA)
        var emptyAutomataFailure = 0
        val ruleAutomata = ruleActionListWithoutDuplicates.flatMap { part, r ->
            val automata = runCatching {
                transformSemgrepRuleToAutomata(r.rule, r.metaVarInfo, strategy.typeOps, automataBuildTimeout)
            }.onFailure {
                t2aTrace.error(FailedToLoadPart(part, it.message))
                return@flatMap emptyList()
            }.getOrThrow()

            if (automata.containsAcceptState()) {
                listOf(RuleWithMetaVars(automata, r.metaVarInfo))
            } else {
                t2aTrace.error(RuleContainsIncompatiblePatterns(part))
                emptyAutomataFailure++
                emptyList()
            }
        }

        stats.emptyAutomata += emptyAutomataFailure
        t2aTrace.phaseError(emptyAutomataFailure) {
            error(EmptyAcceptingState())
        }

        return ruleAutomata
    }

    /**
     * The action lists of the alternative [rule] that [raw] was rewritten into. A pattern that
     * fails is named as the author wrote it when the rewriting kept the patterns in their places.
     */
    private fun convertToActionList(
        raw: RawSemgrepRule,
        rule: NormalizedSemgrepRule<P>,
        part: RulePart,
        semgrepTrace: SemgrepRuleLoadStepTrace
    ): ActionListSemgrepRule? {
        fun convert(patterns: List<P>, rawPatterns: List<String>): List<SemgrepPatternActionList>? =
            patterns.mapIndexed { i, pattern ->
                when (val result = strategy.converter.createActionList(pattern)) {
                    is PatternResult.Ok -> result.value
                    is PatternResult.Failure -> {
                        val rawPattern = rawPatterns.getOrNull(i)?.takeIf { rawPatterns.size == patterns.size }
                        semgrepTrace.error(PatternNotSupported(part, rawPattern, result.causes))
                        return null
                    }
                }
            }

        return ActionListSemgrepRule(
            patterns = convert(rule.patterns, raw.patterns) ?: return null,
            patternNots = convert(rule.patternNots, raw.patternNots) ?: return null,
            patternInsides = convert(rule.patternInsides, raw.patternInsides) ?: return null,
            patternNotInsides = convert(rule.patternNotInsides, raw.patternNotInsides) ?: return null,
        )
    }

    private fun parseSemgrepRule(
        rule: RawSemgrepRule,
        part: RulePart,
        semgrepTrace: SemgrepRuleLoadStepTrace
    ): NormalizedSemgrepRule<P>? {
        fun parse(patterns: List<String>): List<P>? = patterns.map { pattern ->
            when (val result = strategy.parser.parse(pattern)) {
                is PatternResult.Ok -> result.value
                is PatternResult.Failure -> {
                    semgrepTrace.error(
                        if (result.isSyntaxError) PatternParsingFailure(part, pattern, result.causes)
                        else PatternNotSupported(part, pattern, result.causes)
                    )
                    return null
                }
            }
        }

        return NormalizedSemgrepRule(
            patterns = parse(rule.patterns) ?: return null,
            patternNots = parse(rule.patternNots) ?: return null,
            patternInsides = parse(rule.patternInsides) ?: return null,
            patternNotInsides = parse(rule.patternNotInsides) ?: return null,
        )
    }

    private inline fun <T, R, C> SemgrepRule<RuleWithMetaVars<T, C>>.fFlatMap(crossinline body: (RulePart, T) -> List<R>): SemgrepRule<RuleWithMetaVars<R, C>> =
        flatMap { part, r -> r.flatMap { body(part, it) } }

    private fun <T, C> SemgrepRule<RuleWithMetaVars<T, C>>.removeDuplicateRules() = when (this) {
        is SemgrepMatchingRule -> removeDuplicateRules()
        is SemgrepTaintRule -> removeDuplicateRules()
    }

    private fun <T, C> SemgrepMatchingRule<RuleWithMetaVars<T, C>>.removeDuplicateRules() =
        SemgrepMatchingRule(rules.distinct())

    private fun <T, C> SemgrepTaintRule<RuleWithMetaVars<T, C>>.removeDuplicateRules() =
        SemgrepTaintRule(sources.distinct(), sinks.distinct(), propagators.distinct(), sanitizers.distinct())

    private fun <R> RuleWithMetaVars<R, RawMetaVarInfo>.resolveMetaVarInfo(
        part: RulePart,
        semgrepTrace: SemgrepRuleLoadStepTrace
    ): RuleWithMetaVars<R, ResolvedMetaVarInfo>? {
        val resolvedInfo = resolveMetaVarInfo(metaVarInfo, part, semgrepTrace) ?: return null
        return RuleWithMetaVars(rule, resolvedInfo)
    }

    private fun resolveMetaVarInfo(
        info: RawMetaVarInfo,
        part: RulePart,
        semgrepTrace: SemgrepRuleLoadStepTrace
    ): ResolvedMetaVarInfo? {
        if (info.metaVariableConstraints.isEmpty()) {
            return ResolvedMetaVarInfo(info.focusMetaVars, emptyMap())
        }

        val constraints = info.metaVariableConstraints.mapValues { (metavarName, constraint) ->
            val failures = mutableListOf<Pair<String, PatternResult.Failure>>()
            val formula = constraint.transformOrIgnore {
                when (it) {
                    is RawMetaVarConstraint.Pattern -> {
                        patternConstraintValue(it.value)
                            .also { result -> if (result is PatternResult.Failure) failures += it.value to result }
                            .valueOrNull()
                    }

                    is RawMetaVarConstraint.RegExp -> {
                        MetaVarConstraint.RegExp(it.regex)
                    }
                }
            }

            failures.forEach { (pattern, failure) ->
                semgrepTrace.error(
                    if (formula == null) {
                        MetavarConstraintParsingFailure(part, metavarName, pattern, failure.isSyntaxError, failure.causes)
                    } else {
                        MetavarConstraintPatternSkipped(metavarName, pattern, failure.isSyntaxError, failure.causes)
                    }
                )
            }

            MetaVarConstraints(formula ?: return null)
        }

        return ResolvedMetaVarInfo(info.focusMetaVars, constraints)
    }

    private fun patternConstraintValue(pattern: String): PatternResult<MetaVarConstraint> =
        when (val parsed = strategy.parser.parse(pattern)) {
            is PatternResult.Failure -> parsed
            is PatternResult.Ok -> strategy.extractMetaVarConstraint(parsed.value)?.let { PatternResult.Ok(it) }
                ?: PatternResult.Failure(isSyntaxError = false, listOf(strategy.unsupportedMetaVarConstraintCause))
        }

    private fun SemgrepRuleLoadStepTrace.phaseError(failureCount: Int, body: SemgrepRuleLoadStepTrace.() -> Unit) {
        if (failureCount > 0) {
            body()
        }
    }

    companion object {
        private val automataBuildTimeout = 2.seconds
    }
}
