package org.opentaint.semgrep.pattern.conversion

import org.opentaint.semgrep.pattern.MetaVarConstraint
import org.opentaint.semgrep.pattern.NormalizedSemgrepRule
import org.opentaint.semgrep.pattern.ResolvedMetaVarInfo
import org.opentaint.semgrep.pattern.RulePart
import org.opentaint.semgrep.pattern.RuleWithMetaVars

/** Rewrites a normalized rule's AST before action-list conversion (language-specific AST transforms). */
interface RuleRewriter<P : Any> {
    fun rewrite(
        rule: RuleWithMetaVars<NormalizedSemgrepRule<P>, ResolvedMetaVarInfo>
    ): List<RuleWithMetaVars<NormalizedSemgrepRule<P>, ResolvedMetaVarInfo>>
}

/** Everything language-specific in the pipeline, selected by [language]. */
interface LanguageStrategy<P : Any, R> {
    val language: String
    val parser: SemgrepPatternParser<P>
    val rewriter: RuleRewriter<P>
    val converter: ActionListBuilder<P>
    val typeOps: LanguageTypeOps
    val taintRuleStrategy: TaintRuleStrategy<R, *, *, *>

    /** Extract a concrete metavar constraint value from a parsed constraint pattern, or null. */
    fun extractMetaVarConstraint(pattern: P): MetaVarConstraint?

    /** Why [extractMetaVarConstraint] gives null, in the words of the rule author. */
    val unsupportedMetaVarConstraintCause: String

    enum class SinkDiscardMode {
        NONE, TRIVIAL_CONDITION, TRIVIAL_CONDITION_WITH_EMPTY_FUNCTION;

        /** What a discarded sink is a part of: TRIVIAL_CONDITION_WITH_EMPTY_FUNCTION is the mode of a search rule. */
        val part: RulePart get() = if (this == TRIVIAL_CONDITION_WITH_EMPTY_FUNCTION) RulePart.RULE else RulePart.SINK
    }

    /** The metavariable that [metaVar] is, or null when it is not one. */
    fun parseMetaVar(metaVar: String): MetavarAtom?
}
