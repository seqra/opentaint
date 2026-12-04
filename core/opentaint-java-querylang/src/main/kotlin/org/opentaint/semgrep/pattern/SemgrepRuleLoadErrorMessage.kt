package org.opentaint.semgrep.pattern

import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.dataflow.configuration.UnknownName
import org.opentaint.dataflow.configuration.foreignCauses
import org.opentaint.dataflow.configuration.joinWithAnd
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Category
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Severity
import org.opentaint.semgrep.pattern.conversion.MetavarAtom

/**
 * A problem of the rule loading: a [Severity.BLOCKING] one is an error, a [Severity.NON_BLOCKING]
 * one a warning, see [LoadProblem]. A [Category.INTERNAL_WARNING] problem goes only to the log, and
 * only for what the author can do nothing about and what does not change the results. A
 * [PatternProblem] has one text under either label: a warning while the rule loads, one of its
 * errors when nothing of its part is left. A message names a rule by its full rule ID and says
 * "parse" for a pattern that is not valid code, "load" for the other steps.
 */
sealed class SemgrepRuleLoadErrorMessage(val category: Category, val severity: Severity) {
    abstract val message: String
    open val causes: List<String> get() = emptyList()
    open val unknownName: UnknownName? get() = null
}

sealed class RuleIssueBlockingMessage : SemgrepRuleLoadErrorMessage(Category.RULE_ISSUE, Severity.BLOCKING)
sealed class RuleIssueNonBlockingMessage : SemgrepRuleLoadErrorMessage(Category.RULE_ISSUE, Severity.NON_BLOCKING)
sealed class UnsupportedFeatureBlockingMessage : SemgrepRuleLoadErrorMessage(Category.UNSUPPORTED_FEATURE, Severity.BLOCKING)
sealed class UnsupportedFeatureNonBlockingMessage : SemgrepRuleLoadErrorMessage(Category.UNSUPPORTED_FEATURE, Severity.NON_BLOCKING)
sealed class InternalWarningNonBlockingMessage : SemgrepRuleLoadErrorMessage(Category.INTERNAL_WARNING, Severity.NON_BLOCKING)

private const val MAX_PATTERN_LENGTH = 50

private val whitespace = Regex("""\s+""")

/** The text with every run of whitespace, line breaks included, as one space. */
private fun String.oneLine(): String = trim().replace(whitespace, " ")

/** A value as the author wrote it, in backticks: double ones when the value has a backtick. */
fun backticked(value: String): String {
    val text = value.oneLine()
    return if ('`' in text) "`` $text ``" else "`$text`"
}

/** A pattern as a value of a message: on one line and shortened. */
fun backtickedPattern(pattern: String): String {
    val text = pattern.oneLine()
    return backticked(if (text.length <= MAX_PATTERN_LENGTH) text else text.take(MAX_PATTERN_LENGTH - 1).trimEnd() + "…")
}

private fun joinAlias(itemId: String): String = backticked(itemId.substringBefore('#'))

class DuplicateRule(ruleId: String) : RuleIssueNonBlockingMessage() {
    override val message: String = "Skipped a second rule with the rule ID ${backticked(ruleId)}"
}

class AmbiguousOverride(targetRuleId: String, previousRuleId: String) : RuleIssueNonBlockingMessage() {
    override val message: String =
        "Ignored the override of the rule ${backticked(targetRuleId)} because the rule ${backticked(previousRuleId)} overrides it too"
}

class SemgrepStyleRuleIdCollision(semgrepStyleRuleId: String, otherRuleIds: List<String>) : RuleIssueNonBlockingMessage() {
    override val message: String =
        "Found ${otherRuleIds.singleOrNull()?.let { "the rule ${backticked(it)}" } ?: "${otherRuleIds.size} other rules"} " +
            "with the same Semgrep-style rule ID ${backticked(semgrepStyleRuleId)}"

    override val causes: List<String> = if (otherRuleIds.size == 1) emptyList() else otherRuleIds
}

class UnknownRuleIdFilter(ruleId: String, validRuleIds: Collection<String>) : RuleIssueNonBlockingMessage() {
    override val message: String = "Found no rule with the rule ID ${backticked(ruleId)}"
    override val unknownName: UnknownName = UnknownName(ruleId, validRuleIds.sorted())
}

class SkippedSelectedRuleBySeverity(ruleId: String, severity: String) : RuleIssueNonBlockingMessage() {
    override val message: String = "Skipped the rule ${backticked(ruleId)} of the severity $severity"
}

class SkippedSelectedLibraryRule(ruleId: String) : RuleIssueNonBlockingMessage() {
    override val message: String = "Skipped the library rule ${backticked(ruleId)}"
}

class SkippedSelectedDisabledRule(ruleId: String) : RuleIssueNonBlockingMessage() {
    override val message: String = "Skipped the disabled rule ${backticked(ruleId)}"
}

class SkippedSelectedJoinItem(ruleId: String, joinRuleId: String) : RuleIssueNonBlockingMessage() {
    override val message: String = "Skipped the rule ${backticked(ruleId)} that is only used inside the join ${backticked(joinRuleId)}"
}

class SkippedSelectedOverriddenRule(ruleId: String, overridingRuleId: String) : RuleIssueNonBlockingMessage() {
    override val message: String = "Skipped the rule ${backticked(ruleId)} because the rule ${backticked(overridingRuleId)} overrides it"
}

class SkippedJoinOfExcludedRule(joinRuleId: String, alias: String, isTag: Boolean) : RuleIssueNonBlockingMessage() {
    override val message: String = if (isTag)
        "Skipped the rule ${backticked(joinRuleId)} because all rules joined as ${backticked(alias)} are excluded"
    else
        "Skipped the rule ${backticked(joinRuleId)} because the rule joined as ${backticked(alias)} is excluded"
}

class NoRuleSelected : RuleIssueBlockingMessage() {
    override val message: String = "No rule is left to run"
}

class MissingRuleProperty(property: String, isEmpty: Boolean = false) : RuleIssueBlockingMessage() {
    override val message: String = if (isEmpty) "The property `$property` is empty" else "Missing the property `$property`"
}

class UnknownSeverity(severity: String, knownSeverities: Collection<String>) : RuleIssueNonBlockingMessage() {
    override val message: String = "Treated the unknown severity ${backticked(severity)} as note"
    override val unknownName: UnknownName = UnknownName(severity, knownSeverities.sorted())
}

/** An override of a rule that is not loaded: [targetRuleId] is unknown, disabled, or failed to load. */
class RuleOverridesNothing(
    targetRuleId: String,
    isKnown: Boolean,
    isDisabled: Boolean,
    validRuleIds: Collection<String>,
) : RuleIssueNonBlockingMessage() {
    override val message: String = when {
        !isKnown -> "Ignored the override of the unknown rule ${backticked(targetRuleId)}"
        isDisabled -> "Ignored the override of the disabled rule ${backticked(targetRuleId)}"
        else -> "Ignored the override of the rule ${backticked(targetRuleId)}, which failed to load"
    }
    override val unknownName: UnknownName? = if (isKnown) null else UnknownName(targetRuleId, validRuleIds.sorted())
}

class OverriddenByFailedRule(overridingRuleId: String) : RuleIssueBlockingMessage() {
    override val message: String = "The overriding rule ${backticked(overridingRuleId)} failed to load"
}

class OverrideLoop(ruleIds: List<String>) : RuleIssueBlockingMessage() {
    override val message: String = when (ruleIds.size) {
        1 -> "The rule overrides itself"
        2 -> "The overrides of the rules ${ruleIds.joinWithAnd(::backticked)} form a cycle"
        else -> "The overrides of ${ruleIds.size} rules form a cycle"
    }
    override val causes: List<String> = if (ruleIds.size > 2) ruleIds else emptyList()
}

class JoinRuleWithoutJoinSection : RuleIssueBlockingMessage() {
    override val message: String = "Missing the property `join` for `mode: join`"
}

class UnsupportedMode(mode: String) : RuleIssueBlockingMessage() {
    override val message: String = "Unsupported mode ${backticked(mode)}, use search, taint, or join"
}

/**
 * No alternative of a search rule, no source or no sink of a taint rule, or no sink of a join is
 * left. The report lists the problems of [gonePart] in place of it, as the errors that tell why
 * the rule is not used, and lists it only when there are none. [joinedAs] is the alias of a rule
 * defined in a join, whose problems the report lists under the join.
 */
class NothingToMatch(
    val gonePart: RulePart,
    isJoin: Boolean = false,
    joinedAs: String? = null,
) : RuleIssueBlockingMessage() {
    private val what = when (gonePart) {
        RulePart.SOURCE -> "source"
        RulePart.SINK -> "sink"
        else -> "pattern"
    }
    override val message: String = when {
        isJoin -> "The join has no sink that can be matched"
        joinedAs != null -> "The rule joined as ${backticked(joinedAs)} has no $what that can be matched"
        gonePart == RulePart.RULE -> "The rule has no pattern that can be matched"
        else -> "The taint rule has no $what that can be matched"
    }
}

class FailedToLoadRule(causeMessage: String?) : RuleIssueBlockingMessage() {
    override val message: String = "Failed to load the rule"
    override val causes: List<String> = foreignCauses(causeMessage)
}

class AutomataBuildIssues : InternalWarningNonBlockingMessage() {
    override val message: String = "Automata build completed with non-fatal issues; some patterns may be skipped"
}

/** No source of the rule joined as [itemId] is left, and no problem of its sources tells why. */
class JoinedRuleWithoutSources(itemId: String) : RuleIssueBlockingMessage() {
    override val message: String =
        "The rule joined as ${joinAlias(itemId)} on the left of `->` has no source that can be matched"
}

class RefRuleNotRegistered(ruleId: String, validRuleIds: Collection<String>) : RuleIssueBlockingMessage() {
    override val message: String = "Unknown rule ${backticked(ruleId)} in `refs`"
    override val unknownName: UnknownName = UnknownName(ruleId, validRuleIds.sorted())
}

class RefRuleDisabled(ruleId: String) : RuleIssueBlockingMessage() {
    override val message: String = "The referenced rule ${backticked(ruleId)} is disabled"
}

class RefRuleNotLoaded(ruleId: String) : RuleIssueBlockingMessage() {
    override val message: String = "The referenced rule ${backticked(ruleId)} failed to load"
}

class IncorrectJoinOnCondition(alias: String) : RuleIssueBlockingMessage() {
    override val message: String = "Unknown alias ${backticked(alias)} in the `on` conditions"
}

class JoinRuleWithoutJoinOn(isMissing: Boolean) : RuleIssueBlockingMessage() {
    override val message: String =
        if (isMissing) "Missing the property `on` in `join`" else "The join has no `on` conditions"
}

class JoinRuleMetavarExpected(metaVarStr: String, inRenames: Boolean) : RuleIssueBlockingMessage() {
    override val message: String =
        "Invalid metavariable ${backticked(metaVarStr)} in ${if (inRenames) "`renames`" else "the `on` conditions"}"
}

class FailedToLoadRuleSetFromYaml(problem: LoadProblem) : RuleIssueBlockingMessage() {
    override val message: String = problem.message
    override val causes: List<String> = problem.causes
    override val unknownName: UnknownName? = problem.unknownName
}

/** Listed under the rules file, not the rule: kaml stops at the first unknown property of the file and names only it. */
class UnknownProperty(propertyName: String, line: Int, column: Int, validProperties: Collection<String>) : RuleIssueNonBlockingMessage() {
    override val message: String = "Ignored the unknown property ${backticked(propertyName)} at line $line, column $column"
    override val unknownName: UnknownName = UnknownName(propertyName, validProperties.sorted())
}

class JoinOnConditionParseFailed(condition: String) : RuleIssueBlockingMessage() {
    override val message: String =
        "Invalid `on` condition ${backticked(condition)}, use <alias>.<metavariable> -> <alias>.<metavariable>"
}

class UnsupportedPattern : UnsupportedFeatureBlockingMessage() {
    override val message: String = "Missing the property `pattern`, `patterns`, or `pattern-either`"
}

/** [parent] is where the item without an operator is, such as "an item of `patterns`". */
class UnexpectedComplexPattern(parent: String) : UnsupportedFeatureBlockingMessage() {
    override val message: String = "${parent.replaceFirstChar { it.uppercase() }} has no supported operator"
}

/**
 * A problem in a pattern of [part] that drops an alternative of the rule or a taint item. The
 * report lists it as a warning while something of [part] is left and as one of the errors of the
 * rule when nothing is, see [ReportedPatternProblem]. The message is the same but for its subject.
 */
sealed class PatternProblem(category: Category, val part: RulePart) : SemgrepRuleLoadErrorMessage(category, Severity.NON_BLOCKING) {
    abstract fun message(where: PartWords): String

    override val message: String get() = message(PartWords(part))
}

/**
 * The words for [part] in the message of a [PatternProblem]. They name what the label of the
 * message is true for: under a warning the alternative of the rule that is dropped, under an
 * error ([isError]) the rule that is not used. A taint item is "a source" under both. A rule
 * defined in a join, whose problems the report lists under the join, is named by its alias
 * [joinedAs]: "a source of the rule joined as `c`".
 */
class PartWords(part: RulePart, isError: Boolean = false, joinedAs: String? = null) {
    private val rule = "the rule" + joinedAs?.let { " joined as ${backticked(it)}" }.orEmpty()
    val words: String = when {
        part != RulePart.RULE -> if (joinedAs == null) part.words else "${part.words} of $rule"
        isError -> rule
        else -> "an alternative of $rule"
    }
    val subject: String = words.replaceFirstChar { it.uppercase() }
    val inPart: String = when {
        part != RulePart.RULE -> " in $words"
        joinedAs != null -> " in $rule"
        else -> ""
    }
}

/** [problem] as the report lists it: an error when nothing of its part is left, for the rule joined as [joinedAs]. */
class ReportedPatternProblem(
    problem: PatternProblem,
    isError: Boolean,
    joinedAs: String? = null,
) : SemgrepRuleLoadErrorMessage(problem.category, if (isError) Severity.BLOCKING else Severity.NON_BLOCKING) {
    override val message: String = problem.message(PartWords(problem.part, isError, joinedAs))
    override val causes: List<String> = problem.causes
}

/** "Failed to parse the pattern `p`" or "Unsupported pattern `p`". */
private fun patternReason(pattern: String, isSyntaxError: Boolean): String =
    if (isSyntaxError) "Failed to parse the pattern ${backtickedPattern(pattern)}"
    else "Unsupported pattern ${backtickedPattern(pattern)}"

/** [parent] is where the item without an operator is, such as "an item of `patterns`", or null for the item itself. */
class TaintItemWithoutOperator(part: RulePart, parent: String?) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    private val capitalizedParent = parent?.replaceFirstChar { it.uppercase() }
    override fun message(where: PartWords): String =
        if (capitalizedParent == null) "${where.subject} has no supported operator"
        else "$capitalizedParent in ${where.words} has no supported operator"
}

class PatternInsideIsNotLeaf(part: RulePart, negated: Boolean) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    private val operator = if (negated) "pattern-not-inside" else "pattern-inside"
    override fun message(where: PartWords): String = "Unsupported `$operator` that is not a single pattern${where.inPart}"
}

class NotImplementedNegatedMetavarFocus(part: RulePart, metavarName: String) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    private val operator = backticked("focus-metavariable: $metavarName")
    override fun message(where: PartWords): String = "Unsupported negated $operator${where.inPart}"
}

class NotImplementedMetavarCond(part: RulePart, metavarName: String) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    private val operator = "`metavariable-comparison` on ${backticked(metavarName)}"
    override fun message(where: PartWords): String = "Unsupported $operator${where.inPart}"
}

class NotImplementedComplexMetavarPattern(part: RulePart, metavarName: String) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    private val operator = "the `metavariable-pattern` on ${backticked(metavarName)}"
    override fun message(where: PartWords): String = "Unsupported operator in $operator${where.inPart}"
    override val causes: List<String> =
        listOf("only `pattern`, `pattern-regex`, `pattern-not`, `patterns`, and `pattern-either` are supported")
}

class NotImplementedRegex(part: RulePart, regex: String, negated: Boolean) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    private val operator = backtickedPattern("${if (negated) "pattern-not-regex" else "pattern-regex"}: $regex")
    override fun message(where: PartWords): String = "Unsupported $operator${where.inPart}"
}

class RuleHasNoPatterns(part: RulePart) : PatternProblem(Category.RULE_ISSUE, part) {
    override fun message(where: PartWords): String = "${where.subject} has no positive pattern"
}

class PatternParsingFailure(
    part: RulePart,
    private val pattern: String,
    override val causes: List<String>,
) : PatternProblem(Category.RULE_ISSUE, part) {
    override fun message(where: PartWords): String = patternReason(pattern, isSyntaxError = true) + where.inPart
}

/** [pattern] is null when the pattern that failed is not known after the rewriting of the alternative. */
class PatternNotSupported(
    part: RulePart,
    private val pattern: String?,
    override val causes: List<String>,
) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    override fun message(where: PartWords): String =
        if (pattern == null) "${where.subject} has an unsupported pattern"
        else patternReason(pattern, isSyntaxError = false) + where.inPart
}

class EmptyPatternsAfterConvertToRawRule(times: Int) : InternalWarningNonBlockingMessage() {
    override val message: String = "$times pattern variant(s) were dropped during normalization because they produced no positive patterns"
}

class FailedParseNormalizedRule(times: Int) : InternalWarningNonBlockingMessage() {
    override val message: String = "$times normalized pattern variant(s) failed to parse and were skipped"
}

class FailedResolveMetaVar : InternalWarningNonBlockingMessage() {
    override val message: String = "Failed to resolve a metavariable reference; the affected pattern variant will be skipped"
}

class FailedToConvertToActionList : InternalWarningNonBlockingMessage() {
    override val message: String = "Failed to convert a normalized pattern to an action list; the affected pattern variant will be skipped"
}

/** An alternative of the rule or a taint item that failed to load with an exception. */
class FailedToLoadPart(part: RulePart, causeMessage: String?) : PatternProblem(Category.RULE_ISSUE, part) {
    override fun message(where: PartWords): String = "Failed to load ${where.words}"
    override val causes: List<String> = foreignCauses(causeMessage)
}

class RuleContainsIncompatiblePatterns(part: RulePart) : PatternProblem(Category.RULE_ISSUE, part) {
    override fun message(where: PartWords): String = "The patterns of ${where.words} can never match together"
}

class EmptyAcceptingState : InternalWarningNonBlockingMessage() {
    override val message: String = "Automata built with no accepting states; the corresponding pattern variants were dropped"
}

/** A pattern of a `metavariable-pattern` that the analyzer cannot use and that the alternative needs. */
class MetavarConstraintParsingFailure(
    part: RulePart,
    metavarName: String,
    pattern: String,
    isSyntaxError: Boolean,
    override val causes: List<String>,
) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    private val failedPattern = "${patternReason(pattern, isSyntaxError)} in the `metavariable-pattern` on ${backticked(metavarName)}"
    override fun message(where: PartWords): String = failedPattern + where.inPart
}

/** A pattern of a `pattern-either` of a `metavariable-pattern` that the analyzer cannot use: only the pattern goes. */
class MetavarConstraintPatternSkipped(
    metavarName: String,
    pattern: String,
    isSyntaxError: Boolean,
    override val causes: List<String>,
) : UnsupportedFeatureNonBlockingMessage() {
    override val message: String =
        "${patternReason(pattern, isSyntaxError)} in a `pattern-either` of the `metavariable-pattern` on ${backticked(metavarName)}"
}

class EmptyAutomataAfterGeneratedEdgeElimination(part: RulePart) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    override fun message(where: PartWords): String = "${where.subject} can never match"
}

class UnexpectedAnalysisEndEdge : InternalWarningNonBlockingMessage() {
    override val message: String = "Encountered an unexpected end-of-analysis edge in the taint automata; it will be ignored"
}

class LoopVarAssign : InternalWarningNonBlockingMessage() {
    override val message: String = "Detected a loop variable assignment in taint flow; this pattern is not fully supported and may produce imprecise results"
}

class EdgesWithoutPositivePredicate(count: Int) : InternalWarningNonBlockingMessage() {
    override val message: String = "$count automata edge(s) have no positive predicate and were removed; rule coverage may be reduced"
}

class TaintRuleMatchAnything(part: RulePart) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    override fun message(where: PartWords): String = "${where.subject} matches any call with no condition"
}

class TaintRuleHasNoLabels : InternalWarningNonBlockingMessage() {
    override val message: String = "Taint rule defines no taint labels; sink 'requires' expressions cannot be evaluated and will be treated as unconditional"
}

class JoinRuleWithUnsupportedOperation(operation: SemgrepJoinOnOperation) : UnsupportedFeatureBlockingMessage() {
    override val message: String = "Unsupported `on` operator `${operation.op}`, use ${SemgrepJoinOnOperation.COMPOSE.op}"
}

class JoinRuleWithChainedOperations(itemId: String) : UnsupportedFeatureBlockingMessage() {
    override val message: String = "Unsupported chain of `on` conditions through the alias ${joinAlias(itemId)}"
    override val causes: List<String> = listOf("the alias is on the right of one condition and on the left of another")
}

class JoinSinkMetavarConflict(itemId: String) : RuleIssueBlockingMessage() {
    override val message: String = "The `on` conditions join the alias ${joinAlias(itemId)} on different metavariables"
}

class JoinMetavarNotReferenced(itemId: String, metavar: String) : RuleIssueBlockingMessage() {
    override val message: String = "The rule joined as ${joinAlias(itemId)} has no metavariable ${backticked(metavar)}"
}

class JoinOnTaintRuleWithNonEmptySources(itemId: String) : RuleIssueBlockingMessage() {
    override val message: String = "Unsupported `pattern-sources` in the rule joined as ${joinAlias(itemId)} on the right of `->`"
}

class LeftTaintRuleShouldNotHaveSinks(itemId: String) : RuleIssueBlockingMessage() {
    override val message: String = "Unsupported `pattern-sinks` in the rule joined as ${joinAlias(itemId)} on the left of `->`"
}

class LeftTaintRuleMustHaveSources(itemId: String) : RuleIssueBlockingMessage() {
    override val message: String =
        "Missing the property `pattern-sources` in the rule joined as ${joinAlias(itemId)} on the left of `->`"
}

class ComplexMetavarInJoin(metavar: String) : RuleIssueBlockingMessage() {
    override val message: String = "Unsupported metavariable ${backticked(metavar)} in the `on` conditions"
}

class JoinIsImpossibleNoLabelFound(itemId: String, label: String) : RuleIssueBlockingMessage() {
    override val message: String = "The rule joined as ${joinAlias(itemId)} has no source with the label ${backticked(label)}"
}

class EmptyTagExpansion(tag: String, language: String?) : RuleIssueBlockingMessage() {
    override val message: String = "No enabled ${language?.let { "`$it` " }.orEmpty()}rule has the tag ${backticked(tag)}"
}

class JoinRefMissingTarget(alias: String) : RuleIssueBlockingMessage() {
    override val message: String = "The reference ${backticked(alias)} has neither `rule` nor `tag`"
}

class JoinRefAmbiguousTarget(alias: String) : RuleIssueBlockingMessage() {
    override val message: String = "The reference ${backticked(alias)} has both `rule` and `tag`"
}

class JoinRefExcludeRequiresTag(alias: String) : RuleIssueBlockingMessage() {
    override val message: String = "The reference ${backticked(alias)} has `exclude` without `tag`"
}

class JoinRefToUnsupportedRuleKind(ruleId: String) : RuleIssueBlockingMessage() {
    override val message: String = "Unsupported reference to the join rule ${backticked(ruleId)}"
}

class JoinRefDuplicateAlias(alias: String) : RuleIssueBlockingMessage() {
    override val message: String = "Duplicate alias ${backticked(alias)}"
}

class NonMethodCallCleaner : PatternProblem(Category.UNSUPPORTED_FEATURE, RulePart.SANITIZER) {
    override fun message(where: PartWords): String = "${where.subject} is not a call"
}

class PlaceholderMethodName : InternalWarningNonBlockingMessage() {
    override val message: String = "Method name could not be resolved and was substituted with a placeholder; matching precision is reduced"
}

class PlaceholderTypeName : InternalWarningNonBlockingMessage() {
    override val message: String = "Type name could not be resolved and was substituted with a placeholder; matching precision is reduced"
}

class PlaceholderAnnotation : InternalWarningNonBlockingMessage() {
    override val message: String = "Annotation could not be resolved and was substituted with a placeholder; matching precision is reduced"
}

class IgnoredMetavarConstraint(metavar: MetavarAtom) : UnsupportedFeatureNonBlockingMessage() {
    override val message: String = "Ignored the constraints on the metavariable ${backticked(metavar.toString())}"
}

class PlaceholderStringValue : InternalWarningNonBlockingMessage() {
    override val message: String = "String value could not be resolved and was substituted with a placeholder; matching precision is reduced"
}

sealed class UnsupportedRuleSinkWithRequires(override val message: String) : UnsupportedFeatureNonBlockingMessage() {

    class RequiresMetaVars : UnsupportedRuleSinkWithRequires(
        "Ignored the unsupported `requires` list in a sink"
    )

    class UnparsedRequires(part: RulePart, requires: String) : UnsupportedRuleSinkWithRequires(
        "Ignored the invalid ${backticked("requires: $requires")} in ${part.words}"
    )
}

sealed class UnsupportedGoTaintItem(part: RulePart, private val predicate: String) : PatternProblem(Category.UNSUPPORTED_FEATURE, part) {
    override fun message(where: PartWords): String = "${where.subject} $predicate"
    override val causes: List<String> = listOf("not supported in Go rules yet")

    class NotACall(part: RulePart) : UnsupportedGoTaintItem(part, "is not a function call")

    class OnGlobal(part: RulePart) : UnsupportedGoTaintItem(part, "is on a global variable")

    class OnFieldRead(part: RulePart) : UnsupportedGoTaintItem(part, "is on a field read")
}
