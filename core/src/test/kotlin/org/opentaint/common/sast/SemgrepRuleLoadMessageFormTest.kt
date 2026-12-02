package org.opentaint.common.sast

import org.opentaint.dataflow.configuration.LoadProblem
import org.opentaint.semgrep.pattern.*
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Category
import org.opentaint.semgrep.pattern.SemgrepErrorEntry.Severity
import org.opentaint.semgrep.pattern.conversion.JavaLanguageStrategy
import org.opentaint.semgrep.pattern.conversion.MetavarAtom
import org.opentaint.semgrep.pattern.conversion.PatternResult
import kotlin.reflect.KClass
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SemgrepRuleLoadMessageFormTest {
    private val multiLinePattern = "${'$'}X.exec(\n    ${'$'}CMD, ...)"

    private val longPattern = "void ${'$'}M(String ${'$'}A, String ${'$'}B, String ${'$'}C, String ${'$'}D) { ... }"

    private val goRawStringPattern = "fmt.Sprintf(`%s`, ${'$'}X)"

    private val id = "java/a.yaml:sqli"

    private val samples: List<SemgrepRuleLoadErrorMessage> = listOf(
        DuplicateRule(id), AmbiguousOverride(id, "java/b.yaml:sqli"), UnknownRuleIdFilter(id, listOf()),
        SemgrepStyleRuleIdCollision("java.sqli", listOf(id)), SemgrepStyleRuleIdCollision("java.sqli", listOf(id, "java/b.yaml:sqli")),
        SkippedSelectedRuleBySeverity(id, "note"), SkippedSelectedLibraryRule(id), SkippedSelectedDisabledRule(id),
        SkippedSelectedJoinItem(id, "java/a.yaml:join"), SkippedSelectedOverriddenRule(id, "java/b.yaml:sqli"),
        SkippedJoinOfExcludedRule(id, "src", isTag = false), SkippedJoinOfExcludedRule(id, "src", isTag = true),
        NoRuleSelected(), MissingRuleProperty("languages"), MissingRuleProperty("languages", isEmpty = true),
        UnknownSeverity("EROR", listOf("ERROR")),
        RuleOverridesNothing(id, isKnown = false, isDisabled = false, listOf()),
        RuleOverridesNothing(id, isKnown = true, isDisabled = true, listOf(id)),
        RuleOverridesNothing(id, isKnown = true, isDisabled = false, listOf(id)), OverriddenByFailedRule(id),
        OverrideLoop(listOf(id)), OverrideLoop(listOf(id, "java/a.yaml:b")), OverrideLoop(listOf(id, "java/a.yaml:b", "java/a.yaml:c")),
        JoinRuleWithoutJoinSection(), UnsupportedMode("extract"), FailedToLoadRule("Timeout after 10s"),
        NothingToMatch(RulePart.RULE), NothingToMatch(RulePart.SOURCE), NothingToMatch(RulePart.SINK, isJoin = true),
        NothingToMatch(RulePart.SOURCE, joinedAs = "src"), JoinedRuleWithoutSources("src#1"),
        RefRuleNotRegistered(id, listOf()), RefRuleDisabled(id), RefRuleNotLoaded(id), IncorrectJoinOnCondition("src"),
        JoinRuleWithoutJoinOn(isMissing = true), JoinRuleWithoutJoinOn(isMissing = false),
        JoinRuleMetavarExpected("foo()", inRenames = false), JoinRuleMetavarExpected("foo()", inRenames = true),
        FailedToLoadRuleSetFromYaml(LoadProblem("Failed to load the rules", listOf("Unexpected end of input"))),
        UnknownProperty("patern", 5, 5, listOf("pattern")), JoinOnConditionParseFailed("src.\$X sink.\$Y"),
        UnsupportedPattern(), UnexpectedComplexPattern("an item of `patterns`"),
        TaintItemWithoutOperator(RulePart.SANITIZER, null), TaintItemWithoutOperator(RulePart.SOURCE, "an item of `pattern-either`"),
        PatternInsideIsNotLeaf(RulePart.SINK, negated = true), NotImplementedNegatedMetavarFocus(RulePart.RULE, "\$X"),
        NotImplementedMetavarCond(RulePart.SOURCE, "\$X"), NotImplementedComplexMetavarPattern(RulePart.PROPAGATOR, "\$X"),
        NotImplementedRegex(RulePart.SANITIZER, "`.*`", negated = true), RuleHasNoPatterns(RulePart.SOURCE),
        PatternParsingFailure(RulePart.RULE, multiLinePattern, listOf("mismatched input '(' expecting ';' at column 3")),
        PatternParsingFailure(RulePart.SINK, goRawStringPattern, emptyList()),
        PatternNotSupported(RulePart.SANITIZER, "$longPattern\n$longPattern", listOf("control flow statements are not supported")),
        PatternNotSupported(RulePart.SOURCE, null, listOf("the object of a call is not supported")),
        FailedToLoadPart(RulePart.SOURCE, "Unexpected state"), RuleContainsIncompatiblePatterns(RulePart.SINK),
        MetavarConstraintParsingFailure(
            RulePart.RULE, "\$X", "foo(...)", isSyntaxError = false, listOf("only a string literal or a dotted name is supported"),
        ),
        MetavarConstraintParsingFailure(RulePart.SINK, "\$X", "foo(", isSyntaxError = true, listOf("mismatched input '<EOF>' at column 5")),
        MetavarConstraintPatternSkipped("\$X", "foo(", isSyntaxError = true, listOf("mismatched input '<EOF>' at column 5")),
        EmptyAutomataAfterGeneratedEdgeElimination(RulePart.RULE), TaintRuleMatchAnything(RulePart.SINK),
        JoinRuleWithUnsupportedOperation(SemgrepJoinOnOperation.EQ), JoinRuleWithChainedOperations("b#0"),
        JoinSinkMetavarConflict("sink#1"), JoinMetavarNotReferenced("sink", "\$X"), JoinOnTaintRuleWithNonEmptySources("sink"),
        LeftTaintRuleShouldNotHaveSinks("src"), LeftTaintRuleMustHaveSources("src"), ComplexMetavarInJoin("\$A&\$B"),
        JoinIsImpossibleNoLabelFound("src", "\$X"), EmptyTagExpansion("sql-source", "java"), EmptyTagExpansion("sql-source", null),
        JoinRefMissingTarget("src"), JoinRefAmbiguousTarget("src"), JoinRefExcludeRequiresTag("src"),
        JoinRefToUnsupportedRuleKind("java/a.yaml:join"), JoinRefDuplicateAlias("src"), NonMethodCallCleaner(),
        IgnoredMetavarConstraint(MetavarAtom.create("\$X")), UnsupportedRuleSinkWithRequires.RequiresMetaVars(),
        UnsupportedRuleSinkWithRequires.UnparsedRequires(RulePart.SOURCE, "A and"),
        UnsupportedGoTaintItem.NotACall(RulePart.SOURCE), UnsupportedGoTaintItem.OnGlobal(RulePart.SINK),
        UnsupportedGoTaintItem.OnFieldRead(RulePart.SANITIZER),
        // only for the log
        AutomataBuildIssues(), EmptyPatternsAfterConvertToRawRule(2), FailedParseNormalizedRule(2), FailedResolveMetaVar(),
        FailedToConvertToActionList(), EmptyAcceptingState(), UnexpectedAnalysisEndEdge(), LoopVarAssign(),
        EdgesWithoutPositivePredicate(3), TaintRuleHasNoLabels(), PlaceholderMethodName(), PlaceholderTypeName(),
        PlaceholderAnnotation(), PlaceholderStringValue(),
    )

    /** A [PatternProblem] as the report lists it under either label for its rule or a joined rule, with the class of the problem. */
    private val reportedPatternProblems: List<Pair<SemgrepRuleLoadErrorMessage, KClass<*>>> =
        samples.filterIsInstance<PatternProblem>().flatMap { problem ->
            listOf(false, true).flatMap { isError ->
                listOf(ReportedPatternProblem(problem, isError), ReportedPatternProblem(problem, isError, joinedAs = "src"))
            }.map { it to problem::class }
        }

    /** The problems of a part that the loader dropped: they have the form of an error under either label. */
    private fun SemgrepRuleLoadErrorMessage.isPartProblem(): Boolean =
        this is PatternProblem || this is ReportedPatternProblem || this is MetavarConstraintPatternSkipped

    /** The messages whose causes are texts of other libraries or of exceptions, as they are. */
    private val foreignCauses: Set<KClass<*>> = setOf(
        FailedToLoadRule::class,
        FailedToLoadRuleSetFromYaml::class,
        PatternParsingFailure::class,
        MetavarConstraintParsingFailure::class,
        MetavarConstraintPatternSkipped::class,
        FailedToLoadPart::class,
    )

    @Test
    fun `every message of the catalog has a sample`() {
        val withSample = (samples + reportedPatternProblems.map { it.first }).map { it::class }.toSet()
        val withoutSample = SemgrepRuleLoadErrorMessage::class.concreteSubclasses() - withSample
        assertEquals(emptyList(), withoutSample.map { it.qualifiedName })
    }

    @Test
    fun `a warning starts with a verb in the past tense unless it is a problem of a part, and every other message has the form of an error`() {
        val reported = samples.filter { it.category != Category.INTERNAL_WARNING }.map { it to it::class } + reportedPatternProblems
        val violations = reported.associate { (sample, kind) ->
            val startsWithVerb = sample.severity == Severity.NON_BLOCKING && !sample.isPartProblem()
            sample.message to messageFormViolations(sample.message, startsWithVerb) +
                causeFormViolations(sample.causes, ownCauses = kind !in foreignCauses)
        }.filterValues { it.isNotEmpty() }
        assertEquals(emptyMap(), violations)
    }

    @Test
    fun `a value with a backtick is in double backticks`() {
        val message = PatternParsingFailure(RulePart.SINK, goRawStringPattern, emptyList()).message
        assertTrue("`` fmt.Sprintf(`%s`, \$X) ``" in message, message)
    }

    @Test
    fun `problems of broken rule files have the form of a load problem`() {
        val rule = "  - id: a\n    message: m\n    severity: ERROR\n    languages: [java]\n"
        val files = listOf(
            "rules:\n  - id: a\n    message: [x\n    pattern: a()\n",
            "rules:\n  - message: m\n    severity: ERROR\n    pattern: a()\n",
            "rules:\n  - message: m\n    pattern: a()\n",
            "rules:\n${rule}    pattern-either: a()\n",
            "rules:\n${rule}    patern: a()\n    pattern: a()\n",
            "rules:\n${rule}    pattern: a()\n    pattern: b()\n",
            "rules: a\n",
            "",
        )
        val trace = SemgrepLoadTrace()
        files.forEachIndexed { i, text -> parseSemgrepYaml(text, trace.fileTrace("$i.yaml")) }

        val entries = trace.fileTraces.flatMap { it.entries }.filterIsInstance<SemgrepErrorEntry>()
        assertEquals(files.size, entries.size, entries.toString())
        entries.forEach { assertMessageForm(LoadProblem(it.message, it.causes), isWarning = it.severity == Severity.NON_BLOCKING) }
    }

    @Test
    fun `causes of unsupported patterns are in the words of the author`() {
        val strategy = JavaLanguageStrategy()
        val expected = mapOf(
            "\$X" to "a pattern must be a call, an object creation, an assignment, a return, or a declaration",
            "a.\$_()" to "a method name cannot be `\$_`",
            "foo.Bar x = \$Y;" to "an assignment to a variable other than a metavariable is not supported",
            "class Foo { int x; }" to "a class name must be a metavariable",
            "\$R \$M(String p) { ... }" to "a parameter name must be a metavariable",
            "void \$M(...) { ... }" to "the type `void` is not supported",
            "a(\$A[1])" to "an array index other than `...` is not supported",
            "@Foo(a = \"\$X\", b = 1) \$R \$M() { ... }" to "an annotation with several arguments is not supported",
            "for (;;) { a(); }" to "control flow statements are not supported",
            "a(1 2)" to "extraneous input '2' expecting ')' at column 5",
        )
        val causes = expected.mapValues { (pattern, _) ->
            when (val parsed = strategy.parser.parse(pattern)) {
                is PatternResult.Failure -> parsed.causes
                is PatternResult.Ok -> (strategy.converter.createActionList(parsed.value) as? PatternResult.Failure)?.causes.orEmpty()
            }.joinToString("; ")
        }
        assertEquals(expected, causes)

        val codeIdentifier = Regex("""\b[A-Za-z]+_[A-Za-z_]+\b|\b[A-Z][a-z]+[A-Z]\w*\b""")
        val violations = causes.values.filter { cause ->
            causeFormViolations(listOf(cause), ownCauses = true).isNotEmpty() ||
                codeIdentifier.containsMatchIn(textOutsideBackticks(cause).orEmpty())
        }
        assertEquals(emptyList(), violations)
    }

    private fun KClass<*>.concreteSubclasses(): Set<KClass<*>> =
        if (isSealed) sealedSubclasses.flatMapTo(hashSetOf()) { it.concreteSubclasses() } else setOf(this)
}
