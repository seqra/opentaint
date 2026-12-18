package org.opentaint.semgrep.pattern

import com.charleskorn.kaml.YamlMap
import org.opentaint.dataflow.configuration.CommonTaintConfigurationSinkMeta.Severity
import org.opentaint.dataflow.configuration.jvm.serialized.SinkMetaData
import org.opentaint.dataflow.jvm.ap.ifds.taint.PrimitiveTaintExt
import org.opentaint.semgrep.pattern.SemgrepTraceEntry.Step
import org.opentaint.semgrep.pattern.conversion.LanguageStrategy
import org.opentaint.semgrep.pattern.conversion.MetavarAtom
import org.opentaint.semgrep.pattern.conversion.SemgrepRuleAutomataBuilder
import org.opentaint.semgrep.pattern.conversion.taint.RuleConversionCtx
import org.opentaint.semgrep.pattern.conversion.taint.TaintAutomataJoinMetaVarRef
import org.opentaint.semgrep.pattern.conversion.taint.TaintAutomataJoinOperation
import org.opentaint.semgrep.pattern.conversion.taint.TaintAutomataJoinRule
import org.opentaint.semgrep.pattern.conversion.taint.TaintAutomataJoinRuleItem
import org.opentaint.semgrep.pattern.conversion.taint.TaintRegisterStateAutomata
import org.opentaint.semgrep.pattern.conversion.taint.convertTaintAutomataJoinToTaintRules
import org.opentaint.semgrep.pattern.conversion.taint.convertTaintAutomataToTaintRules
import org.opentaint.semgrep.pattern.conversion.taint.createTaintAutomata
import java.nio.file.Path
import kotlin.io.path.Path
import kotlin.io.path.absolutePathString

data class RuleMetadata(
    val ruleId: String,
    val shortRuleId: String,
    val message: String,
    val severity: Severity,
    val metadata: YamlMap?
)

private typealias BuiltRule = RuleWithMetaVars<TaintRegisterStateAutomata, ResolvedMetaVarInfo>

class SemgrepRuleLoader(
    strategies: List<LanguageStrategy<*, *>>
) {
    private val strategies: Map<String, LanguageStrategy<*, *>> =
        strategies.associateBy { it.language }

    private fun strategyFor(rule: SemgrepYamlRule): LanguageStrategy<*, *>? =
        rule.languages.orEmpty().firstNotNullOfOrNull { strategies[it.lowercase()] }


    private fun <P : Any, R> automataBuilder(strategy: LanguageStrategy<P, R>) = SemgrepRuleAutomataBuilder(strategy)

    private data class RegisteredRule(
        val ruleId: String,
        val rule: SemgrepYamlRule,
        val pathInfo: RuleSetPathInfo,
        val ruleTrace: SemgrepRuleLoadTrace,
        val joinRuleId: String? = null,
    )

    private data class RuleSetPathInfo(
        val rulesRoot: Path,
        val ruleRelativePath: Path,
    )

    private val registeredRules = hashMapOf<String, RegisteredRule>()

    fun registerRuleSet(
        ruleSetText: String,
        ruleRelativePath: Path,
        rulesRoot: Path,
        trace: SemgrepLoadTrace,
    ) {
        val pathInfo = RuleSetPathInfo(rulesRoot, ruleRelativePath)
        val ruleSetName = pathInfo.ruleSetName()
        val fileTrace = trace.fileTrace(rulesRoot.resolve(ruleRelativePath).absolutePathString())
        registerRuleSet(ruleSetText, ruleSetName, pathInfo, fileTrace)
    }

    private fun registerRuleSet(
        ruleSetText: String,
        ruleSetName: String,
        pathInfo: RuleSetPathInfo,
        semgrepFileTrace: SemgrepFileLoadTrace
    ) {
        val ruleSet = parseSemgrepYaml(ruleSetText, semgrepFileTrace) ?: return

        ruleSet.rules.filter { it.languages.isNullOrEmpty() }.forEach {
            semgrepFileTrace.ruleTrace(SemgrepRuleUtils.getRuleId(ruleSetName, it.id), it.id)
                .stepTrace(Step.LOAD_RULESET)
                .error(MissingRuleProperty("languages", isEmpty = it.languages != null))
        }

        val (supportedRules, _) = ruleSet.rules.partition { it.isSupportedRule() }
        semgrepFileTrace.info("Found ${supportedRules.size} supported rules")

        supportedRules.forEach {
            val ruleId = SemgrepRuleUtils.getRuleId(ruleSetName, it.id)
            val trace = semgrepFileTrace.ruleTrace(ruleId, it.id)
            if (it.severity.uppercase() !in KNOWN_SEVERITIES) {
                trace.stepTrace(Step.LOAD_RULESET).error(UnknownSeverity(it.severity, KNOWN_SEVERITIES))
            }
            registerRule(RegisteredRule(ruleId, it, pathInfo, trace))
        }

        semgrepFileTrace.info("Register ${supportedRules.size} rules")
    }

    private fun buildTagIndex(): Map<String, List<String>> {
        val tagIndex = hashMapOf<String, MutableList<String>>()
        for (registered in registeredRules.values) {
            if (parsedRules[registered.ruleId] is RuleOverride<*>) continue
            for (tag in registered.rule.tags) {
                tagIndex.getOrPut(tag, ::mutableListOf).add(registered.ruleId)
            }
        }
        return tagIndex
    }

    private fun registerRule(rule: RegisteredRule): Boolean {
        if (rule.ruleId in registeredRules) {
            rule.ruleTrace.stepTrace(Step.LOAD_RULESET)
                .error(DuplicateRule(rule.ruleId))
            return false
        }

        registeredRules[rule.ruleId] = rule
        return true
    }

    data class RuleLoadResult(
        val rulesByLanguage: Map<String, List<Pair<TaintRuleFromSemgrep<*>, RuleMetadata>>>,
        val disabledRules: Set<String>,
        val noRuleSelected: Boolean,
    ) {
        val rulesWithMeta: List<Pair<TaintRuleFromSemgrep<*>, RuleMetadata>>
            get() = rulesByLanguage.values.flatten()

        fun forLanguage(language: String): RuleLoadResult =
            copy(rulesByLanguage = rulesByLanguage.filterKeys { it == language })
    }

    fun loadRules(
        severity: List<Severity> = emptyList(),
        ruleIdFilter: List<String> = emptyList(),
        ruleIdExclude: List<String> = emptyList(),
        semgrepStyleRuleIdFilter: List<String> = emptyList(),
        semgrepStyleRuleIdExclude: List<String> = emptyList(),
        useSemgrepStyleRuleId: Boolean = false,
        trace: SemgrepLoadTrace = SemgrepLoadTrace(),
    ): RuleLoadResult {
        val ruleIdFilters = RuleIdFilters(
            ruleIdFilter.map(SemgrepRuleUtils::normalizeRuleId),
            ruleIdExclude.map(SemgrepRuleUtils::normalizeRuleId),
            semgrepStyleRuleIdFilter,
            semgrepStyleRuleIdExclude,
        )

        fun Rule<*>.skip(): Boolean =
            info.isDisabled || info.isLibraryRule
                || !ruleSeverityAllow(this, severity)
                || !ruleIdFilters.allows(info.ruleId)
                || ruleIdFilters.excludes(info.ruleId)

        registeredRules.values.toList()
            .forEach { parseRule(it, forceLibraryMode = false) }

        resolveRuleOverrides()

        reportRuleIdIssues(ruleIdFilters, useSemgrepStyleRuleId, trace)

        val loaded = linkedMapOf<String, MutableList<Pair<TaintRuleFromSemgrep<*>, RuleMetadata>>>()
        val tagIndex = buildTagIndex()
        val excludedRuleIds = registeredRules.keys.filterTo(hashSetOf(), ruleIdFilters::excludes)

        // A rule runs for every language of the run that it lists, so it is built once per language.
        for (language in strategies.keys) {
            fun addLoaded(rule: Pair<TaintRuleFromSemgrep<*>, RuleMetadata>?) {
                if (rule != null) loaded.getOrPut(language, ::mutableListOf) += rule
            }

            val languageRules = parsedRules.values.filter { language in it.info.languages }

            builtNormalRules.clear()
            languageRules
                .filterIsInstance<NormalRule<Formula>>()
                .forEach { buildNormalRule(it, language) }

            builtNormalRules.values
                .filterNot { it.skip() }
                .forEach { addLoaded(loadNormalRule(it, language)) }

            languageRules
                .filterIsInstance<JoinRule<*>>()
                .filterNot { it.skip() }
                .forEach { addLoaded(loadJoinRule(it, language, tagIndex, excludedRuleIds, trace)) }
        }

        val loadedRuleIds = loaded.values.flatten().mapTo(hashSetOf()) { it.second.ruleId }
        reportRulesReplacedByFailedOverrides({ it.skip() }, loadedRuleIds)

        reportSelectedRulesThatDoNotRun(ruleIdFilters, severity, trace)

        trace.fileTraces.forEach { file ->
            file.ruleTraces.removeAll { !ruleIdFilters.allows(it.ruleId) || ruleIdFilters.excludes(it.ruleId) }
        }

        val noRuleSelected = loaded.isEmpty()
        if (noRuleSelected) {
            trace.error(Step.LOAD_RULESET, NoRuleSelected())
        }

        return RuleLoadResult(loaded, disabledRules, noRuleSelected)
    }

    private class RuleIdFilters(
        val include: List<String>,
        val exclude: List<String>,
        val semgrepStyleInclude: List<String>,
        val semgrepStyleExclude: List<String>,
    ) {
        val usesSemgrepStyleRuleId: Boolean
            get() = semgrepStyleInclude.isNotEmpty() || semgrepStyleExclude.isNotEmpty()

        fun allows(ruleId: String): Boolean =
            (include.isEmpty() && semgrepStyleInclude.isEmpty()) || selects(ruleId)

        fun selects(ruleId: String): Boolean =
            ruleId in include || SemgrepRuleUtils.getSemgrepStyleRuleId(ruleId) in semgrepStyleInclude

        fun excludes(ruleId: String): Boolean =
            ruleId in exclude || SemgrepRuleUtils.getSemgrepStyleRuleId(ruleId) in semgrepStyleExclude
    }

    private fun reportRuleIdIssues(
        filters: RuleIdFilters,
        useSemgrepStyleRuleId: Boolean,
        trace: SemgrepLoadTrace,
    ) {
        if (useSemgrepStyleRuleId || filters.usesSemgrepStyleRuleId) {
            reportSemgrepStyleRuleIdCollisions()
        }

        val ruleIdsBySemgrepStyleId = registeredRules.keys.groupBy(SemgrepRuleUtils::getSemgrepStyleRuleId)
        (filters.include + filters.exclude).filterNot { it in registeredRules }
            .forEach { trace.error(Step.LOAD_RULESET, UnknownRuleIdFilter(it, registeredRules.keys)) }
        (filters.semgrepStyleInclude + filters.semgrepStyleExclude).filterNot { it in ruleIdsBySemgrepStyleId }
            .forEach { trace.error(Step.LOAD_RULESET, UnknownRuleIdFilter(it, ruleIdsBySemgrepStyleId.keys)) }
    }

    /** Why a selected rule does not run, unless it has an error that says it. */
    private fun reportSelectedRulesThatDoNotRun(filters: RuleIdFilters, severity: List<Severity>, trace: SemgrepLoadTrace) {
        val ruleIdsBySemgrepStyleId = registeredRules.keys.groupBy(SemgrepRuleUtils::getSemgrepStyleRuleId)
        val selectedRuleIds = filters.include.filter { it in registeredRules } +
            filters.semgrepStyleInclude.flatMap { ruleIdsBySemgrepStyleId[it].orEmpty().sorted() }
        selectedRuleIds.distinct()
            .filterNot(filters::excludes)
            .map(registeredRules::getValue)
            .filterNot { it.ruleTrace.hasErrors }
            .forEach { rule ->
                val skipReason = rule.skipReason(severity) ?: return@forEach
                trace.error(Step.LOAD_RULESET, skipReason)
            }
    }

    private fun RegisteredRule.skipReason(severity: List<Severity>): SemgrepRuleLoadErrorMessage? {
        notReportingReason()?.let { return it }
        val ruleSeverity = rule.ruleSeverity()
        if (severity.isNotEmpty() && ruleSeverity !in severity) {
            return SkippedSelectedRuleBySeverity(ruleId, ruleSeverity.name.lowercase())
        }
        return null
    }

    /** Why the rule never reports under its own ID, whatever the filters are. */
    private fun RegisteredRule.notReportingReason(): SemgrepRuleLoadErrorMessage? {
        val override = parsedRules[ruleId] as? RuleOverride<*>
        return when {
            rule.isDisabled() -> SkippedSelectedDisabledRule(ruleId)
            rule.isLibraryRule() -> SkippedSelectedLibraryRule(ruleId)
            joinRuleId != null -> SkippedSelectedJoinItem(ruleId, joinRuleId)
            override != null -> SkippedSelectedOverriddenRule(ruleId, override.refId)
            else -> null
        }
    }

    private fun reportSemgrepStyleRuleIdCollisions() {
        val ruleIdsBySemgrepStyleId = registeredRules.values
            .filter { it.notReportingReason() == null }
            .map { it.ruleId }
            .groupBy(SemgrepRuleUtils::getSemgrepStyleRuleId)
        for ((semgrepStyleRuleId, ruleIds) in ruleIdsBySemgrepStyleId) {
            if (ruleIds.size < 2) continue
            for (ruleId in ruleIds) {
                registeredRules.getValue(ruleId).ruleTrace
                    .stepTrace(Step.LOAD_RULESET)
                    .error(SemgrepStyleRuleIdCollision(semgrepStyleRuleId, (ruleIds - ruleId).sorted()))
            }
        }
    }

    private data class RuleInfo(
        val ruleId: String,
        val shortRuleId: String,
        val languages: List<String>,
        val primitiveTracking: Boolean,
        val overridesRuleId: String?,
        val isLibraryRule: Boolean,
        val isDisabled: Boolean,
        val metadata: RuleMetadata,
        val sinkMeta: SinkMetaData,
        val ruleTrace: SemgrepRuleLoadTrace,
        val pathInfo: RuleSetPathInfo,
    )

    private fun resolveRuleOverrides() {
        val overrideMapping = hashMapOf<String, String>()
        for ((ruleId, rule) in parsedRules) {
            val override = rule.info.overridesRuleId ?: continue
            val prev = overrideMapping.putIfAbsent(override, ruleId)
            if (prev != null) {
                registeredRules[ruleId]?.ruleTrace
                    ?.stepTrace(Step.LOAD_RULESET)
                    ?.error(AmbiguousOverride(targetRuleId = override, previousRuleId = prev))
            }
        }

        for ((ruleId, overrideId) in overrideMapping) {
            val info = parsedRules[ruleId]?.info
            if (info == null) {
                registeredRules[overrideId]?.ruleTrace
                    ?.stepTrace(Step.LOAD_RULESET)
                    ?.error(
                        RuleOverridesNothing(
                            ruleId,
                            isKnown = ruleId in registeredRules,
                            isDisabled = ruleId in disabledRules,
                            validRuleIds = registeredRules.keys,
                        ),
                    )
                continue
            }
            parsedRules[ruleId] = RuleOverride(overrideId, info)
        }

        reportOverrideCycles(overrideMapping)
    }

    /** Each rule of a cycle of overrides is replaced by another rule of the cycle, so none of them loads. */
    private fun reportOverrideCycles(overrideMapping: Map<String, String>) {
        for (start in overrideMapping.keys.sorted()) {
            val chain = generateSequence(start) { overrideMapping[it] }.take(overrideMapping.size + 1).toList()
            val cycleLength = chain.drop(1).indexOf(start) + 1
            if (cycleLength == 0) continue
            registeredRules[start]?.ruleTrace
                ?.stepTrace(Step.LOAD_RULESET)
                ?.error(OverrideLoop(chain.take(cycleLength).sorted()))
        }
    }

    /**
     * A rule that an overriding rule replaces is not used either when the overriding rule was meant
     * to run and failed to load. The rules of a cycle of overrides have an error of their own.
     */
    private fun reportRulesReplacedByFailedOverrides(skip: (Rule<*>) -> Boolean, loadedRuleIds: Set<String>) {
        for ((ruleId, rule) in parsedRules) {
            if (rule !is RuleOverride<*> || skip(rule)) continue
            val overriding = parsedRules[rule.refId] ?: continue
            if (overriding is RuleOverride<*> || skip(overriding) || rule.refId in loadedRuleIds) continue
            registeredRules[ruleId]?.ruleTrace
                ?.stepTrace(Step.LOAD_RULESET)
                ?.error(OverriddenByFailedRule(rule.refId))
        }
    }

    private sealed interface Rule<P> {
        val info: RuleInfo
    }

    private data class NormalRule<P>(
        val rule: SemgrepRule<P>,
        override val info: RuleInfo
    ) : Rule<P>

    private data class JoinRule<P>(
        val refs: List<SemgrepYamlJoinRuleRef>,
        val on: List<SemgrepJoinRuleOn>,
        override val info: RuleInfo,
    ) : Rule<P>

    private data class RuleOverride<P>(
        val refId: String,
        override val info: RuleInfo
    ) : Rule<P>

    private val parsedRules = hashMapOf<String, Rule<Formula>>()

    private val disabledRules = hashSetOf<String>()

    private fun parseRule(registeredRule: RegisteredRule, forceLibraryMode: Boolean) {
        val ruleInfo = parseRuleInfo(registeredRule, forceLibraryMode)
        val loadTrace = ruleInfo.ruleTrace.stepTrace(Step.LOAD_RULESET)

        if (ruleInfo.isDisabled) {
            disabledRules.add(ruleInfo.ruleId)
            loadTrace.info("Skip disabled rule")
            return
        }

        val rule = registeredRule.rule
        when (rule.mode) {
            null, "search" -> {
                val parsed = parseMatchingRule(rule, loadTrace) ?: return
                addParsedRule(ruleInfo, NormalRule(parsed, ruleInfo), loadTrace)
            }

            "taint" -> {
                val missingProperty = when {
                    ruleInfo.isLibraryRule -> null
                    rule.patternSources.isEmpty() -> "pattern-sources"
                    rule.patternSinks.isEmpty() -> "pattern-sinks"
                    else -> null
                }
                if (missingProperty != null) {
                    loadTrace.error(MissingRuleProperty(missingProperty))
                    return
                }
                val parsed = parseTaintRule(rule, loadTrace)
                addParsedRule(ruleInfo, NormalRule(parsed, ruleInfo), loadTrace)
            }
            "join" -> {
                val joinRule = rule.join ?: run {
                    loadTrace.error(JoinRuleWithoutJoinSection())
                    return
                }

                val parsed = parseJoinRule(joinRule, loadTrace) ?: return

                val refs = parsed.refs.map { ref ->
                    val nestedRule = parsed.rules.firstOrNull { it.id == ref.rule }
                    if (nestedRule == null) return@map ref

                    val ruleSetName = registeredRule.pathInfo.ruleSetName()
                    val nestedRuleId = SemgrepRuleUtils.getRuleId(ruleSetName, nestedRule.id)
                    val nestedRegistered = RegisteredRule(
                        nestedRuleId, nestedRule, registeredRule.pathInfo,
                        ruleInfo.ruleTrace.joinedRuleTrace(nestedRuleId, nestedRule.id, ref.`as`),
                        joinRuleId = ruleInfo.ruleId,
                    )
                    if (registerRule(nestedRegistered)) {
                        parseRule(nestedRegistered, forceLibraryMode = true)
                    }

                    ref.copy(rule = nestedRule.id)
                }

                val parsedJoin = JoinRule<Formula>(refs, parsed.on, ruleInfo)
                addParsedRule(ruleInfo, parsedJoin, loadTrace)
            }

            else -> {
                loadTrace.error(UnsupportedMode(rule.mode))
                return
            }
        }
    }

    private fun addParsedRule(ruleInfo: RuleInfo, rule: Rule<Formula>, trace: SemgrepRuleLoadStepTrace) {
        val goneParts = (rule as? NormalRule)?.rule?.goneParts(ruleInfo).orEmpty()
        if (goneParts.isNotEmpty()) {
            goneParts.forEach(trace::error)
            return
        }

        val id = ruleInfo.ruleId
        if (id in parsedRules) {
            trace.error(DuplicateRule(id))
            return
        }

        parsedRules[id] = rule
    }

    private val builtNormalRules = hashMapOf<String, NormalRule<BuiltRule>>()

    private fun buildNormalRule(rule: NormalRule<Formula>, language: String) {
        val trace = rule.info.ruleTrace

        val strategy = strategies.getValue(language)
        val ruleAutomataBuilder = automataBuilder(strategy)
        val ruleAutomata = runCatching {
            ruleAutomataBuilder.build(rule.rule, trace)
        }.onFailure { ex ->
            trace.stepTrace(Step.BUILD).error(FailedToLoadRule(ex.message))
            return
        }.getOrThrow()

        val stats = ruleAutomataBuilder.stats
        if (stats.isFailure) {
            trace.stepTrace(Step.BUILD).error(AutomataBuildIssues())
        }

        val btaTrace = trace.stepTrace(Step.BUILD_TAINT_AUTOMATA)
        val taintAutomata = createTaintAutomata(ruleAutomata, btaTrace, strategy.typeOps)

        val goneParts = taintAutomata.goneParts(rule.info)
        if (goneParts.isNotEmpty()) {
            goneParts.forEach(trace.stepTrace(Step.BUILD)::error)
            return
        }

        builtNormalRules[rule.info.ruleId] = NormalRule(taintAutomata, rule.info)
    }

    private fun loadNormalRule(rule: NormalRule<BuiltRule>, language: String): Pair<TaintRuleFromSemgrep<*>, RuleMetadata>? {
        val trace = rule.info.ruleTrace

        val a2trTrace = trace.stepTrace(Step.AUTOMATA_TO_TAINT_RULE)
        val strategy = strategies.getValue(language)
        val typeOps = strategy.typeOps
        return runCatching {
            val ctx = RuleConversionCtx(rule.info.ruleId, rule.modeModifier(), rule.info.sinkMeta, a2trTrace, typeOps)
            val rules = convertNormalRuleWithStrategy(strategy, ctx, rule.rule)
            rules to rule.info.metadata
        }.onFailure { ex ->
            a2trTrace.error(FailedToLoadRule(ex.message))
            return null
        }.getOrThrow().also {
            trace.info("Generate ${it.first.size} rules from ${it.first.ruleId}")
        }.let { a2trTrace.dropIfNothingToMatch(it) }
    }

    /** The [loaded] rule, or null and the errors why when nothing of a part that it needs is left. */
    private fun SemgrepRuleLoadStepTrace.dropIfNothingToMatch(
        loaded: Pair<TaintRuleFromSemgrep<*>, RuleMetadata>,
    ): Pair<TaintRuleFromSemgrep<*>, RuleMetadata>? {
        val goneParts = loaded.first.goneParts()
        goneParts.forEach(::error)
        return loaded.takeIf { goneParts.isEmpty() }
    }

    private fun TaintRuleFromSemgrep<*>.goneParts(): List<NothingToMatch> = when (val root = root) {
        is TaintRuleFromSemgrep.Structure.Matching -> listOfNotNull(NothingToMatch(RulePart.RULE).takeIf { size == 0 })
        // with no source left, a sink has no taint to require and is dropped too, so it is not a reason
        is TaintRuleFromSemgrep.Structure.Taint -> when {
            root.sources.all { it.rules.isEmpty() } -> listOf(NothingToMatch(RulePart.SOURCE))
            root.sinks.all { it.rules.isEmpty() } -> listOf(NothingToMatch(RulePart.SINK))
            else -> emptyList()
        }
        is TaintRuleFromSemgrep.Structure.Join -> listOfNotNull(
            NothingToMatch(RulePart.SINK, isJoin = true).takeIf {
                root.branches.all { branch -> branch.rightOperand.flatten().all { it.rules.isEmpty() } }
            }
        )
    }

    /**
     * The parts that nothing is left of, so that the rule is not used. A library rule is a part of
     * a join and may have only sources or only sinks: it is not used when nothing of them is left.
     */
    private fun SemgrepRule<*>.goneParts(info: RuleInfo): List<NothingToMatch> {
        fun gone(part: RulePart) = NothingToMatch(part, joinedAs = info.ruleTrace.joinedAs)
        return when (this) {
            is SemgrepMatchingRule -> listOfNotNull(gone(RulePart.RULE).takeIf { rules.isEmpty() })
            is SemgrepTaintRule -> {
                if (sinks.isNotEmpty() || info.isLibraryRule && sources.isNotEmpty()) return emptyList()
                val yamlRule = registeredRules.getValue(info.ruleId).rule
                listOfNotNull(
                    gone(RulePart.SOURCE).takeIf { sources.isEmpty() && yamlRule.patternSources.isNotEmpty() },
                    gone(RulePart.SINK).takeIf { yamlRule.patternSinks.isNotEmpty() },
                )
            }
        }
    }

    private fun <P : Any, R> convertNormalRuleWithStrategy(
        strategy: LanguageStrategy<P, R>,
        ctx: RuleConversionCtx,
        rule: SemgrepRule<RuleWithMetaVars<TaintRegisterStateAutomata, ResolvedMetaVarInfo>>,
    ): TaintRuleFromSemgrep<R> = ctx.convertTaintAutomataToTaintRules(strategy.taintRuleStrategy, rule)

    private fun loadJoinRule(
        rule: JoinRule<*>,
        language: String,
        tagIndex: Map<String, List<String>>,
        excludedRuleIds: Set<String>,
        runTrace: SemgrepLoadTrace,
    ): Pair<TaintRuleFromSemgrep<*>, RuleMetadata>? {
        val trace = rule.info.ruleTrace

        val taintAutomata = buildJoinRule(rule, language, tagIndex, excludedRuleIds, runTrace, trace.stepTrace(Step.BUILD))
            ?: return null

        val a2trTrace = trace.stepTrace(Step.AUTOMATA_TO_TAINT_RULE)
        val strategy = strategies.getValue(language)
        val typeOps = strategy.typeOps
        return runCatching {
            val ctx = RuleConversionCtx(rule.info.ruleId, rule.modeModifier(), rule.info.sinkMeta, a2trTrace, typeOps)
            val rules = convertJoinRuleWithStrategy(strategy, ctx, taintAutomata)
                ?: return null
            rules to rule.info.metadata
        }.onFailure { ex ->
            a2trTrace.error(FailedToLoadRule(ex.message))
            return null
        }.getOrThrow().also {
            trace.info("Generate ${it.first.size} rules from ${it.first.ruleId}")
        }.let { a2trTrace.dropIfNothingToMatch(it) }
    }

    private fun <P : Any, R> convertJoinRuleWithStrategy(
        strategy: LanguageStrategy<P, R>,
        ctx: RuleConversionCtx,
        taintAutomata: TaintAutomataJoinRule,
    ): TaintRuleFromSemgrep<R>? = ctx.convertTaintAutomataJoinToTaintRules(strategy.taintRuleStrategy, taintAutomata)

    private fun resolveBuiltRuleWrtOverrides(
        ruleId: String,
        joinRuleId: String,
        trace: SemgrepRuleLoadStepTrace,
        overrideChain: MutableSet<String>
    ): NormalRule<BuiltRule>? {
        val parsedRule = parsedRules[ruleId]
        if (parsedRule == null) {
            when (ruleId) {
                !in registeredRules -> trace.error(RefRuleNotRegistered(ruleId, registeredRules.keys))
                in disabledRules -> trace.error(RefRuleDisabled(ruleId))
                else -> trace.refRuleNotLoaded(ruleId, joinRuleId)
            }
            return null
        }

        if (parsedRule is RuleOverride<*>) {
            if (!overrideChain.add(ruleId)) {
                trace.error(RefRuleNotLoaded(ruleId))
                return null
            }

            return resolveBuiltRuleWrtOverrides(parsedRule.refId, joinRuleId, trace, overrideChain)
        }

        val builtRule = builtNormalRules[ruleId]
        if (builtRule == null) {
            trace.refRuleNotLoaded(ruleId, joinRuleId)
            return null
        }

        return builtRule
    }

    /** A rule defined in the join that did not load has its errors listed under the join, named by its alias. */
    private fun SemgrepRuleLoadStepTrace.refRuleNotLoaded(ruleId: String, joinRuleId: String) {
        val definedInJoin = registeredRules[ruleId]?.takeIf { it.joinRuleId == joinRuleId }
        if (definedInJoin?.ruleTrace?.hasErrors == true) return
        error(RefRuleNotLoaded(ruleId))
    }

    private fun buildJoinRule(
        rule: JoinRule<*>,
        language: String,
        tagIndex: Map<String, List<String>>,
        excludedRuleIds: Set<String>,
        runTrace: SemgrepLoadTrace,
        trace: SemgrepRuleLoadStepTrace
    ): TaintAutomataJoinRule? {
        val items = hashMapOf<String, TaintAutomataJoinRuleItem>()
        val aliasItemIds = hashMapOf<String, List<String>>()
        val itemRenames = hashMapOf<String, List<Pair<MetavarAtom, MetavarAtom>>>()

        val strategy = strategies.getValue(language)

        for (ref in rule.refs) {
            if (ref.`as` in aliasItemIds) {
                trace.error(JoinRefDuplicateAlias(ref.`as`))
                return null
            }

            val refIds = resolveRefTargets(ref, rule.info, language, tagIndex, excludedRuleIds, runTrace, trace)
                ?: return null
            if (refIds.isEmpty()) return null

            val renames = ref.renames.map {
                val from = strategy.parseMetaVar(it.from, inRenames = true, trace) ?: return null
                val to = strategy.parseMetaVar(it.to, inRenames = true, trace) ?: return null
                Pair(from, to)
            }

            // A single-rule ref keeps its alias as the item id so plain joins convert exactly as
            // before; only tag-expanded refs (several rules) get index-suffixed item ids.
            aliasItemIds[ref.`as`] = refIds.mapIndexed { index, refId ->
                if (parsedRules[refId] is JoinRule<*>) {
                    trace.error(JoinRefToUnsupportedRuleKind(refId))
                    return null
                }
                val itemAutomata = resolveBuiltRuleWrtOverrides(refId, rule.info.ruleId, trace, hashSetOf())
                    ?: return null
                val itemId = if (refIds.size == 1) ref.`as` else "${ref.`as`}#$index"
                items[itemId] = TaintAutomataJoinRuleItem(itemAutomata.info.ruleId, itemAutomata.rule)
                itemId
            }
            itemRenames[ref.`as`] = renames
        }

        val operations = rule.on.flatMap { op ->
            val unknownAlias = listOf(op.left.ruleName, op.right.ruleName).firstOrNull { it !in aliasItemIds }
            if (unknownAlias != null) {
                trace.error(IncorrectJoinOnCondition(unknownAlias))
                return null
            }

            val lhs = strategy.parseJoinMetaVarWithRenames(op.left, itemRenames, trace) ?: return null
            val rhs = strategy.parseJoinMetaVarWithRenames(op.right, itemRenames, trace) ?: return null

            // A tag-expanded alias joins each of its rules: one operation per (left, right) item pair.
            aliasItemIds.getValue(op.left.ruleName).flatMap { lhsItemId ->
                aliasItemIds.getValue(op.right.ruleName).map { rhsItemId ->
                    TaintAutomataJoinOperation(op.op, lhs.copy(itemId = lhsItemId), rhs.copy(itemId = rhsItemId))
                }
            }
        }

        if (operations.isEmpty()) {
            trace.error(JoinRuleWithoutJoinOn(isMissing = false))
            return null
        }

        return TaintAutomataJoinRule(items, operations)
    }

    private fun resolveRefTargets(
        ref: SemgrepYamlJoinRuleRef,
        joinInfo: RuleInfo,
        language: String,
        tagIndex: Map<String, List<String>>,
        excludedRuleIds: Set<String>,
        runTrace: SemgrepLoadTrace,
        trace: SemgrepRuleLoadStepTrace
    ): List<String>? {
        val hasRule = ref.rule != null
        val hasTag = ref.tag != null
        if (hasRule == hasTag) {
            trace.error(if (hasRule) JoinRefAmbiguousTarget(ref.`as`) else JoinRefMissingTarget(ref.`as`))
            return null
        }

        if (hasRule) {
            if (ref.exclude.isNotEmpty()) {
                trace.error(JoinRefExcludeRequiresTag(ref.`as`))
                return null
            }
            val ruleId = resolveRefRuleId(ref.rule!!, joinInfo.pathInfo.ruleRelativePath)
            if (ruleId in excludedRuleIds) {
                runTrace.error(Step.LOAD_RULESET, SkippedJoinOfExcludedRule(joinInfo.ruleId, ref.`as`, isTag = false))
                return emptyList()
            }
            return listOf(ruleId)
        }

        // A tag names an open union: disabled rules and rules of other languages narrow it
        // silently instead of failing the join.
        val matched = tagIndex[ref.tag].orEmpty().filter { taggedId ->
            val taggedInfo = parsedRules[taggedId]?.info
            taggedInfo != null && !taggedInfo.isDisabled && language in taggedInfo.languages
        }
        if (matched.isEmpty()) {
            trace.error(EmptyTagExpansion(ref.tag!!, language))
            return null
        }
        val locallyExcludedRuleIds = ref.exclude.mapTo(hashSetOf()) {
            resolveRefRuleId(it, joinInfo.pathInfo.ruleRelativePath)
        }
        val refIds = matched
            .filterNot { it in excludedRuleIds || it in locallyExcludedRuleIds }
            .distinct()
            .sorted()
        if (refIds.isEmpty()) {
            if (matched.any { it in excludedRuleIds }) {
                runTrace.error(Step.LOAD_RULESET, SkippedJoinOfExcludedRule(joinInfo.ruleId, ref.`as`, isTag = true))
            } else {
                trace.info("Skip join because ref '${ref.`as`}' resolves only to excluded rules")
            }
        }
        return refIds
    }

    private fun LanguageStrategy<*, *>.parseJoinMetaVarWithRenames(
        ref: SemgrepJoinRuleOnVar,
        renames: Map<String, List<Pair<MetavarAtom, MetavarAtom>>>,
        trace: SemgrepRuleLoadStepTrace
    ): TaintAutomataJoinMetaVarRef? {
        var metaVar = parseMetaVar(ref.varName, inRenames = false, trace) ?: return null
        val rename = renames[ref.ruleName].orEmpty()

        for ((from, to) in rename) {
            if (to == metaVar) {
                metaVar = from
            }
        }

        return TaintAutomataJoinMetaVarRef(ref.ruleName, metaVar)
    }

    private fun LanguageStrategy<*, *>.parseMetaVar(
        metaVar: String,
        inRenames: Boolean,
        trace: SemgrepRuleLoadStepTrace,
    ): MetavarAtom? = parseMetaVar(metaVar) ?: run {
        trace.error(JoinRuleMetavarExpected(metaVar, inRenames))
        null
    }

    private fun parseRuleInfo(rule: RegisteredRule, forceLibraryMode: Boolean): RuleInfo {
        val semgrepRule = rule.rule
        val ruleCwe = semgrepRule.cweInfo()
        val severity = semgrepRule.ruleSeverity()

        val sinkMeta = SinkMetaData(ruleCwe, semgrepRule.message, severity, rule.ruleId)
        val metadata = RuleMetadata(rule.ruleId, semgrepRule.id, semgrepRule.message, severity, semgrepRule.metadata)
        val overrides = semgrepRule.overrides(rule.pathInfo.ruleRelativePath)
        val languages = semgrepRule.languages.orEmpty().map { it.lowercase() }.filter { it in strategies }.distinct()
        val primitiveTracking = semgrepRule.primitiveTrackingEnabled()
        return RuleInfo(
            rule.ruleId, semgrepRule.id,
            languages = languages,
            primitiveTracking = primitiveTracking,
            overridesRuleId = overrides,
            isLibraryRule = forceLibraryMode || semgrepRule.isLibraryRule(),
            isDisabled = semgrepRule.isDisabled(),
            metadata, sinkMeta, rule.ruleTrace, rule.pathInfo
        )
    }

    private fun SemgrepYamlRule.ruleSeverity(): Severity = when (severity.lowercase()) {
        "high", "critical", "error" -> Severity.Error
        "medium", "warning" -> Severity.Warning
        else -> Severity.Note
    }

    private fun SemgrepYamlRule.isSupportedRule(): Boolean = strategyFor(this) != null

    private fun SemgrepYamlRule.isLibraryRule(): Boolean =
        options?.getBoolKeyOrFalse("lib") ?: false

    private fun SemgrepYamlRule.isDisabled(): Boolean =
        options?.getKey("disabled") != null

    private fun SemgrepYamlRule.overrides(ruleRelativePath: Path): String? {
        val overrides = options?.getScalar("overrides") ?: return null
        return resolveRefRuleId(overrides.content, ruleRelativePath)
    }

    private fun SemgrepYamlRule.primitiveTrackingEnabled(): Boolean =
        options?.getBoolKeyOrFalse("primitive-tracking") ?: false

    private fun SemgrepYamlRule.cweInfo(): List<Int>? {
        val rawCwes = metadata?.readStrings("cwe") ?: return null
        val cwes = rawCwes.mapNotNull { s -> parseCwe(s) }
        return cwes.ifEmpty { null }
    }

    private fun parseCwe(str: String): Int? {
        val match = cweRegex.matchEntire(str) ?: return null
        return match.groupValues[1].toInt()
    }

    private fun RuleSetPathInfo.ruleSetName(): String = ruleRelativePath.ruleSetName()
    private fun Path.ruleSetName(): String = this.toString()

    private fun resolveRefRuleId(refRule: String, ruleRelativePath: Path): String {
        val refRuleId = refRule.substringAfter('#')

        val refRulePath = refRule.substringBefore('#', missingDelimiterValue = "")
            .takeIf { it.isNotBlank() }
            ?.removePrefix("/")
            ?.let { Path(it) }

        val refRulePathInfo = refRulePath ?: ruleRelativePath
        val refRuleSetName = refRulePathInfo.ruleSetName()
        return SemgrepRuleUtils.getRuleId(refRuleSetName, refRuleId)
    }

    private fun ruleSeverityAllow(rule: Rule<*>, severity: List<Severity>): Boolean =
        severity.isEmpty() || severity.contains(rule.info.metadata.severity)

    private fun Rule<*>.modeModifier(): String? {
        if (!info.primitiveTracking) return null
        return PrimitiveTaintExt.PRIMITIVE_TRACKING_ENABLED_MODE
    }

    companion object {
        private val cweRegex = Regex("CWE-(\\d+).*", RegexOption.IGNORE_CASE)

        /** The severities of Semgrep and of SARIF, which the rules use. */
        private val KNOWN_SEVERITIES = listOf("CRITICAL", "HIGH", "ERROR", "MEDIUM", "WARNING", "LOW", "INFO", "NOTE")
    }
}
