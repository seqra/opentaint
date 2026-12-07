package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.Seed
import org.opentaint.dataflow.bidi.interp.SinkRule
import org.opentaint.dataflow.bidi.interp.ProofKey
import org.opentaint.dataflow.bidi.interp.SourceRuleOccurrence
import org.opentaint.dataflow.bidi.interp.RulePredicate
import org.opentaint.dataflow.bidi.interp.ResumeSite
import org.opentaint.dataflow.bidi.interp.ActionId
import org.opentaint.dataflow.bidi.store.*
import org.opentaint.ir.api.common.cfg.CommonInst

/** Rule joins use the method abstraction for completed mark-demand deliveries. */
class RunMethodLocalServices(core: BlockRunState) : MethodLocalServices {
    private var owner: BlockRunState? = core
    private var conjunctionStore: ConjunctionStore? = if (core.forward) ConjunctionStore(core.ap, core.context.shared.n2Statistics) else null
    private var predicateStore: RulePredicateStore? =
        if (core.forward) RulePredicateStore(core.ap, core.context.shared.formStatistics) else null
    private var originConjunctionStore: Run1OriginConjunctionStore? =
        if (core.forward && core.config.run1) Run1OriginConjunctionStore(core.ap) else null
    private var originPredicateStore: Run1OriginPredicateStore? =
        if (core.forward && core.config.run1) Run1OriginPredicateStore(core.ap, core.context.shared.formStatistics) else null
    // FULL condition evidence belongs to one semantic operation point. E6
    // call-summary joins keep the separate actor-wide conjunctionStore above.
    private val conditionConjunctions = HashMap<NormalRuleSite, ConjunctionStore>()
    private val conditionPredicates = HashMap<NormalRuleSite, RulePredicateStore>()
    private val conditionOriginConjunctions = HashMap<NormalRuleSite, Run1OriginConjunctionStore>()
    private val conditionOriginPredicates = HashMap<NormalRuleSite, Run1OriginPredicateStore>()
    override val conjunctions: ConjunctionStore? get() = conjunctionStore
    private var triggered: HashSet<Pair<CommonInst, Any>>? = HashSet()
    override val hasPendingRequests: Boolean get() = owner?.abstraction?.hasPending == true

    private fun activeCore(): BlockRunState =
        checkNotNull(owner) { "The local services were frozen" }.also { it.ap.cancellation.checkpoint() }

    private fun predicatesAt(rule: NormalRuleDescriptor, at: OperationInput): RulePredicateStore {
        val core = activeCore()
        return if (core.mode.markMode != MarkMode.FULL) checkNotNull(predicateStore)
        else conditionPredicates.getOrPut(NormalRuleContributors.stableSite(rule, at.site)) {
            RulePredicateStore(core.ap, core.context.shared.formStatistics)
        }
    }

    private fun conjunctionsAt(rule: NormalRuleDescriptor, at: OperationInput): ConjunctionStore {
        val core = activeCore()
        return if (core.mode.markMode != MarkMode.FULL) checkNotNull(conjunctionStore)
        else conditionConjunctions.getOrPut(NormalRuleContributors.stableSite(rule, at.site)) {
            ConjunctionStore(core.ap, core.context.shared.n2Statistics)
        }
    }

    private fun originPredicatesAt(rule: NormalRuleDescriptor, at: OperationInput): Run1OriginPredicateStore {
        val core = activeCore()
        return if (core.mode.markMode != MarkMode.FULL) checkNotNull(originPredicateStore)
        else conditionOriginPredicates.getOrPut(NormalRuleContributors.stableSite(rule, at.site)) {
            Run1OriginPredicateStore(core.ap, core.context.shared.formStatistics)
        }
    }

    private fun originConjunctionsAt(rule: NormalRuleDescriptor, at: OperationInput): Run1OriginConjunctionStore {
        val core = activeCore()
        return if (core.mode.markMode != MarkMode.FULL) checkNotNull(originConjunctionStore)
        else conditionOriginConjunctions.getOrPut(NormalRuleContributors.stableSite(rule, at.site)) {
            Run1OriginConjunctionStore(core.ap)
        }
    }

    /** Only a current accepted leaf activates earlier NORMAL conditional
     * evidence. Ready cached bindings use this invocation's ordinary callback. */
    private fun <B> acceptedLeaf(rule: NormalRuleDescriptor, at: OperationInput, leaf: Int,
                               input: ConjunctionStore.Input,
                               add: (Int, ConjunctionStore.Input, (B) -> Unit) -> Unit,
                               cache: Boolean = true,
                               emit: (B) -> Unit) {
        val core = activeCore()
        if (!cache) { add(leaf, input, emit); return }
        val ready = ArrayList<B>()
        if (!core.config.run1) core.normalRuleContributors.restoreOnce(rule, at.site) { saved ->
            add(saved.leaf, saved.input) { ready += it }
        }
        core.normalRuleContributors.keep(rule, at.site, leaf, input)
        for (binding in ready) emit(binding)
        add(leaf, input, emit)
    }

    override fun addMarkRequest(premise: InitialAp, mark: TaintMark) {
        val core = activeCore()
        check(core.config.run1) { "Requests exist only in run 1" }
        checkNotNull(core.abstraction).requireMark(premise, mark)
        if (hasPendingRequests) core.requestWork()
    }

    override fun addMarkRequests(premise: InitialAp, marks: RequestMarkSet) {
        val core = activeCore()
        check(core.config.run1) { "Requests exist only in run 1" }
        checkNotNull(core.abstraction).requireMarks(premise, marks)
        if (hasPendingRequests) core.requestWork()
    }

    override fun flushRequests(quantum: Int): Boolean {
        val core = activeCore()
        require(quantum > 0) { "The request-work quantum must be positive" }
        return core.abstraction?.flush(quantum) ?: true
    }

    override fun conjunction(edge: ConjunctiveEdge, premise: PremiseKey, facts: Facts, node: CommonInst,
                             sink: (PremiseKey, Facts) -> Unit) = conjunctionAt(edge, premise, facts, node,
        OperationInput(ResumeSite.StatementInput(activeCore().operation(node)), premise, facts), sink)

    override fun conjunctionAt(edge: ConjunctiveEdge, premise: PremiseKey, facts: Facts, node: CommonInst,
                               at: OperationInput, sink: (PremiseKey, Facts) -> Unit) {
        val core = activeCore()
        if (!RuntimeDataDomain.packet(premise, facts) || !RuntimeDataDomain.base(edge.target.base)) return
        check(core.forward) { "A backward form has independent conjunction branches" }
        val rule = NormalRuleDescriptor.legacyConjunction(edge)
        val store = conjunctionsAt(rule, at)
        for ((index, literal) in edge.literals.withIndex()) {
            core.ap.cancellation.checkpoint()
            if (literal.fact.base != facts.base) continue
            when (val checked = core.ops.checkMark(facts, literal, core.mode, core.unchangedStaticInitial(premise))) {
                MarkCheck.None -> Unit
                is MarkCheck.Request -> core.needGroups(at, checked.mark)
                is MarkCheck.Holds -> {
                    val input = ConjunctionStore.Input(premise, checked.facts.layer, checked.facts)
                    if (core.config.run1) {
                        core.normalRuleContributors.keep(rule, at.site, index, input)
                        val targets = HashMap<Layer, Facts>()
                        val assigned = runtimeAtom(core, (edge.target.mark as? MarkSlot.Concrete)?.mark)
                        val triggering = runtimeAtom(core, (literal.fact.mark as? MarkSlot.Concrete)?.mark)
                        originConjunctionsAt(rule, at).addProtectedOrigins(edge, node, edge.literals.size, index, input, assigned, triggering) { initial, layer, nonSubsumable ->
                            val result = targets.getOrPut(layer) { core.ops.targetTree(edge.target, layer, core.mode) }
                            sink(initial, core.forceRun1Layer(initial, protectTarget(result, nonSubsumable)))
                        }
                        continue
                    }
                    acceptedLeaf<ConjunctionStore.Combination>(rule, at, index, input,
                        add = { leaf, accepted, emit ->
                            for (combination in store.add(edge, node, edge.literals.size, leaf, accepted)) emit(combination)
                        }) { combination ->
                        core.ap.cancellation.checkpoint()
                        val result = core.ops.targetTree(edge.target, combination.layer, core.mode)
                        val protected = ruleProtection(core, combination.inputs, combination.premise,
                            runtimeAtom(core, (edge.target.mark as? MarkSlot.Concrete)?.mark))
                        sink(combination.premise, core.forceRun1Layer(combination.premise, protectTarget(result, protected)))
                        core.ap.cancellation.checkpoint()
                    }
                }
            }
        }
    }

    override fun sourcePredicate(source: SourceRuleOccurrence, premise: PremiseKey, facts: Facts, node: CommonInst,
                                 statementEdge: Boolean, sink: (PremiseKey, Facts) -> Unit) =
        sourcePredicateAt(source, premise, facts, node, statementEdge,
            OperationInput(ResumeSite.StatementInput(activeCore().operation(node)), premise, facts), sink)

    override fun sourcePredicateAt(source: SourceRuleOccurrence, premise: PremiseKey, facts: Facts, node: CommonInst,
                                   statementEdge: Boolean, at: OperationInput, sink: (PremiseKey, Facts) -> Unit) =
        sourcePredicateActionsAt(source, premise, facts, node, statementEdge, at) { pr, result, _ -> sink(pr, result) }

    override fun sourcePredicateActionsAt(source: SourceRuleOccurrence, premise: PremiseKey, facts: Facts, node: CommonInst,
                                          statementEdge: Boolean, at: OperationInput,
                                          sink: (PremiseKey, Facts, ActionId?) -> Unit) {
        val core = activeCore()
        if (!RuntimeDataDomain.packet(premise, facts)) return
        if (source.actions.isEmpty()) return
        val predicate = source.predicate
        fun transfer(pattern: Pattern, multi: Boolean) {
            // R2 (spec backward-condition-progress §II.4, S3 and S5): the capture tree of a reversed [any] literal.
            val tree = if (source.backward && pattern.fact.tail == Tail.ANY)
                core.config.seeds.sourceTree(core.key, node, source.id, pattern) else null
            // R2 (§I.3): a fired unary [any] edge captures the checked input once per call (S-H5).
            var captured = source.backward || core.captures == null || pattern.fact.tail != Tail.ANY
            for (action in source.actions) {
                core.ap.cancellation.checkpoint()
                val edge = source.transfer(pattern, action, multi)
                if (!RuntimeDataDomain.producer(edge) || edge.edge.from.base != facts.base) continue
                if (core.config.seededSources && !core.config.seeds.allowsSource(core.key, node, edge.forward, action.id)) continue
                core.ops.applyEdge(facts, premise, edge.edge, statementEdge, core.mode,
                    core.collectAfterRun1Policy(at) { _, result ->
                        core.sourceHits?.add(core.key, node, edge.forward, action.id)
                        if (!captured) {
                            captured = true
                            val checked = core.ops.checkMark(facts, pattern, core.mode, core.unchangedStaticInitial(premise))
                            core.captures?.addSource(CaptureKey(core.key, node, source.id, pattern),
                                (checked as? MarkCheck.Holds)?.facts)                     // no Holds: nothing stored (A7)
                        }
                        sink(premise, if (tree == null) result else refineReversed(core, result, pattern, tree), action.id)
                    }, may = edge.may, ruleAssignment = true)
            }
        }
        if (source.backward) {
            check(!core.forward)
            for (leaf in predicate.leaves.indices) {
                core.ap.cancellation.checkpoint()
                if (predicate.isUnary(leaf)) transfer(predicate.leaves[leaf], multi = false)
                if (predicate.isMulti(leaf)) transfer(predicate.leaves[leaf], multi = true)
            }
            return
        }
        check(core.forward)
        val rule = NormalRuleDescriptor.predicate(source.id)
        fun multiLeaf(selected: RulePredicate, leaf: Int, pattern: Pattern, allowSingle: Boolean) {
            when (val checked = core.ops.checkMark(facts, pattern, core.mode, core.unchangedStaticInitial(premise))) {
                MarkCheck.None -> Unit
                is MarkCheck.Request -> core.needGroups(at, checked.mark)
                is MarkCheck.Holds -> if (core.config.run1) {
                    val input = ConjunctionStore.Input(premise, checked.facts.layer, checked.facts)
                    core.normalRuleContributors.keep(rule, at.site, leaf, input)
                    originPredicatesAt(rule, at).add(source.id, node, selected, leaf, input) { cube ->
                        if (allowSingle || cube.leaves.size >= 2) core.captures?.let { store ->
                            cube.forEachInput { index, cubeInput ->
                                store.addSource(CaptureKey(core.key, node, source.id, selected.leaves[index]), cubeInput.facts)
                            }
                        }
                        if (allowSingle || cube.leaves.size >= 2) for (action in source.actions) {
                            core.ap.cancellation.checkpoint()
                            if (!RuntimeDataDomain.base(action.target.base)) continue
                            if (core.config.seededSources && cube.leaves.none { index ->
                                core.config.seeds.allowsSource(core.key, node,
                                    source.transfer(selected.leaves[index], action, multi = true).forward, action.id)
                            }) continue
                            val results = HashMap<Layer, Facts>()
                            val assigned = runtimeAtom(core, (action.target.mark as? MarkSlot.Concrete)?.mark)
                            cube.emitProtectedOrigins(action.id, assigned) { initial, layer, nonSubsumable ->
                                val result = results.getOrPut(layer) { core.ops.targetTree(action.target, layer, core.mode) }
                                sink(initial, core.forceRun1Layer(initial, protectTarget(result, nonSubsumable)), action.id)
                            }
                        }
                    }
                } else acceptedLeaf<RulePredicateStore.Combination>(rule, at, leaf,
                    ConjunctionStore.Input(premise, checked.facts.layer, checked.facts),
                    add = { index, input, emit -> predicatesAt(rule, at).add(source.id, node, selected, index, input, emit) }) { combination ->
                    // GROUP folding can leave one accepted leaf in an original MULTI transfer.
                    if (allowSingle || combination.leaves.size >= 2) core.captures?.let { store ->
                        combination.inputs.forEachIndexed { k, input ->
                            store.addSource(CaptureKey(core.key, node, source.id, selected.leaves[combination.leaves[k]]), input.facts)
                        }
                    }
                    if (allowSingle || combination.leaves.size >= 2) for (action in source.actions) {
                        core.ap.cancellation.checkpoint()
                        if (!RuntimeDataDomain.base(action.target.base)) continue
                        if (core.config.seededSources && combination.leaves.none { index ->
                            core.config.seeds.allowsSource(core.key, node,
                                source.transfer(selected.leaves[index], action, multi = true).forward, action.id)
                        }) continue
                        val result = core.ops.targetTree(action.target, combination.layer, core.mode)
                        val protected = ruleProtection(core, combination.inputs, combination.premise,
                            runtimeAtom(core, (action.target.mark as? MarkSlot.Concrete)?.mark))
                        sink(combination.premise, core.forceRun1Layer(combination.premise, protectTarget(result, protected)), action.id)
                    }
                }
            }
        }
        if (core.config.run1 && source.groupTransfers) {
            for (unary in source.unaryTransfers) {
                core.ap.cancellation.checkpoint()
                matchingLeaves(core, unary.predicate, facts) { _, _ ->
                    // Use the declared anchor and original Facts, never the checked AP piece.
                    transfer(unary.anchor, multi = false)
                }
            }
            source.multiPredicate?.let { multi ->
                matchingLeaves(core, multi, facts) { leaf, pattern -> multiLeaf(multi, leaf, pattern, allowSingle = true) }
            }
            return
        }
        matchingLeaves(core, predicate, facts) { leaf, pattern ->
            core.ap.cancellation.checkpoint()
            if (predicate.isUnary(leaf)) transfer(pattern, multi = false)
            if (predicate.isMulti(leaf)) multiLeaf(predicate, leaf, pattern, allowSingle = false)
        }
    }

    private fun runtimeAtom(core: BlockRunState, atom: TaintMark?): TaintMark? =
        atom?.let { core.ap.marks.runtimeAtom(it, core.mode.markMode) }

    /** All accepted contributors remain in the exact ND premise. */
    private fun ruleProtection(core: BlockRunState, inputs: List<ConjunctionStore.Input>,
                               premise: PremiseKey, assigned: TaintMark?): Boolean {
        if (assigned == null) return false
        val triggers = ArrayList<TaintMark>()
        for (input in inputs) {
            val facts = input.facts as? TaintTree ?: continue
            if (facts.nonSubsumable != null) return true
            val leaves = core.ap.taintAlg.foldAll(facts.root, core.ap.cancellation)
            for (id in (leaves.exact + leaves.any).ids) triggers += core.ap.marks.runtimeAtom(TaintMark(id), core.mode.markMode)
        }
        if (assigned in triggers) return true
        return triggers.any { it != assigned } && premise.members.any {
            runtimeAtom(core, (it.mark as? MarkSlot.Concrete)?.mark) == assigned
        }
    }

    private fun protectTarget(result: Facts, nonSubsumable: Boolean): Facts =
        if (nonSubsumable && result is TaintTree) result.withProtection(result.root) else result

    override fun checkSinks(premise: PremiseKey, node: CommonInst, facts: Facts, sinks: List<SinkRule>): Triggers {
        return checkSinksAt(premise, node, facts, sinks,
            OperationInput(ResumeSite.StatementInput(activeCore().operation(node)), premise, facts))
    }

    override fun checkSinksAt(premise: PremiseKey, node: CommonInst, facts: Facts, sinks: List<SinkRule>, at: OperationInput): Triggers {
        val core = activeCore()
        if (!RuntimeDataDomain.packet(premise, facts)) return Triggers(emptyList(), emptyList())
        if (!core.forward || sinks.isEmpty()) return Triggers.NONE
        val fired = ArrayList<Pair<SinkRule, Layer>>()
        val parts = ArrayList<Facts>()
        for (sink in sinks) {
            core.ap.cancellation.checkpoint()
            val predicate = sink.predicate
            if (predicate != null && !predicate.isTrue) {
                val rule = NormalRuleDescriptor.predicate(checkNotNull(sink.occurrenceId))
                matchingLeaves(core, predicate, facts) { index, literal ->
                    core.ap.cancellation.checkpoint()
                    when (val checked = core.ops.checkMark(facts, literal, core.mode, core.unchangedStaticInitial(premise))) {
                        MarkCheck.None -> Unit
                        is MarkCheck.Request -> core.needGroups(at, checked.mark)
                        is MarkCheck.Holds -> {
                            parts += checked.facts
                            acceptedLeaf<RulePredicateStore.CompletePredicateBinding>(rule, at, index,
                                ConjunctionStore.Input(premise, checked.facts.layer, checked.facts),
                                add = { leaf, input, emit -> predicatesAt(rule, at).addBinding(
                                    checkNotNull(sink.occurrenceId), node, predicate, leaf, input, emit) },
                                cache = predicate.isMulti(index)) { combination ->
                                core.captures?.let { store -> combination.inputs.forEachIndexed { k, input ->
                                    store.addSink(CaptureKey(core.key, node, checkNotNull(sink.occurrenceId),
                                        predicate.leaves[combination.leaves[k]]), input.facts)
                                } }
                                val edges = combination.inputs.map {
                                    SinkEdge(it.premise, it.layer, checkNotNull(it.facts))
                                }
                                witness(core, sink, node, edges, combination.proof)
                                fired += sink to combination.layer
                            }
                        }
                    }
                }
                continue
            }
            for ((index, literal) in sink.patterns.withIndex()) {
                core.ap.cancellation.checkpoint()
                when (val checked = core.ops.checkMark(facts, literal, core.mode, core.unchangedStaticInitial(premise))) {
                    MarkCheck.None -> Unit
                    is MarkCheck.Request -> core.needGroups(at, checked.mark)
                    is MarkCheck.Holds -> {
                        parts += checked.facts
                        if (!sink.conjunctive) {
                            core.captures?.addSink(CaptureKey(core.key, node, sink.rule, literal), checked.facts)
                            witness(core, sink, node, listOf(SinkEdge(premise, checked.facts.layer, checked.facts)))
                            fired += sink to checked.facts.layer
                        } else {
                            val rule = NormalRuleDescriptor.legacySink(sink)
                            acceptedLeaf<ConjunctionStore.CompleteBinding>(rule, at, index,
                                ConjunctionStore.Input(premise, checked.facts.layer, checked.facts),
                                add = { leaf, input, emit ->
                                    for (combination in conjunctionsAt(rule, at).addBinding(sink.joinKey, node,
                                        sink.patterns.size, leaf, input)) emit(combination)
                                }) { combination ->
                                core.ap.cancellation.checkpoint()
                                core.captures?.let { store -> combination.inputs.forEachIndexed { k, input ->
                                    store.addSink(CaptureKey(core.key, node, sink.rule, sink.patterns[k]), input.facts)
                                } }
                                val edges = combination.inputs.map { input ->
                                    core.ap.cancellation.checkpoint()
                                    SinkEdge(input.premise, input.layer, checkNotNull(input.facts))
                                }
                                witness(core, sink, node, edges)
                                fired += sink to combination.layer
                            }
                        }
                    }
                }
            }
        }
        return Triggers(fired.distinct(), parts)
    }

    private fun matchingLeaves(core: BlockRunState, predicate: RulePredicate, facts: Facts,
                               visit: (Int, Pattern) -> Unit) {
        when (facts) {
            is FlowTree -> predicate.matchingLeaves(facts.base, mark = null, visit)
            is Reach -> predicate.matchingLeaves(facts.base, TaintMark.ZERO, visit)
            is TaintTree -> {
                val leaves = core.ap.taintAlg.foldAll(facts.root, core.ap.cancellation)
                val marks = leaves.exact + leaves.any
                for (mark in marks.data) {
                    core.ap.cancellation.checkpoint()
                    predicate.matchingLeaves(facts.base, TaintMark(mark), visit)
                }
            }
        }
    }

    private fun witness(core: BlockRunState, sink: SinkRule, node: CommonInst, edges: List<SinkEdge>, proof: ProofKey? = null) {
        core.ap.cancellation.checkpoint()
        if (edges.any { !RuntimeDataDomain.packet(it.premise, it.facts) }) return
        val origins = edges.map { it.premise }.distinct()
        val cubeLayer = if (edges.any { it.layer == Layer.DEMAND }) Layer.DEMAND else Layer.NORMAL
        if (core.forward) {
            val id = core.context.shared.reportCatalog.internReached(
                SinkKey(core.key.method, node, sink.rule.id), sink.rule, core.key)
            core.reachedSinkReportIds += id
        }
        var demandSeedCaptured = false
        fun emitArm(premise: PremiseKey, layer: Layer) {
            val target = if (layer == Layer.NORMAL) {
                Target.NormalTarget(core.context.shared.reportCatalog.intern(
                    SinkKey(core.key.method, node, sink.rule.id), sink.rule, core.key))
            } else {
                if (!demandSeedCaptured) {
                    val projected = sink.predicate == null && sink.patterns.any {
                        (it.fact.mark as? MarkSlot.Concrete)?.mark?.let(core.ap.marks::isGroup) == true
                    }
                    core.sinkSeeds.addAll(if (projected)
                        org.opentaint.dataflow.bidi.driver.fullSinkSeedsFor(core.context.shared, sink, core.key, node)
                    else org.opentaint.dataflow.bidi.driver.sinkSeedsFor(sink, core.key, node))
                    demandSeedCaptured = true
                }
                Target.DemandTarget
            }
            core.emitTarget(premise, target)
        }
        if (core.config.run1) {
            val nonzero = origins.filterNot { it.isZero }
            for (origin in nonzero.ifEmpty { listOf(core.ap.zero) }) {
                val complete = origins.all { it.isZero || it == origin }
                emitArm(origin, if (complete) cubeLayer else Layer.DEMAND)
            }
        } else {
            var original: PremiseKey = core.ap.zero
            for (origin in origins) original = core.ap.union(original, origin)
            emitArm(original, cubeLayer)
        }
    }

    override fun fireSinkSeeds(node: CommonInst, emit: (Facts) -> Unit) {
        val core = activeCore()
        val seeds = core.config.seeds
        for (seed in seeds.at(core.key, node)) {
            core.ap.cancellation.checkpoint()
            if (seed is Seed.Sink) sinksAt(core, node) { sinks ->
                seedFact(core, seed.requirement, legacyUnary(sinks, seed.rule, seed.requirement),
                    seeds.sinkTree(core.key, node, seed.rule, seed.requirement), emit)
            }
            if (seed is Seed.PredicateSink) sinksAt(core, node) { sinks ->
                val sink = sinks.singleOrNull { it.occurrenceId == seed.occurrence }
                    ?: error("A predicate seed must resolve to its frozen rule occurrence")
                val predicate = checkNotNull(sink.predicate)
                for (requirement in sink.seedPatterns()) seedFact(core, requirement, predicateUnary(predicate, requirement),
                    seeds.sinkTree(core.key, node, seed.occurrence, requirement), emit)
            }
        }
    }

    override fun fireTriggerSeeds(node: CommonInst, sink: SinkRule, emit: (Facts) -> Unit) {
        val core = activeCore()
        if (!checkNotNull(triggered).add(node to sink.joinKey)) return
        for (literal in sink.seedPatterns()) {
            core.ap.cancellation.checkpoint()
            core.countTriggerSeed()
            val predicate = sink.predicate
            var unary = false
            if (predicate != null) unary = predicateUnary(predicate, literal)
            else sinksAt(core, node) { unary = legacyUnary(it, sink.rule, literal) }
            seedFact(core, literal, unary, tree = null, emit)
        }
    }

    /** The sink alternatives at a node of the backward run (the frozen forms). */
    private fun sinksAt(core: BlockRunState, node: CommonInst, use: (List<SinkRule>) -> Unit) {
        val call = core.context.callAt(node)
        if (call != null) core.forms.withCall(core.key, node, call) { use(it.sinks) }
        else core.forms.withStartRules(core.key, node) { use(it.sinks) }
    }

    /** Lean BackCondImpl.legacyUnary: an alternative of the rule has the literal alone (patterns are never empty). */
    private fun legacyUnary(sinks: List<SinkRule>, rule: RuleId, literal: Pattern): Boolean =
        sinks.any { it.predicate == null && it.rule == rule && it.patterns.all { p -> p == literal } }

    /** Lean Form.single: the predicate flag. A literal that is not a leaf is not unary. */
    private fun predicateUnary(predicate: RulePredicate, literal: Pattern): Boolean =
        predicate.leaves.indexOf(literal).let { it >= 0 && predicate.isUnary(it) }

    /** Spec backward-condition-progress §II.2: a requirement is NORMAL only if its literal is unary and has the `$` tail. */
    private fun seedFact(core: BlockRunState, requirement: Pattern, unary: Boolean, tree: TaintNode?,
                         emit: (Facts) -> Unit) {
        if (!RuntimeDataDomain.base(requirement.fact.base)) return
        core.ap.cancellation.checkpoint()
        val normal = unary && requirement.fact.tail == Tail.EXACT
        val literal = core.ops.targetTree(requirement.fact, if (normal) Layer.NORMAL else Layer.DEMAND)
        core.cut(Cut.SEED, core.ap.zero, refinedSeed(core, literal, requirement, tree)) { _, facts ->
            if (core.config.index == 2) {
                // A seed starts at its check, before any caller-input query gate.
                // Validate the bounded value; a deeper named field is lawful before this cut.
                for (leaf in core.ops.leaves(facts)) validateRun2StaticFullInput(core.ap, leaf, core.config.fieldLimit)
            }
            emit(facts)
            core.ap.cancellation.checkpoint()
        }
    }

    /** R2 for K2 and K4 (spec backward-condition-progress §II.4): the tree seed of an [any] literal; the literal otherwise.
     * An `[any]` seed is `ro` (spec any-kinds S3, `start_identity`): the seed is the start of the requirement. */
    private fun refinedSeed(core: BlockRunState, literal: Facts, requirement: Pattern, tree: TaintNode?): Facts =
        if (requirement.fact.tail == Tail.ANY && literal is TaintTree) {
            if (tree != null) core.ap.treeSeed(literal, requirement.fact.path, tree, AnyKind.RO)
            else core.ap.taintTree(literal.base, literal.layer, literal.root, literal.exclusion, literal.anyTail,
                literal.nonSubsumable, AnyKind.RO)
        } else literal

    /** R2 for S3 and S5: replace the reversed [any] literal by its tree seed. Any other result stays (C9). */
    private fun refineReversed(core: BlockRunState, result: Facts, literal: Pattern, tree: TaintNode): Facts {
        if (result !is TaintTree || literal.fact.tail != Tail.ANY) return result
        val plain = result.withoutProtection()
        if (plain != core.ops.targetTree(literal.fact, Layer.DEMAND, core.mode)) return result      // A3 guard
        val seed = core.ap.treeSeed(plain, literal.fact.path, tree)
        return if (result.nonSubsumable != null) seed.withProtection(seed.root, core.ap.cancellation) else seed
    }

    override fun freeze() {
        conditionConjunctions.clear()
        conditionPredicates.clear()
        conditionOriginConjunctions.clear()
        conditionOriginPredicates.clear()
        conjunctionStore = null
        predicateStore = null
        originConjunctionStore = null
        originPredicateStore = null
        triggered = null
        owner = null
    }
}
