package org.opentaint.dataflow.bidi.ap

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.access.util.AccessorIdx

internal fun ApManager.compile(e: PathEdge): CompiledEdge = CompiledEdge(
    e.from.base, e.from.path.toIntArray(), e.from.tail, e.from.mark,
    e.to.base, path(e.to.path), e.to.tail, e.to.mark,
    intern(e.exclusion), intern(e.fromExclusion), intern(e.toExclusion))

/** Immutable edge form. The from-path array belongs to this value. */
internal class CompiledEdge(
    val fromBase: AccessPathBase, fromPath: IntArray, val fromTail: Tail, val fromMark: MarkSlot,
    val toBase: AccessPathBase, val toPath: PathNode?, val toTail: Tail, val toMark: MarkSlot,
    val exclusion: ExclusionSet,
    val fromExclusion: ExclusionSet = ExclusionSet.Empty,
    val toExclusion: ExclusionSet = ExclusionSet.Empty,
) {
    internal val fromPathData = fromPath.copyOf()
    val fromPath: IntArray get() = fromPathData.copyOf()

    init {
        check(fromMark !is MarkSlot.Star || fromMark.excluded.isEmpty) { "S7: a premise cannot exclude marks" }
        check(toMark !is MarkSlot.Concrete || fromMark is MarkSlot.Concrete) { "S7: a concrete target needs a concrete premise" }
        check(fromTail != Tail.EXACT || toTail != Tail.STAR || fromMark is MarkSlot.Star) {
            "A concrete exact premise cannot have a STAR target"
        }
        check(toTail != Tail.ANY_TAINT || toMark is MarkSlot.Concrete || fromMark is MarkSlot.Star) {
            "An abstract must target needs a FLOW relation"
        }
        check(fromTail == Tail.STAR || toTail == Tail.STAR || exclusion == ExclusionSet.Empty) { "W1: only STAR sides have shared E" }
        check(fromTail == Tail.ANY_TAINT || fromExclusion == ExclusionSet.Empty) { "A2: only a must premise has own E" }
        check(toTail == Tail.ANY_TAINT || toExclusion == ExclusionSet.Empty) { "A2: only a must target has own E" }
    }
}

/** The rule that gives the kind of an `[any]` result of one edge (implementation proposal any-kinds §II.1). */
sealed interface KindRule {
    /** Statement edges (spec any-kinds §1, Lean `stepKind`). */
    data object Statement : KindRule
    /** Rule edges (TR10, BR9, CO2) and every edge without a known origin: RW. */
    data object Rule : KindRule
    /** A summary row or a record view whose `[any]` conclusion has [rowKind] (spec §2.1, §2.4; Lean `callKind`,
     * `moveKind`). [start] is the start premise of the caller fact; [role] is the read role of the caller fact. */
    class Row(val rowKind: AnyKind, val start: InitialAp?,
              val role: SummaryReadRole = SummaryReadRole.CURRENT) : KindRule
}

/** The position of a caller leaf relative to the edge source path. */
private enum class KindAt { ABOVE, AT, BELOW }

/** The tree form of concat. Field cuts belong to the caller. */
internal class EdgeApplication(private val m: ApManager, private val ce: CompiledEdge,
                               private val edgeDemand: Boolean, private val mode: ApMode,
                               private val out: ApOut, private val unchangedStaticInitial: InitialAp? = null,
                               private val kindRule: KindRule = KindRule.Rule) {
    val results = Results(m, ce.toBase)
    private val gate = MarkGate(m, ce.fromMark, ce.toMark, mode)
    private val admitsRest = { a: AccessorIdx ->
        val premiseAdmits = when (ce.fromTail) {
            Tail.EXACT -> false
            Tail.ANY_TAINT -> ce.fromExclusion.admits(a)
            else -> ce.exclusion.admits(a)
        }
        premiseAdmits && (ce.toTail != Tail.STAR || ce.exclusion.admits(a))
    }
    private val aboveTail = if (ce.toTail == Tail.EXACT) Tail.EXACT else Tail.ANY
    private val mustAboveTail = when (ce.toTail) {
        Tail.EXACT -> Tail.EXACT
        Tail.ANY -> Tail.ANY
        Tail.STAR, Tail.ANY_TAINT -> Tail.ANY_TAINT
    }
    private val aboveExclusion = if (ce.toTail == Tail.ANY_TAINT) ce.toExclusion else ce.exclusion
    private var requested = false

    fun reach(c: Reach) {
        check(ce.fromPathData.isEmpty() && !ce.fromTail.isAny)
        gate.taintMarks(m.markSetOf(TaintMark.ZERO))?.let { put(c.layer or edgeDemand, ce.toTail, it, ce.toExclusion) }
    }

    fun flow(c: FlowTree, staticAt: Int) {
        // F78: exclusion creation also creates interest on the original abstract
        // slot. Do this before the positional/mark tests and before any output.
        // The engine's collector applies the normal-origin and static-root guards.
        if (mode.run1) (ce.toMark as? MarkSlot.Star)?.excluded?.data?.forEach { id ->
            m.cancellation.checkpoint()
            out.markRequest(m.marks.runtimeAtom(TaintMark(id), mode.markMode))
            if ((ce.fromMark as? MarkSlot.Concrete)?.mark?.id == id) requested = true
        }
        val mx = gate.flowMarks(c.markExclusion)
        val exact = c.tail == Tail.EXACT
        val must = c.tail == Tail.ANY_TAINT
        val normal = c.tail != Tail.ANY
        val writeKeep = ce.fromBase == ce.toBase && ce.fromTail == Tail.STAR &&
            ce.toTail == Tail.STAR && ce.fromPathData.contentEquals(ce.toPath?.toIntArray() ?: EMPTY_PATH) &&
            ce.exclusion != ExclusionSet.Empty
        val layer = c.layer or edgeDemand
        val unchanged = if (mode.run1 && mode.markMode == MarkMode.FULL) unchangedStaticFlowPath(c, unchangedStaticInitial) else null
        val u = c.root.walk(ce.fromPathData) { d, n ->
            m.cancellation.checkpoint()
            if (n.leaf.isEmpty || (normal && !c.exclusion.admits(ce.fromPathData[d]))) return@walk
            if (normal && d == staticAt) {
                // Prescan catalog emission replaces the old position request. This parent gives no fact.
            } else if (!exact || writeKeep) flowHit(mx, c, { !sameFlowLeaf(m, unchanged, ce.fromPathData, d) }) {
                if (must && keyRule(c.tail, c.layer)) {
                    // The key rule (§2.3): the walk admitted the leaf exclusion on the premise path (`instanceCovers`).
                    results.flow(Layer.NORMAL, ExclusionSet.Empty, it, flagAtTarget(), Tail.ANY_TAINT)
                } else if (must) {
                    val tail = if (layer == Layer.DEMAND) Tail.ANY else mustAboveTail
                    results.flow(if (tail == Tail.ANY) Layer.DEMAND else layer,
                        if (tail == Tail.ANY || tail == Tail.EXACT) ExclusionSet.Empty else aboveExclusion, it, flagAtTarget(), tail)
                } else results.flow(Layer.DEMAND, ExclusionSet.Empty, it, flagAtTarget(),
                    anyKind = kindOf(KindAt.ABOVE, d, c.tail, c.anyKind, c.exclusion, c.layer))
            }
        } ?: return
        val kids = FlowAlgebra.retainChildren(u, m.cancellation, admitsRest)
        when (ce.toTail) {
            Tail.STAR -> {
                if (kids != null) flowHit(mx, c, { changedFlowSubtree(m, kids, ce.fromPathData, unchanged) }) {
                    if (layer == Layer.DEMAND && (exact || must))
                        results.flow(Layer.DEMAND, ExclusionSet.Empty, it, FlowAlgebra.prepend(m, ce.toPath, kids), Tail.ANY)
                    else results.flow(layer, c.exclusion, it, FlowAlgebra.prepend(m, ce.toPath, kids), c.tail,
                        kindOf(KindAt.BELOW, -1, c.tail, c.anyKind, c.exclusion, c.layer))
                }
                if (!u.leaf.isEmpty) flowHit(mx, c, {
                    !sameFlowLeaf(m, unchanged, ce.fromPathData, ce.fromPathData.size)
                }) {
                    if (mode.run1 && ce.exclusion != ExclusionSet.Empty && c.tail != Tail.ANY)
                        results.flow(Layer.DEMAND, ExclusionSet.Empty, it, flagAtTarget(), c.tail)
                    else if (layer == Layer.DEMAND && (exact || must))
                        results.flow(Layer.DEMAND, ExclusionSet.Empty, it, flagAtTarget(), Tail.ANY)
                    else results.flow(layer, c.exclusion.union(ce.exclusion), it, flagAtTarget(), c.tail,
                        kindOf(KindAt.AT, -1, c.tail, c.anyKind, c.exclusion, c.layer))
                }
            }
            else -> if (!u.leaf.isEmpty && must && keyRule(c.tail, c.layer) && c.exclusion.isSubsetOf(ce.exclusion)) {
                // The key rule (§2.3) at the premise (`instanceCovers`: the leaf exclusion lies in the row exclusion).
                // The leaves below give the D reply (K5).
                flowHit(mx, c, { false }) {
                    results.flow(Layer.NORMAL, ExclusionSet.Empty, it, flagAtTarget(), Tail.ANY_TAINT)
                }
                if (kids != null) flowHit(mx, c, { false }) {
                    results.flow(Layer.DEMAND, ExclusionSet.Empty, it, flagAtTarget(), Tail.ANY,
                        kindOf(KindAt.BELOW, -1, c.tail, c.anyKind, c.exclusion, c.layer))
                }
            } else if (kids != null || !u.leaf.isEmpty) flowHit(mx, c, {
                (!u.leaf.isEmpty && !sameFlowLeaf(m, unchanged, ce.fromPathData, ce.fromPathData.size)) ||
                    (kids != null && changedFlowSubtree(m, kids, ce.fromPathData, unchanged))
            }) {
                val tail = if (layer == Layer.DEMAND && ce.toTail != Tail.ANY) Tail.ANY else ce.toTail
                val exclusion = when (tail) {
                    Tail.ANY_TAINT -> ce.toExclusion
                    Tail.EXACT -> ExclusionSet.Empty
                    else -> ExclusionSet.Empty
                }
                // A target that is not STAR joins the leaf at the source path and the leaves below it (K.4).
                val kind = if (ce.toTail != Tail.ANY) AnyKind.RW else joinKinds(
                    if (u.leaf.isEmpty) null else kindOf(KindAt.AT, -1, c.tail, c.anyKind, c.exclusion, c.layer),
                    if (kids == null) null else kindOf(KindAt.BELOW, -1, c.tail, c.anyKind, c.exclusion, c.layer))
                results.flow(if (tail == Tail.ANY) Layer.DEMAND else layer, exclusion, it, flagAtTarget(), tail, kind)
            }
        }
    }

    private inline fun flowHit(mx: MarkExclusions?, c: FlowTree, changed: () -> Boolean, add: (MarkExclusions) -> Unit) {
        if (mx != null) { add(mx); return }
        val mark = gate.flowRequest(c.markExclusion) ?: return
        if (mode.run1 && !requested && changed()) { out.markRequest(mark); requested = true }
    }

    fun taint(c: TaintTree) {
        val layer = c.layer or edgeDemand
        val must = c.anyTail == Tail.ANY_TAINT
        val e = c.exclusion
        val u = c.root.walk(ce.fromPathData) { d, n ->
            m.cancellation.checkpoint()
            if (!e.admits(ce.fromPathData[d])) return@walk
            gate.taintMarks(n.leaf.any)?.let {
                // The key rule (§2.3): the walk admitted the leaf exclusion on the premise path (`instanceCovers`).
                if (must && keyRule(c.anyTail, c.layer)) put(Layer.NORMAL, Tail.ANY_TAINT, it)
                else if (must) put(layer, mustAboveTail, it, aboveExclusion)
                else put(Layer.DEMAND, aboveTail, it, kind = kindOf(KindAt.ABOVE, d, c.anyTail, c.anyKind, e, c.layer))
            }
        } ?: return
        when (ce.toTail) {
            Tail.STAR -> {
                m.taintAlg.retainChildren(u, m.cancellation, admitsRest)?.let { kids ->
                    gateTree(kids)?.let { results.taint(layer, m.taintAlg.prepend(m, ce.toPath, it), e, c.anyTail,
                        kindOf(KindAt.BELOW, -1, c.anyTail, c.anyKind, e, c.layer)) }
                }
                gate.taintMarks(u.leaf.exact)?.let { put(layer, Tail.EXACT, it) }
                gate.taintMarks(u.leaf.any)?.let {
                    when (c.anyTail) {
                        Tail.STAR, Tail.ANY_TAINT -> put(layer, c.anyTail, it, e.union(ce.exclusion))
                        Tail.ANY -> put(Layer.DEMAND, Tail.ANY, it,
                            kind = kindOf(KindAt.AT, -1, c.anyTail, c.anyKind, e, c.layer))
                        else -> error("Nonexact TAINT header")
                    }
                }
            }
            else -> {
                if (must && keyRule(c.anyTail, c.layer) && e.isSubsetOf(ce.exclusion) && !u.leaf.any.isEmpty) {
                    // The key rule (§2.3) at the premise: the must marks of the leaf at the premise path give the N
                    // fact; the `$` marks of that leaf and the leaves below give the D reply (K5).
                    gate.taintMarks(u.leaf.any)?.let { put(Layer.NORMAL, Tail.ANY_TAINT, it) }
                    val rest = m.taintAlg.withLeaf(u, m.taintLeaves(u.leaf.exact, MarkSet.EMPTY))
                    val restAll = rest?.let { m.taintAlg.foldLeaves(it, m.cancellation, admitsRest) }
                    if (restAll != null) gate.taintMarks(restAll.exact + restAll.any)?.let {
                        val below = m.taintAlg.retainChildren(u, m.cancellation, admitsRest)
                            ?.let { kids -> m.taintAlg.foldAll(kids, m.cancellation) }
                        put(layer, ce.toTail, it, ce.toExclusion, joinKinds(
                            if (u.leaf.exact.isEmpty) null
                            else kindOf(KindAt.AT, -1, Tail.EXACT, AnyKind.RW, ExclusionSet.Empty, c.layer),
                            if (below == null || below.exact.isEmpty) null
                            else kindOf(KindAt.BELOW, -1, Tail.EXACT, AnyKind.RW, ExclusionSet.Empty, c.layer),
                            if (below == null || below.any.isEmpty) null
                            else kindOf(KindAt.BELOW, -1, c.anyTail, c.anyKind, e, c.layer)))
                    }
                    return
                }
                val all = m.taintAlg.foldLeaves(u, m.cancellation, admitsRest)
                gate.taintMarks(all.exact + all.any)?.let {
                    // A target that is not STAR joins the `$` and the any marks at and below the source path (K.4).
                    val kind = if (ce.toTail != Tail.ANY) AnyKind.RW else {
                        val below = m.taintAlg.retainChildren(u, m.cancellation, admitsRest)
                            ?.let { kids -> m.taintAlg.foldAll(kids, m.cancellation) }
                        joinKinds(
                            if (u.leaf.exact.isEmpty) null
                            else kindOf(KindAt.AT, -1, Tail.EXACT, AnyKind.RW, ExclusionSet.Empty, c.layer),
                            if (u.leaf.any.isEmpty) null else kindOf(KindAt.AT, -1, c.anyTail, c.anyKind, e, c.layer),
                            if (below == null || below.exact.isEmpty) null
                            else kindOf(KindAt.BELOW, -1, Tail.EXACT, AnyKind.RW, ExclusionSet.Empty, c.layer),
                            if (below == null || below.any.isEmpty) null
                            else kindOf(KindAt.BELOW, -1, c.anyTail, c.anyKind, e, c.layer))
                    }
                    put(layer, ce.toTail, it, ce.toExclusion, kind)
                }
            }
        }
    }

    private fun put(layer: Layer, tail: Tail, marks: MarkSet, exclusion: ExclusionSet = ExclusionSet.Empty,
                    kind: AnyKind = AnyKind.RW) {
        val resultLayer = if (tail == Tail.ANY) Layer.DEMAND else layer
        if (ce.toBase == AccessPathBase.Zero) { results.reach(resultLayer); return }
        val leaf = when (tail) {
            Tail.EXACT -> m.taintLeaves(marks, MarkSet.EMPTY)
            Tail.STAR, Tail.ANY, Tail.ANY_TAINT -> m.taintLeaves(MarkSet.EMPTY, marks)
        }
        val hasExclusion = tail == Tail.STAR || tail == Tail.ANY_TAINT
        val cover = mode.run1 && hasExclusion && exclusion != ExclusionSet.Empty
        results.taint(if (cover) Layer.DEMAND else resultLayer,
            m.taintAlg.prepend(m, ce.toPath, m.taintAlg.leafNode(leaf)),
            if (cover || !hasExclusion) ExclusionSet.Empty else exclusion,
            if (tail == Tail.EXACT) Tail.ANY_TAINT else tail, kind)
    }

    private fun joinKinds(vararg kinds: AnyKind?): AnyKind {
        var result: AnyKind? = null
        for (k in kinds) if (k != null) result = result?.join(k) ?: k
        return result ?: AnyKind.RW
    }

    /** The kind of an `[any]` contribution of a caller leaf with [tail], [kind], [exclusion] and [layer] at [at]
     * (relative to the edge source path; [depth] is the leaf depth for ABOVE). A result that is not `[any]` ignores
     * it. Every case that the spec does not name gives RW. */
    private fun kindOf(at: KindAt, depth: Int, tail: Tail, kind: AnyKind, exclusion: ExclusionSet,
                       layer: Layer): AnyKind = when (val rule = kindRule) {
        KindRule.Rule -> AnyKind.RW
        KindRule.Statement -> statementKind(at, tail, kind, layer)
        is KindRule.Row -> when (ce.toTail) {
            Tail.ANY -> callKind(rule, at, depth, tail, kind, exclusion, layer)
            Tail.STAR -> moveKind(rule, at, depth, tail, kind, exclusion, layer)
            else -> AnyKind.RW
        }
    }

    /** The key rule fires (spec §2.3, Lean `keyFires`) for an N must caller leaf and a FLOW row
     * `x.p.* → dst.[ro-any]` (mark `*`) in a forward restricted run; the caller states `instanceCovers`. */
    private fun keyRule(tail: Tail, layer: Layer): Boolean {
        val rule = kindRule as? KindRule.Row ?: return false
        return rule.rowKind == AnyKind.RO && mode.direction == Direction.FORWARD && !mode.run1 &&
            tail == Tail.ANY_TAINT && layer == Layer.NORMAL && ce.fromTail == Tail.STAR &&
            ce.fromMark == MarkSlot.STAR && ce.toTail == Tail.ANY && ce.toMark is MarkSlot.Star
    }

    /** A STAR fact keeps its identity claim: N, or D in a restricted run (spec K.2). */
    private fun starId(tail: Tail, layer: Layer) = tail == Tail.STAR && (layer == Layer.NORMAL || !mode.run1)

    /** Spec §1 (TR1-TR9, TR14, BR1-BR7c; Lean `stepKind`). */
    private fun statementKind(at: KindAt, tail: Tail, kind: AnyKind, layer: Layer): AnyKind = when {
        // A read from above: the promotion of a STAR fact (TR1, TR3, TR3c, BR1, BR7, BR7c; TR3a', BR7a).
        at == KindAt.ABOVE && tail == Tail.STAR ->
            if (starId(tail, layer) && ce.exclusion == ExclusionSet.Empty) AnyKind.RO else AnyKind.RW
        // A read from above of an `[any]` fact (TR4, TR5, BR5, MV7).
        at == KindAt.ABOVE && tail == Tail.ANY ->
            if (kind == AnyKind.RO && ce.exclusion == ExclusionSet.Empty) AnyKind.RO else AnyKind.RW
        // A move of the region (TR6, TR6', BR4, BR4'; TR7, BR6): the leaves below passed the edge exclusion.
        ce.toTail == Tail.STAR && tail == Tail.ANY -> when (at) {
            KindAt.BELOW -> kind
            KindAt.AT -> if (ce.exclusion == ExclusionSet.Empty) kind else AnyKind.RW
            KindAt.ABOVE -> AnyKind.RW
        }
        else -> AnyKind.RW
    }

    /** Spec §2.1 `callKind` for a STAR-premise row with an `[any]` conclusion of the kind `rowKind` (Lean `callKind`). */
    private fun callKind(rule: KindRule.Row, at: KindAt, depth: Int, tail: Tail, kind: AnyKind,
                         exclusion: ExclusionSet, layer: Layer): AnyKind {
        if (ce.fromTail != Tail.STAR) return AnyKind.RW
        val rowExclusion = ce.exclusion
        val start = rule.start
        val premiseExclusion = start?.exclusion
        val starId = starId(tail, layer)
        val flowDollar = tail == Tail.EXACT && start != null && start.tail == Tail.EXACT && start.mark is MarkSlot.Star
        val taintDollar = tail == Tail.EXACT && start != null && start.tail == Tail.EXACT && start.mark !is MarkSlot.Star
        return when (rule.rowKind) {
            AnyKind.RO -> {
                val holds = when (at) {
                    KindAt.AT -> (starId && exclusion.isSubsetOf(rowExclusion)) ||
                        (tail == Tail.ANY && kind == AnyKind.RO) || (flowDollar && exclusion.isSubsetOf(rowExclusion))
                    // The walk admitted the leaf exclusion on the premise path.
                    KindAt.ABOVE -> (starId && rule.role == SummaryReadRole.SAVED_OPPOSITE &&
                        exclusion.admits(ce.fromPathData[depth])) || (tail == Tail.ANY && kind == AnyKind.RO)
                    KindAt.BELOW -> false
                }
                if (holds) AnyKind.RO else AnyKind.RW
            }
            AnyKind.WO -> {
                val holds = when (at) {
                    KindAt.AT -> (starId && premiseExclusion != null && exclusion.isSubsetOf(premiseExclusion) &&
                        rowExclusion.isSubsetOf(premiseExclusion)) ||
                        (tail == Tail.ANY && kind == AnyKind.WO && rowExclusion == ExclusionSet.Empty) ||
                        (flowDollar && exclusion == ExclusionSet.Empty && rowExclusion == ExclusionSet.Empty) || taintDollar
                    // The leaves below passed the row exclusion (`admitsRest`).
                    KindAt.BELOW -> (starId && premiseExclusion != null && exclusion.isSubsetOf(premiseExclusion)) ||
                        (tail == Tail.ANY && kind == AnyKind.WO) ||
                        (flowDollar && exclusion == ExclusionSet.Empty) || taintDollar
                    KindAt.ABOVE -> false
                }
                if (holds) AnyKind.WO else AnyKind.RW
            }
            AnyKind.RW -> AnyKind.RW
        }
    }

    /** Spec §2.1 `moveKind` for a row with a STAR target (Lean `moveKind`). */
    private fun moveKind(rule: KindRule.Row, at: KindAt, depth: Int, tail: Tail, kind: AnyKind,
                         exclusion: ExclusionSet, layer: Layer): AnyKind {
        val rowExclusion = ce.exclusion
        val keepsId = !edgeDemand || !mode.run1
        if (!keepsId || ce.fromTail != Tail.STAR) return AnyKind.RW
        return when (at) {
            // The leaves below passed the row exclusion (`admitsRest`).
            KindAt.BELOW -> if (tail == Tail.ANY) kind else AnyKind.RW
            KindAt.AT -> if (tail == Tail.ANY && rowExclusion == ExclusionSet.Empty) kind else AnyKind.RW
            KindAt.ABOVE -> when {
                tail == Tail.ANY && kind == AnyKind.RO ->
                    if (rowExclusion == ExclusionSet.Empty) AnyKind.RO else AnyKind.RW
                starId(tail, layer) && rule.role == SummaryReadRole.SAVED_OPPOSITE &&
                    exclusion.admits(ce.fromPathData[depth]) && rowExclusion == ExclusionSet.Empty -> AnyKind.RO
                else -> AnyKind.RW
            }
        }
    }

    private fun gateTree(n: TaintNode): TaintNode? =
        if (ce.fromMark == MarkSlot.STAR && ce.toMark == MarkSlot.STAR) n
        else m.taintAlg.mapLeaves(n, m.cancellation) { p ->
            m.taintLeaves(gate.taintMarks(p.exact) ?: MarkSet.EMPTY, gate.taintMarks(p.any) ?: MarkSet.EMPTY)
        }

    private fun flagAtTarget(): FlowNode = FlowAlgebra.prepend(m, ce.toPath, FlowAlgebra.LEAF_NODE)
}
