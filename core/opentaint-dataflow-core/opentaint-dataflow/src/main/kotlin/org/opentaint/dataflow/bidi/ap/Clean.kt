package org.opentaint.dataflow.bidi.ap

import org.opentaint.dataflow.util.Cancellation
import java.util.ArrayDeque

/** A leaf on the cleaner spine is above or at its position. */
internal fun cleanPosAt(cl: Cleaner, tail: Tail, d: Int, admitsRest: Boolean): Pos =
    if (d < cl.pathArray.size) when (tail) {
        Tail.EXACT -> Pos.DISJOINT
        Tail.STAR, Tail.ANY, Tail.ANY_TAINT -> if (admitsRest) Pos.PART else Pos.DISJOINT
    } else when (tail) {
        Tail.EXACT -> if (cl.reach == CleanReach.BELOW) Pos.DISJOINT else Pos.INSIDE
        else -> if (cl.reach == CleanReach.AT_AND_BELOW) Pos.INSIDE else Pos.PART
    }

private class CleanFrame<P : TrieLeaf>(val node: TrieNode<P>, val kept: P, val accessor: Int)

/** Keep the original positional callback interface. */
internal fun <P : TrieLeaf> LeafAlgebra<P>.cleanSpine(
    n: TrieNode<P>, p: IntArray, reach: CleanReach, d: Int,
    atNode: (Int, P) -> P, inside: (TrieNode<P>) -> TrieNode<P>?,
): TrieNode<P>? = cleanSpine(n, p, reach, d, null, atNode, inside)

/** Visit and rebuild one spine. Only children below its end go through inside. */
internal fun <P : TrieLeaf> LeafAlgebra<P>.cleanSpine(
    n: TrieNode<P>, p: IntArray, reach: CleanReach, d: Int, cancellation: Cancellation?,
    atNode: (Int, P) -> P, inside: (TrieNode<P>) -> TrieNode<P>?,
): TrieNode<P>? {
    val parents = ArrayDeque<CleanFrame<P>>()
    var current = n
    var depth = d
    var result: TrieNode<P>?
    while (true) {
        cancellation?.checkpoint()
        val kept = atNode(depth, current.leaf)
        if (depth >= p.size) {
            result = if (reach == CleanReach.EXACT) withLeaf(current, kept) else {
                val kids = retainChildren(current, cancellation) { true }
                withLeaf(kids?.let(inside), kept)
            }
            break
        }
        val accessor = p[depth]
        val child = current.child(accessor)
        if (child == null) {
            result = replaceChild(current, kept, accessor, null)
            break
        }
        parents.addLast(CleanFrame(current, kept, accessor))
        current = child
        depth++
    }
    while (!parents.isEmpty()) {
        cancellation?.checkpoint()
        val parent = parents.removeLast()
        result = replaceChild(parent.node, parent.kept, parent.accessor, result)
    }
    cancellation?.checkpoint()
    return result
}

/** Requests are attached to the incoming premise by the caller's output. */
@Suppress("UNUSED_PARAMETER")
internal fun cleanFacts(m: ApManager, c: Facts, premise: PremiseKey, cl: Cleaner, mode: ApMode, out: ApOut) {
    m.cancellation.checkpoint()
    if (c.base != cl.base) { out.result(c); return }
    when (c) {
        is Reach -> out.result(c)
        is FlowTree -> FlowClean(m, c, cl, mode, out).run()
        is TaintTree -> TaintClean(m, c, cl, mode, out).run()
    }
}

/** Exact FULL-mask form of the selected nonstatic kernel. Geometry stays in the existing spatial walker. */
internal fun cleanSelectedFullMask(m: ApManager, c: Facts, cl: Cleaner, selected: MarkSet,
                                   mode: ApMode, request: (MarkSet) -> Unit, out: ApOut) {
    require(mode.run1 && mode.direction == Direction.FORWARD && mode.markMode == MarkMode.FULL)
    require(cl.base != STATIC && cl.base != org.opentaint.dataflow.ap.ifds.AccessPathBase.Zero)
    m.cancellation.checkpoint()
    if (c.base != cl.base) { out.result(c); return }
    when (c) {
        is Reach -> out.result(c)
        is FlowTree -> {
            // Selected nonstatic FLOW cleaning intentionally has no spatial test.
            val mx = m.intern(c.markExclusion + selected)
            request(selected) // incoming mx does not remove requested memberships
            out.result(m.flowTree(c.base, c.layer, c.exclusion, mx, c.root, c.tail, c.anyKind))  // keeps its tail and kind
        }
        is TaintTree -> TaintClean(m, c, cl, mode, out, selected).run()
    }
}

/** The selected-mark branch changes the header and shares every path. */
private class FlowClean(private val m: ApManager, private val c: FlowTree, private val cl: Cleaner,
                        private val mode: ApMode, private val out: ApOut) {
    private val results = Results(m, c.base)

    fun run() {
        val selected = cl.mark?.let { m.marks.runtimeAtom(it, mode.markMode) }
        if (selected != null) {
            if (mode.run1 && c.base == STATIC) { selectedStatic(selected); return }
            // A selected-mark cleaner keeps the tail and the kind of the tree (spec §3.3, LF9).
            results.flow(c.layer, c.exclusion, m.intern(c.markExclusion + selected), c.root, c.tail, c.anyKind)
            if (mode.run1) out.markRequest(selected)
            results.flush(out)
            return
        }
        FlowAlgebra.cleanSpine(c.root, cl.pathArray, cl.reach, 0, m.cancellation,
            { depth, leaf ->
                if (leaf.isEmpty) leaf else {
                    val pattern = PathFact(c.base, cl.pathArray.copyOf(depth).asList(), c.tail,
                        MarkSlot.Star(c.markExclusion))
                    for (kept in wholeFlowClean(cl, Conclusion(pattern, c.exclusion, c.layer == Layer.DEMAND))) {
                        val node = FlowAlgebra.prepend(m, m.path(kept.fact.path), FlowAlgebra.LEAF_NODE)
                        results.flow(if (kept.demand) Layer.DEMAND else Layer.NORMAL, kept.exclusion,
                            c.markExclusion, node, kept.fact.tail)
                    }
                    FlowLeaf.NONE
                }
            }, { null })?.let { results.flow(c.layer, c.exclusion, c.markExclusion, it, c.tail, c.anyKind) } // CL2: kept
        results.flush(out.run1Policy(m, mode))
    }

    /** A disjoint static field is not a mark-interest producer. Split selected
     * leaves before changing mx so an unrelated sibling keeps its own header. */
    private fun selectedStatic(selected: TaintMark) {
        val mx = m.intern(c.markExclusion + selected)
        var matched = false
        fun add(node: FlowNode) {
            matched = true
            results.flow(c.layer, c.exclusion, mx, node, c.tail, c.anyKind)
        }
        val kept = FlowAlgebra.cleanSpine(c.root, cl.pathArray, cl.reach, 0, m.cancellation,
            { depth, leaf ->
                if (leaf.isEmpty || cleanPosAt(cl, c.tail, depth,
                        depth < cl.pathArray.size && c.exclusion.admits(cl.pathArray[depth])) == Pos.DISJOINT) leaf
                else {
                    add(FlowAlgebra.prepend(m, m.path(cl.pathArray.copyOf(depth)), FlowAlgebra.LEAF_NODE))
                    FlowLeaf.NONE
                }
            },
            { children ->
                add(FlowAlgebra.prepend(m, cl.path, children))
                null
            })
        kept?.let { results.flow(c.layer, c.exclusion, c.markExclusion, it, c.tail, c.anyKind) }
        if (matched) out.markRequest(selected)
        results.flush(out)
    }


}

/** Concrete and all-mark cleaners retain the spatial and partial-cleaning rows. */
private class TaintClean(private val m: ApManager, private val c: TaintTree, private val cl: Cleaner,
                         private val mode: ApMode, private val out: ApOut, private val selected: MarkSet? = null) {
    private val results = Results(m, c.base)
    private val anyTail = c.anyTail

    private fun gone(marks: MarkSet): MarkSet = when {
        selected != null -> marks intersect selected
        cl.mark == null || marks.isEmpty -> marks
        mode.markMode == MarkMode.GROUP -> MarkSet.EMPTY // selected full mark cannot kill wildcard group
        else -> marks.intersect(m.markSetOf(cl.mark))
    }

    fun run() {
        m.taintAlg.cleanSpine(c.root, cl.pathArray, cl.reach, 0, m.cancellation, ::row) { kids ->
            m.taintAlg.mapLeaves(kids, m.cancellation) {
                m.taintLeaves(it.exact - gone(it.exact), it.any - gone(it.any))
            }
        }?.let { results.taint(c.layer, it, c.exclusion, c.anyTail, c.anyKind) }   // CL2: the kept leaves keep the kind
        results.flush(out)
    }

    private fun row(d: Int, leaf: TaintLeaves): TaintLeaves =
        m.taintLeaves(cut(d, Tail.EXACT, leaf.exact), cut(d, anyTail, leaf.any))

    private fun cut(d: Int, tail: Tail, marks: MarkSet): MarkSet {
        val removed = gone(marks)
        if (removed.isEmpty) return marks
        val path = cl.pathArray
        when (cleanPosAt(cl, tail, d, d >= path.size || c.exclusion.admits(path[d]))) {
            Pos.DISJOINT -> return marks
            Pos.INSIDE -> Unit
            Pos.PART -> {
                // An EXACT cleaner does not apply to a MUST leaf: the leaf keeps its layer, marks and E (ap.md §4.7).
                if (cl.reach == CleanReach.EXACT && tail == Tail.ANY_TAINT) return marks
                val at = m.path(path.copyOf(d))
                when {
                    tail == Tail.ANY_TAINT && d == path.size - 1 && cl.reach != CleanReach.EXACT -> {
                        if (mode.run1) put(Layer.DEMAND, at, Tail.ANY_TAINT, removed)
                        else put(c.layer, at, Tail.ANY_TAINT, removed, c.exclusion.union(ExclusionSet.of(path[d])))
                        if (cl.reach == CleanReach.BELOW) put(c.layer, cl.path, Tail.EXACT, removed)
                    }
                    (tail.isAny || tail == Tail.STAR) && cl.reach == CleanReach.BELOW && d == path.size ->
                        put(c.layer, at, Tail.EXACT, removed)
                    // A selected partial STAR survivor loses suffix correlation.
                    // Keep only the conservative MAY result; its full premise and
                    // existing protection are carried by the caller.
                    tail == Tail.STAR && (selected != null || cl.mark != null) ->
                        put(Layer.DEMAND, at, Tail.ANY, removed)
                    // CL10 (spec any-kinds §3.3): an all-marks cleaner strictly below a TAINT STAR leaf takes the
                    // FLOW rule (wholeFlowClean, CL4): the kept leaf excludes the cleaned field, and a residual
                    // `[any]` leaf at that field keeps a may claim, unless the cleaner is one accessor below.
                    tail == Tail.STAR && d < path.size -> {
                        put(Layer.DEMAND, at, Tail.STAR, removed, c.exclusion.union(ExclusionSet.of(path[d])))
                        if (d < path.size - 1) put(Layer.DEMAND, m.path(path.copyOf(d + 1)), Tail.ANY, removed)
                    }
                    else -> put(Layer.DEMAND, at, tail, removed, c.exclusion)
                }
            }
        }
        return marks - removed
    }

    private fun put(layer: Layer, at: PathNode?, tail: Tail, marks: MarkSet,
                    exclusion: ExclusionSet = ExclusionSet.Empty) {
        val leaf = if (tail == Tail.EXACT) m.taintLeaves(marks, MarkSet.EMPTY) else m.taintLeaves(MarkSet.EMPTY, marks)
        val root = m.taintAlg.prepend(m, at, m.taintAlg.leafNode(leaf))
        results.taint(layer, root, exclusion, if (tail == Tail.EXACT) Tail.ANY_TAINT else tail)
    }
}
