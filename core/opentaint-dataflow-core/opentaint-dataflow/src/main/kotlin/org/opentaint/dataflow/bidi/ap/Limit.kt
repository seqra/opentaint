package org.opentaint.dataflow.bidi.ap

import java.util.ArrayDeque
import java.util.IdentityHashMap

/** Cut before the next counted accessor after the positive public budget is exhausted. The cut leaf is `[any]` D
 * with the cut kind ([cutKind]) relative to the start premise [premise]; without a premise the kind is RW. */
internal fun limitFacts(m: ApManager, c: Facts, fieldLimit: Int, out: ApOut, premise: InitialAp? = null,
                        run1: Boolean = false) {
    require(fieldLimit >= 1) { "The field limit must be positive" }
    m.cancellation.checkpoint()
    when (c) {
        is Reach -> out.result(c)
        is FlowTree -> limitTrie(m, FlowAlgebra, c.root, fieldLimit,
            { out.result(if (it === c.root) c else c.withRoot(it)) },
            { out.result(m.flowTree(c.base, Layer.DEMAND, ExclusionSet.Empty, c.markExclusion, it, Tail.ANY,
                cutKind(premise, run1, c.tail, c.anyKind, c.exclusion, c.layer))) })
        is TaintTree -> limitTrie(m, m.taintAlg, c.root, fieldLimit,
            { out.result(if (it === c.root) c else c.withRoot(it)) },
            { out.result(m.taintTree(c.base, Layer.DEMAND, it, anyKind = taintCutKind(m, premise, run1, c, fieldLimit))) })
    }
}

/** The cut kind (spec CT1-CT10, Lean `cutKind`): an `[any]` leaf keeps `wo`; a STAR leaf that keeps its identity
 * claim (N, or D in a restricted run) gives `wo` when its exclusion lies in the premise exclusion; a `$` leaf gives
 * `wo` in a TAINT `$` start and in a FLOW `$` start without an exclusion; a must leaf gives `rw`. */
internal fun cutKind(premise: InitialAp?, run1: Boolean, tail: Tail, kind: AnyKind, exclusion: ExclusionSet,
                     layer: Layer): AnyKind {
    if (premise == null) return AnyKind.RW
    val wo = when (tail) {
        Tail.ANY -> kind == AnyKind.WO
        Tail.STAR -> (layer == Layer.NORMAL || !run1) && premise.tail == Tail.STAR &&
            exclusion.isSubsetOf(premise.exclusion)
        Tail.EXACT -> premise.tail == Tail.EXACT && (premise.mark !is MarkSlot.Star || exclusion == ExclusionSet.Empty)
        Tail.ANY_TAINT -> false
    }
    return if (wo) AnyKind.WO else AnyKind.RW
}

/** A TAINT tree holds `$` leaves and any leaves; the leaves that the cut moves to one path join (K.4). Only the cut
 * leaves join: a leaf that stays above the cut keeps its own position. */
private fun taintCutKind(m: ApManager, premise: InitialAp?, run1: Boolean, c: TaintTree, fieldLimit: Int): AnyKind {
    if (premise == null) return AnyKind.RW
    val exact = cutKind(premise, run1, Tail.EXACT, AnyKind.RW, ExclusionSet.Empty, c.layer)
    val any = cutKind(premise, run1, c.anyTail, c.anyKind, c.exclusion, c.layer)
    if (exact == any) return exact
    val all = cutLeaves(m, m.taintAlg, c.root, fieldLimit)
    return when {
        all.exact.isEmpty -> any
        all.any.isEmpty -> exact
        else -> exact.join(any)
    }
}

/** The leaves that [FieldLimitCut] moves to the cut paths, before they become `[any]`: the subtrees below a counted
 * accessor at the zero budget. */
private fun <P : TrieLeaf> cutLeaves(m: ApManager, alg: LeafAlgebra<P>, root: TrieNode<P>, budget: Int): P {
    var leaf = alg.empty
    val stack = ArrayDeque<Pair<TrieNode<P>, Int>>()
    stack.addLast(root to budget)
    while (stack.isNotEmpty()) {
        m.cancellation.checkpoint()
        val (n, b) = stack.removeLast()
        if (n.boundedDepth <= b) continue
        val accessors = n.accessorData ?: continue
        for (i in accessors.indices) {
            val child = n.childData!![i]
            val counted = accessors[i].isCounted()
            if (counted && b == 0) leaf = alg.union(leaf, alg.foldAll(child, m.cancellation))
            else stack.addLast(child to (b - if (counted) 1 else 0))
        }
    }
    return leaf
}

private inline fun <P : TrieLeaf> limitTrie(
    m: ApManager, alg: LeafAlgebra<P>, root: TrieNode<P>, budget: Int,
    kept: (TrieNode<P>) -> Unit, cut: (TrieNode<P>) -> Unit,
) {
    if (root.boundedDepth <= budget) { kept(root); return }
    val (within, overflow) = FieldLimitCut(alg, m).keep(root, budget)
    m.cancellation.checkpoint()
    within?.let(kept)
    overflow?.let(cut)
}

/** A subtree can occur at different counted depths, so sharing is memoized by node identity and remaining budget. */
internal class FieldLimitCut<P : TrieLeaf>(private val alg: LeafAlgebra<P>, private val m: ApManager) {
    private val memo = HashMap<Int, IdentityHashMap<TrieNode<P>, Pair<TrieNode<P>?, TrieNode<P>?>>>()

    private class Frame<P : TrieLeaf>(val node: TrieNode<P>, val budget: Int, empty: P) {
        var next = 0
        var cutHere = empty
        val keptAccessors = ArrayList<Int>()
        val keptChildren = ArrayList<TrieNode<P>>()
        val cutAccessors = ArrayList<Int>()
        val cutChildren = ArrayList<TrieNode<P>>()
    }

    /** Both results are rooted at n. Zero is a valid internal remaining budget; class edges do not consume it. */
    fun keep(n: TrieNode<P>, budget: Int): Pair<TrieNode<P>?, TrieNode<P>?> {
        require(budget >= 0) { "The remaining field budget must be nonnegative" }
        m.cancellation.checkpoint()
        if (n.boundedDepth <= budget) return n to null
        memo[budget]?.get(n)?.let { return it }
        val stack = ArrayDeque<Frame<P>>()
        stack.addLast(Frame(n, budget, alg.empty))
        while (stack.isNotEmpty()) {
            m.cancellation.checkpoint()
            val frame = stack.peekLast()
            val accessors = frame.node.accessorData
            if (accessors != null && frame.next < accessors.size) {
                val accessor = accessors[frame.next]
                val child = frame.node.childData!![frame.next]
                val counted = accessor.isCounted()
                if (counted && frame.budget == 0) {
                    frame.cutHere = alg.union(frame.cutHere, alg.asAny(alg.foldAll(child, m.cancellation)))
                    frame.next++
                    continue
                }
                val childBudget = frame.budget - if (counted) 1 else 0
                val result = if (child.boundedDepth <= childBudget) child to null else memo[childBudget]?.get(child)
                if (result == null) {
                    stack.addLast(Frame(child, childBudget, alg.empty))
                    continue
                }
                result.first?.let {
                    frame.keptAccessors.add(accessor)
                    frame.keptChildren.add(it)
                }
                result.second?.let {
                    frame.cutAccessors.add(accessor)
                    frame.cutChildren.add(it)
                }
                frame.next++
                continue
            }
            val kept = alg.node(frame.node.leaf, frame.keptAccessors.toIntArray(), frame.keptChildren.toTypedArray())
                .takeIf { !it.isEmpty }
            val cut = alg.node(frame.cutHere, frame.cutAccessors.toIntArray(), frame.cutChildren.toTypedArray())
                .takeIf { !it.isEmpty }
            memo.getOrPut(frame.budget) { IdentityHashMap() }[frame.node] = kept to cut
            stack.removeLast()
        }
        return memo.getValue(budget).getValue(n)
    }
}
