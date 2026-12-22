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
        is TaintTree -> if (c.root.boundedDepth <= fieldLimit) out.result(c) else {
            // Different paths can cut to the same mark. Keep both protection classes at that coordinate.
            c.forEachDataPart(m) { part ->
                limitTaint(m, part as TaintTree, fieldLimit, out, premise, run1)
            }
        }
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

/** Keep the exact and non-exact marks in their source slots until each slot has its own cut kind. */
private fun limitTaint(m: ApManager, c: TaintTree, fieldLimit: Int, out: ApOut, premise: InitialAp?, run1: Boolean) {
    val exact = cutKind(premise, run1, Tail.EXACT, AnyKind.RW, ExclusionSet.Empty, c.layer)
    val any = cutKind(premise, run1, c.anyTail, c.anyKind, c.exclusion, c.layer)
    val separate = c.root.hasAny && exact != any
    val protected = c.nonSubsumable != null

    fun emitAny(root: TaintNode?, kind: AnyKind) {
        if (root == null) return
        out.result(m.taintTree(c.base, Layer.DEMAND, root, nonSubsumable = if (protected) root else null, anyKind = kind))
    }

    limitTrie(m, m.taintAlg, c.root, fieldLimit, rawOverflow = separate, kept = { root ->
        out.result(if (root === c.root) c else m.taintTree(c.base, c.layer, root, c.exclusion, c.anyTail,
            if (protected) root else null, c.anyKind))
    }, cut = { overflow ->
        if (separate) {
            emitAny(m.taintAlg.mapLeaves(overflow, m.cancellation) { m.taintLeaves(MarkSet.EMPTY, it.exact) }, exact)
            emitAny(m.taintAlg.mapLeaves(overflow, m.cancellation) { m.taintLeaves(MarkSet.EMPTY, it.any) }, any)
        } else {
            emitAny(overflow, exact)
        }
    })
}

private inline fun <P : TrieLeaf> limitTrie(
    m: ApManager, alg: LeafAlgebra<P>, root: TrieNode<P>, budget: Int,
    kept: (TrieNode<P>) -> Unit, cut: (TrieNode<P>) -> Unit, rawOverflow: Boolean = false,
) {
    if (root.boundedDepth <= budget) { kept(root); return }
    val (within, overflow) = FieldLimitCut(alg, m, rawOverflow).keep(root, budget)
    m.cancellation.checkpoint()
    within?.let(kept)
    overflow?.let(cut)
}

/** A subtree can occur at different counted depths, so sharing is memoized by node identity and remaining budget. */
internal class FieldLimitCut<P : TrieLeaf>(
    private val alg: LeafAlgebra<P>, private val m: ApManager, private val rawOverflow: Boolean = false,
) {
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
                    val payload = alg.foldAll(child, m.cancellation)
                    frame.cutHere = alg.union(frame.cutHere, if (rawOverflow) payload else alg.asAny(payload))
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
