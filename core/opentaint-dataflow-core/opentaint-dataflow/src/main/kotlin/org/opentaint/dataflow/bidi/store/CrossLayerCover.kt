package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.bidi.ap.*

/**
 * The cross-layer cover (spec/must-cover-rules.md N.6): a NORMAL leaf n covers a DEMAND leaf d of the same base;
 * neither is protected. Rules SA (forward cover points) and HZ (forward hand-off) use it
 * (spec/must-cover-apply-implementation.md C1).
 *
 * TAINT, the same concrete mark:
 *  - n = p.[any-taint]/E covers d strictly below p (first step admitted by E), each tail; d = p.$; and
 *    d = p.tail/E' with tail in {[any-taint], [any], *} and E a subset of E'.
 *  - n = p.$ covers d = p.$.
 * FLOW, the mark exclusion of n a subset of the mark exclusion of d:
 *  - n = p.[any-taint]/E covers d at p (each tail, E a subset of the exclusion of d) and d strictly below p.
 *  - n = p.$ or p.STAR/E covers d at p with the same tail (E a subset of the exclusion of d).
 *
 * `remaining === d.root` means "nothing removed", as in the in-layer law (TaintGroup.subtractSubsumed).
 */

/** TAINT: the part of the DEMAND tree [d] that no NORMAL tree of [covers] covers; null when all of it is covered. */
internal fun crossLayerRemaining(m: ApManager, d: TaintTree, covers: Sequence<Facts>): TaintTree? {
    check(d.layer == Layer.DEMAND)
    val alg = m.taintAlg
    var remaining = d.root
    for (n in covers) {
        m.cancellation.checkpoint()
        if (n !is TaintTree || n.layer != Layer.NORMAL || n.base != d.base) continue
        if (n.nonSubsumable != null || d.nonSubsumable != null) continue
        val must = n.anyTail == Tail.ANY_TAINT
        val atAny = must && n.exclusion.isSubsetOf(d.exclusion)
        remaining = alg.subtract(remaining, n.root, TaintLeaves.EMPTY,
            at = { alg.leaves(if (must) it.exact + it.any else it.exact, if (atAny) it.any else MarkSet.EMPTY) },
            below = { alg.leaves(if (must) it.any else MarkSet.EMPTY, if (must) it.any else MarkSet.EMPTY) },
            admits = n.exclusion::admits, cancellation = m.cancellation) ?: return null
    }
    return if (remaining === d.root) d else d.withRoot(remaining)
}

/** FLOW: the part of the DEMAND tree [d] that no NORMAL tree of [covers] covers; null when all of it is covered. */
internal fun crossLayerRemainingFlow(m: ApManager, d: FlowTree, covers: Sequence<Facts>): FlowTree? {
    check(d.layer == Layer.DEMAND)
    var root = d.root
    for (n in covers) {
        m.cancellation.checkpoint()
        if (n !is FlowTree || n.layer != Layer.NORMAL || n.base != d.base) continue
        if (!n.markExclusion.isSubsetOf(d.markExclusion)) continue
        val atOk = when (n.tail) {
            Tail.ANY_TAINT -> n.exclusion.isSubsetOf(d.exclusion)
            Tail.EXACT -> d.tail == Tail.EXACT && n.exclusion.isSubsetOf(d.exclusion)
            Tail.STAR -> d.tail == Tail.STAR && n.exclusion.isSubsetOf(d.exclusion)
            Tail.ANY -> false
        }
        val belowOk = n.tail == Tail.ANY_TAINT
        root = FlowAlgebra.subtract(root, n.root, FlowLeaf.NONE,
            at = { if (atOk) it else FlowLeaf.NONE },
            below = { if (belowOk) it else FlowLeaf.NONE },
            admits = n.exclusion::admits, cancellation = m.cancellation) ?: return null
    }
    return if (root === d.root) d else d.withRoot(root)
}

/** One entry for both kinds. The cover uses equal protection flags (spec/ap.md): protected NORMAL leaves cover a protected
 * tree, and unprotected trees cover an unprotected one. A tree with mixed protection and REACH are never covered. */
internal fun crossLayerRemainingAny(m: ApManager, d: Facts, covers: Sequence<Facts>): Facts? = when (d) {
    is TaintTree -> when (d.nonSubsumable) {
        null -> crossLayerRemaining(m, d, covers)
        d.root -> {
            val plain = d.withoutProtection()
            val left = crossLayerRemaining(m, plain, covers.mapNotNull { n ->
                (n as? TaintTree)?.nonSubsumable?.let { n.withoutProtection().withRoot(it) }
            })
            if (left === plain) d else left?.withProtection(left.root)
        }
        else -> d
    }
    is FlowTree -> crossLayerRemainingFlow(m, d, covers)
    is Reach -> d
}
