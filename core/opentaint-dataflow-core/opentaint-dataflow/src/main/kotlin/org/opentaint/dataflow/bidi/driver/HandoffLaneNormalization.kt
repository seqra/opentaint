package org.opentaint.dataflow.bidi.driver

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import java.util.IdentityHashMap

/**
 * Rule H1S (spec/must-cover-apply-implementation.md II.3, C5): the hand-off read of one summary store, runs >= 2,
 * both directions, after rule HZ.
 *
 * The TAINT rows of the store are grouped by lane (premise, base, layer, protection class). In a lane with two or
 * more rows, the rows are sorted by a launch-independent order key, and each row loses the coordinates that the other
 * current rows cover by the in-layer law ([subsumeTaintLane]). Rows are not merged. FLOW rows, REACH rows, trees with
 * mixed protection and one-row lanes do not change. The output keeps the store order.
 */
internal class HandoffLaneNormalization(private val ap: ApManager, private val keys: HandoffServiceKeys) {
    private data class Lane(val base: AccessPathBase, val layer: Layer, val protected: Boolean)
    private val ops = ApOps(ap)

    fun normalize(edges: Sequence<Pair<PremiseKey, Facts>>): List<Pair<PremiseKey, Facts>> {
        val list = edges.toMutableList<Pair<PremiseKey, Facts>?>()
        // The store gives one premise object for each premise group, so the identity key groups one premise.
        val lanes = IdentityHashMap<PremiseKey, LinkedHashMap<Lane, ArrayList<Int>>>()
        for ((index, edge) in list.withIndex()) {
            ap.cancellation.checkpoint()
            val (premise, facts) = edge!!
            val t = facts as? TaintTree ?: continue
            if (t.nonSubsumable != null && t.nonSubsumable != t.root) continue          // mixed protection
            lanes.getOrPut(premise, ::LinkedHashMap)
                .getOrPut(Lane(t.base, t.layer, t.nonSubsumable != null), ::ArrayList) += index
        }
        // The lanes are disjoint, so the iteration order of the identity map does not change the result.
        for (byLane in lanes.values) for (members in byLane.values) {
            if (members.size < 2) continue                                                // no other row can cover
            val ordered = members.sortedBy { orderKey(list[it]!!.second as TaintTree) }
            val kept = subsumeTaintLane(ap, ordered.map { list[it]!!.second as TaintTree })
            for ((position, index) in ordered.withIndex()) {
                val value = kept[position]
                val old = list[index]!!
                if (value == null) list[index] = null
                else if (value !== old.second) list[index] = old.first to value
            }
        }
        return list.filterNotNull()
    }

    /** Launch-independent order: the header, then the sorted decoded leaves. */
    private fun orderKey(t: TaintTree): String = t.anyTail.name + "|" + when (val e = t.exclusion) {
        ExclusionSet.Empty -> ""
        is ExclusionSet.Concrete -> e.ids.map { ap.accessors.accessor(it).toString() }.sorted().joinToString(",")
    } + "|" + ops.leaves(t).map { p: Pattern -> keys.order(p) }.sorted().joinToString("")
}
