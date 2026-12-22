package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.RunMethodCallServices.PlanFact

private fun PlanFact.header(): GroupKey? {
    if (premise !is InitialAp || facts is Reach || !RuntimeDataDomain.packet(premise, facts)) return null
    if (premise.isFlow != (facts is FlowTree)) return null
    // A partial mask has no single group key. A shared root proves full protection.
    if (facts is TaintTree && facts.nonSubsumable != null && facts.nonSubsumable !== facts.root) return null
    return facts.groupKey
}

/** Equal headers only. Keep the header even when both roots contain only exact marks. */
private fun ApManager.unionConclusions(first: Facts, next: Facts): Facts = when (first) {
    is FlowTree -> {
        next as FlowTree
        if (first.root === next.root) first
        else first.withRoot(FlowAlgebra.mergeAdd(first.root, next.root, cancellation))
    }
    is TaintTree -> {
        next as TaintTree
        if (first.root === next.root) first else {
            val root = taintAlg.mergeAdd(first.root, next.root, cancellation)
            // withRoot would restrict the old mask and lose protection on new members.
            val mask = if (first.nonSubsumable == null) null else root
            TaintTree(first.base, first.layer, root, first.exclusion, first.anyTail, mask, first.anyKind)
        }
    }
    is Reach -> error("Control cannot be grouped")
}

/**
 * Compact the completed results of one input, producer and continuation. The caller
 * keeps native and pending demotion in separate lists. The last written item is
 * pending when its header is non-null. No callbacks run during this scan.
 */
internal fun BlockRunState.compactConclusions(out: ArrayList<PlanFact>, first: Int = 0) {
    // With inherited B2 entries a larger packet can change the visits made by C2.
    if (out.size - first < 2 || config.demand?.hasStaticCompletion == true) return
    var write = first
    var header: GroupKey? = null
    for (read in first until out.size) {
        ap.cancellation.checkpoint()
        val current = out[read]
        val key = current.header()
        if (key != null && key == header) {
            val pending = out[write - 1]
            if (pending.premise === current.premise && pending.identityCandidate == current.identityCandidate) {
                val merged = ap.unionConclusions(pending.facts, current.facts)
                if (merged !== pending.facts) out[write - 1] = pending.copy(facts = merged)
                continue
            }
        }
        header = key
        if (write != read) out[write] = current
        write++
    }
    if (write < out.size) out.subList(write, out.size).clear()
}
