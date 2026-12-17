package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.store.Record

/** Read the previous-run store on every original offer, without live input history.
 *
 * K8 and RR1 (spec/summary-application.md §3.1 A1, A2): a record or a view is read with the offer, then with each MAY
 * input of the offer ([savedInputs]). [recordsFromAbove] = false: the SA3 cover replay reads records without the MAY
 * inputs (no cover beyond SA); its view reads keep them. */
internal fun replayPersistedSummaries(
    config: RunConfig,
    ops: ApOps,
    part: Subscription,
    applier: SummaryApplier,
    statistics: N2Statistics? = null,
    recordsFromAbove: Boolean = true,
) {
    check(config.restricted && !part.zeroOnly)
    val records = config.records
    val direction = config.direction
    val mode = config.mode
    val cancellation = ops.manager.cancellation
    statistics?.persistedReplayStarted()
    val seen = HashSet<Record>()
    val seenViews = HashSet<Pair<RecordLeafView, Boolean>>()
    for (leaf in ops.leaves(part.added)) {
        cancellation.checkpoint()
        for (record in records.byEntry(part.callee, leaf)) {
            cancellation.checkpoint()
            statistics?.persistedReplayCandidate()
            if (record.direction != direction || !seen.add(record)) continue
            for (input in savedInputs(ops, part, record.premise.toPattern(), recordsFromAbove)) {
                val added = ops.satisfying(input.added, record.premise, mode, record = true) ?: continue
                statistics?.persistedReplayMatched()
                applier.applyRecord(input.copy(added = added), record)
            }
        }
        for (record in records.byExit(part.callee, leaf)) {
            cancellation.checkpoint()
            statistics?.persistedReplayCandidate()
            if (record.direction == direction) continue
            record.forEachReversedAt(leaf) { view, nonSubsumable ->
                cancellation.checkpoint()
                if (!seenViews.add(view to nonSubsumable)) return@forEachReversedAt
                for (input in savedInputs(ops, part, view.premise, fromAbove = true)) {
                    val added = ops.satisfying(input.added, view.premise, mode, record = true) ?: continue
                    statistics?.persistedReplayMatched()
                    applier.applyRecordView(input.copy(added = added), view, nonSubsumable)
                }
            }
        }
    }
}

/** The inputs of one saved read (RR1): the offer, and with [fromAbove] the MAY input of each STAR leaf of the offer
 * strictly above [j], with the link layer D (as a PR input). */
internal fun savedInputs(ops: ApOps, part: Subscription, j: Pattern, fromAbove: Boolean): List<Subscription> {
    val above = if (fromAbove) ops.mayInputs(part.added, j) else emptyList()
    if (above.isEmpty()) return listOf(part)
    return buildList(above.size + 1) {
        add(part)
        for ((_, may) in above) add(Subscription(part.callee, part.ref, Layer.DEMAND, may))
    }
}
