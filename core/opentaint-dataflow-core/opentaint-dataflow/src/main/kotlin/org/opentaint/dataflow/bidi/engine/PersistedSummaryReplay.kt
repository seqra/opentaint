package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.store.Record

/** Read the previous-run store on every original offer, without live input history.
 *
 * [recordRole]: the read role of the same-direction records (K8, spec/summary-application.md §3.1 A1): the role
 * [SAME_DIRECTION_RECORD_ROLE] at a call; the SA3 cover replay passes SAVED_DIRECT (no cover beyond SA). */
internal fun replayPersistedSummaries(
    config: RunConfig,
    ops: ApOps,
    part: Subscription,
    applier: SummaryApplier,
    statistics: N2Statistics? = null,
    recordRole: SummaryReadRole = SAME_DIRECTION_RECORD_ROLE,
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
            val added = ops.satisfying(part.added, record.premise, mode, record = true, role = recordRole) ?: continue
            statistics?.persistedReplayMatched()
            applier.applyRecord(part.copy(added = added), record)
        }
        for (record in records.byExit(part.callee, leaf)) {
            cancellation.checkpoint()
            statistics?.persistedReplayCandidate()
            if (record.direction == direction) continue
            record.forEachReversedAt(leaf) { view, nonSubsumable ->
                cancellation.checkpoint()
                if (!seenViews.add(view to nonSubsumable)) return@forEachReversedAt
                val added = ops.satisfying(part.added, view.premise, mode, record = true, role = SummaryReadRole.SAVED_OPPOSITE)
                    ?: return@forEachReversedAt
                statistics?.persistedReplayMatched()
                applier.applyRecordView(part.copy(added = added), view, nonSubsumable)
            }
        }
    }
}

/** K8 (spec/summary-application.md §3.1 A1): the read role of a same-direction record at the three record read sites
 * (the call replay, the loop replay `MethodBlockRuntime.replaySaved`, the loop observation
 * `LocalRelationApplication.applyRecord`). SAVED_OPPOSITE differs from SAVED_DIRECT only for a STAR leaf strictly above
 * the premise, so this constant role is the rule of §3.1 A1 (Lean `SappImpl.readRecordL7_eq`). The pending-demotion lane
 * of a must-premise record reads CURRENT; the SA3 and SA4 cover replays read SAVED_DIRECT. */
internal val SAME_DIRECTION_RECORD_ROLE: SummaryReadRole = SummaryReadRole.SAVED_OPPOSITE
