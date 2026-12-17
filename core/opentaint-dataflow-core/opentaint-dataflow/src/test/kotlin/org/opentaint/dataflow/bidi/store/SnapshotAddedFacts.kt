package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.bidi.ap.ApManager
import org.opentaint.dataflow.bidi.ap.Facts
import org.opentaint.dataflow.bidi.ap.Layer

/** The scalar accumulator of the test oracles. It keeps the snapshot of each handle from the live add results. */
internal class SnapshotAddedFacts(private val m: ApManager) {
    private var values = AddedFactAccumulator(m)
    private val snapshots = ArrayList<AddedFactAccumulator.Snapshot>()
    val size: Int get() = snapshots.size

    fun add(ref: CallerRef, linkLayer: Layer, added: Facts): AddedFactAccumulator.Update? =
        values.add(ref, linkLayer, added)?.also { update ->
            if (update.newGroup) {
                check(update.handle == snapshots.size) { "A new group gets the next handle" }
                snapshots += update.snapshot
            } else snapshots[update.handle] = update.snapshot
        }

    fun snapshot(handle: Int): AddedFactAccumulator.Snapshot {
        m.cancellation.checkpoint()
        return snapshots[handle]
    }

    fun clear() {
        values = AddedFactAccumulator(m)
        snapshots.clear()
    }
}
