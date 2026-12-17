package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.store.*

/** Invocation-local positional capability. It does not participate in native record identity. */
internal class SavedRecordSelection(
    val record: Record,
    private val reversePositions: List<Pair<Pattern, List<RecordOutputPosition>>>? = null,
) {
    fun forEachReversedAt(actual: Facts, ops: ApOps, emit: (RecordLeafView, Boolean) -> Unit) {
        val seen = LinkedHashSet<Pair<RecordLeafView, Boolean>>()
        fun offer(view: RecordLeafView, protected: Boolean) {
            if (seen.add(view to protected)) emit(view, protected)
        }
        val selected = reversePositions
        if (selected == null) {
            for (leaf in ops.leaves(actual)) record.forEachReversedAt(leaf, ::offer)
        } else {
            for ((leaf, positions) in selected) for (position in positions) {
                ops.manager.cancellation.checkpoint()
                position.forEachReversedAt(leaf, ::offer)
            }
        }
    }
}

/** Preserve record-first discovery, then submitted-leaf and native output-position order. */
internal fun selectSavedRecords(records: RecordStore, method: MethodKey, scope: BlockScope,
                                actual: Facts, ops: ApOps, direction: Direction): List<SavedRecordSelection> {
    val leaves = ops.leaves(actual).toList()
    val positions = leaves.map { leaf -> records.byExitPositions(method, scope, leaf) }
    val ordered = LinkedHashSet<Record>()
    val reverse = LinkedHashMap<Record, MutableList<Pair<Pattern, List<RecordOutputPosition>>>>()
    for ((index, leaf) in leaves.withIndex()) {
        ops.manager.cancellation.checkpoint()
        for (record in records.byEntry(method, scope, leaf))
            if (record.direction == direction) ordered += record
        val groups = LinkedHashMap<Record, MutableList<RecordOutputPosition>>()
        for (position in positions[index]) {
            val record = position.record
            if (record.direction == direction) continue
            ordered += record
            groups.getOrPut(record) { ArrayList() }.add(position)
        }
        for ((record, selected) in groups) reverse.getOrPut(record) { ArrayList() }
            .add(leaf to selected.sortedBy { it.ordinal })
    }
    return ordered.map { SavedRecordSelection(it, reverse[it]) }
}
