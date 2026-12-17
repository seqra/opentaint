package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.bidi.ap.TaintMark

/** Immutable membership. Emptiness never enumerates marks or computes cardinality. */
interface ImmutableRequestMarks : RequestMarkSelection {
    val isEmpty: Boolean
}

/** Cursor work is bounded even when a step only consumes duplicate source IDs. */
internal fun ImmutableRequestMarks.forEachMark(visit: (TaintMark) -> Unit) {
    val values = cursor()
    while (!values.isComplete) values.step(256, visit)
}
