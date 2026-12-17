package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.bidi.ap.Direction
import org.opentaint.dataflow.bidi.ap.Pattern
import org.opentaint.dataflow.bidi.ap.RecordLeafView

/** AP reversal is below; reverse the control ports independently. */
fun Record.scopeIn(direction: Direction): BlockScope? = scope?.let {
    if (direction == this.direction) it else BlockScope(it.block, checkNotNull(exit))
}

/** Read-only geometry view for the reference clients. */
fun Record.reversedAt(a: Pattern): Sequence<RecordLeafView> = reversedLeavesAt(a).map { it.first }
