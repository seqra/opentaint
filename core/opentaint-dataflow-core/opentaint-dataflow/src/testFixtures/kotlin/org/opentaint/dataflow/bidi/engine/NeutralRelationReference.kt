package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.interp.StatementSummary

/** Each mark of the batch with its own initial and its own tree (the scalar reference of a batch). */
fun NeutralRelationBatch.decode(): Sequence<Pair<InitialAp, TaintTree>> = sequence {
    for (id in marks.ids) {
        initialShape.manager.cancellation.checkpoint()
        val mark = TaintMark(id)
        yield(initial(mark) to decode(mark))
    }
}

/** Existing scalar boundaries decode only after the form has been classified. */
fun NeutralRelationBatch.apply(ops: ApOps, summary: StatementSummary, mode: ApMode,
                               emit: (PremiseKey, Facts) -> Unit,
                               untouched: (PremiseKey, Facts) -> Unit = emit): Boolean =
    applyPacked(ops, summary, mode,
        { _, facts, mask -> emitDecoded(ops.manager, facts, emit, mask) },
        { _, facts, mask -> emitDecoded(ops.manager, facts, untouched, mask) })

private fun NeutralRelationBatch.emitDecoded(m: ApManager, packed: Facts, emit: (PremiseKey, Facts) -> Unit,
                                             selected: MarkSet) {
    check(packed is TaintTree) { "A nonstatic STAR-to-STAR transfer preserves TAINT" }
    NeutralRelationBatch.decodePacked(m, initialShape, packed, selected, emit)
}
