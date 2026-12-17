package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.Facts
import org.opentaint.dataflow.bidi.ap.PremiseKey
import org.opentaint.dataflow.bidi.interp.MicroEdge

/** GEN on the engine algebra of [this] run state: each edge from the base of [c], outside a statement. */
internal fun BlockRunState.gen(edges: List<MicroEdge>, premise: PremiseKey, c: Facts,
                               sink: (PremiseKey, Facts) -> Unit) {
    val algebra = EngineAlgebra(this)
    for (me in edges) if (me.edge.from.base == algebra.base(c))
        algebra.applyEdge(me, c, premise, statementEdge = false, sink)
}
