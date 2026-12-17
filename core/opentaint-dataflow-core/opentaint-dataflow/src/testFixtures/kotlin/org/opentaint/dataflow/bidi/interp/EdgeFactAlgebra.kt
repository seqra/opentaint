package org.opentaint.dataflow.bidi.interp

import org.opentaint.ir.api.common.cfg.CommonInst

/** A reference fact algebra that applies one edge without its place. Its source predicates have no action identity. */
interface EdgeFactAlgebra<P, F> : FactAlgebra<P, F> {
    fun applyEdge(me: MicroEdge, c: F, premise: P, statementEdge: Boolean, out: (P, F) -> Unit)
    override fun applyEdgeAt(me: MicroEdge, c: F, premise: P, at: Place, out: (P, F) -> Unit) =
        applyEdge(me, c, premise, at.statementEdge, out)
    fun sourcePredicate(source: SourceRuleOccurrence, premise: P, c: F, node: CommonInst,
                        statementEdge: Boolean, out: (P, F) -> Unit) {
        error("This fact algebra does not implement rule predicates")
    }
    fun sourcePredicateAt(source: SourceRuleOccurrence, premise: P, c: F, at: Place, out: (P, F) -> Unit) =
        sourcePredicate(source, premise, c, at.node, at.statementEdge, out)
    override fun sourcePredicateActionsAt(source: SourceRuleOccurrence, premise: P, c: F, at: Place,
                                          out: (P, F, ActionId?) -> Unit) =
        sourcePredicateAt(source, premise, c, at) { pr, result -> out(pr, result, null) }
}

/** GEN adds results. Its caller retains the input and handles end-fact triggers. */
fun <P, F> EdgeFactAlgebra<P, F>.gen(edges: List<MicroEdge>, premise: P, c: F, sink: (P, F) -> Unit) {
    for (me in edges) if (me.edge.from.base == base(c))
        applyEdge(me, c, premise, statementEdge = false, sink)
}
