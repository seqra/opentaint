package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.bidi.ap.InitialAp
import org.opentaint.dataflow.bidi.ap.Pattern

/** C5 can reject a packed label before graph-owner tests and endpoint allocation. */
internal fun interface StaticCandidateFilter {
    fun keep(from: Pattern, to: Pattern, marks: GuidanceMarks): Boolean
}

/** Internal capability; packed storage and its geometry stay private to the snapshot. */
internal interface C5StaticDemandView : StaticDemandView {
    fun selectedTargets(actual: Pattern, prefixesOnly: Boolean, query: StaticRowQuery,
                        keep: StaticCandidateFilter): Sequence<StaticGuidanceEdge>
    fun selectedIncoming(input: Pattern, query: StaticRowQuery,
                         keep: StaticCandidateFilter): Sequence<StaticGuidanceEdge>
    fun selectedHasComposedEndpoints(initial: InitialAp, outputs: List<Pattern>, query: StaticRowQuery,
                                     keep: StaticCandidateFilter): Boolean
}
