package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.store.InitialLinkSink

/** Complete fixed-run admission, evaluated once in the caller on the original offer. */
internal fun emitRestrictedInitials(
    config: RunConfig,
    ops: ApOps,
    callee: MethodKey,
    actual: Facts,
    statistics: N2Statistics? = null,
    links: InitialLinkSink? = null,
): List<AdmittedInitial> {
    check(config.restricted)
    val ap = ops.manager
    val result = LinkedHashSet<AdmittedInitial>()
    ops.limit(actual, config.fieldLimit, object : ApOut {
        override fun markRequest(mark: TaintMark): Nothing = error("A field cut cannot request a mark")
        override fun result(bounded: Facts) {
            for (leaf in ops.leaves(bounded)) {
                ap.cancellation.checkpoint()
                if (config.index == 2) validateRun2StaticFullInput(ap, leaf, config.fieldLimit)
            }
            result.addAll(checkNotNull(config.demand).initials(callee, bounded, config.admissionPolicy, links))
        }
    })
    statistics?.demandLookupCompleted(result.isNotEmpty())
    return result.toList()
}
