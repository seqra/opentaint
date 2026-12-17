package org.opentaint.dataflow.bidi.ap

/** Query-local selections. Each stream keeps its own native exclusion/tail header. */
internal class ProgramBucket {
    val protectedSelections = LinkedHashSet<Conclusion>()
    val ordinarySelections = LinkedHashSet<Conclusion>()
}

/** The same protected-first traversal as transportProtection, with independent headers. [visit] gets the kind of the
 * leaf ([leafKind]) beside the scalar; the scalar has no kind, as the source of the native C5 (`restrictRaw`). */
internal fun forEachDemandScalar(ops: ApOps, raw: Facts,
                                visit: (protected: Boolean, scalar: Conclusion, kind: AnyKind) -> Boolean) {
    fun stream(value: Facts, protected: Boolean): Boolean {
        for (leaf in ops.leaves(value)) {
            ops.manager.cancellation.checkpoint()
            if (!visit(protected, Conclusion(leaf.fact, leaf.exclusion, value.layer == Layer.DEMAND),
                    value.leafKind(leaf))) return false
        }
        return true
    }
    for (packet in raw.membershipPackets(ops.manager)) {
        val protected = packet is TaintTree && packet.protectionClass()
        if (!stream(packet.withoutProtection(), protected)) return
    }
}

/** Preserve native whole-program packing, protected masks and first header order. */
internal fun packProgramStreams(ops: ApOps, bucket: ProgramBucket): List<Facts> {
    val result = ArrayList<Facts>()
    if (bucket.ordinarySelections.isNotEmpty())
        result += packRestrictedSelections(ops, bucket.ordinarySelections)
    if (bucket.protectedSelections.isNotEmpty()) {
        for (value in packRestrictedSelections(ops, bucket.protectedSelections))
            result += if (value is TaintTree) value.withProtection(value.root) else value
    }
    return result
}
