package org.opentaint.dataflow.bidi.ap

/** The payload of a demand pair outside its pattern key (spec any-kinds §7.3, PD1, PD5).
 *
 * [excl] is the entry exclusion as the producer leaf made it, before `guidancePattern` drops it for a FLOW STAR entry
 * (HN7). C2 reads it below a STAR entry (EE1, §4.5). Equal pairs and the pairs of one entry pattern meet it: [join] is
 * the intersection. An entry without a pair (the static carry, the run-2 static completion) and every control pair have
 * [RW] (EE-S3, PD2). The value is fixed during a run: the demand store is frozen at the barrier (K.4). */
data class EntryInfo(val excl: ExclusionSet) {
    fun join(other: EntryInfo): EntryInfo =
        if (this == other) this else of(excl.intersect(other.excl))

    companion object {
        val RW = EntryInfo(ExclusionSet.Empty)

        fun of(excl: ExclusionSet): EntryInfo = if (excl == ExclusionSet.Empty) RW else EntryInfo(excl)

        /** The payload of a pair whose entry is made from [leaf]: only a STAR entry keeps an exclusion (EE1). */
        fun ofLeaf(leaf: Pattern): EntryInfo =
            if (leaf.fact.tail == Tail.STAR) of(leaf.exclusion) else RW
    }
}
