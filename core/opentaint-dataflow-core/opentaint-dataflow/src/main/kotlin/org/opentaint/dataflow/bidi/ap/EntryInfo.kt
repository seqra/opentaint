package org.opentaint.dataflow.bidi.ap

/** The payload of a hand-off pair and of a C2 entry (spec any-kinds §7.3, PD1, PD5; implementation proposal §IV.1):
 * the pair kind and the produced exclusion of a mark-`*` STAR entry (`entryExcl`, EE1, HN7). It is not part of the
 * pattern key: pairs of one key, and the pairs of one entry pattern, join it (the kind joins, the exclusions meet).
 * A pair without a kind (a STAR or `$` entry, a control pair) has the kind RW. */
data class EntryInfo(val kind: AnyKind, val excl: ExclusionSet) {
    fun join(other: EntryInfo): EntryInfo =
        if (this == other) this else of(kind.join(other.kind), excl.intersect(other.excl))

    companion object {
        val RW = EntryInfo(AnyKind.RW, ExclusionSet.Empty)

        fun of(kind: AnyKind, excl: ExclusionSet): EntryInfo =
            if (kind == AnyKind.RW && excl == ExclusionSet.Empty) RW else EntryInfo(kind, excl)

        /** The payload of the pair (leaf, member) of a row with [members] (Lean `pairKind`, `guidanceEntryNew`). */
        fun ofPair(members: Int, leaf: Pattern, leafKind: AnyKind, member: Pattern): EntryInfo {
            val excl = if (leaf.fact.tail == Tail.STAR && leaf.fact.mark is MarkSlot.Star) leaf.exclusion
                else ExclusionSet.Empty
            return of(pairKind(members, leaf, leafKind, member), excl)
        }

        /** `pairKind` (§7.3, DC1-DC14): none (RW here) for a STAR or `$` leaf; RW for a ZERO member, a must leaf and a
         * FLOW leaf with a mark exclusion; else the leaf kind, `ro → rw` for two or more members (DC7), `wo → rw` where
         * the exit is widened (HN2, HN5; DC5). */
        private fun pairKind(members: Int, leaf: Pattern, leafKind: AnyKind, member: Pattern): AnyKind {
            if (leaf.fact.tail != Tail.ANY) return AnyKind.RW
            if (member.fact.base == org.opentaint.dataflow.ap.ifds.AccessPathBase.Zero) return AnyKind.RW
            val mark = leaf.fact.mark
            if (mark is MarkSlot.Star && mark != MarkSlot.STAR) return AnyKind.RW
            val k1 = if (members >= 2 && leafKind == AnyKind.RO) AnyKind.RW else leafKind
            val widened = member.exclusion != ExclusionSet.Empty && (member.fact.tail == Tail.ANY_TAINT ||
                (member.fact.tail == Tail.STAR && member.fact.mark is MarkSlot.Star))
            return if (widened && k1 == AnyKind.WO) AnyKind.RW else k1
        }
    }
}
