package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*

/** [cut]: the premise fields that the C5 cut kind reads (NZ5c, `cutKind`); members of one class share a program. */
internal data class OutputProgramKey(val fullExit: Pattern, val fieldBudget: Int, val cut: CutPremise)

internal data class CutPremise(val tail: Tail, val abstractMark: Boolean, val exclusion: ExclusionSet) {
    companion object {
        fun of(member: Pattern) = CutPremise(member.fact.tail, member.fact.mark is MarkSlot.Star, member.exclusion)
    }
}

/** The representative is a capability obtained after one exact paired entry check. */
internal class OutputProgram(
    val ordinal: Int,
    val key: OutputProgramKey,
    val representative: AcceptedEntryOutput,
)

/** Immutable within one exact normalized whole-original/scope/policy query. */
internal class PreparedOutputPrograms private constructor(
    private val ap: ApManager,
    private val templates: List<Pattern>,
    private val programs: List<OutputProgram>,
    private val outputs: FrozenDemandTrie<Int>,
) : PreparedLocalDataPlan {
    override fun emptyForBase(base: AccessPathBase): Boolean = !outputs.hasBase(base)

    override fun intersect(original: PremiseKey, raw: Facts): List<Facts>? {
        ap.cancellation.checkpoint()
        if (raw is Reach || original.isZero || original.members.map { it.toPattern() } != templates) return null
        if (!RuntimeDataDomain.packet(original, raw)) return emptyList()
        if (!outputs.hasBase(raw.base)) return emptyList()
        val ops = ApOps(ap)
        val buckets = arrayOfNulls<ProgramBucket>(programs.size)
        var references = 0
        var overflow = false
        forEachDemandScalar(ops, raw) { protected, scalar, kind ->
            if (!overflow) outputs.visitNativeOrder(Pattern(scalar.fact, scalar.exclusion),
                DemandQueryKind.OUTPUT_C5, ap.marks) { ordinal ->
                if (!overflow) {
                    ap.cancellation.checkpoint()
                    val program = programs[ordinal]
                    // restrictNew (spec any-kinds §5): the same kind as the native C5 (`EntryRestrictionTicket.restrict`).
                    val exit = program.representative.fullExit
                    val selected = restrictConclusionOnly(scalar, exit, ap.marks)?.let { restrictedKind(it, scalar, kind, exit) }
                    if (selected != null) {
                        val bucket = buckets[ordinal] ?: ProgramBucket().also { buckets[ordinal] = it }
                        val selections = if (protected) bucket.protectedSelections else bucket.ordinarySelections
                        if (selections.add(selected)) {
                            references++
                            if (references > MAX_SELECTED_REFERENCES) overflow = true
                        }
                    }
                }
            }
            !overflow
        }
        // No partial output escapes an oversized pure query. Native C5 recomputes it.
        if (overflow) return null
        val result = ExactDemandResults(ap)
        for (program in programs) {
            ap.cancellation.checkpoint()
            val bucket = buckets[program.ordinal] ?: continue
            // NZ5c: the cut kind of the premise member, as the native C5 (`offerDataPair`); the key holds its class.
            // A representative outside the templates gets no premise: the cut kind is then rw (sound).
            val member = templates.indexOf(program.representative.initial).takeIf { it >= 0 }?.let { original.members[it] }
            for (packet in packProgramStreams(ops, bucket)) {
                ops.limit(packet, program.key.fieldBudget, object : ApOut {
                    override fun result(f: Facts) {
                        result.add(f)
                    }
                    override fun markRequest(mark: TaintMark) = error("A field cut must not emit a mark request")
                }, member, false)
            }
        }
        return result.all()
    }

    class Builder(private val ap: ApManager, private val templates: List<Pattern>,
                  private val policy: RestrictedInitialPolicy) {
        private val programs = LinkedHashMap<OutputProgramKey, OutputProgram>()

        /** Call for every native member/prefix/row occurrence, including rejected rows. */
        fun offer(ticket: EntryRestrictionTicket?) {
            if (ticket == null) return
            val output = ticket.acceptedOutput() ?: return
            val depth = output.fullExit.fact.path.count { it.isCounted() }
            val global = policy.fieldLimit
            check(global >= 1)
            val key = OutputProgramKey(output.fullExit, if (depth >= global) global else depth + 1,
                CutPremise.of(output.initial))
            programs.getOrPut(key) { OutputProgram(programs.size, key, output) }
        }

        fun build(): PreparedOutputPrograms {
            val outputs = FrozenDemandTrie.Builder<Int>(ap.cancellation)
            for (program in programs.values) outputs.add(program.key.fullExit, program.ordinal)
            return PreparedOutputPrograms(ap, templates.toList(), programs.values.toList(),
                outputs.build())
        }
    }

    companion object {
        internal const val MAX_SELECTED_REFERENCES = 2048
    }
}
