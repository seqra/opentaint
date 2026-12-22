package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.bidi.ap.*

/** Exact query union retains both protection memberships. */
internal class ExactDemandResults(private val ap: ApManager) {
    private val values = LinkedHashSet<Facts>()
    val hasResults: Boolean get() = values.isNotEmpty()
    fun add(value: Facts) {
        ap.cancellation.checkpoint()
        values.addAll(value.membershipPackets(ap))
    }
    fun all(): List<Facts> = values.toList()
}

/** A pure local capability. Unsupported views reject before any scan or interning. */
internal interface LocalAdmissionView {
    fun supportsScan(actual: Facts, policy: RestrictedInitialPolicy): Boolean
    fun visitInitialEmissions(actual: Facts, policy: RestrictedInitialPolicy,
                              visit: (InitialEmission) -> DemandVisit): DemandScan
}

/** The starts of one C2 query by added leaf (spec/summary-application.md §3.1, the PJ link): [pj] says that the PJ case
 * of [RestrictedInitialPolicy.emitAdmissions] made [start] for [leaf]. A function of the leaf and the entries of the run. */
fun interface InitialLinkSink {
    fun start(leaf: Pattern, start: Pattern, pj: Boolean)
}

/** One ordered complete-family emitter serves native materialization and pure probes. */
internal class InitialEmissionResults(private val policy: RestrictedInitialPolicy,
                                      private val actualLayer: Layer,
                                      private val links: InitialLinkSink? = null) {
    val keys = LinkedHashSet<InitialEmission>()
    // The payload is a function of the entry within one index; an entry of another source (the static carry, the
    // run-2 static completion) with the same pattern has its own payload, and its starts are offered too.
    private val offered = HashSet<Triple<Pattern, Pattern, EntryInfo>>()
    fun offer(entry: Pattern, actual: Pattern, visit: (InitialEmission) -> DemandVisit,
              info: EntryInfo = EntryInfo.RW): DemandVisit {
        if (!offered.add(Triple(entry, actual, info))) return DemandVisit.CONTINUE
        val emissions = policy.emitAdmissions(entry, actual, actualLayer, info)
        if (links != null && emissions.isNotEmpty()) {
            val pj = policy.pjApplies(entry, actual)
            for (emitted in emissions) links.start(actual, emitted.pattern, pj)
        }
        for (emitted in emissions) if (keys.add(emitted) && visit(emitted) == DemandVisit.STOP)
            return DemandVisit.STOP
        return DemandVisit.CONTINUE
    }
}

/** Compare structural keys from the scalar emitter. This check never interns hypothetical APs. */
internal class InitialDemandResults(private val ap: ApManager, private val policy: RestrictedInitialPolicy,
                                    private val actualLayer: Layer,
                                    links: InitialLinkSink? = null,
                                    private val structuralOnly: Boolean = false) {
    val initials = LinkedHashSet<AdmittedInitial>()
    private val emissions = InitialEmissionResults(policy, actualLayer, links)
    private val missing = HashSet<InitialEmission>()
    val hasEmissions: Boolean get() = emissions.keys.isNotEmpty()
    val fullyCovered: Boolean get() = missing.isEmpty()

    fun offer(entry: Pattern, actual: Pattern, info: EntryInfo = EntryInfo.RW) {
        ap.cancellation.checkpoint()
        emissions.offer(entry, actual, { emitted ->
            if (!structuralOnly) initials += AdmittedInitial(ap.initial(emitted.pattern), emitted.layer)
            missing.remove(emitted)
            DemandVisit.CONTINUE
        }, info)
    }
    fun has(entry: Pattern, actual: Pattern): Boolean {
        ap.cancellation.checkpoint()
        return policy.emitAdmissions(entry, actual, actualLayer).all { it in emissions.keys }
    }
    fun requireFamily(target: Pattern, flow: Boolean, actual: Pattern, info: EntryInfo = EntryInfo.RW) {
        fun require(entry: Pattern) {
            for (potential in policy.emitAdmissions(entry, actual, actualLayer, info))
                if (potential !in emissions.keys) missing += potential
        }
        require(target)
        if (flow && actual.fact.mark is MarkSlot.Concrete && actual.fact.mark.mark != TaintMark.ZERO)
            require(target.copy(fact = target.fact.copy(mark = actual.fact.mark)))
    }
}
