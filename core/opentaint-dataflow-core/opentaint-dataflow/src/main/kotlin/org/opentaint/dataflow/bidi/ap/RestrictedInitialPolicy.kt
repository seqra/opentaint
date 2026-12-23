package org.opentaint.dataflow.bidi.ap

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.access.util.AccessorInterner.Companion.isFieldAccessor

/** One run's pure C2 policy. Image tests inspect templates; they never intern hypothetical facts. */
class RestrictedInitialPolicy(
    val run: Int = 2,
    val fieldLimit: Int = Int.MAX_VALUE,
    val direction: Direction = if (run % 2 == 0) Direction.BACKWARD else Direction.FORWARD,
    private val catalog: MarkTable? = null,
) {
    init { require(run >= 2 && fieldLimit >= 1) }

    fun emit(demand: Pattern, actual: Pattern): Pattern? {
        if (!validDemand(demand)) return null
        val d = normalizeDemandFieldExclusion(demand)
        if (d.fact.base != actual.fact.base || !markSub(d.fact.mark, actual.fact.mark, catalog)) return null
        if (d.fact.base == AccessPathBase.Zero && !canonicalZero(actual)) return null
        if (!fitsBudget(d) || !fitsBudget(actual)) return null
        // Only a concrete MAY witness can supply a provisional exact data point.
        if (d.fact.tail == Tail.EXACT && actual.fact.tail == Tail.ANY && d.fact.mark is MarkSlot.Star) return null
        val p = d.fact.path
        val q = actual.fact.path
        val mark = boundMark(d.fact.mark, actual.fact.mark)
        fun result(path: List<Int>, tail: Tail, e: ExclusionSet = ExclusionSet.Empty): Pattern? {
            val value = Pattern(PathFact(d.fact.base, path, tail, mark), e)
            return value.takeIf(::legalInitial)
        }
        val entryTail = if (ownsRegion(d)) Tail.ANY else d.fact.tail
        if (q == p) return when (entryTail) {
            Tail.ANY -> when (actual.fact.tail) {
                Tail.STAR, Tail.ANY -> result(p, Tail.STAR, d.exclusion)
                Tail.EXACT -> result(p, Tail.EXACT)
                Tail.ANY_TAINT -> must(d, d.exclusion.union(actual.exclusion), mark)
            }
            Tail.STAR, Tail.EXACT -> result(p, Tail.EXACT)
            Tail.ANY_TAINT -> null // A demand entry never has a MUST tail.
        }
        if (q.startsWith(p)) {
            if (!d.tailAdmits(q.drop(p.size))) return null
            return when (entryTail) {
                Tail.STAR -> if (run == 2) result(p, Tail.STAR, d.exclusion) else null
                Tail.ANY -> {
                    val end = firstFieldEnd(d.fact.base, p, q) ?: return null
                    val tail = if (mark is MarkSlot.Concrete && actual.fact.tail == Tail.EXACT && end == q.size)
                        Tail.EXACT else Tail.STAR
                    result(q.take(end), tail)
                }
                else -> null
            }
        }
        if (p.startsWith(q) && actual.fact.tail in setOf(Tail.ANY, Tail.ANY_TAINT) &&
            actual.tailAdmits(p.drop(q.size))) return when (entryTail) {
            Tail.ANY -> if (actual.fact.tail == Tail.ANY) result(p, Tail.STAR, d.exclusion) else must(d, d.exclusion, mark)
            Tail.STAR, Tail.EXACT -> result(p, Tail.EXACT)
            Tail.ANY_TAINT -> null
        }
        return null
    }

    /** RT1 (spec any-kinds §4.7): after run 2 a concrete STAR entry gives the starts of an `[any]` entry, inside its
     * exclusion. A FLOW pair of the same entry does not always carry the region: an exact cleaner, or the reset of a rule
     * that assigns the mark, removes the mark from the FLOW row. */
    private fun ownsRegion(d: Pattern): Boolean =
        run > 2 && d.fact.tail == Tail.STAR && d.fact.mark is MarkSlot.Concrete

    /** The must start at the entry [d]. A backward run has no must start; a STAR entry gives the STAR start there. */
    private fun must(d: Pattern, e: ExclusionSet, mark: MarkSlot): Pattern? {
        val star = direction == Direction.BACKWARD && d.fact.tail == Tail.STAR
        return Pattern(d.fact.copy(tail = if (star) Tail.STAR else Tail.ANY_TAINT, mark = mark), if (star) d.exclusion else e)
            .takeIf(::legalInitial)
    }

    /** The scalar primary is kept for reference checks. Production uses the complete family. */
    fun emitAdmission(demand: Pattern, actual: Pattern, actualLayer: Layer): InitialEmission? {
        val emitted = emit(demand, actual) ?: return null
        return InitialEmission(emitted, admissionLayer(emitted, actual, actualLayer))
    }

    /** PJ (spec/summary-application.md §2.1, Lean `PjPrOps.pjApplies`): the guards of [emit] before the position test,
     * and a STAR added fact strictly above the entry whose exclusion admits the first field below it, at an entry that is
     * not must. [legalInitial] applies to the PJ start in [emit]. */
    fun pjApplies(demand: Pattern, actual: Pattern): Boolean {
        if (!validDemand(demand)) return false
        val d = normalizeDemandFieldExclusion(demand)
        if (d.fact.base != actual.fact.base || !markSub(d.fact.mark, actual.fact.mark, catalog)) return false
        if (d.fact.base == AccessPathBase.Zero && !canonicalZero(actual)) return false
        if (!fitsBudget(d) || !fitsBudget(actual)) return false
        val p = d.fact.path
        val q = actual.fact.path
        return actual.fact.tail == Tail.STAR && q.size < p.size && p.startsWith(q) &&
            actual.tailAdmits(p.drop(q.size)) && d.fact.tail != Tail.ANY_TAINT
    }

    /** The projection `x.p.*(addedMark)/∅` (spec/summary-application.md §2.1, Lean `PjPrOps.projectPat`): the part of
     * the added fact inside the entry. */
    fun project(demand: Pattern, actual: Pattern): Pattern =
        Pattern(PathFact(actual.fact.base, normalizeDemandFieldExclusion(demand).fact.path, Tail.STAR,
            actual.fact.mark), ExclusionSet.Empty)

    /** The C2 starts of one entry and one added fact (spec/summary-application.md §2.1, Lean `PjPrOps.emitPj`): where
     * [pjApplies] holds, the starts of the projection; otherwise [emitBase]. */
    fun emitAdmissions(demand: Pattern, actual: Pattern, actualLayer: Layer,
                       info: EntryInfo = EntryInfo.RW): List<InitialEmission> =
        emitBase(demand, if (pjApplies(demand, actual)) project(demand, actual) else actual, actualLayer, info)

    /** The C2 starts of one entry and one added fact without PJ (Lean `PjPrOps.emitBase`). The first case that applies:
     * EE1 (below a STAR entry the added fact passes the entry exclusion of the pairs, [EntryInfo.excl]); the primary
     * and, at a FLOW entry, the companion (CP1). No FLOW form (NF1). Every admitted start is an identity. Companions
     * require a successful primary. */
    internal fun emitBase(demand: Pattern, actual: Pattern, actualLayer: Layer,
                          info: EntryInfo = EntryInfo.RW): List<InitialEmission> {
        val p = demand.fact.path
        val q = actual.fact.path
        val below = p.size < q.size && q.startsWith(p)
        if (demand.fact.tail == Tail.STAR && below && !info.excl.admits(q[p.size])) return emptyList()   // EE1
        val companion = InitialEmission(Pattern(PathFact(demand.fact.base, demand.fact.path, Tail.EXACT,
            MarkSlot.STAR), ExclusionSet.Empty), Layer.NORMAL)
        if (demand.fact.tail == Tail.ANY && info.kind == AnyKind.RO) {
            // ES1, ES2 (spec any-kinds §4.1, §4.2): an `[ro-any]` entry is the region of its exit. At or above the
            // entry the start is the `$` start; below it only the companion of a FLOW entry (ES1f), with the
            // CURRENT primary as its condition; a concrete entry gives no start below (ES2f).
            val point = if (demand.fact.mark is MarkSlot.Star) Tail.STAR else Tail.EXACT
            if (!below) return listOfNotNull(emitAdmission(
                Pattern(demand.fact.copy(tail = point), ExclusionSet.Empty), actual, actualLayer))
            if (demand.fact.mark !is MarkSlot.Star) return emptyList()
            return if (emitAdmission(demand, actual, actualLayer) != null) listOf(companion) else emptyList()
        }
        // ES3 (§4.3): below a `[wo-any]` entry the primary only, no companion.
        if (demand.fact.tail == Tail.ANY && info.kind == AnyKind.WO && below)
            return listOfNotNull(emitAdmission(demand, actual, actualLayer))
        val primary = emitAdmission(demand, actual, actualLayer) ?: return emptyList()
        val result = linkedSetOf(primary)
        if (demand.fact.tail == Tail.ANY && demand.fact.mark is MarkSlot.Star && below) result += companion   // CP1
        check(result.none { it.pattern.fact.tail == Tail.ANY })
        return result.toList()
    }

    /** Complete structural output image, including the non-idempotent run-2 requested STAR. */
    fun canEmitInitial(demand: Pattern, initial: Pattern): Boolean {
        if (!validDemand(demand)) return false
        val d = normalizeDemandFieldExclusion(demand)
        if (!legalInitial(initial) || !fitsBudget(d) || d.fact.base != initial.fact.base ||
            !renderedMark(d.fact.mark, initial.fact.mark)) return false
        val p = d.fact.path
        val q = initial.fact.path
        val region = d.fact.tail == Tail.ANY || ownsRegion(d)
        if (q == p) return when (initial.fact.tail) {
            Tail.EXACT -> initial.exclusion == ExclusionSet.Empty && d.fact.tail != Tail.ANY_TAINT
            Tail.ANY -> false
            Tail.ANY_TAINT -> region && d.exclusion.isSubsetOf(initial.exclusion)
            Tail.STAR -> region && initial.exclusion == d.exclusion ||
                run == 2 && d.fact.tail == Tail.STAR && initial.exclusion == d.exclusion &&
                p.count { it.isCounted() } < fieldLimit &&
                !(initial.fact.base == STATIC && p.size == 1)
        }
        if (!region || !q.startsWith(p) || !d.tailAdmits(q.drop(p.size))) return false
        val end = firstFieldEnd(d.fact.base, p, q) ?: return false
        return end == q.size && initial.exclusion == ExclusionSet.Empty &&
            (initial.fact.tail == Tail.STAR || initial.fact.tail == Tail.EXACT && initial.fact.mark is MarkSlot.Concrete)
    }

    /** Public C5 keys use the complete normalized C2 image, without interning query witnesses (Lean
     * `PjPrOps.canStoreInitialPj`): no FLOW-form clause (NF1), a FLOW start is admitted only under a FLOW entry. No
     * image above the entry: every PJ start lies inside its entry (spec/summary-application.md §2.3). */
    fun canStoreInitial(entry: Pattern, stored: Pattern): Boolean {
        fun fits(raw: Pattern): Boolean = canEmitInitial(entry, raw) && insideDemand(raw, entry, catalog)
        fun primaryImage(candidate: Pattern): Boolean {
            if (fits(candidate)) return true
            return candidate.fact.mark is MarkSlot.Star && candidate.fact.tail == Tail.STAR &&
                candidate.exclusion == ExclusionSet.Empty &&
                fits(candidate.copy(fact = candidate.fact.copy(tail = Tail.EXACT)))
        }
        return validDemand(entry) && primaryImage(stored)
    }

    private fun boundMark(required: MarkSlot, actual: MarkSlot): MarkSlot =
        if (required is MarkSlot.Concrete && catalog?.isGroup(required.mark) == true &&
            actual is MarkSlot.Concrete) actual else required

    private fun renderedMark(required: MarkSlot, rendered: MarkSlot): Boolean =
        if (required is MarkSlot.Star) rendered == required
        else rendered is MarkSlot.Concrete && markSub(required, rendered, catalog)

    private fun fitsBudget(p: Pattern): Boolean = p.fact.path.count { it.isCounted() } <= fieldLimit

    private fun validDemand(p: Pattern): Boolean =
        !(p.fact.tail == Tail.EXACT && p.fact.mark is MarkSlot.Concrete && p.exclusion != ExclusionSet.Empty) &&
            (p.fact.base != AccessPathBase.Zero || canonicalZero(p))

    private fun canonicalZero(p: Pattern): Boolean = p.fact.path.isEmpty() && p.fact.tail == Tail.EXACT &&
        p.exclusion == ExclusionSet.Empty && p.fact.mark == MarkSlot.Concrete(TaintMark.ZERO)

    private fun legalInitial(p: Pattern): Boolean {
        if (!fitsBudget(p) || p.fact.tail == Tail.ANY || p.fact.tail == Tail.ANY_TAINT && direction == Direction.BACKWARD) return false
        if (p.fact.mark is MarkSlot.Concrete && catalog?.isGroup(p.fact.mark.mark) == true) return false
        if (p.fact.tail != Tail.STAR && p.fact.tail != Tail.ANY_TAINT && p.exclusion != ExclusionSet.Empty) return false
        if (p.fact.mark is MarkSlot.Star && !p.fact.mark.excluded.isEmpty) return false
        if (p.fact.base == AccessPathBase.Zero) return p.fact.path.isEmpty() && p.fact.tail == Tail.EXACT &&
            p.exclusion == ExclusionSet.Empty && p.fact.mark == MarkSlot.Concrete(TaintMark.ZERO)
        if (p.fact.base != STATIC || p.fact.mark is MarkSlot.Star) return true
        val path = p.fact.path
        return path.size == 1 && path[0].isClass() && p.fact.tail == Tail.EXACT ||
            path.size >= 2 && path[0].isClass() && path[1].isFieldAccessor()
    }

    /** A JVM static anchor is indivisible. A raw array element cannot become a class abstraction. */
    private fun firstFieldEnd(base: AccessPathBase, prefix: List<Int>, path: List<Int>): Int? {
        val index = (prefix.size until path.size).firstOrNull { path[it].isCounted() } ?: return null
        val end = index + 1
        if (base == STATIC && (end < 2 || !path[0].isClass() || !path[1].isFieldAccessor())) return null
        return end
    }
}
