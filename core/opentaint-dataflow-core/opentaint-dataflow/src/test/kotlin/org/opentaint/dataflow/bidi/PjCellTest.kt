package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import kotlin.test.*

/**
 * The unit check of spec/pj-pr.md §9 (proto/ea1-pj): on every EA1 cell of any-kinds round 43 the PJ start equals the
 * carrier start of the design note (PJ-S3; except the FLOW `$` entry, which does not occur, INV-F$) (the CURRENT start of the `[any]` widening `x.q.[any]/∅` of the added fact at the
 * entry, in the layer of the added fact). The expected PJ starts are the §2.2 table (Lean `pja_flow`, `pjb_taint`,
 * `pj_static`); the PJ-O cells (no EA1 cell) are [RestrictedInitialPolicy.emitBase] unchanged.
 */
class PjCellTest {
    private val fx = StoreFixtures()
    private val ap = fx.manager
    private val x = AccessPathBase.Argument(0)
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val t = MarkSlot.Concrete(fx.mark("T"))
    private val star = MarkSlot.STAR
    private val none = ExclusionSet.Empty
    private val N = Layer.NORMAL
    private val D = Layer.DEMAND
    private val kinds = listOf(AnyKind.RO, AnyKind.WO, AnyKind.RW)

    private fun ex(vararg ids: Int) = ExclusionSet.of(ids)
    private fun pat(path: List<Int>, tail: Tail, mark: MarkSlot = star, e: ExclusionSet = none,
                    base: AccessPathBase = x) = Pattern(PathFact(base, path, tail, mark), e)
    private fun policy(run: Int, limit: Int = 3) = RestrictedInitialPolicy(run, limit,
        if (run % 2 == 0) Direction.BACKWARD else Direction.FORWARD, ap.marks)

    /** The carrier of the design note (proto a4bddf19f): the starts of the widening `x.q.[any]/∅` at the entry,
     * re-layered with the added fact. */
    private fun carrier(p: RestrictedInitialPolicy, entry: Pattern, added: Pattern, layer: Layer, info: EntryInfo) =
        p.emitBase(entry, Pattern(added.fact.copy(tail = Tail.ANY), none), layer, info)
            .map { InitialEmission(it.pattern, admissionLayer(it.pattern, added, layer)) }.toSet()

    private class Cell(val entry: Pattern, val kind: AnyKind, val expected: (Layer) -> Set<InitialEmission>)

    /** The §2.2 table for the entry path `p` and the entry mark [mark]. */
    private fun cells(p: List<Int>, mark: MarkSlot, run: Int): List<Cell> {
        val flow = mark is MarkSlot.Star
        fun s(tail: Tail, layer: Layer) = setOf(InitialEmission(pat(p, tail, mark), layer))
        return buildList {
            // [ro-any]: `x.p.$`, FLOW N (ES1b), TAINT in the layer of the added fact (ES2b).
            add(Cell(pat(p, Tail.ANY, mark), AnyKind.RO) { l -> s(Tail.EXACT, if (flow) N else l) })
            // [wo-any], [rw-any]: `x.p.*/∅`, FLOW N, TAINT D (NF1 at equal paths).
            for (k in listOf(AnyKind.WO, AnyKind.RW)) add(Cell(pat(p, Tail.ANY, mark), k) { _ -> s(Tail.STAR, if (flow) N else D) })
            // `x.p.*/demandExcl` and `x.p.$`: `x.p.$`, FLOW N, TAINT in the layer of the added fact. RT1: after run 2 a
            // TAINT STAR entry gives `x.p.*/demandExcl` D.
            add(Cell(pat(p, Tail.STAR, mark, ex(h)), AnyKind.RW) { l ->
                if (!flow && run > 2) setOf(InitialEmission(pat(p, Tail.STAR, mark, ex(h)), D))
                else s(Tail.EXACT, if (flow) N else l)
            })
            add(Cell(pat(p, Tail.EXACT, mark), AnyKind.RW) { l -> s(Tail.EXACT, if (flow) N else l) })
        }
    }

    private fun check(run: Int, p: List<Int>, entryMark: MarkSlot, added: Pattern, layer: Layer) {
        val policy = policy(run)
        for (cell in cells(p, entryMark, run)) {
            val info = EntryInfo.of(cell.kind, none)
            val what = "run $run: entry ${cell.entry} (${cell.kind}), added $added $layer"
            assertTrue(policy.pjApplies(cell.entry, added), "EA1 cell: $what")
            val pj = policy.emitAdmissions(cell.entry, added, layer, info).toSet()
            assertEquals(cell.expected(layer), pj, "PJ start (§2.2): $what")
            // PJ-S3: the PJ start is the carrier start, except at a FLOW `$` entry, where the MAY form gets no start
            // (`emit`: a MAY region is no evidence for an exact location) and PJ gives `x.p.$` N. Such an entry does
            // not occur in a run (INV-F$).
            if (cell.entry.fact.tail == Tail.EXACT && cell.entry.fact.mark is MarkSlot.Star)
                assertEquals(emptySet(), carrier(policy, cell.entry, added, layer, info), "INV-F$ carrier: $what")
            else assertEquals(carrier(policy, cell.entry, added, layer, info), pj, "PJ = carrier: $what")
        }
    }

    @Test fun `PJa - a FLOW STAR added fact above a FLOW entry gets the at-entry cell, the carrier start`() {
        for (run in listOf(2, 3)) for (layer in listOf(N, D)) {
            check(run, listOf(f), star, pat(emptyList(), Tail.STAR, star, ex(g)), layer)
            check(run, listOf(f, g), star, pat(listOf(f), Tail.STAR, star), layer)
            check(run, listOf(f, g), star, pat(emptyList(), Tail.STAR, star, ex(h)), layer)
        }
    }

    @Test fun `PJb - a TAINT STAR added fact above a TAINT entry gets the at-entry cell, the carrier start`() {
        for (run in listOf(2, 3)) for (layer in listOf(N, D)) {
            check(run, listOf(f), t, pat(emptyList(), Tail.STAR, t, ex(g)), layer)
            check(run, listOf(f, g), t, pat(listOf(f), Tail.STAR, t), layer)
        }
    }

    @Test fun `PJc - a TAINT STAR added fact above a FLOW entry gets the FLOW at-entry cell, the carrier start`() {
        for (run in listOf(2, 3)) for (layer in listOf(N, D))
            check(run, listOf(f), star, pat(emptyList(), Tail.STAR, t), layer)
    }

    @Test fun `PJ-S - a TAINT static added fact above a TAINT static field entry gets the STAR start at the field`() {
        val c = ap.accessors.index(org.opentaint.dataflow.ap.ifds.ClassStaticAccessor("C"))
        val static = STATIC
        val entry = pat(listOf(c, f), Tail.ANY, t, base = static)
        val added = pat(listOf(c), Tail.STAR, t, base = static)
        for (run in listOf(2, 3)) {
            val policy = policy(run)
            assertTrue(policy.pjApplies(entry, added))
            val pj = policy.emitAdmissions(entry, added, D, EntryInfo.RW).toSet()
            assertEquals(setOf(InitialEmission(pat(listOf(c, f), Tail.STAR, t, base = static), D)), pj, "PJ-S run $run")
            assertEquals(carrier(policy, entry, added, D, EntryInfo.RW), pj, "PJ-S = carrier run $run")
        }
    }

    @Test fun `PJd PJe PJf - no PJ start and no start`() {
        val p = listOf(f)
        for (run in listOf(2, 3)) {
            val policy = policy(run)
            for ((entryMark, added) in listOf(
                star to pat(emptyList(), Tail.EXACT),            // PJd: a `$` added fact
                star to pat(emptyList(), Tail.STAR, star, ex(f)), // PJe: the exclusion has first(p)
                t to pat(emptyList(), Tail.STAR, star),           // PJf: markSub fails
            )) for (cell in cells(p, entryMark, run)) {
                assertFalse(policy.pjApplies(cell.entry, added), "run $run: ${cell.entry} $added")
                assertEquals(emptyList(), policy.emitAdmissions(cell.entry, added, N, EntryInfo.of(cell.kind, none)),
                    "run $run: ${cell.entry} (${cell.kind}) $added")
            }
            // `[any-taint]` entry: the condition fails.
            assertFalse(policy.pjApplies(pat(p, Tail.ANY_TAINT), pat(emptyList(), Tail.STAR)))
        }
    }

    @Test fun `PJ-O - every other cell is the C2 of r43 without EA1`() {
        val p = listOf(f)
        val addeds = listOf(pat(p, Tail.STAR), pat(p, Tail.EXACT), pat(p, Tail.ANY), pat(listOf(f, g), Tail.STAR),
            pat(listOf(f, g), Tail.EXACT, t), pat(emptyList(), Tail.ANY), pat(emptyList(), Tail.ANY_TAINT, star, ex(g)),
            pat(p, Tail.STAR, t), pat(emptyList(), Tail.ANY, t))
        for (run in listOf(2, 3)) for (mark in listOf(star, t)) for (cell in cells(p, mark, run)) for (added in addeds)
            for (layer in listOf(N, D)) {
                val policy = policy(run)
                val info = EntryInfo.of(cell.kind, none)
                assertFalse(policy.pjApplies(cell.entry, added))
                assertEquals(policy.emitBase(cell.entry, added, layer, info), policy.emitAdmissions(cell.entry, added,
                    layer, info), "run $run: ${cell.entry} (${cell.kind}) $added $layer")
            }
    }
}
