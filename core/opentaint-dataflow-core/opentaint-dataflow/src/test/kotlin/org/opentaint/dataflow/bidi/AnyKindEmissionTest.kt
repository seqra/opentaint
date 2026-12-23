package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.*
import kotlin.test.*

/**
 * T-C2 of the `[any]` kinds implementation proposal (spec/any-kinds-implementation.md, Tests).
 *
 * The expected starts are the cells of the four C2 matrices of spec/any-kinds.md §4 and the rules ES1-ES3, EA1, EE1,
 * CP1 and NF1 (Lean `AnyKindsOps.Policy.emitNew`). The pair payload follows §7.3 (Lean `pairKind`, PD1, PD5).
 * The tests never take an expected value from the current output.
 *
 * Notation in the comments: `x` is the callee base. The entry path `p` is `x.f`. A start is `pattern layer`.
 */
class AnyKindEmissionTest {
    private val fx = StoreFixtures()
    private val ap = fx.manager
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val t = MarkSlot.Concrete(fx.mark("T"))
    private val s = MarkSlot.Concrete(fx.mark("U"))
    private val star = MarkSlot.STAR
    private val none = ExclusionSet.Empty
    private val N = Layer.NORMAL
    private val D = Layer.DEMAND
    private val kinds = listOf(AnyKind.RO, AnyKind.WO, AnyKind.RW)

    private fun ex(vararg ids: Int) = ExclusionSet.of(ids)
    private fun pat(path: List<Int>, tail: Tail, mark: MarkSlot = star, e: ExclusionSet = none,
                    base: AccessPathBase = x) = Pattern(PathFact(base, path, tail, mark), e)
    private fun start(path: List<Int>, tail: Tail, mark: MarkSlot, layer: Layer, e: ExclusionSet = none) =
        InitialEmission(pat(path, tail, mark, e), layer)
    private fun policy(run: Int = 3, limit: Int = 3) = RestrictedInitialPolicy(run, limit,
        if (run % 2 == 0) Direction.BACKWARD else Direction.FORWARD, ap.marks)

    /** The starts of one C2 cell. The order of the starts is not part of the spec, so the cell is a set. */
    private fun cell(entry: Pattern, kind: AnyKind, added: Pattern, layer: Layer, run: Int = 3,
                     excl: ExclusionSet = none, limit: Int = 3): Set<InitialEmission> =
        policy(run, limit).emitAdmissions(entry, added, layer, EntryInfo.of(kind, excl)).toSet()

    private fun assertCell(expected: Set<InitialEmission>, entry: Pattern, kind: AnyKind, added: Pattern,
                           layer: Layer, run: Int = 3, excl: ExclusionSet = none, rule: String) {
        assertEquals(expected, cell(entry, kind, added, layer, run, excl), "$rule: entry $entry ($kind), added $added $layer")
    }

    // The entry columns of one mark: the `$` entry, the three kind columns of `[any]`, and the STAR entry.
    private fun anyEntry(path: List<Int>, mark: MarkSlot) = pat(path, Tail.ANY, mark)
    private fun dollarEntry(path: List<Int>, mark: MarkSlot) = pat(path, Tail.EXACT, mark)
    private fun starEntry(path: List<Int>, mark: MarkSlot) = pat(path, Tail.STAR, mark, ex(h))

    // ---------------------------------------------------------------------------------------------------------------
    // §4 matrix 1: equal paths, FLOW entries (mark `*`).

    @Test fun `ES1a - an EXACT added fact gets x$ N at every FLOW entry`() {
        val dollar = setOf(start(emptyList(), Tail.EXACT, star, N))
        for (layer in listOf(N, D)) for (added in listOf(pat(emptyList(), Tail.EXACT), pat(emptyList(), Tail.EXACT, t))) {
            assertCell(dollar, dollarEntry(emptyList(), star), AnyKind.RW, added, layer, rule = "CURRENT \$ entry")
            for (kind in kinds) assertCell(dollar, anyEntry(emptyList(), star), kind, added, layer, rule = "ES1a")
            assertCell(dollar, starEntry(emptyList(), star), AnyKind.RW, added, layer, rule = "CURRENT STAR entry")
        }
    }

    @Test fun `ES1b - a STAR added fact gets x$ N at an RO FLOW entry and x STAR at WO and RW`() {
        for (added in listOf(pat(emptyList(), Tail.STAR, star, ex(g)), pat(emptyList(), Tail.STAR, t, ex(g))))
            for (layer in listOf(N, D)) {
                val dollar = setOf(start(emptyList(), Tail.EXACT, star, N))
                val flowStar = setOf(start(emptyList(), Tail.STAR, star, N))
                assertCell(dollar, dollarEntry(emptyList(), star), AnyKind.RW, added, layer, rule = "CURRENT \$ entry")
                assertCell(dollar, anyEntry(emptyList(), star), AnyKind.RO, added, layer, rule = "ES1b")
                assertCell(flowStar, anyEntry(emptyList(), star), AnyKind.WO, added, layer, rule = "CURRENT wo")
                assertCell(flowStar, anyEntry(emptyList(), star), AnyKind.RW, added, layer, rule = "CURRENT rw")
                assertCell(dollar, starEntry(emptyList(), star), AnyKind.RW, added, layer, rule = "CURRENT STAR entry")
            }
    }

    @Test fun `ES1c - an ANY added fact gets x$ N at an RO FLOW entry and none at a FLOW dollar entry`() {
        val added = pat(emptyList(), Tail.ANY)
        assertCell(emptySet(), dollarEntry(emptyList(), star), AnyKind.RW, added, D, rule = ":22 (INV-F\$)")
        assertCell(setOf(start(emptyList(), Tail.EXACT, star, N)), anyEntry(emptyList(), star), AnyKind.RO, added, D,
            rule = "ES1c")
        for (kind in listOf(AnyKind.WO, AnyKind.RW))
            assertCell(setOf(start(emptyList(), Tail.STAR, star, N)), anyEntry(emptyList(), star), kind, added, D,
                rule = "CURRENT $kind")
        assertCell(setOf(start(emptyList(), Tail.EXACT, star, N)), starEntry(emptyList(), star), AnyKind.RW, added, D,
            rule = "CURRENT STAR entry")
    }

    @Test fun `ES1d - a must added fact gets x$ N at an RO FLOW entry and the must start at WO and RW`() {
        val added = pat(emptyList(), Tail.ANY_TAINT, star, ex(g))
        val dollar = setOf(start(emptyList(), Tail.EXACT, star, N))
        assertCell(dollar, dollarEntry(emptyList(), star), AnyKind.RW, added, N, rule = "CURRENT \$ entry")
        assertCell(dollar, anyEntry(emptyList(), star), AnyKind.RO, added, N, rule = "ES1d")
        for (kind in listOf(AnyKind.WO, AnyKind.RW))
            assertCell(setOf(start(emptyList(), Tail.ANY_TAINT, star, N, ex(g))), anyEntry(emptyList(), star), kind,
                added, N, rule = "CURRENT must start $kind")
        assertCell(dollar, starEntry(emptyList(), star), AnyKind.RW, added, N, rule = "CURRENT STAR entry")
    }

    // ---------------------------------------------------------------------------------------------------------------
    // §4 matrix 2: equal paths, TAINT entries (mark T).

    @Test fun `ES2a - an EXACT added fact gets x$(T) in its own layer at every TAINT entry`() {
        for (layer in listOf(N, D)) {
            val added = pat(emptyList(), Tail.EXACT, t)
            val dollar = setOf(start(emptyList(), Tail.EXACT, t, layer))
            assertCell(dollar, dollarEntry(emptyList(), t), AnyKind.RW, added, layer, rule = "CURRENT \$ entry")
            for (kind in kinds) assertCell(dollar, anyEntry(emptyList(), t), kind, added, layer, rule = "ES2a")
            assertCell(dollar, starEntry(emptyList(), t), AnyKind.RW, added, layer, rule = "CURRENT STAR entry")
        }
    }

    @Test fun `ES2b and NF1 - a STAR added fact gets x$(T) at an RO TAINT entry and only the TAINT STAR start else`() {
        for (layer in listOf(N, D)) {
            val added = pat(emptyList(), Tail.STAR, t, ex(g))
            val dollar = setOf(start(emptyList(), Tail.EXACT, t, layer))
            assertCell(dollar, dollarEntry(emptyList(), t), AnyKind.RW, added, layer, rule = "CURRENT \$ entry")
            assertCell(dollar, anyEntry(emptyList(), t), AnyKind.RO, added, layer, rule = "ES2b")
            // NF1: no FLOW form `x.*/∅ N` next to the concrete STAR start.
            for (kind in listOf(AnyKind.WO, AnyKind.RW))
                assertCell(setOf(start(emptyList(), Tail.STAR, t, D)), anyEntry(emptyList(), t), kind, added, layer,
                    rule = "NF1 $kind")
            // RT1: the starts of an ANY entry, inside the exclusion of the STAR entry.
            assertCell(setOf(start(emptyList(), Tail.STAR, t, D, ex(h))), starEntry(emptyList(), t), AnyKind.RW, added,
                layer, rule = "RT1")
        }
    }

    @Test fun `ES2c and NF1 - an ANY added fact gets x$(T) D at an RO TAINT entry`() {
        val added = pat(emptyList(), Tail.ANY, t)
        val dollar = setOf(start(emptyList(), Tail.EXACT, t, D))
        assertCell(dollar, dollarEntry(emptyList(), t), AnyKind.RW, added, D, rule = "CURRENT \$ entry")
        assertCell(dollar, anyEntry(emptyList(), t), AnyKind.RO, added, D, rule = "ES2c")
        for (kind in listOf(AnyKind.WO, AnyKind.RW))
            assertCell(setOf(start(emptyList(), Tail.STAR, t, D)), anyEntry(emptyList(), t), kind, added, D,
                rule = "NF1 $kind")
        assertCell(setOf(start(emptyList(), Tail.STAR, t, D, ex(h))), starEntry(emptyList(), t), AnyKind.RW, added, D,
            rule = "RT1")
    }

    @Test fun `ES2d - a must added fact gets x$(T) in its own layer at an RO TAINT entry`() {
        for (layer in listOf(N, D)) {
            val added = pat(emptyList(), Tail.ANY_TAINT, t, ex(g))
            val dollar = setOf(start(emptyList(), Tail.EXACT, t, layer))
            assertCell(dollar, dollarEntry(emptyList(), t), AnyKind.RW, added, layer, rule = "CURRENT \$ entry")
            assertCell(dollar, anyEntry(emptyList(), t), AnyKind.RO, added, layer, rule = "ES2d")
            for (kind in listOf(AnyKind.WO, AnyKind.RW))
                assertCell(setOf(start(emptyList(), Tail.ANY_TAINT, t, layer, ex(g))), anyEntry(emptyList(), t), kind,
                    added, layer, rule = "CURRENT must start $kind")
            assertCell(setOf(start(emptyList(), Tail.ANY_TAINT, t, layer, ex(g, h))), starEntry(emptyList(), t),
                AnyKind.RW, added, layer, rule = "RT1")
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // §4 matrix 3: other positions, FLOW entries `x.f.…` (mark `*`).

    @Test fun `ES1e - an ANY added fact above an RO FLOW entry gets x f$ N`() {
        val p = listOf(f)
        val added = pat(emptyList(), Tail.ANY)
        assertCell(setOf(start(p, Tail.EXACT, star, N)), anyEntry(p, star), AnyKind.RO, added, D, rule = "ES1e")
        for (kind in listOf(AnyKind.WO, AnyKind.RW))
            assertCell(setOf(start(p, Tail.STAR, star, N)), anyEntry(p, star), kind, added, D, rule = "CURRENT $kind")
        assertCell(setOf(start(p, Tail.EXACT, star, N)), starEntry(p, star), AnyKind.RW, added, D,
            rule = "CURRENT STAR entry")
        assertCell(emptySet(), dollarEntry(p, star), AnyKind.RW, added, D, rule = ":22 (INV-F\$)")
    }

    @Test fun `ES1e - a must added fact above an RO FLOW entry gets x f$ N`() {
        val p = listOf(f)
        val added = pat(emptyList(), Tail.ANY_TAINT, star, ex(g))
        val dollar = setOf(start(p, Tail.EXACT, star, N))
        assertCell(dollar, anyEntry(p, star), AnyKind.RO, added, N, rule = "ES1e")
        for (kind in listOf(AnyKind.WO, AnyKind.RW))
            assertCell(setOf(start(p, Tail.ANY_TAINT, star, N)), anyEntry(p, star), kind, added, N,
                rule = "CURRENT must start $kind")
        assertCell(dollar, starEntry(p, star), AnyKind.RW, added, N, rule = "CURRENT STAR entry")
        assertCell(dollar, dollarEntry(p, star), AnyKind.RW, added, N, rule = "CURRENT \$ entry")
        // The must exclusion does not admit `f`: no start at any column.
        val blocked = pat(emptyList(), Tail.ANY_TAINT, star, ex(f))
        for (kind in kinds) assertCell(emptySet(), anyEntry(p, star), kind, blocked, N, rule = "no read through {f}")
    }

    // proto/ea1-pj (spec pj-pr §2.2, PJa; Lean `pja_flow`): PJ replaces EA1. The STAR added fact above the entry gets
    // the at-entry cell of its projection `x.f.*/∅`: `x.f.$` N at `[ro-any]`, at the STAR and the `$` entry,
    // `x.f.*/∅` N at `[wo-any]` and `[rw-any]` (was the EA1 start `x.*/∅` N at every column).
    @Test fun `PJa - a STAR added fact above a FLOW entry gets the at-entry cell of its projection`() {
        val p = listOf(f)
        val dollar = setOf(start(p, Tail.EXACT, star, N))
        val starStart = setOf(start(p, Tail.STAR, star, N))
        for (layer in listOf(N, D)) {
            val added = pat(emptyList(), Tail.STAR, star, ex(g))
            assertCell(dollar, anyEntry(p, star), AnyKind.RO, added, layer, rule = "PJa RO")
            for (kind in listOf(AnyKind.WO, AnyKind.RW))
                assertCell(starStart, anyEntry(p, star), kind, added, layer, rule = "PJa $kind")
            assertCell(dollar, starEntry(p, star), AnyKind.RW, added, layer, rule = "PJa STAR")
            assertCell(dollar, dollarEntry(p, star), AnyKind.RW, added, layer, rule = "PJa \$")
        }
    }

    @Test fun `EA1d and EA1e - a dollar added fact or an excluded first field above a FLOW entry gets none`() {
        val p = listOf(f)
        for (added in listOf(pat(emptyList(), Tail.EXACT), pat(emptyList(), Tail.STAR, star, ex(f)))) {
            for (kind in kinds) assertCell(emptySet(), anyEntry(p, star), kind, added, N, rule = "EA1d/EA1e $kind")
            assertCell(emptySet(), starEntry(p, star), AnyKind.RW, added, N, rule = "EA1d/EA1e STAR")
            assertCell(emptySet(), dollarEntry(p, star), AnyKind.RW, added, N, rule = "EA1d/EA1e \$")
        }
    }

    @Test fun `ES1f ES3a and CP1 - a STAR added fact below a FLOW entry`() {
        val p = listOf(f)
        val added = pat(listOf(f, g), Tail.STAR)
        val companion = start(p, Tail.EXACT, star, N)
        val primary = start(listOf(f, g), Tail.STAR, star, N)
        assertCell(setOf(companion), anyEntry(p, star), AnyKind.RO, added, N, rule = "ES1f")
        assertCell(setOf(primary), anyEntry(p, star), AnyKind.WO, added, N, rule = "ES3a")
        assertCell(setOf(primary, companion), anyEntry(p, star), AnyKind.RW, added, N, rule = "CURRENT rw (CP1 keeps it)")
        assertCell(emptySet(), dollarEntry(p, star), AnyKind.RW, added, N, rule = "CURRENT \$ entry")
    }

    @Test fun `ES1f ES3a and CP1 - an ANY and a dollar added fact below a FLOW entry`() {
        val p = listOf(f)
        val companion = start(p, Tail.EXACT, star, N)
        val primary = start(listOf(f, g), Tail.STAR, star, N)
        for ((added, layer) in listOf(pat(listOf(f, g), Tail.ANY) to D, pat(listOf(f, g), Tail.EXACT) to N,
                pat(listOf(f, g, h), Tail.EXACT, t) to N)) {
            assertCell(setOf(companion), anyEntry(p, star), AnyKind.RO, added, layer, rule = "ES1f")
            assertCell(setOf(primary), anyEntry(p, star), AnyKind.WO, added, layer, rule = "ES3a")
            assertCell(setOf(primary, companion), anyEntry(p, star), AnyKind.RW, added, layer, rule = "CURRENT rw")
        }
    }

    @Test fun `ES1f - the companion needs the CURRENT primary (EX1)`() {
        // Field limit 1: the added fact `x.f.g.*` does not fit, so CURRENT has no primary and no companion.
        val p = listOf(f)
        val added = pat(listOf(f, g), Tail.STAR)
        assertTrue(policy(limit = 1).emitAdmissions(anyEntry(p, star), added, N, EntryInfo.of(AnyKind.RW, none)).isEmpty(),
            "CURRENT: no primary over the field limit")
        assertTrue(policy(limit = 1).emitAdmissions(anyEntry(p, star), added, N, EntryInfo.of(AnyKind.RO, none)).isEmpty(),
            "ES1f: no companion without the primary")
    }

    @Test fun `EX1 - a cut added fact below the entry at field limit 1`() {
        // Spec §4 EX1: `x.f.g.*/∅` N is cut to `x.f.[any]` D. At `x.[rw-any]`: `x.f.*/∅` N and the companion `x.$` N;
        // at `x.[ro-any]`: `x.$` N (ES1); at `x.[wo-any]`: `x.f.*/∅` N (ES3).
        val entry = anyEntry(emptyList(), star)
        val cut = pat(listOf(f), Tail.ANY)
        fun at(kind: AnyKind) = policy(limit = 1).emitAdmissions(entry, cut, D, EntryInfo.of(kind, none)).toSet()
        val primary = start(listOf(f), Tail.STAR, star, N)
        val companion = start(emptyList(), Tail.EXACT, star, N)
        assertEquals(setOf(primary, companion), at(AnyKind.RW), "EX1 rw")
        assertEquals(setOf(companion), at(AnyKind.RO), "EX1 ro (ES1)")
        assertEquals(setOf(primary), at(AnyKind.WO), "EX1 wo (ES3)")
    }

    @Test fun `run-2 STAR entry - a STAR added fact below gets x f STAR N and none in later runs`() {
        val p = listOf(f)
        val added = pat(listOf(f, g), Tail.STAR)
        // `normalizeDemandFieldExclusion` drops the FLOW entry exclusion `{h}`: the start is `x.f.*/∅`.
        assertCell(setOf(start(p, Tail.STAR, star, N)), starEntry(p, star), AnyKind.RW, added, N, run = 2,
            rule = "run 2 STAR")
        assertCell(emptySet(), starEntry(p, star), AnyKind.RW, added, N, run = 3, rule = "run 3 STAR")
        assertCell(emptySet(), starEntry(p, star), AnyKind.RW, added, N, run = 4, rule = "run 4 STAR")
    }

    @Test fun `apart - no start at any FLOW or TAINT column`() {
        val p = listOf(f)
        for (mark in listOf(star, t)) {
            val added = pat(listOf(g), Tail.STAR, mark)
            for (kind in kinds) assertCell(emptySet(), anyEntry(p, mark), kind, added, D, rule = "apart $kind")
            assertCell(emptySet(), starEntry(p, mark), AnyKind.RW, added, D, run = 2, rule = "apart STAR")
            assertCell(emptySet(), dollarEntry(p, mark), AnyKind.RW, added, D, rule = "apart \$")
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // §4 matrix 4: other positions, TAINT entries `x.f.…(T)`.

    @Test fun `ES2e and NF1 - an ANY added fact above a TAINT entry`() {
        val p = listOf(f)
        val added = pat(emptyList(), Tail.ANY, t)
        assertCell(setOf(start(p, Tail.EXACT, t, D)), anyEntry(p, t), AnyKind.RO, added, D, rule = "ES2e")
        for (kind in listOf(AnyKind.WO, AnyKind.RW))
            assertCell(setOf(start(p, Tail.STAR, t, D)), anyEntry(p, t), kind, added, D, rule = "NF1 $kind")
        assertCell(setOf(start(p, Tail.STAR, t, D, ex(h))), starEntry(p, t), AnyKind.RW, added, D, rule = "RT1")
        assertCell(setOf(start(p, Tail.EXACT, t, D)), dollarEntry(p, t), AnyKind.RW, added, D, rule = "CURRENT \$")
    }

    @Test fun `ES2d - a must added fact above a TAINT entry`() {
        val p = listOf(f)
        for (layer in listOf(N, D)) {
            val added = pat(emptyList(), Tail.ANY_TAINT, t, ex(g))
            val dollar = setOf(start(p, Tail.EXACT, t, layer))
            assertCell(dollar, anyEntry(p, t), AnyKind.RO, added, layer, rule = "ES2d")
            for (kind in listOf(AnyKind.WO, AnyKind.RW))
                assertCell(setOf(start(p, Tail.ANY_TAINT, t, layer)), anyEntry(p, t), kind, added, layer,
                    rule = "CURRENT must start $kind")
            assertCell(setOf(start(p, Tail.ANY_TAINT, t, layer, ex(h))), starEntry(p, t), AnyKind.RW, added, layer,
                rule = "RT1")
            assertCell(dollar, dollarEntry(p, t), AnyKind.RW, added, layer, rule = "CURRENT \$")
        }
    }

    // proto/ea1-pj (spec pj-pr §2.2, PJb; Lean `pjb_taint`): PJ replaces EA1. `x.f.$(T)` in the layer of the added
    // fact at `[ro-any]`, at the STAR and the `$` entry; `x.f.*(T)/∅` D at `[wo-any]` and `[rw-any]` (was the EA1 start
    // `x.*(T)/∅` D at every column).
    @Test fun `PJb - a STAR added fact above a TAINT entry gets the at-entry cell of its projection`() {
        val p = listOf(f)
        for (layer in listOf(N, D)) {
            val added = pat(emptyList(), Tail.STAR, t, ex(g))
            val dollar = setOf(start(p, Tail.EXACT, t, layer))
            val starStart = setOf(start(p, Tail.STAR, t, D))
            assertCell(dollar, anyEntry(p, t), AnyKind.RO, added, layer, rule = "PJb RO")
            for (kind in listOf(AnyKind.WO, AnyKind.RW))
                assertCell(starStart, anyEntry(p, t), kind, added, layer, rule = "PJb $kind")
            assertCell(setOf(start(p, Tail.STAR, t, D, ex(h))), starEntry(p, t), AnyKind.RW, added, layer, rule = "PJb RT1")
            assertCell(dollar, dollarEntry(p, t), AnyKind.RW, added, layer, rule = "PJb \$")
        }
    }

    @Test fun `EA1d EA1e and EA1f - no start above a TAINT entry`() {
        val p = listOf(f)
        for (added in listOf(pat(emptyList(), Tail.EXACT, t), pat(emptyList(), Tail.STAR, t, ex(f)),
                pat(emptyList(), Tail.STAR, star))) {
            for (kind in kinds) assertCell(emptySet(), anyEntry(p, t), kind, added, D, rule = "EA1d-f $kind")
            assertCell(emptySet(), starEntry(p, t), AnyKind.RW, added, D, rule = "EA1d-f STAR")
            assertCell(emptySet(), dollarEntry(p, t), AnyKind.RW, added, D, rule = "EA1d-f \$")
        }
    }

    @Test fun `ES2f ES3b and CP1 - a STAR added fact below a TAINT entry`() {
        val p = listOf(f)
        val added = pat(listOf(f, g), Tail.STAR, t)
        val primary = setOf(start(listOf(f, g), Tail.STAR, t, D))
        assertCell(emptySet(), anyEntry(p, t), AnyKind.RO, added, D, rule = "ES2f")
        assertCell(primary, anyEntry(p, t), AnyKind.WO, added, D, rule = "ES3b")
        assertCell(primary, anyEntry(p, t), AnyKind.RW, added, D, rule = "NF1, CP1")
        assertCell(emptySet(), dollarEntry(p, t), AnyKind.RW, added, D, rule = "CURRENT \$")
    }

    @Test fun `ES2f ES3c and CP1 - a dollar added fact that ends at the first field end below a TAINT entry`() {
        val p = listOf(f)
        for (layer in listOf(N, D)) {
            val added = pat(listOf(f, g), Tail.EXACT, t)
            val primary = setOf(start(listOf(f, g), Tail.EXACT, t, layer))
            assertCell(emptySet(), anyEntry(p, t), AnyKind.RO, added, layer, rule = "ES2f")
            assertCell(primary, anyEntry(p, t), AnyKind.WO, added, layer, rule = "ES3c")
            assertCell(primary, anyEntry(p, t), AnyKind.RW, added, layer, rule = "CP1")
        }
    }

    @Test fun `run-2 TAINT STAR entry - the start keeps the entry exclusion and an excluded field gets none`() {
        val p = listOf(f)
        assertCell(setOf(start(p, Tail.STAR, t, D, ex(h))), starEntry(p, t), AnyKind.RW,
            pat(listOf(f, g), Tail.STAR, t), D, run = 2, rule = "run 2 TAINT STAR")
        assertCell(emptySet(), starEntry(p, t), AnyKind.RW, pat(listOf(f, h), Tail.STAR, t), D, run = 2,
            rule = "through a field of demandExcl")
    }

    @Test fun `RT1 - a concrete STAR entry gives the starts of an ANY entry in every later run`() {
        val p = listOf(f)
        val entry = starEntry(p, t)                          // x.f.*(T)/{h}
        fun cell(expected: Set<InitialEmission>, added: Pattern, layer: Layer, run: Int) =
            assertCell(expected, entry, AnyKind.RW, added, layer, run = run, rule = "RT1 run $run")
        for (run in listOf(3, 4)) for (layer in listOf(N, D)) {
            // Below the entry: the first field. A deeper added fact gives the region of that field.
            cell(setOf(start(listOf(f, g), Tail.EXACT, t, layer)), pat(listOf(f, g), Tail.EXACT, t), layer, run)
            cell(setOf(start(listOf(f, g), Tail.STAR, t, D)), pat(listOf(f, g, f), Tail.EXACT, t), layer, run)
            cell(setOf(start(listOf(f, g), Tail.STAR, t, D)), pat(listOf(f, g), Tail.STAR, t), layer, run)
            // At the entry: the entry exclusion stays.
            cell(setOf(start(p, Tail.EXACT, t, layer)), pat(p, Tail.EXACT, t), layer, run)
            cell(setOf(start(p, Tail.STAR, t, D, ex(h))), pat(p, Tail.STAR, t), layer, run)
            // Through an excluded field, or apart: none.
            cell(emptySet(), pat(listOf(f, h), Tail.EXACT, t), layer, run)
            cell(emptySet(), pat(listOf(g), Tail.EXACT, t), layer, run)
        }
        cell(setOf(start(listOf(f, g), Tail.STAR, t, D)), pat(listOf(f, g), Tail.ANY, t), D, 4)
        cell(setOf(start(p, Tail.STAR, t, D, ex(h))), pat(emptyList(), Tail.ANY, t), D, 4)
        for (run in listOf(3, 4))
            cell(setOf(start(listOf(f, g), Tail.STAR, t, D)), pat(listOf(f, g), Tail.ANY_TAINT, t, ex(f)), N, run)
        // A backward run has no must start.
        cell(setOf(start(p, Tail.ANY_TAINT, t, N, ex(f, h))), pat(p, Tail.ANY_TAINT, t, ex(f)), N, 3)
        cell(setOf(start(p, Tail.STAR, t, D, ex(h))), pat(p, Tail.ANY_TAINT, t, ex(f)), N, 4)
    }

    @Test fun `RT1 - a FLOW STAR entry keeps the point start`() {
        val p = listOf(f)
        for (run in listOf(3, 4)) {
            assertCell(setOf(start(p, Tail.EXACT, star, N)), starEntry(p, star), AnyKind.RW, pat(p, Tail.STAR, t), D,
                run = run, rule = "FLOW at")
            assertCell(emptySet(), starEntry(p, star), AnyKind.RW, pat(listOf(f, g), Tail.EXACT, t), N, run = run,
                rule = "FLOW below")
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // EE1 (§4.5): below a STAR entry the added fact must pass `entryExcl`.

    @Test fun `EE1 - below a FLOW STAR entry an excluded first field gets no start`() {
        val p = listOf(f)
        val entry = pat(p, Tail.STAR, star)
        assertCell(emptySet(), entry, AnyKind.RW, pat(listOf(f, g), Tail.STAR), N, run = 2, excl = ex(g),
            rule = "EE1 g in entryExcl")
        assertCell(emptySet(), entry, AnyKind.RW, pat(listOf(f, g, h), Tail.EXACT), N, run = 2, excl = ex(g),
            rule = "EE1 g in entryExcl (deep)")
        assertCell(setOf(start(p, Tail.STAR, star, N)), entry, AnyKind.RW, pat(listOf(f, h), Tail.STAR), N, run = 2,
            excl = ex(g), rule = "EE1 h not in entryExcl")
    }

    @Test fun `EE1 - the entry exclusion does not act at or above the entry`() {
        val p = listOf(f)
        val entry = pat(p, Tail.STAR, star)
        assertCell(setOf(start(p, Tail.EXACT, star, N)), entry, AnyKind.RW, pat(p, Tail.STAR), N, excl = ex(g),
            rule = "EE1 at")
        assertCell(setOf(start(p, Tail.EXACT, star, N)), entry, AnyKind.RW, pat(emptyList(), Tail.ANY), D,
            excl = ex(g), rule = "EE1 above")
        // proto/ea1-pj (spec pj-pr §2.2, PJa): a STAR added fact above the entry gets the at-entry cell of its
        // projection, `x.f.$` N at the STAR entry (was the EA1 start `x.*/∅` N); EE1 does not act above the entry.
        assertCell(setOf(start(p, Tail.EXACT, star, N)), entry, AnyKind.RW, pat(emptyList(), Tail.STAR), N,
            excl = ex(f), rule = "PJ above EE1")
    }

    @Test fun `EE1 - an ANY entry does not read entryExcl`() {
        val p = listOf(f)
        assertCell(setOf(start(listOf(f, g), Tail.STAR, star, N), start(p, Tail.EXACT, star, N)), anyEntry(p, star),
            AnyKind.RW, pat(listOf(f, g), Tail.STAR), N, excl = ex(g), rule = "EE1 is STAR only")
    }

    // ---------------------------------------------------------------------------------------------------------------
    // EM1 (§4): the starts of an `ro` or `wo` entry lie in the starts of the `rw` entry of the same pattern.

    private val universe: List<List<Int>> = buildList {
        val fields = listOf(f, g, h)
        add(emptyList())
        for (a in fields) { add(listOf(a)); for (b in fields) { add(listOf(a, b)); for (c in fields) add(listOf(a, b, c)) } }
    }

    private fun locations(starts: Set<InitialEmission>): Set<Pair<MarkSlot, List<Int>>> = buildSet {
        for (start in starts) {
            val fact = start.pattern.fact
            for (path in universe) {
                if (path.size < fact.path.size || path.subList(0, fact.path.size) != fact.path) continue
                val rest = path.drop(fact.path.size)
                val inside = when (fact.tail) {
                    Tail.EXACT -> rest.isEmpty()
                    Tail.STAR, Tail.ANY_TAINT -> start.pattern.exclusion.admits(rest)
                    Tail.ANY -> true
                }
                if (inside) add(fact.mark to path)
            }
        }
    }

    @Test fun `EM1 - every RO or WO start location lies in an RW start`() {
        val p = listOf(f)
        val addedFacts = listOf(
            pat(emptyList(), Tail.EXACT) to N, pat(emptyList(), Tail.STAR, star, ex(g)) to N,
            pat(emptyList(), Tail.ANY) to D, pat(emptyList(), Tail.ANY_TAINT, star, ex(g)) to N,
            pat(p, Tail.STAR) to N, pat(p, Tail.ANY) to D, pat(listOf(f, g), Tail.STAR) to N,
            pat(listOf(f, g), Tail.ANY) to D, pat(listOf(f, g), Tail.EXACT, t) to N,
            pat(emptyList(), Tail.STAR, t, ex(g)) to D, pat(emptyList(), Tail.ANY, t) to D,
            pat(emptyList(), Tail.ANY_TAINT, t, ex(g)) to N, pat(p, Tail.STAR, t) to D,
            pat(listOf(f, g), Tail.STAR, t) to D, pat(listOf(f, g), Tail.EXACT, t) to D)
        for (mark in listOf(star, t)) for (path in listOf(emptyList(), p)) for ((added, layer) in addedFacts) {
            val entry = anyEntry(path, mark)
            val rw = locations(cell(entry, AnyKind.RW, added, layer))
            for (kind in listOf(AnyKind.RO, AnyKind.WO)) {
                val kinded = locations(cell(entry, kind, added, layer))
                assertTrue(rw.containsAll(kinded), "EM1: $kind entry $entry, added $added: $kinded not in $rw")
            }
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // §7.3: the pair payload (`EntryInfo.ofPair`, Lean `pairKind`) and the join (PD1).

    private val zeroMember = Pattern(PathFact(AccessPathBase.Zero, emptyList(), Tail.EXACT,
        MarkSlot.Concrete(TaintMark.ZERO)), none)

    private fun payload(members: Int, leaf: Pattern, kind: AnyKind, member: Pattern) =
        EntryInfo.ofPair(members, leaf, kind, member)

    @Test fun `DC1 and DC2 - one member keeps the leaf kind`() {
        assertEquals(EntryInfo(AnyKind.RO, none),
            payload(1, pat(emptyList(), Tail.ANY, base = ret), AnyKind.RO, pat(emptyList(), Tail.STAR)), "DC1")
        assertEquals(EntryInfo(AnyKind.WO, none),
            payload(1, pat(emptyList(), Tail.ANY), AnyKind.WO, pat(emptyList(), Tail.STAR, base = ret)), "DC2")
        assertEquals(EntryInfo.RW,
            payload(1, pat(emptyList(), Tail.ANY, base = ret), AnyKind.RW, pat(emptyList(), Tail.STAR)), "rw leaf")
    }

    @Test fun `DC3 - a leaf with a mark exclusion gives RW (HN3)`() {
        val excluded = MarkSlot.Star(MarkSet.of(s.mark))
        for (kind in kinds) assertEquals(EntryInfo.RW,
            payload(1, pat(emptyList(), Tail.ANY, excluded, base = ret), kind, pat(emptyList(), Tail.STAR)), "DC3 $kind")
    }

    @Test fun `DC4 DC5 DC6 and HN5 - a widened exit keeps RO and turns WO into RW`() {
        val leaf = pat(emptyList(), Tail.ANY, base = ret)
        val mustG = pat(emptyList(), Tail.ANY_TAINT, star, ex(g))
        val must = pat(emptyList(), Tail.ANY_TAINT, star)
        assertEquals(EntryInfo(AnyKind.RO, none), payload(1, leaf, AnyKind.RO, mustG), "DC4")
        assertEquals(EntryInfo.RW, payload(1, leaf, AnyKind.WO, mustG), "DC5")
        assertEquals(EntryInfo(AnyKind.WO, none), payload(1, leaf, AnyKind.WO, must), "DC6")
        val starG = pat(listOf(f), Tail.STAR, star, ex(g))
        assertEquals(EntryInfo(AnyKind.RO, none), payload(1, leaf, AnyKind.RO, starG), "HN5 ro")
        assertEquals(EntryInfo.RW, payload(1, leaf, AnyKind.WO, starG), "HN5 wo")
        // HN5 acts on a mark-`*` STAR exit only; a TAINT STAR exit keeps its exclusion (no widening).
        val taintLeaf = pat(emptyList(), Tail.ANY, t, base = ret)
        assertEquals(EntryInfo(AnyKind.WO, none), payload(1, taintLeaf, AnyKind.WO, pat(emptyList(), Tail.STAR, t, ex(g))),
            "TAINT STAR exit")
    }

    @Test fun `DC7 - two members turn RO into RW and keep WO`() {
        val leaf = pat(emptyList(), Tail.ANY, s, base = ret)
        assertEquals(EntryInfo.RW, payload(2, leaf, AnyKind.RO, pat(emptyList(), Tail.STAR, t)), "DC7 ro")
        assertEquals(EntryInfo(AnyKind.WO, none), payload(2, leaf, AnyKind.WO, pat(emptyList(), Tail.STAR, t)), "DC7 wo")
    }

    @Test fun `DC8 and DC9 - a must leaf gives RW (HN1)`() {
        assertEquals(EntryInfo.RW, payload(2, pat(emptyList(), Tail.ANY_TAINT, s, ex(g), ret), AnyKind.RW,
            pat(emptyList(), Tail.STAR, t)), "DC8")
        assertEquals(EntryInfo.RW, payload(1, pat(emptyList(), Tail.ANY_TAINT, t, base = ret), AnyKind.RW,
            pat(emptyList(), Tail.STAR, s)), "DC9")
    }

    @Test fun `DC10 and HN7 - a STAR leaf has no kind and a FLOW STAR leaf keeps its exclusion as entryExcl`() {
        assertEquals(EntryInfo.RW, payload(1, pat(emptyList(), Tail.STAR, t, base = ret), AnyKind.RW,
            pat(emptyList(), Tail.STAR, t)), "DC10")
        assertEquals(EntryInfo.RW, payload(1, pat(emptyList(), Tail.STAR, t, ex(g), ret), AnyKind.RW,
            pat(emptyList(), Tail.STAR, t)), "DC10: a TAINT STAR entry keeps its exclusion in the pattern")
        assertEquals(EntryInfo(AnyKind.RW, ex(g)), payload(1, pat(listOf(f), Tail.STAR, star, ex(g), ret), AnyKind.RW,
            pat(emptyList(), Tail.STAR)), "HN7")
        assertEquals(EntryInfo.RW, payload(1, pat(emptyList(), Tail.EXACT, t, base = ret), AnyKind.RW,
            pat(emptyList(), Tail.STAR, t)), "a dollar leaf")
    }

    @Test fun `DC11 and DC12 - a control pair and a seed pair have the payload RW`() {
        for (kind in kinds) assertEquals(EntryInfo.RW, payload(1, pat(emptyList(), Tail.ANY, t), kind, zeroMember),
            "DC11 $kind")
        assertEquals(EntryInfo.RW, PairedDemand(DemandEntry.Data(pat(emptyList(), Tail.ANY, t)),
            DemandExit.Data(pat(emptyList(), Tail.STAR, t, base = ret))).info, "DC12")
    }

    @Test fun `DC13 - an ANY member keeps RO`() {
        val cls = ap.accessors.index(ClassStaticAccessor("C"))
        val member = pat(listOf(cls, f), Tail.ANY, t, base = STATIC)
        assertEquals(EntryInfo(AnyKind.RO, none), payload(1, pat(emptyList(), Tail.ANY, t, base = ret), AnyKind.RO,
            member), "DC13")
    }

    @Test fun `PD1 - equal pairs join the kinds and meet the entry exclusions`() {
        assertEquals(EntryInfo(AnyKind.RW, ex(g)), EntryInfo(AnyKind.RO, ex(g)).join(EntryInfo(AnyKind.WO, ex(g, h))))
        assertEquals(EntryInfo(AnyKind.RO, none), EntryInfo(AnyKind.RO, none).join(EntryInfo(AnyKind.RO, none)))
        assertEquals(EntryInfo(AnyKind.WO, ex(h)), EntryInfo(AnyKind.WO, ex(g, h)).join(EntryInfo(AnyKind.WO, ex(h))))
        assertEquals(EntryInfo.RW, EntryInfo(AnyKind.RO, ex(g)).join(EntryInfo(AnyKind.WO, ex(h))))
        assertEquals(EntryInfo.RW, EntryInfo.RW.join(EntryInfo(AnyKind.RO, ex(g))), "PD2: RW joins to RW")
    }

    @Test fun `HN-payload - the hand-off projection gives the pair kind of the row tree`() {
        val premise = ap.initial(pat(emptyList(), Tail.STAR))
        val row = ap.factsOf(PathFact(ret, emptyList(), Tail.ANY, star), none, D, AnyKind.RO)
        val pairs = org.opentaint.dataflow.bidi.driver.projectSummaryGuidance(ap, premise, row)
        assertEquals(1, pairs.size)
        assertEquals(DemandEntry.Data(pat(emptyList(), Tail.ANY, base = ret)), pairs[0].entry)
        assertEquals(DemandExit.Data(pat(emptyList(), Tail.STAR)), pairs[0].exit)
        assertEquals(EntryInfo(AnyKind.RO, none), pairs[0].info, "DC1 via projectSummaryGuidance")
        val starRow = ap.factsOf(PathFact(ret, listOf(f), Tail.STAR, star), ex(g), N)
        val starPairs = org.opentaint.dataflow.bidi.driver.projectSummaryGuidance(ap, premise, starRow)
        assertEquals(DemandEntry.Data(pat(listOf(f), Tail.STAR, base = ret)), starPairs.single().entry, "HN7 pattern")
        assertEquals(EntryInfo(AnyKind.RW, ex(g)), starPairs.single().info, "HN7 payload")
    }

    // ---------------------------------------------------------------------------------------------------------------
    // VK1-VK3 (K.4) and PD1/PD5 through the frozen demand store.

    private fun store(vararg pairs: Pair<DemandPattern, EntryInfo>): DemandStore =
        DemandStore.Builder(ap).apply { for ((pair, info) in pairs) add(fx.method, pair, info) }.build()

    private fun initials(store: DemandStore, added: Pattern, layer: Layer, run: Int = 3): Set<AdmittedInitial> =
        store.initials(fx.method, ap.factsOf(added.fact, added.exclusion, layer), policy(run))

    private fun admitted(vararg starts: InitialEmission) = starts.map { AdmittedInitial(ap.initial(it.pattern), it.layer) }.toSet()

    private val vkEntry = pat(emptyList(), Tail.ANY, t)
    private val vkAdded = pat(emptyList(), Tail.STAR, t)

    @Test fun `VK1 and VK3 - one RO pair gives x$(T) D`() {
        val vk1 = store(DemandPattern(vkEntry, pat(emptyList(), Tail.STAR, t, base = ret)) to EntryInfo(AnyKind.RO, none))
        assertEquals(admitted(start(emptyList(), Tail.EXACT, t, D)), initials(vk1, vkAdded, D), "VK1 (ES2b)")
    }

    @Test fun `VK2 - an RO and a WO pair of one entry pattern give the RW starts`() {
        val vk2 = store(
            DemandPattern(vkEntry, pat(emptyList(), Tail.STAR, t, base = ret)) to EntryInfo(AnyKind.RO, none),
            DemandPattern(vkEntry, pat(listOf(g), Tail.STAR, t, base = ret)) to EntryInfo(AnyKind.WO, none))
        assertEquals(admitted(start(emptyList(), Tail.STAR, t, D)), initials(vk2, vkAdded, D), "VK2 (NF1)")
    }

    @Test fun `VK4 - a row that changes its kind in the run does not change the frozen entry kind`() {
        // Spec K.4 VK4: run 3 as VK1; during run 3 a row of `m` changes `ro → rw`. C2 gives `x.$(T)` D for the whole
        // run. The change re-delivers the row in run 3, and its pair goes to the store of run 4.
        val run3 = store(DemandPattern(vkEntry, pat(emptyList(), Tail.STAR, t, base = ret)) to EntryInfo(AnyKind.RO, none))
        val vk1 = admitted(start(emptyList(), Tail.EXACT, t, D))
        assertEquals(vk1, initials(run3, vkAdded, D), "VK4 at the start of run 3")
        // A row of `m` in run 3 (F): x.*(T)/∅ → ret.[ro-any](T) D, then a second derivation ret.[wo-any](T) D.
        val premise = ap.initial(pat(emptyList(), Tail.STAR, t))
        fun row(kind: AnyKind) = ap.factsOf(PathFact(ret, emptyList(), Tail.ANY, t), none, D, kind)
        val rows = TaintGroup(ap, ap.newInterners().taint)
        rows.addAll(row(AnyKind.RO) as TaintTree)
        val delivered = rows.addAll(row(AnyKind.WO) as TaintTree)
        assertEquals(listOf(AnyKind.RW), delivered.map { it.anyKind }, "K.4: the join ro ⊔ wo is delivered as rw (DV1)")
        assertEquals(vk1, initials(run3, vkAdded, D), "VK4: the frozen store of run 3 keeps entryKind = ro")
        // The hand-off after run 3 projects the joined row into the store of run 4 (B).
        val run4 = DemandStore.Builder(ap).apply {
            for (tree in rows.all()) for (pair in org.opentaint.dataflow.bidi.driver.projectSummaryGuidance(ap, premise, tree))
                add(fx.method, pair)
        }.build()
        val retAdded = pat(emptyList(), Tail.STAR, t, base = ret)
        assertEquals(setOf(AdmittedInitial(ap.initial(pat(emptyList(), Tail.STAR, t, base = ret)), D)),
            initials(run4, retAdded, D, run = 4), "VK4: run 4 reads the rw pair (NF1 start)")
        // Without the change the pair is ro, and run 4 gives the `$` start (ES2b).
        val unchanged = DemandStore.Builder(ap).apply {
            for (pair in org.opentaint.dataflow.bidi.driver.projectSummaryGuidance(ap, premise, row(AnyKind.RO)))
                add(fx.method, pair)
        }.build()
        assertEquals(setOf(AdmittedInitial(ap.initial(pat(emptyList(), Tail.EXACT, t, base = ret)), D)),
            initials(unchanged, retAdded, D, run = 4), "VK4 contrast: an ro pair gives ret.$(T) D")
    }

    // ---------------------------------------------------------------------------------------------------------------
    // EX2-EX5 (spec §4, the cases that the tables do not show; Lean `AnyKindsOpsExamples.ex2` … `ex5`). The NEW
    // rules do not change them, for every kind of the entry.

    @Test fun `EX2 - a STATIC added fact below the entry whose first counted accessor is not a field gets no start`() {
        // Lean `ex2`: polF.emitNew (pA .static [C]) .rw (pS .static [C, el]).n = []; the CURRENT cell with the
        // field `fp` gives the primary and the companion.
        val cls = ap.accessors.index(ClassStaticAccessor("C"))
        val element = ap.accessors.index(org.opentaint.dataflow.ap.ifds.ElementAccessor)
        val entry = pat(listOf(cls), Tail.ANY, base = STATIC)
        val added = pat(listOf(cls, element), Tail.STAR, base = STATIC)
        for (kind in kinds) assertCell(emptySet(), entry, kind, added, N, rule = "EX2 $kind: no primary, no companion")
        // Contrast (CURRENT, Lean `ex2` third part): a field below the class gives the primary and the companion.
        val withField = pat(listOf(cls, f), Tail.STAR, base = STATIC)
        assertCell(setOf(InitialEmission(pat(listOf(cls, f), Tail.STAR, base = STATIC), N),
            InitialEmission(pat(listOf(cls), Tail.EXACT, base = STATIC), N)), entry, AnyKind.RW, withField, N,
            rule = "EX2 contrast rw")
    }

    @Test fun `EX3 - the ZERO base gets only the canonical zero start and an ANY entry has no ZERO base`() {
        // Lean `ex3`: polF.emitNew (pE .zero [] ZERO) .rw (pE .zero [] ZERO).n = [(pE .zero [] ZERO).n];
        //             polF.emitNew (pA .zero []) .rw (pE .zero [] ZERO).n = [].
        val zero = Pattern(PathFact(AccessPathBase.Zero, emptyList(), Tail.EXACT, MarkSlot.Concrete(TaintMark.ZERO)), none)
        assertCell(setOf(InitialEmission(zero, N)), zero, AnyKind.RW, zero, N, rule = "EX3 canonical zero")
        for (kind in kinds) assertCell(emptySet(), pat(emptyList(), Tail.ANY, base = AccessPathBase.Zero), kind, zero, N,
            rule = "EX3 an ANY entry with the ZERO base, $kind")
    }

    @Test fun `EX4 - a group-mark entry binds the mark of the added fact and never starts with the group mark`() {
        // Lean `ex4`: polG.emitNew (pA x [] none G) .rw (pS x [] [] T).d = [(pS x [] [] T).d]. The other cells are
        // `#eval ([Kind.ro, .wo, .rw].map fun k => polG.emitNew (pA x [] none G) k added)` for each added fact below.
        val group = MarkSlot.Concrete(ap.marks.group(ap.marks.groupOf(t.mark)))
        val entry = pat(emptyList(), Tail.ANY, group)
        val dollarT = setOf(start(emptyList(), Tail.EXACT, t, D))
        val starT = setOf(start(emptyList(), Tail.STAR, t, D))
        val cases = listOf(
            // added fact                            ro            wo                                   rw
            Triple(pat(emptyList(), Tail.STAR, t), dollarT, starT) to starT,
            Triple(pat(listOf(f, g), Tail.STAR, t), emptySet<InitialEmission>(),
                setOf(start(listOf(f), Tail.STAR, t, D))) to setOf(start(listOf(f), Tail.STAR, t, D)),
            Triple(pat(emptyList(), Tail.EXACT, t), dollarT, dollarT) to dollarT,
            Triple(pat(emptyList(), Tail.ANY, t), dollarT, starT) to starT,
        )
        for ((first, rw) in cases) {
            val (added, ro, wo) = first
            assertCell(ro, entry, AnyKind.RO, added, D, rule = "EX4 ro")
            assertCell(wo, entry, AnyKind.WO, added, D, rule = "EX4 wo")
            assertCell(rw, entry, AnyKind.RW, added, D, rule = "EX4 rw")
        }
    }

    @Test fun `EX5 - a backward run gives no must start for a must added fact`() {
        // Lean `ex5`: polB.emitNew (pA x []) .rw (pM x []).n = []. The other cells are
        // `#eval ([Kind.ro, .wo, .rw].map fun k => pol.emitNew (pA x [] none m) k (pM x [] e m).n)` for pol = polB, pol2,
        // m = *, T and e = [], [g]: ro gives the ES1d / ES2d start `x.$(m)` N, wo and rw give none.
        for (run in listOf(2, 4)) for (mark in listOf(star, t)) for (e in listOf(none, ex(g))) {
            val added = pat(emptyList(), Tail.ANY_TAINT, mark, e)
            assertCell(setOf(start(emptyList(), Tail.EXACT, mark, N)), anyEntry(emptyList(), mark), AnyKind.RO, added, N,
                run = run, rule = "EX5 ro run $run")
            for (kind in listOf(AnyKind.WO, AnyKind.RW))
                assertCell(emptySet(), anyEntry(emptyList(), mark), kind, added, N, run = run, rule = "EX5 $kind run $run")
        }
    }

    @Test fun `PD1 - one pair added with RO and then WO joins to RW`() {
        val pair = DemandPattern(vkEntry, pat(emptyList(), Tail.STAR, t, base = ret))
        val joined = store(pair to EntryInfo(AnyKind.RO, none), pair to EntryInfo(AnyKind.WO, none))
        assertEquals(admitted(start(emptyList(), Tail.STAR, t, D)), initials(joined, vkAdded, D), "PD1")
        val same = store(pair to EntryInfo(AnyKind.RO, none), pair to EntryInfo(AnyKind.RO, none))
        assertEquals(admitted(start(emptyList(), Tail.EXACT, t, D)), initials(same, vkAdded, D), "PD1 ro ⊔ ro")
    }

    @Test fun `PD2 - a control pair of the entry pattern joins the payload to RW`() {
        val s0 = DemandStore.Builder(ap).apply {
            add(fx.method, DemandPattern(vkEntry, pat(emptyList(), Tail.STAR, t, base = ret)), EntryInfo(AnyKind.RO, none))
            add(fx.method, PairedDemand(DemandEntry.Data(vkEntry), DemandExit.Zero))
        }.build()
        assertEquals(admitted(start(emptyList(), Tail.STAR, t, D)), initials(s0, vkAdded, D), "PD2")
    }

    @Test fun `ES3 and ES1f through the store - below a WO and an RO FLOW entry`() {
        val entry = pat(listOf(f), Tail.ANY)
        val added = pat(listOf(f, g), Tail.STAR)
        val wo = store(DemandPattern(entry, pat(emptyList(), Tail.STAR, base = ret)) to EntryInfo(AnyKind.WO, none))
        assertEquals(admitted(start(listOf(f, g), Tail.STAR, star, N)), initials(wo, added, N), "ES3a")
        val ro = store(DemandPattern(entry, pat(emptyList(), Tail.STAR, base = ret)) to EntryInfo(AnyKind.RO, none))
        assertEquals(admitted(start(listOf(f), Tail.EXACT, star, N)), initials(ro, added, N), "ES1f")
    }

    @Test fun `SC1a and SC1b - the run-2 static carry reads the mark STAR`() {
        val cls = ap.accessors.index(ClassStaticAccessor("C"))
        val slot = listOf(cls, f)
        val carry = DemandStore.Builder(ap).apply { withSharedStaticCarry() }.build()
        fun carried(tail: Tail): Set<AdmittedInitial> = carry.initials(fx.method,
            ap.factsOf(PathFact(STATIC, slot, tail, t), none, D), policy(run = 2))
        // SC1a: `S.p.[any](T)` D gets one start `S.p.*/∅` N (no TAINT STAR start, no FLOW form).
        assertEquals(setOf(AdmittedInitial(ap.initial(pat(slot, Tail.STAR, star, base = STATIC)), N)), carried(Tail.ANY),
            "SC1a")
        // SC1b: `S.p.$(T)` gets the FLOW `$` start `S.p.$` N.
        assertEquals(setOf(AdmittedInitial(ap.initial(pat(slot, Tail.EXACT, star, base = STATIC)), N)), carried(Tail.EXACT),
            "SC1b")
    }

    @Test fun `EE1 and PD5 through the store - the entry exclusions of the pairs meet`() {
        val entryG = pat(listOf(f), Tail.STAR, star, ex(g))
        val entryGH = pat(listOf(f), Tail.STAR, star, ex(g, h))
        val joined = store(
            DemandPattern(entryG, pat(emptyList(), Tail.STAR, base = ret)) to EntryInfo(AnyKind.RW, ex(g)),
            DemandPattern(entryGH, pat(listOf(g), Tail.STAR, base = ret)) to EntryInfo(AnyKind.RW, ex(g, h)))
        // entryExcl = {g} ∩ {g, h} = {g}: `h` passes, `g` does not.
        assertEquals(admitted(start(listOf(f), Tail.STAR, star, N)), initials(joined, pat(listOf(f, h), Tail.STAR), N, run = 2),
            "EE1: h is not in entryExcl")
        assertEquals(emptySet(), initials(joined, pat(listOf(f, g), Tail.STAR), N, run = 2), "EE1: g is in entryExcl")
    }
}
