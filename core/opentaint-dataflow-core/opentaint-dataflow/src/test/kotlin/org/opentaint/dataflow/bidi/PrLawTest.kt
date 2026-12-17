package org.opentaint.dataflow.bidi

import org.junit.jupiter.api.Test
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import kotlin.test.assertEquals
import kotlin.test.assertNull

// The PR law of spec/pj-pr.md §10 step 2 (proto/ea1-pj) at the ApOps level, on the rows of §3.3 (PR1-PR7, the M1-M4
// rows of B run 2): the PR read of a row of a PJ start is the CURRENT read of the MAY form `x.q.[ro-any]/∅` D of the
// caller leaf (`RunMethodCallServices.applyProjected`); it gives the NEW column of §3.3, and for a row it equals the
// view read from above of the leaf (the leaf, then its MAY inputs: Lean `pr_eq_may_form`, `SappImpl.readView_rr1_code`).
// The CURRENT read of the STAR leaf reads no premise strictly
// below it (PJ-S4). The caller leaf is already at the callee base (the call binding is a rename of bases).
class PrLawTest {
    private val fx = StoreFixtures()
    private val m = fx.manager
    private val ops = fx.ops

    private val y = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val k = fx.field("k")
    private val n = fx.field("n")
    private val t = MarkSlot.Concrete(fx.mark("T"))
    private val star = MarkSlot.STAR
    private val none = ExclusionSet.Empty
    private val N = Layer.NORMAL
    private val D = Layer.DEMAND
    private val restrictedB = ApMode(false, Direction.BACKWARD, 5)
    private val restrictedF = ApMode(false, Direction.FORWARD, 5)

    private data class Obs(val base: AccessPathBase, val path: List<Int>, val tail: Tail, val mark: MarkSlot,
                           val exclusion: ExclusionSet, val layer: Layer, val kind: AnyKind)

    private fun pattern(base: AccessPathBase, path: List<Int>, tail: Tail, mark: MarkSlot = star,
                        exclusion: ExclusionSet = none) = Pattern(PathFact(base, path, tail, mark), exclusion)
    private fun fact(base: AccessPathBase, path: List<Int>, tail: Tail, layer: Layer, mark: MarkSlot = star,
                     exclusion: ExclusionSet = none, kind: AnyKind = AnyKind.RW): Facts =
        m.factsOf(PathFact(base, path, tail, mark), exclusion, layer, kind)

    private fun decode(facts: Facts): List<Obs> = ops.leaves(facts).map { leaf ->
        val kind = if (leaf.fact.tail != Tail.ANY) AnyKind.RW else when (facts) {
            is FlowTree -> facts.anyKind
            is TaintTree -> facts.anyKind
            is Reach -> AnyKind.RW
        }
        Obs(leaf.fact.base, leaf.fact.path, leaf.fact.tail, leaf.fact.mark, leaf.exclusion, facts.layer, kind)
    }.toList()

    private class Collect : ApOut {
        val results = ArrayList<Facts>()
        override fun result(f: Facts) { results += f }
        override fun markRequest(mark: TaintMark) {}
    }

    /** The MAY form `x.q.[ro-any](markA)/∅` D of a STAR caller leaf (spec pj-pr §3.1), with the engine construction. */
    private fun mayForm(leaf: Pattern): Facts =
        m.factsOf(PathFact(leaf.fact.base, leaf.fact.path, Tail.ANY, leaf.fact.mark), none, D, AnyKind.RO)

    /** The CURRENT read of [caller] on the row `premise → row` (`satisfying`, then `applySummary`). */
    private fun current(caller: Facts, premise: Pattern, row: Facts, mode: ApMode, start: Pattern): Set<Obs>? {
        val j = m.initial(premise)
        val selected = ops.satisfying(caller, j, mode) ?: return null
        val out = Collect()
        ops.applySummary(selected, j, row, mode, out, original = m.initial(start))
        return out.results.flatMap(::decode).toSet()
    }

    /** PR: the CURRENT read of the MAY form. */
    private fun pr(leaf: Pattern, premise: Pattern, row: Facts, mode: ApMode, start: Pattern): Set<Obs> =
        current(mayForm(leaf), premise, row, mode, start).orEmpty()

    /** The view read from above of the STAR leaf on the row seen as a record view (RR1): the leaf, then each of its MAY
     * inputs (`mayInputs`), read with the record flag, then `applyRecordLeaf`. */
    private fun opposite(leaf: Facts, premise: Pattern, row: Facts, mode: ApMode, start: Pattern): Set<Obs> {
        val out = Collect()
        for (input in listOf(leaf) + ops.mayInputs(leaf, premise).map { it.second }) {
            val selected = ops.satisfying(input, premise, mode, record = true) ?: continue
            for (l in ops.leaves(row)) {
                val kind = if (l.fact.tail != Tail.ANY) AnyKind.RW else decode(row).first { it.path == l.fact.path }.kind
                val view = RecordLeafView(premise, Conclusion(l.fact, l.exclusion, row.layer == D, kind))
                ops.applyRecordLeaf(selected, view, false, mode, out, original = m.initial(start))
            }
        }
        return out.results.flatMap(::decode).toSet()
    }

    private fun anyD(base: AccessPathBase, path: List<Int>, kind: AnyKind, mark: MarkSlot = star) =
        Obs(base, path, Tail.ANY, mark, none, D, kind)

    /** One §3.3 row in B: caller leaf `ret.*` with the exclusion E (N), the PJ start key [premise], the row [row]; expected NEW. */
    private fun checkB(name: String, leafExcl: ExclusionSet, premise: Pattern, row: Facts, expected: Set<Obs>,
                       equalOpposite: Boolean = true) {
        val leafPattern = pattern(ret, emptyList(), Tail.STAR, star, leafExcl)
        val leaf = fact(ret, emptyList(), Tail.STAR, N, exclusion = leafExcl)
        val start = pattern(ret, listOf(g), Tail.STAR)   // the caller start (a B start of the caller, any)
        // PJ-S4: the CURRENT read of the STAR leaf does not read the premise strictly below it.
        assertNull(current(leaf, premise, row, restrictedB, start), "$name: CURRENT reads no premise below the leaf")
        val got = pr(leafPattern, premise, row, restrictedB, start)
        assertEquals(expected, got, "$name: PR (NEW column)")
        if (equalOpposite) assertEquals(got, opposite(leaf, premise, row, restrictedB, start),
            "$name: PR = the view read from above (pr_eq_may_form)")
    }

    @Test fun `PR1 M1 - a move with no row exclusion read from above gives ro D`() {
        checkB("PR1", none, pattern(ret, listOf(f), Tail.STAR), fact(y, listOf(h), Tail.STAR, N),
            setOf(anyD(y, listOf(h), AnyKind.RO)))
    }

    @Test fun `PR2 M2 - an ro row read from above gives ro D`() {
        checkB("PR2", none, pattern(ret, listOf(n), Tail.STAR), fact(y, listOf(h), Tail.ANY, D, kind = AnyKind.RO),
            setOf(anyD(y, listOf(h), AnyKind.RO)))
    }

    @Test fun `PR3 M3 - one PJ start for each entry, each read gives ro D`() {
        checkB("PR3 f", none, pattern(ret, listOf(f), Tail.STAR), fact(y, listOf(h), Tail.STAR, N),
            setOf(anyD(y, listOf(h), AnyKind.RO)))
        checkB("PR3 g", none, pattern(ret, listOf(g), Tail.STAR), fact(y, listOf(k), Tail.STAR, N),
            setOf(anyD(y, listOf(k), AnyKind.RO)))
    }

    @Test fun `PR4 M4 - the leaf with exclusion g reads the f row as ro D`() {
        checkB("PR4", ExclusionSet.of(g), pattern(ret, listOf(f), Tail.STAR), fact(y, listOf(h), Tail.STAR, N),
            setOf(anyD(y, listOf(h), AnyKind.RO)))
    }

    @Test fun `PR7 - a wo row, an rw row and a move with a row exclusion read from above give rw D`() {
        val premise = pattern(ret, listOf(f), Tail.STAR)
        checkB("PR7 wo", none, premise, fact(y, listOf(h), Tail.ANY, D, kind = AnyKind.WO),
            setOf(anyD(y, listOf(h), AnyKind.RW)))
        checkB("PR7 rw", none, premise, fact(y, listOf(h), Tail.ANY, D, kind = AnyKind.RW),
            setOf(anyD(y, listOf(h), AnyKind.RW)))
        checkB("PR7 move/{g}", none, pattern(ret, listOf(f), Tail.STAR, star, ExclusionSet.of(g)),
            fact(y, listOf(h), Tail.STAR, N, exclusion = ExclusionSet.of(g)), setOf(anyD(y, listOf(h), AnyKind.RW)))
    }

    @Test fun `PR6 - a TAINT dollar PJ start read by a D TAINT leaf gives the dollar result D`() {
        val leafPattern = pattern(ret, emptyList(), Tail.STAR, t)
        val leaf = fact(ret, emptyList(), Tail.STAR, D, t)
        val premise = pattern(ret, listOf(f), Tail.EXACT, t)
        val row = fact(y, listOf(h), Tail.EXACT, N, t)
        val start = pattern(ret, listOf(g), Tail.STAR, t)
        assertNull(current(leaf, premise, row, restrictedB, start), "PR6: CURRENT reads no premise below the leaf")
        assertEquals(setOf(Obs(y, listOf(h), Tail.EXACT, t, none, D, AnyKind.RW)),
            pr(leafPattern, premise, row, restrictedB, start), "PR6: PR (NEW column)")
    }

    @Test fun `PR in F - the same law on a forward row`() {
        // F: the caller leaf `x.*/∅` N above the PJ start `x.f.*/∅`, the row `x.f.*/∅ → ret.h.*/∅` N.
        val leafPattern = pattern(y, emptyList(), Tail.STAR)
        val leaf = fact(y, emptyList(), Tail.STAR, N)
        val premise = pattern(y, listOf(f), Tail.STAR)
        val row = fact(ret, listOf(h), Tail.STAR, N)
        val start = pattern(AccessPathBase.Argument(1), emptyList(), Tail.STAR)
        assertNull(current(leaf, premise, row, restrictedF, start))
        val got = pr(leafPattern, premise, row, restrictedF, start)
        assertEquals(setOf(anyD(ret, listOf(h), AnyKind.RO)), got, "F PR")
        assertEquals(got, opposite(leaf, premise, row, restrictedF, start), "F PR = the view read from above")
    }
}
