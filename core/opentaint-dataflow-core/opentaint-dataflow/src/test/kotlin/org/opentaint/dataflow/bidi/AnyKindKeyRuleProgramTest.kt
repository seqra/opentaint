package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.Seed
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds

/**
 * T-KEY of the `[any]` kinds implementation proposal: the key rule K1 (spec/any-kinds.md §2.3) on a whole forward
 * restricted run (run 3) of the engine.
 *
 * The program (re-pinned for PJ, `sapp-20261208/dtests/k1/README.md`):
 * ```
 * root():  v = source_must();  u = source();  c = may(u);  w(v);  w(c);
 * w(a):    b.f = a;  r = m(b);
 * m(x):    ret = x.f.g;
 * ```
 * The demand of run 3: `w` has the FLOW entry `a.[any]` and `m` has the FLOW entry `x.[any]` (both rw, seed pairs). The
 * entry of `m` holds the location `x.f.g` that `m` reads, so the demand is consistent with the program.
 * - `w(v)`: the added fact `a.[any-taint](T)/∅` N gives the must start `a.[any-taint]/∅` (ES1d at an rw entry).
 * - `w(c)`: the added fact `a.[any](T)` D gives the STAR start `a.*∕∅` (ES1c at an rw entry).
 * - In `w`, `b.f = a` gives `b.f.[any-taint]/∅` N and `b.f.*∕∅` N. At `r = m(b)` both added facts are strictly below
 *   the entry `x.[any]`: C2 gives the STAR start `x.f.*∕∅` at the first field end and the companion `x.$` (CURRENT;
 *   PJ does not act: no added fact is above an entry). The must added fact gets no must start.
 * - The row of `m` is `x.f.*∕∅ → ret.[ro-any]` D (TR1: a read below the start). The companion has no row at `ret`.
 * - K1: the must added fact `x.f.[any-taint]/∅` N is at the premise `x.f.*∕∅` (`∅ ⊆ ∅`). The result is
 *   `r.[any-taint]/∅` N, not the D reply `r.[rw-any]` D. `m` has no must start, so only the key rule can give this
 *   fact (K12 cannot).
 *
 * The program before the re-pin had `w(a): r = m(a);`, `m(x): ret = x.g;` and the entry `x.f.[any]` of `m`. Its row
 * came from the EA1 start `x.*∕∅` above the entry, which read `x.g` outside the entry region (PJ-S2). PJ gives the
 * start `x.f.*∕∅` inside the entry, and the read of `x.g` has no row. A whole driver run never gives `m` that entry:
 * `m` gets the run-2 B record `ret.*∕∅ → x.g.*∕∅` N instead (`DtestK1Test`, proto/dtest-k1-20261210).
 */
class AnyKindKeyRuleProgramTest {
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val r = AccessPathBase.LocalVar(0)

    /** One observed leaf: the pattern, the layer and the kind (RW for a leaf that is not `[any]`). */
    private data class Leaf(val pattern: Pattern, val layer: Layer, val kind: AnyKind)

    private fun leaves(f: DriverFixtures, facts: Facts): List<Leaf> =
        f.ops.leaves(facts).map { Leaf(it, facts.layer, facts.leafKind(it)) }.toList()

    private fun leaf(base: AccessPathBase, tail: Tail, layer: Layer, kind: AnyKind = AnyKind.RW) =
        Leaf(Pattern(PathFact(base, emptyList(), tail, MarkSlot.STAR), ExclusionSet.Empty), layer, kind)

    private fun call(f: DriverFixtures, method: MethodKey, index: Int, callee: MethodKey,
                     from: AccessPathBase, to: AccessPathBase, back: AccessPathBase) =
        f.program.call(method, index, CallPlan(setOf(from, back), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(from, emptyList(), to, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(ZERO_KEEP, starEdge(ret, emptyList(), back, emptyList()))),
        ), emptyList(), BEFORE, AFTER))

    @Test
    fun `K1 - a must caller fact at the premise of an ro STAR row gives the N must fact in run 3`(): Unit = DriverFixtures().use { f ->
        val p = f.program
        val fld = p.field("f")
        val g = p.field("g")
        val t = MarkSlot.Concrete(p.mark("T"))
        val star = MarkSlot.STAR
        val none = ExclusionSet.Empty

        // m(x): ret = x.f.g;
        val m = p.method("k1 m", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        p.statement(m, 1, StatementSummary(setOf(AccessPathBase.Zero, x, ret), listOf(MicroEdge.of(ZERO_KEEP),
            MicroEdge.of(keepEdge(x)), MicroEdge.of(starEdge(x, listOf(fld, g), ret, emptyList()))), emptyList(), emptyMap()))
        // w(a): b.f = a; r = m(b);
        val b = AccessPathBase.LocalVar(1)
        val w = p.method("k1 w", listOf(listOf(1), listOf(2), listOf(3), emptyList()), 3).key()
        p.statement(w, 1, MicroEdgeBuilder().apply {
            keepZero()
            write(b, listOf(fld), weak = false, values = listOf(x), aliasPaths = emptyList())
        }.build())
        call(f, w, 2, m, b, x, r)
        // root(): v = source_must(); u = source(); c = may(u); w(v); w(c);
        val v = AccessPathBase.LocalVar(0); val c = AccessPathBase.LocalVar(1); val u = AccessPathBase.LocalVar(2)
        val root = p.method("k1 root", listOf(listOf(1), listOf(2), listOf(3), listOf(4), listOf(5), emptyList()), 5).key()
        val mustSource = PathEdge(ZERO_FACT, PathFact(v, emptyList(), Tail.ANY_TAINT, t), none)
        val exactSource = PathEdge(ZERO_FACT, PathFact(u, emptyList(), Tail.EXACT, t), none)
        p.statement(root, 1, f.summary(ZERO_KEEP, mustSource, exactSource))
        p.statement(root, 2, f.summary(ZERO_KEEP, keepEdge(v),
            PathEdge(PathFact(u, emptyList(), Tail.EXACT, t), PathFact(c, emptyList(), Tail.ANY, t), none)))
        call(f, root, 3, w, v, x, AccessPathBase.LocalVar(3))
        call(f, root, 4, w, c, x, AccessPathBase.LocalVar(4))

        val config = p.config(3, roots = listOf(root), demand = listOf(
            root to DemandPattern(ZERO_PATTERN, p.pattern(ret, tail = Tail.ANY, mark = t)),
            w to DemandPattern(p.pattern(x, tail = Tail.ANY, mark = star), p.pattern(ret, tail = Tail.ANY, mark = star)),
            m to DemandPattern(p.pattern(x, tail = Tail.ANY, mark = star), p.pattern(ret, tail = Tail.ANY, mark = star)),
        ), seeds = listOf(Seed.Source(root, p.inst(root, 1), mustSource), Seed.Source(root, p.inst(root, 1), exactSource)))
        assertEquals(Direction.FORWARD, config.direction)
        assertTrue(config.restricted)
        val result = f.run(config, timeout = 20.seconds)
        assertEquals(RunStatus.COMPLETE, result.status)
        fun actor(key: MethodKey) = result.analyzers.single { it.key == key }

        val mustStart = Pattern(PathFact(x, emptyList(), Tail.ANY_TAINT, star), none)   // a.[any-taint]/∅ in w
        val starStart = Pattern(PathFact(x, emptyList(), Tail.STAR, star), none)        // a.*/∅ in w
        val calleeStar = Pattern(PathFact(x, listOf(fld), Tail.STAR, star), none)      // x.f.*/∅ in m
        val companion = Pattern(PathFact(x, emptyList(), Tail.EXACT, star), none)       // x.$ in m

        // The starts of the program (ES1d, ES1c, C2 below an rw entry): the premises that each method processed in run 3.
        // (The run releases the start store of each method at its end.)
        fun startsOf(key: MethodKey) = f.processed.filter { it.run == 3 && it.method == key }
            .flatMap { it.delta.premise.members }.map { it.toPattern() }.toSet()
        val wStarts = startsOf(w)
        assertTrue(mustStart in wStarts && starStart in wStarts, "w: the must start and the STAR start, got $wStarts")
        val mStarts = startsOf(m)
        assertEquals(setOf(calleeStar, companion), mStarts, "m: the STAR start x.f.*/∅ and the companion x.$ only")

        // The row of m: x.f.*/∅ → ret.[ro-any] D. No start of m has an N row at ret.
        val mRows = actor(m).summaries.all().toList()
        fun rowsOf(start: Pattern) = mRows.filter { (pr, _) -> pr == p.ap.initial(start) }.flatMap { leaves(f, it.second) }
        assertTrue(leaf(ret, Tail.ANY, Layer.DEMAND, AnyKind.RO) in rowsOf(calleeStar),
            "m: the row x.f.*/∅ → ret.[ro-any] D, got ${rowsOf(calleeStar)}")
        assertTrue(mRows.flatMap { leaves(f, it.second) }.none { it.pattern.fact.base == ret && it.layer == Layer.NORMAL },
            "m: no N row at ret (so K12 does not apply), got $mRows")

        // K1 at the call in w: the must premise gets r.[any-taint]/∅ N and no D reply at r.
        val wAtR = f.processed.filter { it.run == 3 && it.method == w }.flatMap { row ->
            leaves(f, row.delta.facts).filter { it.pattern.fact.base == r }.map { row.delta.premise to it }
        }.toSet()
        val fromMust = wAtR.filter { it.first == p.ap.initial(mustStart) }.map { it.second }.toSet()
        assertEquals(setOf(leaf(r, Tail.ANY_TAINT, Layer.NORMAL)), fromMust,
            "K1: only r.[any-taint]/∅ N under the must premise (the D reply r.[rw-any] D is replaced); all rows at r: $wAtR")
        // CA1 (cover_at): the STAR premise of w gets r.[ro-any] D from the same row.
        val fromStar = wAtR.filter { it.first == p.ap.initial(starStart) }.map { it.second }.toSet()
        assertTrue(leaf(r, Tail.ANY, Layer.DEMAND, AnyKind.RO) in fromStar,
            "CA1: r.[ro-any] D under the STAR premise, got $fromStar")
    }
}
