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
 * The program:
 * ```
 * root():  v = source_must();  u = source();  c = may(u);  w(v);  w(c);
 * w(a):    r = m(a);
 * m(x):    ret = x.g;
 * ```
 * The demand of run 3: `w` has the FLOW entry `a.[any]` and `m` has the FLOW entry `x.f.[any]` (both rw, seed pairs).
 * - `w(v)`: the added fact `a.[any-taint](T)/∅` N gives the must start `a.[any-taint]/∅` (ES1d at an rw entry).
 * - `w(c)`: the added fact `a.[any](T)` D gives the STAR start `a.*∕∅` (ES1c at an rw entry).
 * - In `w`, `r = m(a)`: the STAR fact `x.*∕∅` N is above the entry `x.f.[any]`, so it gets the start `x.*∕∅` (EA1).
 *   The must fact `x.[any-taint]/∅` N gets the must start `x.f.[any-taint]/∅`, which does not reach `ret`.
 * - The row of `m` is `x.*∕∅ → ret.[ro-any]` D (TR1: a read from above).
 * - K1: the must fact `a.[any-taint]/∅` N of `w` reads that row at `x` (`∅ ⊆ ∅`). The result is
 *   `r.[any-taint]/∅` N, not the D reply `r.[any]` D. The must start of `m` gives no row at `ret`, so only the key rule
 *   can give this fact (K12 cannot).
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

        // m(x): ret = x.g;
        val m = p.method("k1 m", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        p.statement(m, 1, StatementSummary(setOf(AccessPathBase.Zero, x, ret), listOf(MicroEdge.of(ZERO_KEEP),
            MicroEdge.of(keepEdge(x)), MicroEdge.of(starEdge(x, listOf(g), ret, emptyList()))), emptyList(), emptyMap()))
        // w(a): r = m(a);
        val w = p.method("k1 w", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        call(f, w, 1, m, x, x, r)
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
            m to DemandPattern(p.pattern(x, listOf(fld), Tail.ANY, star), p.pattern(ret, tail = Tail.ANY, mark = star)),
        ), seeds = listOf(Seed.Source(root, p.inst(root, 1), mustSource), Seed.Source(root, p.inst(root, 1), exactSource)))
        assertEquals(Direction.FORWARD, config.direction)
        assertTrue(config.restricted)
        val result = f.run(config, timeout = 20.seconds)
        assertEquals(RunStatus.COMPLETE, result.status)
        fun actor(key: MethodKey) = result.analyzers.single { it.key == key }

        val mustStart = Pattern(PathFact(x, emptyList(), Tail.ANY_TAINT, star), none)   // a.[any-taint]/∅ in w
        val starStart = Pattern(PathFact(x, emptyList(), Tail.STAR, star), none)        // a.*/∅ in w, x.*/∅ in m
        val calleeMust = Pattern(PathFact(x, listOf(fld), Tail.ANY_TAINT, star), none)  // x.f.[any-taint]/∅ in m

        // The starts of the program (ES1d, ES1c, EA1): the premises that each method processed in run 3. (The run
        // releases the start store of each method at its end.)
        fun startsOf(key: MethodKey) = f.processed.filter { it.run == 3 && it.method == key }
            .flatMap { it.delta.premise.members }.map { it.toPattern() }.toSet()
        val wStarts = startsOf(w)
        assertTrue(mustStart in wStarts && starStart in wStarts, "w: the must start and the STAR start, got $wStarts")
        val mStarts = startsOf(m)
        assertTrue(starStart in mStarts, "m: the EA1 start x.*/∅, got $mStarts")
        assertTrue(calleeMust in mStarts, "m: the must start x.f.[any-taint]/∅, got $mStarts")

        // The row of m: x.*/∅ → ret.[ro-any] D. The must start of m has no row at ret.
        val mRows = actor(m).summaries.all().toList()
        fun rowsOf(start: Pattern) = mRows.filter { (pr, _) -> pr == p.ap.initial(start) }.flatMap { leaves(f, it.second) }
        assertTrue(leaf(ret, Tail.ANY, Layer.DEMAND, AnyKind.RO) in rowsOf(starStart),
            "m: the row x.*/∅ → ret.[ro-any] D, got ${rowsOf(starStart)}")
        assertTrue(rowsOf(calleeMust).none { it.pattern.fact.base == ret },
            "m: the must start reaches no ret row (so K12 does not apply), got ${rowsOf(calleeMust)}")

        // K1 at the call in w: the must premise gets r.[any-taint]/∅ N and no D reply at r.
        val wAtR = f.processed.filter { it.run == 3 && it.method == w }.flatMap { row ->
            leaves(f, row.delta.facts).filter { it.pattern.fact.base == r }.map { row.delta.premise to it }
        }.toSet()
        val fromMust = wAtR.filter { it.first == p.ap.initial(mustStart) }.map { it.second }.toSet()
        assertEquals(setOf(leaf(r, Tail.ANY_TAINT, Layer.NORMAL)), fromMust,
            "K1: only r.[any-taint]/∅ N under the must premise (the D reply r.[any] D is replaced); all rows at r: $wAtR")
        // CA1 (cover_at): the STAR premise of w gets r.[ro-any] D from the same row.
        val fromStar = wAtR.filter { it.first == p.ap.initial(starStart) }.map { it.second }.toSet()
        assertTrue(leaf(r, Tail.ANY, Layer.DEMAND, AnyKind.RO) in fromStar,
            "CA1: r.[ro-any] D under the STAR premise, got $fromStar")
    }
}
