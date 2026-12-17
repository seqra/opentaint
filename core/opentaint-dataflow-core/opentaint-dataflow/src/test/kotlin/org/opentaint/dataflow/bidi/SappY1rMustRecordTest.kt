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
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.seconds

/**
 * Row R10 of the examples table of the summary application (from proto/sapp-gate-20261209 a4c3c5afd and
 * proto/pj-y1r-20261210; sapp-20261208/table/table.md; Lean `ApSpec.SappExamples.sapp_r10_*`): a TAINT STAR caller
 * leaf strictly above the must premise (concrete mark) of a saved same-direction record. K8
 * (spec/summary-application.md §3.1, L7) reads the record from above.
 *
 * One restricted forward run (run 3).
 * ```
 * root():  u = src();          u.$(T) N under ZERO
 *          c = may(u);         c.[any](T) D
 *          k(c);               BIND_IN c.* -> p.*
 * k(p):    r1 = m(p);          BIND_IN p.* -> x.*;  BIND_BACK ret.* -> r1.*
 *                              (k has the entry p.[any](T), kind rw: C2 gives the start p.*(T)/∅ D)
 * m(x):    ret = x;            (no entry: C2 gives no start; m is not analyzed in run 3)
 * record of m (FORWARD, N):    x.f.[any-taint](T) -> ret.[any-taint](T)
 * ```
 * The caller leaf at `m` is `x.*(T)/∅` D. The record premise `x.f` lies strictly below it (BELOW). The leaf is D, not
 * N: a TAINT STAR fact comes only from a C2 start (D); a source cannot have a STAR TAINT target (`CompiledEdge`), and a
 * STAR edge keeps the tail of the fact it moves.
 */
class SappY1rMustRecordTest {
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val u = AccessPathBase.LocalVar(0)
    private val c = AccessPathBase.LocalVar(2)
    private val r1 = AccessPathBase.LocalVar(4)
    private val none = ExclusionSet.Empty
    private val star = MarkSlot.STAR

    private data class Leaf(val base: AccessPathBase, val path: List<Int>, val tail: Tail, val mark: MarkSlot,
                            val exclusion: ExclusionSet, val layer: Layer, val kind: AnyKind)

    private fun call(f: DriverFixtures, method: MethodKey, index: Int, callee: MethodKey,
                     from: AccessPathBase, back: AccessPathBase) =
        f.program.call(method, index, CallPlan(setOf(from, back), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(from, emptyList(), x, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(ZERO_KEEP, starEdge(ret, emptyList(), back, emptyList()))),
        ), emptyList(), BEFORE, AFTER))

    @Test
    fun `R10 - TAINT STAR leaf above a saved must-premise record`() = DriverFixtures().use { f ->
        val p = f.program
        val t = MarkSlot.Concrete(p.mark("T"))
        val fld = p.field("f")
        // m(x): ret = x;
        val m = p.method("r10 m", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        p.statement(m, 1, StatementSummary(setOf(AccessPathBase.Zero, x, ret), listOf(MicroEdge.of(ZERO_KEEP),
            MicroEdge.of(keepEdge(x)), MicroEdge.of(starEdge(x, emptyList(), ret, emptyList()))), emptyList(), emptyMap()))
        // k(p): r1 = m(p);
        val k = p.method("r10 k", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        call(f, k, 1, m, x, r1)
        // root(): u = src(); c = may(u); k(c);
        val root = p.method("r10 root", listOf(listOf(1), listOf(2), listOf(3), listOf(4), emptyList()), 4).key()
        val su = PathEdge(ZERO_FACT, PathFact(u, emptyList(), Tail.EXACT, t), none)
        p.statement(root, 1, f.summary(ZERO_KEEP, su))
        p.statement(root, 2, f.summary(ZERO_KEEP, PathEdge(su.to, PathFact(c, emptyList(), Tail.ANY, t), none)))
        call(f, root, 3, k, c, AccessPathBase.LocalVar(1))
        val premise = p.ap.initial(p.pattern(x, listOf(fld), Tail.ANY_TAINT, t))
        val record = p.record(m, Direction.FORWARD, premise,
            listOf(Conclusion(PathFact(ret, emptyList(), Tail.ANY_TAINT, t), none, false)))
        val config = p.config(3, roots = listOf(root), demand = listOf(
            root to DemandPattern(ZERO_PATTERN, p.pattern(ret, tail = Tail.ANY, mark = t)),
            k to DemandPattern(p.pattern(x, tail = Tail.ANY, mark = t), p.pattern(ret, tail = Tail.ANY, mark = star))),
            records = listOf(m to record),
            seeds = listOf(Seed.Source(root, p.inst(root, 1), su)))
        val result = f.run(config, timeout = 20.seconds)

        fun at(method: MethodKey, base: AccessPathBase) = f.processed.filter { it.run == 3 && it.method == method }
            .flatMap { row ->
                f.ops.leaves(row.delta.facts).filter { it.fact.base == base }.map {
                    Leaf(base, it.fact.path, it.fact.tail, it.fact.mark, it.exclusion, row.delta.facts.layer,
                        row.delta.facts.leafKind(it))
                }.toList()
            }.toSet()
        val kStart = at(k, x)
        val atR1 = at(k, r1)
        val mProcessed = f.processed.filter { it.run == 3 && it.method == m }

        // The reads of the caller leaf `x.*(T)/∅` D at `m`, and the lanes of nativeRecordLanes.
        val leaf = f.manager.factsOf(PathFact(x, emptyList(), Tail.STAR, t), none, Layer.DEMAND)
        val direct = f.ops.satisfying(leaf, premise, config.mode, record = true)
        val mayInput = f.ops.mayInputs(leaf, premise.toPattern()).single().second
        val opposite = f.ops.satisfying(mayInput, premise, config.mode, record = true)
        val current = f.ops.satisfying(leaf, premise, config.mode)
        val lanes = opposite?.let { nativeRecordLanes(f.ops, config.mode, it, premise) }.orEmpty()
        fun show(v: Facts?) = v?.let { s -> f.ops.leaves(s).map { it.toString() }.toList() }
        println("SAPPR10 status=${result.status}\n" +
            "  k start=$kStart\n  r1=$atR1\n  m processed=${mProcessed.size}\n" +
            "  leaf=${show(direct)} mayInput=${show(opposite)} CURRENT=${show(current)}\n" +
            "  lanes(mayInput)=${lanes.map { show(it.actual) to it.pendingDemotion }}")

        assertEquals(RunStatus.COMPLETE, result.status)
        // The caller leaf: the start `x.*(T)/∅` D of `k` (C2 at the entry `x.[any](T)`, kind rw). `m` has no start.
        assertEquals(setOf(Leaf(x, emptyList(), Tail.STAR, t, none, Layer.DEMAND, AnyKind.RW)), kStart)
        assertEquals(0, mProcessed.size)
        // RR1: the saved read of the STAR leaf selects nothing; its MAY input `x.[ro-any](T)` D is selected (the read
        // from above); CURRENT selects nothing. The MAY input is an `[any]` leaf above the must premise, so the CURRENT
        // read selects it and it is the definite lane (the role form had it in the pending lane: the same result,
        // implementation proposal IV.2).
        assertNull(direct)
        assertNotNull(opposite)
        assertNull(current)
        assertEquals(listOf(false), lanes.map { it.pendingDemotion })
        // K8: the record is read from above; the result is the same D fact as in the role form.
        assertEquals(setOf(Leaf(r1, emptyList(), Tail.ANY, t, none, Layer.DEMAND, AnyKind.RW)), atR1)
    }
}
