package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.ap.ExclusionSet
import org.opentaint.dataflow.bidi.driver.EndReason
import org.opentaint.dataflow.bidi.driver.FixedLimits
import org.opentaint.dataflow.bidi.engine.RunStatus
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.*
import kotlin.time.Duration.Companion.seconds

/**
 * The form of OWASP `Thing2.doSomething`: `return new StringBuilder(x).toString()` with a propagator on `toString`. The
 * propagator resets the mark of its result position, so each mark that stays in a field of the result is protected.
 *
 *     root:  a = source(); r = mid(a); observe(r.<read>)
 *     mid:   return wrap(x)
 *     wrap:  r = x or {c: x}; reset T at r; return r
 *
 * A concrete STAR entry starts `wrap` in DEMAND (RT1), so `mid` gets each protected flow in both layers. The NORMAL row
 * must cover the DEMAND row at the hand-off (HZ1); otherwise `mid` demands the same flow in each round.
 */
class ResetHandoffConvergenceTest {
    private fun run(tails: List<Tail>, read: List<String>, reset: Boolean): Pair<Int, Int> = DriverFixtures().use { f ->
        val p = f.program
        val x = AccessPathBase.Argument(0)
        val ret = AccessPathBase.Return
        val a = AccessPathBase.LocalVar(0)
        val r = AccessPathBase.LocalVar(1)
        val t = MarkSlot.Concrete(p.mark("T"))
        fun line(name: String, exit: Int) =
            p.method(name, List(exit + 1) { if (it == exit) emptyList() else listOf(it + 1) }, exit).key()
        fun call(owner: MethodKey, at: Int, from: AccessPathBase, to: AccessPathBase, callee: MethodKey) =
            p.call(owner, at, CallPlan(setOf(from, to), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(ZERO_KEEP, starEdge(from, emptyList(), x, emptyList()))),
                CallStage.Actions(BOUND, ADDED, emptyList()),
                CallStage.Callees(ADDED, RETURNED, listOf(callee)),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(ZERO_KEEP, starEdge(ret, emptyList(), to, emptyList()))),
            ), emptyList(), BEFORE, AFTER))
        val root = line("root", 2)
        val mid = line("mid", 1)
        val wrap = line("wrap", 2)
        p.entry(root, RuleStatement(f.summary(ZERO_KEEP, *tails.map {
            PathEdge(ZERO_FACT, PathFact(a, emptyList(), it, t), ExclusionSet.Empty) }.toTypedArray()), emptyList()))
        call(root, 1, a, r, mid)
        call(mid, 0, x, ret, wrap)
        p.statement(wrap, 0, MicroEdgeBuilder().apply { read(r, x, emptyList()) }.build())
        val keep = f.summary(ZERO_KEEP, keepEdge(ret))
        p.call(wrap, 1, CallPlan(setOf(r, ret), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(ZERO_KEEP,
                starEdge(r, emptyList(), ret, emptyList()), starEdge(r, emptyList(), ret, listOf(p.field("c"))))),
            CallStage.Actions(BOUND, ADDED, if (reset)
                listOf(CleanStep.Clean(Cleaner(ret, null, CleanReach.EXACT, t.mark))) else emptyList()),
            CallStage.Edges(ADDED, RETURNED, UNRESOLVED, keep),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, keep),
        ), emptyList(), BEFORE, AFTER))
        p.exit(root, 2, ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(SinkRule(f.rule("observe"),
            listOf(p.pattern(r, read.map(p::field), tail = Tail.ANY, mark = t))))), false, emptySet()))
        val report = f.driver(FixedLimits(List(15) { maxOf(1, it) }), 20.seconds).analyze(listOf(root))
        assertEquals(RunStatus.COMPLETE, report.end.status)
        assertEquals(EndReason.NO_DEMAND_EDGE, report.end.reason, "acyclic code ends with no demand")
        report.end.run to report.entries.count { !it.provisional }
    }

    @Test fun `demand for a protected flow ends when the flow is normal`() {
        for ((tails, read) in listOf(
            listOf(Tail.ANY_TAINT) to listOf("c"),
            listOf(Tail.ANY_TAINT) to listOf("c", "c"),
            listOf(Tail.EXACT, Tail.ANY_TAINT) to emptyList(),
            listOf(Tail.EXACT, Tail.ANY_TAINT) to listOf("c"),
            listOf(Tail.EXACT, Tail.ANY_TAINT) to listOf("c", "c"),
        )) {
            assertEquals(5 to 1, run(tails, read, reset = true), "$tails $read")
        }
    }

    @Test fun `control without the reset`() {
        for (read in listOf(listOf("c"), listOf("c", "c"))) {
            val (end, confirmed) = run(listOf(Tail.ANY_TAINT), read, reset = false)
            assertEquals(1, confirmed, "$read")
            assertTrue(end <= 5, "$read ends in run $end")
        }
    }
}
