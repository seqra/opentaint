package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.fixtures.StartAudit
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds

/**
 * T-START of the `[any]` kinds implementation proposal: A-START (no start has an `[any]` tail).
 *
 * The audit is [StartAudit]. The fixture ports of the engine tests (DriverFixtures, CurrentModeFixtures,
 * ProductionSchedule, MethodAnalysisFixtures and the tests that make a RunManager) send each start and each processed
 * premise through it, and `StartAuditExtension` fails each test that made a start with an `[any]` tail. This class
 * shows that the audit finds such a start, and that it sees the starts of each run of a program that sends `[any]` facts
 * to calls.
 */
class AnyKindStartAuditTest {
    @Test
    fun `the audit stops on a start with an ANY tail and accepts the other tails`() {
        val fx = StoreFixtures()
        val m = fx.manager
        for (tail in listOf(Tail.EXACT, Tail.STAR, Tail.ANY_TAINT))
            StartAudit.start("probe", fx.method, m.initial(AccessPathBase.Argument(0), null, tail, ExclusionSet.Empty, MarkSlot.STAR))
        val any = m.initial(AccessPathBase.Argument(0), null, Tail.ANY, ExclusionSet.Empty, MarkSlot.STAR)
        assertFailsWith<AssertionError> { StartAudit.start("probe", fx.method, any) }
        assertFailsWith<AssertionError> {
            StartAudit.initials("probe", fx.method, listOf(AdmittedInitial(any, Layer.DEMAND)))
        }
        assertFailsWith<AssertionError> { StartAudit.premise("probe", fx.method, any) }
        // Remove the probe violations, so that the extension does not fail this test.
        assertEquals(3, StartAudit.takeViolations().size)
    }

    private fun call(f: DriverFixtures, method: MethodKey, index: Int, callee: MethodKey,
                     from: AccessPathBase, to: AccessPathBase, back: AccessPathBase) =
        f.program.call(method, index, CallPlan(setOf(from, back), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(from, emptyList(), to, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK,
                f.summary(ZERO_KEEP, starEdge(AccessPathBase.Return, emptyList(), back, emptyList()))),
        ), emptyList(), BEFORE, AFTER))

    /**
     * root(): v = source_must(); u = source(); c = may(u); w(v); w(c);
     * w(a):   r = m(a); sink(r.[any](T));
     * m(x):   ret = x.g;
     * The `[any]` facts `c.[any](T)` (root), `ret.[any]` (m) and `r.[any]` (w) reach calls and exits in each run.
     */
    @Test
    fun `the driver runs of a program with ANY facts at calls make no start with an ANY tail`(): Unit = DriverFixtures().use { f ->
        val p = f.program
        val g = p.field("g")
        val t = MarkSlot.Concrete(p.mark("T"))
        val none = ExclusionSet.Empty
        val x = AccessPathBase.Argument(0)
        val ret = AccessPathBase.Return
        val r = AccessPathBase.LocalVar(0)
        val m = p.method("t-start m", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        p.statement(m, 1, StatementSummary(setOf(AccessPathBase.Zero, x, ret), listOf(MicroEdge.of(ZERO_KEEP),
            MicroEdge.of(keepEdge(x)), MicroEdge.of(starEdge(x, listOf(g), ret, emptyList()))), emptyList(), emptyMap()))
        val w = p.method("t-start w", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        call(f, w, 1, m, x, x, r)
        val sink = SinkRule(f.rule("t-start sink"), 0, listOf(p.pattern(r, tail = Tail.ANY, mark = t)), emptyList())
        p.exit(w, 2, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(sink)), false, emptySet()))
        val v = AccessPathBase.LocalVar(0); val c = AccessPathBase.LocalVar(1); val u = AccessPathBase.LocalVar(2)
        val root = p.method("t-start root", listOf(listOf(1), listOf(2), listOf(3), listOf(4), listOf(5), emptyList()), 5).key()
        p.statement(root, 1, f.summary(ZERO_KEEP, PathEdge(ZERO_FACT, PathFact(v, emptyList(), Tail.ANY_TAINT, t), none),
            PathEdge(ZERO_FACT, PathFact(u, emptyList(), Tail.EXACT, t), none)))
        p.statement(root, 2, f.summary(ZERO_KEEP, keepEdge(v),
            PathEdge(PathFact(u, emptyList(), Tail.EXACT, t), PathFact(c, emptyList(), Tail.ANY, t), none)))
        call(f, root, 3, w, v, x, AccessPathBase.LocalVar(3))
        call(f, root, 4, w, c, x, AccessPathBase.LocalVar(4))

        val before = StartAudit.checked
        val report = f.driver(FixedLimits(listOf(1, 1, 2, 2, 3)), 30.seconds).analyze(listOf(root))
        assertTrue(StartAudit.takeViolations().isEmpty(), "A-START")
        assertTrue(report.end.run >= 3, "The program needs a forward restricted run: ${report.end}")
        assertTrue(StartAudit.checked > before, "The audit examined the starts of the runs")
        // The audit sees the starts of each run: each run processes deltas whose premise has a start (not ZERO).
        for (run in 1..3) assertTrue(f.processed.any { it.run == run && it.delta.premise.members.any { !it.isZero } },
            "run $run processed a premise with a start")
        // The `[any]` facts reach the calls: the caller facts at the calls in the forward runs include `[any]` leaves.
        for (run in listOf(1, 3)) assertTrue(f.processed.any { row -> row.run == run &&
            f.ops.leaves(row.delta.facts).any { it.fact.tail == Tail.ANY } }, "run $run has [any] facts")
    }
}
