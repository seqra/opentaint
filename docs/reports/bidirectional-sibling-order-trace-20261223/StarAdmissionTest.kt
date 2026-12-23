package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.RunStatus
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.time.Duration.Companion.seconds

/** No choice, field cut, exclusion or competing demand. Both copies preserve T on value. */
class StarAdmissionTest {
    @Test
    fun copyOnlyT() = checkCopy(allMarks = false)

    @Test
    fun copyAllMarks() = checkCopy(allMarks = true)

    private fun checkCopy(allMarks: Boolean) = DriverFixtures().use { f ->
        val p = f.program
        val graph = listOf(listOf(1), listOf(2), emptyList())
        val root = p.method("main", graph, 2).key()
        val wrap = p.method("wrap", graph, 2).key()
        val input = AccessPathBase.LocalVar(0)
        val wrapped = AccessPathBase.LocalVar(1)
        val arg = AccessPathBase.Argument(0)
        val ret = AccessPathBase.Return
        val value = p.field("value")
        val source = PathEdge(ZERO_FACT, p.pattern(input, listOf(value)).fact, ExclusionSet.Empty)
        p.entry(root, RuleStatement(f.summary(ZERO_KEEP, source), emptyList()))
        p.call(root, 1, CallPlan(setOf(input, wrapped), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(input, emptyList(), arg, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(wrap)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(starEdge(ret, emptyList(), wrapped, emptyList()), ZERO_KEEP))
        ), emptyList(), BEFORE, AFTER))

        // A synthetic subtree copy for T requests a concrete start. An ordinary move uses FLOW.
        val copy = if (allMarks) starEdge(arg, emptyList(), ret, emptyList()) else
            PathEdge(p.pattern(arg, tail = Tail.STAR).fact, p.pattern(ret, tail = Tail.STAR).fact, ExclusionSet.Empty)
        p.statement(wrap, 1, f.summary(copy, ZERO_KEEP))
        val sink = SinkRule(f.rule("result"), listOf(p.pattern(wrapped, tail = Tail.ANY)))
        p.exit(root, 2, ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(sink)), false, emptySet()))

        val driver = IterationDriver(configuredIncreasingLimits(), f.shared, 30.seconds)
        val report = driver.analyze(listOf(root))
        assertEquals(RunStatus.COMPLETE, report.end.status)
        assertEquals(EndReason.NO_DEMAND_EDGE, report.end.reason)
        assertEquals(listOf("result" to false), report.entries.map { it.descriptor.rule.id to it.provisional })
    }
}
