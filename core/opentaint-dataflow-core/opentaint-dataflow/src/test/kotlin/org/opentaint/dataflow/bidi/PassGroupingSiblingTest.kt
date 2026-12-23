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

class PassGroupingSiblingTest {
    @Test
    fun siblingsInOneStage() = checkOutput(separateStages = false)

    @Test
    fun siblingsInSeparateStages() = checkOutput(separateStages = true)

    private fun checkOutput(separateStages: Boolean) = DriverFixtures().use { fixture ->
        val p = fixture.program
        val root = p.method("root", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        val middle = p.method("middle", listOf(
            listOf(1), listOf(2), listOf(3, 4, 5), listOf(6), listOf(6), listOf(6), emptyList()
        ), 6).key()
        val x = AccessPathBase.LocalVar(0)
        val arg = AccessPathBase.Argument(0)
        val ret = AccessPathBase.Return
        val f = p.field("f")
        val g = p.field("g")
        val prefix = listOf(p.field("outer"), p.field("inner"))

        p.call(root, 1, CallPlan(setOf(x, arg), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, fixture.summary(keepEdge(arg), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(middle)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, StatementSummary(setOf(ret, x),
                listOf(MicroEdge.of(starEdge(ret, emptyList(), x, emptyList())), MicroEdge.of(ZERO_KEEP)), emptyMap()))
        ), emptyList(), BEFORE, AFTER))
        p.statement(middle, 1, StatementSummary(setOf(arg, x),
            listOf(MicroEdge.of(starEdge(arg, prefix, x, emptyList()))), emptyMap()))

        // The middle branch offers x.f and x.g with the same mark exclusion in B4.
        // Neither sibling covers the other. Only the stage boundary changes.
        fun copy(field: Int) = MicroEdge.of(PathEdge(
            starSide(x, listOf(field)), PathFact(ret, emptyList(), Tail.EXACT, MarkSlot.STAR), ExclusionSet.Empty
        ))
        fun edges(to: CallPoint, moves: List<MicroEdge>) = CallStage.Edges(
            BEFORE, to, UNRESOLVED, StatementSummary(setOf(x, ret), moves, emptyMap())
        )
        val moves = listOf(MicroEdge.of(keepEdge(x)), copy(f), copy(g))
        val stages = moves.chunked(if (separateStages) 1 else moves.size).map { edges(AFTER, it) }
        p.call(middle, 2, CallPlan(setOf(x, ret), stages, emptyList(), BEFORE, AFTER))

        // The two outside branches each read one sibling and exclude U.
        // The middle branch keeps the result from node 2 and excludes T.
        fun clean(from: CallPoint, name: String) = CallStage.Actions(from, AFTER, listOf(
            CleanStep.Clean(Cleaner(ret, null, CleanReach.AT_AND_BELOW, p.mark(name)))
        ))
        fun single(field: Int) = CallPlan(setOf(x, ret), listOf(
            edges(RETURNED, listOf(copy(field))), clean(RETURNED, "U")
        ), emptyList(), BEFORE, AFTER)
        p.call(middle, 4, CallPlan(setOf(ret), listOf(clean(BEFORE, "T")), emptyList(), BEFORE, AFTER))
        p.call(middle, 5, single(f))
        p.call(middle, 3, single(g))

        // V survives both cleaners. The caller must receive demand for the exact source.
        val mark = MarkSlot.Concrete(p.mark("V"))
        val source = PathEdge(ZERO_FACT, p.pattern(arg, prefix + f, Tail.EXACT, mark).fact, ExclusionSet.Empty)
        p.entry(root, RuleStatement(fixture.summary(ZERO_KEEP, source), emptyList()))
        val sink = SinkRule(fixture.rule("output"), listOf(p.pattern(x, tail = Tail.ANY, mark = mark)))
        p.exit(root, 2, ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(sink)), false, emptySet()))

        val driver = IterationDriver(configuredIncreasingLimits(), fixture.shared, 30.seconds)
        val report = driver.analyze(listOf(root))
        assertEquals(AnalysisEnd(RunStatus.COMPLETE, 5, Direction.FORWARD, EndReason.NO_DEMAND_EDGE), report.end)
        assertEquals(listOf("output" to false), report.entries.map { it.descriptor.rule.id to it.provisional })
    }
}
