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

/** Both fields survive the pass. The previous statement in B4 reads them
 * through a parent and a child of the same access path. */
class PassGroupingSiblingOrderTest {
    @Test
    fun siblingsInOneStageReachTheChild() = checkResult(separateStages = false, parentFirst = true)

    @Test
    fun separateStagesReachTheChild() = checkResult(separateStages = true, parentFirst = true)

    @Test
    fun reversingTheStatementKeepsTheResult() = checkResult(separateStages = false, parentFirst = false)

    private fun checkResult(separateStages: Boolean, parentFirst: Boolean) = DriverFixtures().use { f ->
        val p = f.program
        val root = p.method("main", listOf(listOf(1), listOf(2), listOf(3), listOf(4), emptyList()), 4).key()
        val wrap = p.method("wrap", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        val input = AccessPathBase.LocalVar(0)
        val wrapped = AccessPathBase.LocalVar(1)
        val result = AccessPathBase.LocalVar(2)
        val arg = AccessPathBase.Argument(0)
        val ret = AccessPathBase.Return
        val value = p.field("value")
        val path = listOf(p.field("outer"), p.field("inner"))
        val exclude = ExclusionSet.of(p.field("unrelated"))
        val source = PathEdge(ZERO_FACT, p.pattern(input, listOf(value)).fact, ExclusionSet.Empty)
        p.entry(root, RuleStatement(f.summary(ZERO_KEEP, source), emptyList()))
        p.call(root, 1, CallPlan(setOf(input, wrapped), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(input, emptyList(), arg, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(wrap)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(starEdge(ret, emptyList(), wrapped, emptyList()), ZERO_KEEP))
        ), emptyList(), BEFORE, AFTER))

        val copy = PathEdge(p.pattern(arg, tail = Tail.STAR).fact, p.pattern(ret, path, Tail.STAR).fact, exclude)
        p.statement(wrap, 1, f.summary(copy, ZERO_KEEP))
        val tmp = AccessPathBase.LocalVar(3)
        val left = p.field("left")
        val right = p.field("right")

        // The exact source travels through wrapped.outer.inner.value and tmp.left.
        val parent = starEdge(wrapped, path, tmp, listOf(right)).copy(exclusion = exclude)
        val child = starEdge(wrapped, path + value, tmp, listOf(left)).copy(exclusion = exclude)
        p.statement(root, 2, if (parentFirst) f.summary(parent, child) else f.summary(child, parent))

        // The two backward moves offer tmp.right and tmp.left in that order.
        val siblings = listOf(right, left).map {
            starEdge(tmp, listOf(it), result, emptyList()).copy(exclusion = exclude)
        }
        val stages = siblings.chunked(if (separateStages) 1 else 2).map {
            CallStage.Edges(BEFORE, AFTER, UNRESOLVED, f.summary(*it.toTypedArray()))
        }
        p.call(root, 3, CallPlan(setOf(tmp, result), stages, emptyList(), BEFORE, AFTER))
        val sink = SinkRule(f.rule("result"), listOf(p.pattern(result, tail = Tail.ANY)))
        p.exit(root, 4, ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(sink)), false, emptySet()))

        val driver = IterationDriver(configuredIncreasingLimits(), f.shared, 30.seconds)
        val report = driver.analyze(listOf(root))
        assertEquals(AnalysisEnd(RunStatus.COMPLETE, 5, Direction.FORWARD, EndReason.NO_DEMAND_EDGE), report.end)
        assertEquals(listOf("result" to false), report.entries.map { it.descriptor.rule.id to it.provisional })
    }
}
