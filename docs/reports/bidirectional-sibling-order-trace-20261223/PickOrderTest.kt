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

/** Opt-in reproducer. Both branch orders must confirm the same observation. */
class PickOrderTest {
    @Test
    fun rightThenLeft() = checkOrder(rightFirst = true)

    @Test
    fun leftThenRight() = checkOrder(rightFirst = false)

    @Test
    fun allMarksWithOriginalExclusions() = checkBothOrders(Copy.ALL_MARKS, excludeField = true)

    @Test
    fun allMarksWithoutExclusions() = checkBothOrders(Copy.ALL_MARKS, excludeField = false)

    @Test
    fun exactValueWithoutExclusions() = checkBothOrders(Copy.VALUE_T, excludeField = false)

    private enum class Copy { SUBTREE_T, ALL_MARKS, VALUE_T }

    private fun checkBothOrders(copyKind: Copy, excludeField: Boolean) {
        checkOrder(true, copyKind, excludeField)
        checkOrder(false, copyKind, excludeField)
    }

    private fun checkOrder(
        rightFirst: Boolean, copyKind: Copy = Copy.SUBTREE_T, excludeField: Boolean = true
    ) = DriverFixtures().use { f ->
        val p = f.program
        val graph = listOf(listOf(1), listOf(2), listOf(3), listOf(4, 5), listOf(6), listOf(6), emptyList())
        val root = p.method("main", graph, 6).key()
        val wrap = p.method("wrap", listOf(listOf(1), listOf(2), emptyList()), 2).key()
        val input = AccessPathBase.LocalVar(0)
        val wrapped = AccessPathBase.LocalVar(1)
        val result = AccessPathBase.LocalVar(2)
        val arg = AccessPathBase.Argument(0)
        val ret = AccessPathBase.Return
        val value = p.field("value")
        val path = listOf(p.field("outer"), p.field("inner"))
        val exclude = if (excludeField) ExclusionSet.of(p.field("unrelated")) else ExclusionSet.Empty
        val source = PathEdge(ZERO_FACT, p.pattern(input, listOf(value)).fact, ExclusionSet.Empty)
        p.entry(root, RuleStatement(f.summary(ZERO_KEEP, source), emptyList()))
        p.call(root, 1, CallPlan(setOf(input, wrapped), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(input, emptyList(), arg, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(wrap)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(starEdge(ret, emptyList(), wrapped, emptyList()), ZERO_KEEP))
        ), emptyList(), BEFORE, AFTER))

        val copy = when (copyKind) {
            Copy.SUBTREE_T -> PathEdge(p.pattern(arg, tail = Tail.STAR).fact, p.pattern(ret, path, Tail.STAR).fact, exclude)
            Copy.ALL_MARKS -> starEdge(arg, emptyList(), ret, path).copy(exclusion = exclude)
            Copy.VALUE_T -> PathEdge(p.pattern(arg, listOf(value)).fact, p.pattern(ret, path + value).fact, ExclusionSet.Empty)
        }
        p.statement(wrap, 1, f.summary(copy, ZERO_KEEP))
        val tmp = AccessPathBase.LocalVar(3)
        val left = p.field("left")
        val right = p.field("right")

        // The exact source travels through wrapped.outer.inner.value and tmp.left.
        val parent = starEdge(wrapped, path, tmp, listOf(right)).copy(exclusion = exclude)
        val child = starEdge(wrapped, path + value, tmp, listOf(left)).copy(exclusion = exclude)
        p.statement(root, 2, f.summary(keepEdge(wrapped), parent))
        p.statement(root, 3, f.summary(keepEdge(wrapped), child))

        // Inline pick. The fixture explores both arms of the unknown condition.
        val fields = if (rightFirst) listOf(right, left) else listOf(left, right)
        for ((i, field) in fields.withIndex()) {
            val move = starEdge(tmp, listOf(field), result, emptyList()).copy(exclusion = exclude)
            p.statement(root, 4 + i, f.summary(move))
        }
        val sink = SinkRule(f.rule("result"), listOf(p.pattern(result, tail = Tail.ANY)))
        p.exit(root, 6, ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(sink)), false, emptySet()))

        val driver = IterationDriver(configuredIncreasingLimits(), f.shared, 30.seconds)
        val report = driver.analyze(listOf(root))
        assertEquals(AnalysisEnd(RunStatus.COMPLETE, 5, Direction.FORWARD, EndReason.NO_DEMAND_EDGE), report.end)
        assertEquals(listOf("result" to false), report.entries.map { it.descriptor.rule.id to it.provisional })
    }
}
