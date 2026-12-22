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

class PassGroupingReportTest {
    @Test
    fun `a child followed by its parent still reaches the result in one pass`() {
        checkResult(separateStages = true)
        checkResult(separateStages = false)
    }

    private fun checkResult(separateStages: Boolean) {
        DriverFixtures().use { f ->
            val p = f.program
            val root = p.method("main", listOf(listOf(1), listOf(2), listOf(3), emptyList()), 3).key()
            val wrap = p.method("wrap", listOf(listOf(1), listOf(2), emptyList()), 2).key()
            val input = AccessPathBase.LocalVar(0)
            val wrapped = AccessPathBase.LocalVar(1)
            val result = AccessPathBase.LocalVar(2)
            val arg = AccessPathBase.Argument(0)
            val ret = AccessPathBase.Return
            val value = p.field("value")
            val path = listOf(p.field("outer"), p.field("inner"))
            val exclude = ExclusionSet.of(p.field("unrelated"))

            // The marked input field maps to wrapped.outer.inner.value. The first
            // two forward runs cut this path. The next one can keep all three fields.
            val source = PathEdge(ZERO_FACT, p.pattern(input, listOf(value)).fact, ExclusionSet.Empty)
            p.entry(root, RuleStatement(f.summary(ZERO_KEEP, source), emptyList()))
            val bindIn = starEdge(input, emptyList(), arg, emptyList())
            val bindBack = starEdge(ret, emptyList(), wrapped, emptyList())
            p.call(root, 1, CallPlan(setOf(input, wrapped), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(bindIn, ZERO_KEEP)),
                CallStage.Actions(BOUND, ADDED, emptyList()),
                CallStage.Callees(ADDED, RETURNED, listOf(wrap)),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(bindBack, ZERO_KEEP))
            ), emptyList(), BEFORE, AFTER))
            val copy = PathEdge(p.pattern(arg, tail = Tail.STAR).fact, p.pattern(ret, path, Tail.STAR).fact, exclude)
            p.statement(wrap, 1, f.summary(copy, ZERO_KEEP))

            // Backward delivery of the child creates the entry for arg.value.
            // A parent STAR alone cannot admit that exact field in the next run.
            val child = starEdge(wrapped, path + value, result, emptyList()).copy(exclusion = exclude)
            val parent = starEdge(wrapped, path, result, emptyList()).copy(exclusion = exclude)
            fun pass(vararg edges: PathEdge) = CallStage.Edges(BEFORE, AFTER, UNRESOLVED, f.summary(*edges))
            val stages = if (separateStages) listOf(pass(child), pass(parent)) else listOf(pass(child, parent))
            p.call(root, 2, CallPlan(setOf(wrapped, result), stages, emptyList(), BEFORE, AFTER))
            val sink = SinkRule(f.rule("result"), listOf(p.pattern(result, tail = Tail.ANY)))
            p.exit(root, 3, ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(sink)), false, emptySet()))

            val report = IterationDriver(configuredIncreasingLimits(), f.shared, 30.seconds).analyze(listOf(root))
            assertEquals(RunStatus.COMPLETE, report.end.status)
            assertEquals(listOf("result" to false), report.entries.map { it.descriptor.rule.id to it.provisional },
                "separateStages=$separateStages")
        }
    }
}
