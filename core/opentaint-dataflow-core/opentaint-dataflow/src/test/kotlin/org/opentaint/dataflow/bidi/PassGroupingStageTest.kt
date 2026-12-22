package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.store.DemandStore
import org.opentaint.dataflow.bidi.store.DetachedStaticCallGraph
import org.opentaint.dataflow.bidi.store.FrozenStaticCompletion
import kotlin.test.*

class PassGroupingStageTest {
    private val x = AccessPathBase.Argument(0)

    @Test fun `each pass and alias input preserves all seven siblings in both directions`() {
        for (kind in listOf(StageKind.UNRESOLVED, StageKind.ALIASES, StageKind.BIND_BACK))
            for (run in listOf(1, 2, 3, 6)) checkDispatch(kind, run)
    }

    @Test fun `inherited B2 entries keep the original visits`() {
        checkDispatch(StageKind.UNRESOLVED, 2, completion = true)
    }

    private fun checkDispatch(kind: StageKind, run: Int, completion: Boolean = false) {
        MethodAnalysisFixtures().use { f ->
            val ap = f.manager
            val fields = (1..7).map { f.field("f$it") }
            val edges = fields.map {
                MicroEdge.of(if (run % 2 == 1) starEdge(x, emptyList(), x, listOf(it))
                    else starEdge(x, listOf(it), x, emptyList()))
            }
            val pass = CallStage.Edges(BEFORE, AFTER, kind, StatementSummary(setOf(x), edges, emptyMap()))
            // Two equal stages have distinct continuations. Each sees both inputs separately.
            f.call(1, CallPlan(setOf(x), listOf(pass, pass.copy()), emptyList(), BEFORE, AFTER))
            val config = if (!completion) f.config(run) else {
                val graph = DetachedStaticCallGraph.copyOf(mapOf(f.key.method to emptySet()), ap.cancellation)
                val snapshot = FrozenStaticCompletion.Builder(ap, graph).build()
                f.config(run, demand = DemandStore.Builder(ap).apply { withCompletion(snapshot) }.build())
            }
            lateinit var calls: RunMethodCallServices
            val core = f.core(config, callFactory = MethodCallServicesFactory {
                RunMethodCallServices(it).also { service -> calls = service }
            })
            repeat(2) {
                val input = if (run == 1) f.run1Fact() else f.fact()
                calls.process(EdgeDelta(ap.zero, f.inst(1), input))
            }
            val cuts = f.cuts.filter { it.first == Cut.CALL }.map { it.second }
            val expected = fields.map { listOf(it) }.toSet()
            assertEquals(expected, methodEntries(f.ops, core.edges.edgesAt(f.inst(1))).map { it.second.fact.path }.toSet())
            // The four inputs must retain their own paths even when two stages are equal.
            val visits = cuts.flatMap { f.ops.leaves(it).map { p -> p.fact.path } }.groupingBy { it }.eachCount()
            assertEquals(expected.associateWith { 4 }, visits, "$kind in run $run")
            if (completion) assertEquals(28, cuts.size)
        }
    }
}
