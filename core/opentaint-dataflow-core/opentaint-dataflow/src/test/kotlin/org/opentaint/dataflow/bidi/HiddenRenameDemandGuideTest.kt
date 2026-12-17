package org.opentaint.dataflow.bidi

import org.junit.jupiter.api.Test
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ElementAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.ap.ExclusionSet
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.*
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import org.opentaint.dataflow.bidi.store.*
import kotlin.test.*
import kotlin.time.Duration.Companion.seconds

/** Two programs have the same FLOW guide and different uses of it. Since the [any] kinds the U route no longer needs
 * the run-6 guide: the cut keeps the delayed U sink. With PJ (spec summary-application §2.3, no IA1/IA3) the guide is
 * no longer repeated: the run-3 row `arg.* -> ret.bytes.[wo-any] D` (an IA1 row: the start `arg.*` under the pair of the
 * deeper entry `arg.bytes`, cut at the NZ5c budget 1 of the exit `ret.*`) goes, so the run-4 guide has two pairs, and
 * the demand moves one field deeper per B/F pair (run 6: below `ret.bytes`). The reports do not change. */
class HiddenRenameDemandGuideTest {
    @Test
    fun `the reports do not need the run-6 guide with or without the latent rename`() {
        val common = setOf("common T sink")
        assertEquals(common, run(extra = false, cut = false))
        assertEquals(common, run(extra = false, cut = true))
        assertEquals(common + "delayed U sink", run(extra = true, cut = false))
        // DV-K, ES1 (spec any-kinds §6, §4.1): the U sink is reported at run 11 with and without the run-6 guide.
        assertEquals(common + "delayed U sink", run(extra = true, cut = true))
    }

    private fun run(extra: Boolean, cut: Boolean): Set<String> = DriverFixtures().use { f ->
        val p = f.program
        val main = p.method("main", listOf(listOf(1),listOf(2),listOf(3),listOf(4),listOf(5),listOf(6),emptyList()),6).key()
        val helper = p.method("helper", listOf(listOf(1),listOf(2),emptyList()),2).key()
        val before = AccessPathBase.LocalVar(0)
        val localP = AccessPathBase.LocalVar(1)
        val localRet = AccessPathBase.LocalVar(2)
        val after = AccessPathBase.LocalVar(3)
        val arg = AccessPathBase.Argument(0)
        val ret = AccessPathBase.Return
        // Declare exactly the same vocabulary in both worlds, before adding any edge.
        val bytes = p.field("bytes")
        val element = f.manager.accessors.index(ElementAccessor)
        val g = p.field("g")
        val outF = p.field("f")
        val depth = (1..8).map { p.field("d$it") }
        val t = MarkSlot.Concrete(p.mark("T"))
        val u = MarkSlot.Concrete(p.mark("U"))
        fun summary(vararg edges: PathEdge) = f.summary(*edges)
        fun gen(base: AccessPathBase, path: List<Int>, tail: Tail, mark: MarkSlot) =
            PathEdge(ZERO_FACT, PathFact(base,path,tail,mark),ExclusionSet.Empty)
        val sourceU = gen(before,depth + listOf(bytes,g),Tail.EXACT,u)
        p.entry(main,RuleStatement(summary(ZERO_KEEP,sourceU),StatementSummary.EMPTY,emptyList()))
        p.statement(main,1,summary(starEdge(before,depth,localP,emptyList())))
        val sourceT = gen(localP,emptyList(),Tail.ANY_TAINT,t)
        p.call(main,2,CallPlan(setOf(localP),listOf(
            CallStage.Edges(BEFORE,BOUND,BIND_IN,summary(keepEdge(localP),ZERO_KEEP)),
            CallStage.Edges(BOUND,ADDED,SOURCES,summary(keepEdge(localP),ZERO_KEEP,sourceT)),
            CallStage.Edges(ADDED,AFTER,BIND_BACK,summary(keepEdge(localP),ZERO_KEEP))
        ),emptyList(),BEFORE,AFTER))
        p.call(main,3,CallPlan(setOf(localP,localRet),listOf(
            CallStage.Edges(BEFORE,BOUND,BIND_IN,summary(starEdge(localP,emptyList(),arg,emptyList()),ZERO_KEEP)),
            CallStage.Actions(BOUND,ADDED,emptyList()),
            CallStage.Callees(ADDED,RETURNED,listOf(helper)),
            CallStage.Actions(RETURNED,REWRITTEN,emptyList()),
            CallStage.Edges(REWRITTEN,AFTER,BIND_BACK,summary(starEdge(ret,emptyList(),localRet,emptyList()),ZERO_KEEP))
        ),emptyList(),BEFORE,AFTER))
        val sinkT=SinkRule(f.rule("common T sink"),0,listOf(p.pattern(localRet,mark=t)),emptyList())
        p.call(main,4,CallPlan(setOf(localRet),listOf(
            CallStage.Edges(BEFORE,BOUND,BIND_IN,summary(keepEdge(localRet),ZERO_KEEP)),
            CallStage.Actions(BOUND,ADDED,emptyList()),
            CallStage.Edges(ADDED,RETURNED,UNRESOLVED,summary(keepEdge(localRet),ZERO_KEEP)),
            CallStage.Actions(RETURNED,REWRITTEN,emptyList()),
            CallStage.Edges(REWRITTEN,AFTER,BIND_BACK,summary(keepEdge(localRet),ZERO_KEEP))
        ),listOf(sinkT),BEFORE,AFTER))
        p.statement(main,5,summary(keepEdge(localRet),starEdge(localRet,emptyList(),after,depth)))
        val sinkU=SinkRule(f.rule("delayed U sink"),0,listOf(p.pattern(after,depth + outF,mark=u)),emptyList())
        p.exit(main,6,ExitRules(RuleStatement(StatementSummary.EMPTY,StatementSummary.EMPTY,listOf(sinkU)),false,emptySet()))
        val sharedEdges=listOf(
            starEdge(arg,emptyList(),ret,emptyList()),
            starEdge(arg,listOf(bytes),ret,emptyList()),
            starEdge(arg,emptyList(),ret,listOf(bytes)),
            starEdge(arg,listOf(bytes,element),ret,emptyList()),
            starEdge(arg,emptyList(),ret,listOf(bytes,element)))
        val hidden=starEdge(arg,listOf(bytes,g),ret,listOf(outF))
        p.statement(helper,1,summary(*(sharedEdges + if(extra) listOf(hidden) else emptyList()).toTypedArray()))
        fun guide(entry: List<Int>, exit: List<Int>) = DemandPattern(p.pattern(ret,entry,tail=Tail.ANY,mark=MarkSlot.STAR),
            p.pattern(arg,exit,tail=Tail.STAR,mark=MarkSlot.STAR))
        // PJ: the run-4 guide is (ret.[any], arg.bytes.*) and (ret.bytes.[any], arg.bytes.*); the head also had
        // (ret.bytes.[any], arg.*) from the IA1 row. The latent rename adds (ret.f.[any], arg.bytes.*).
        val run4 = setOf(guide(emptyList(), listOf(bytes)), guide(listOf(bytes), listOf(bytes))) +
            if (extra) setOf(guide(listOf(outF), listOf(bytes))) else emptySet()
        // Run 6: the guide one field deeper, the same in both programs.
        val run6 = setOf(guide(listOf(bytes, element), listOf(bytes)), guide(listOf(bytes, element), listOf(bytes, element)),
            guide(listOf(bytes, bytes), listOf(bytes, element)))
        var repeatedHandoffs = 0
        var removedOrigins = 0
        val driver = f.driver(IncreasingLimits, budget = 15.seconds, run1MarkMode = MarkMode.FULL,
            guardBarrier = { _, body ->
                val next = body()
                if (next !is Next.Run || next.config.index !in listOf(4, 6)) next
                else {
                    val config = next.config
                    val rows = checkNotNull(config.demand).explicitRows(helper).toSet()
                    assertEquals(if (config.index == 4) run4 else run6, rows)
                    repeatedHandoffs++
                    if (!cut || config.index == 4) next
                    else {
                        val demand = rebuildHandoff(f, Direction.FORWARD) { origin ->
                            // The whole repeated guide: every helper origin of the run-6 hand-off.
                            val drop = origin.owner == HandoffOwner(helper)
                            if (drop) removedOrigins++
                            drop
                        }
                        assertTrue(demand.explicitRows(helper).isEmpty())
                        Next.Run(RunConfig(config.index, config.fieldLimit, demand, config.records, config.seeds,
                            config.roots, config.disableRun1Statics, config.run1MarkMode, config.fieldLimitSchedule,
                            config.normalTargets))
                    }
                }
            })
        val report = driver.analyze(listOf(main))
        // PJ: helper D edges 2 (3 with the rename) at run 3, 3 at run 5 (head: 3 and 3; 4 and 7 with the rename).
        for ((run, edges) in listOf(3 to if (extra) 3 else 2, 5 to 3)) {
            val frontier = driver.frontiers.single { it.run == run }
            assertEquals(mapOf(main to 1, helper to edges), frontier.demandEdges)
        }
        assertEquals(2, repeatedHandoffs)
        assertEquals(if (!cut) 0 else 2, removedOrigins)
        assertEquals(RunStatus.COMPLETE, report.end.status)
        assertEquals(EndReason.NO_DEMAND_EDGE, report.end.reason)
        assertEquals(11, report.end.run)
        return report.entries.map { entry ->
            assertFalse(entry.provisional)
            entry.descriptor.key.ruleId
        }.toSet()
    }
}
