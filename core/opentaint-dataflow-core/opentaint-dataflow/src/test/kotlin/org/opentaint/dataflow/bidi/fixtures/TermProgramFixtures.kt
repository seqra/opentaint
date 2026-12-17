package org.opentaint.dataflow.bidi.fixtures

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ElementAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import org.opentaint.dataflow.bidi.rebuildHandoff
import kotlin.time.Duration.Companion.seconds

/** The end and the report of one analysis: entries as `rule:C` (confirmed) or `rule:P` (provisional), sorted. */
internal data class ProbeOutcome(val reason: EndReason, val run: Int, val entries: List<String>)

/**
 * The programs of `AcyclicTerminationBaselineTest.nestedSavedReplay` and `RepeatedDemandHiddenRenameTest`, with
 * parameters for the variants of `PjAcyclicEndVariantsTest` (from the program builders of the termination gap search,
 * proto/dtest-term-20261210). Each analysis prints one `TERM_END` line.
 */
internal object TermProgramFixtures {
    data class Nested(
        val name: String,
        val producer: List<String>,
        val read: List<String>,
        val write: List<String>,
        val calls: Int,
        val wrapper: Boolean = true,
        /** The sink pattern on the last local: path and tail (the baseline test: empty path, [any]). */
        val sinkPath: List<String> = emptyList(),
        val sinkTail: Tail = Tail.ANY,
        val producerTail: Tail = Tail.ANY_TAINT,
        /** Two nested wrappers in place of one. */
        val deepWrapper: Boolean = false,
        val lastRun: Int = TERMINATION_BASELINE_LAST_RUN,
    )

    private fun entries(report: Report) =
        report.entries.map { "${it.descriptor.key.ruleId}:${if (it.provisional) "P" else "C"}" }.sorted()

    /** The program of `AcyclicTerminationBaselineTest.run` (no overwrite, no protect), with parameters. */
    fun nested(case: Nested): ProbeOutcome = DriverFixtures().use { f ->
        val p = f.program
        val x = AccessPathBase.Argument(0)
        val result = AccessPathBase.Return
        val temporary = AccessPathBase.LocalVar(0)
        val locals = List(case.calls + 1) { AccessPathBase.LocalVar(it) }
        val mark = MarkSlot.Concrete(p.mark("T"))
        val names = (case.producer + case.read + case.write + case.sinkPath + listOf("f", "g", "h")).distinct()
        names.forEach { p.field(it) }
        fun path(fields: List<String>) = fields.map(p::field)
        fun straight(name: String, exit: Int) =
            p.method(name, List(exit + 1) { if (it == exit) emptyList() else listOf(it + 1) }, exit).key()
        fun call(owner: MethodKey, index: Int, from: AccessPathBase, to: AccessPathBase, callee: MethodKey) {
            p.call(owner, index, CallPlan(setOf(from, to), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(
                    ZERO_KEEP, starEdge(from, emptyList(), x, emptyList()))),
                CallStage.Actions(BOUND, ADDED, emptyList()),
                CallStage.Callees(ADDED, RETURNED, listOf(callee)),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(
                    ZERO_KEEP, starEdge(result, emptyList(), to, emptyList()))),
            ), emptyList(), BEFORE, AFTER))
        }
        val root = straight("entry", case.calls + 1)
        val choose = p.method("choose", listOf(listOf(1), listOf(2, 3), listOf(4), listOf(4),
            listOf(5), listOf(6), emptyList()), 6).key()
        p.statement(choose, 2, MicroEdgeBuilder().apply { read(temporary, x, path(case.read)) }.build())
        p.statement(choose, 3, MicroEdgeBuilder().apply {
            write(temporary, path(case.write), weak = false, values = listOf(x), aliasPaths = emptyList())
        }.build())
        p.statement(choose, 5, MicroEdgeBuilder().apply { move(result, temporary) }.build())
        val callee = if (!case.wrapper) choose else {
            val inner = straight("wrapper", 2).also { call(it, 1, x, result, choose) }
            if (!case.deepWrapper) inner else straight("outer", 2).also { call(it, 1, x, result, inner) }
        }
        p.entry(root, RuleStatement(f.summary(ZERO_KEEP, PathEdge(ZERO_FACT,
            PathFact(locals.first(), path(case.producer), case.producerTail, mark), ExclusionSet.Empty)),
            StatementSummary.EMPTY, emptyList()))
        repeat(case.calls) { call(root, it + 1, locals[it], locals[it + 1], callee) }
        val observer = SinkRule(f.rule("observe"), 0,
            listOf(p.pattern(locals.last(), path(case.sinkPath), tail = case.sinkTail, mark = mark)), emptyList())
        p.exit(root, case.calls + 1, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY,
            listOf(observer)), false, emptySet()))
        val driver = f.driver(HardRunLimitPolicy(IncreasingLimits, case.lastRun), 60.seconds, run1MarkMode = MarkMode.FULL)
        val report = driver.analyze(listOf(root))
        println("TERM_END ${case.name} run=${report.end.run} reason=${report.end.reason} status=${report.end.status} " +
            "entries=${entries(report)} pairsPerRun=${driver.frontiers.joinToString(",") { "${it.run}:${it.demandEdges.values.sum()}" }}")
        ProbeOutcome(report.end.reason, report.end.run, entries(report))
    }

    /** The program of `RepeatedDemandHiddenRenameTest.run` without its barrier asserts.
     * [extra]: the latent rename. [cut]: remove the helper origins from the run-6 hand-off. [uSource], [uSink]: the paths
     * below the depth prefix of the U source and the U sink (the test: bytes.g, f). [extraEdge]: the hidden edge as
     * (from path, to path) at arg/ret (the test: bytes.g -> f). */
    fun rename(extra: Boolean, cut: Boolean, label: String = "rename-extra=$extra-cut=$cut",
               uSource: List<String> = listOf("bytes", "g"), uSink: List<String> = listOf("f"),
               extraEdge: Pair<List<String>, List<String>> = listOf("bytes", "g") to listOf("f")): ProbeOutcome =
        DriverFixtures().use { f ->
            val p = f.program
            val main = p.method("main", listOf(listOf(1),listOf(2),listOf(3),listOf(4),listOf(5),listOf(6),emptyList()),6).key()
            val helper = p.method("helper", listOf(listOf(1),listOf(2),emptyList()),2).key()
            val before = AccessPathBase.LocalVar(0)
            val localP = AccessPathBase.LocalVar(1)
            val localRet = AccessPathBase.LocalVar(2)
            val after = AccessPathBase.LocalVar(3)
            val arg = AccessPathBase.Argument(0)
            val ret = AccessPathBase.Return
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
            val byName = mapOf("bytes" to bytes, "g" to g, "f" to outF, "e" to element) +
                listOf("h", "k").associateWith { p.field(it) }
            fun names(path: List<String>) = path.map { byName.getValue(it) }
            val sourceU = gen(before,depth + names(uSource),Tail.EXACT,u)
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
            val sinkU=SinkRule(f.rule("delayed U sink"),0,listOf(p.pattern(after,depth + names(uSink),mark=u)),emptyList())
            p.exit(main,6,ExitRules(RuleStatement(StatementSummary.EMPTY,StatementSummary.EMPTY,listOf(sinkU)),false,emptySet()))
            val sharedEdges=listOf(
                starEdge(arg,emptyList(),ret,emptyList()),
                starEdge(arg,listOf(bytes),ret,emptyList()),
                starEdge(arg,emptyList(),ret,listOf(bytes)),
                starEdge(arg,listOf(bytes,element),ret,emptyList()),
                starEdge(arg,emptyList(),ret,listOf(bytes,element)))
            val hidden=starEdge(arg,names(extraEdge.first),ret,names(extraEdge.second))
            p.statement(helper,1,summary(*(sharedEdges + if(extra) listOf(hidden) else emptyList()).toTypedArray()))
            var removedOrigins = 0
            val driver = f.driver(IncreasingLimits, budget = 15.seconds, run1MarkMode = MarkMode.FULL,
                guardBarrier = { _, body ->
                    val next = body()
                    if (next !is Next.Run || next.config.index != 6 || !cut) next
                    else {
                        val config = next.config
                        val demand = rebuildHandoff(f, Direction.FORWARD) { origin ->
                            (origin.owner == HandoffOwner(helper)).also { if (it) removedOrigins++ } }
                        Next.Run(RunConfig(config.index, config.fieldLimit, demand, config.records, config.seeds,
                            config.roots, config.disableRun1Statics, config.run1MarkMode, config.fieldLimitSchedule,
                            config.normalTargets))
                    }
                })
            val report = driver.analyze(listOf(main))
            println("TERM_END $label run=${report.end.run} removed=$removedOrigins reason=${report.end.reason} " +
                "entries=${entries(report)} pairsPerRun=${driver.frontiers.joinToString(",") { fr ->
                    "${fr.run}:${fr.demandEdges.entries.joinToString("+") { (m, n) -> "${if (m == main) "main" else "helper"}=$n" }}" }}")
            ProbeOutcome(report.end.reason, report.end.run, entries(report))
        }
}
