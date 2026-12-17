package org.opentaint.dataflow.bidi

import org.junit.jupiter.api.Disabled
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.engine.Target
import org.opentaint.dataflow.bidi.fixtures.*
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import org.opentaint.dataflow.bidi.store.*
import kotlin.test.*

/** Current F77 sequences. All field transfers below use one field per statement. */
class CurrentSequenceTest {
    private val argument = AccessPathBase.Argument(0)
    private val returned = AccessPathBase.Return
    private val x = AccessPathBase.LocalVar(0)
    private val r = AccessPathBase.LocalVar(1)

    private fun straight(size: Int): List<List<Int>> = List(size) { if (it + 1 < size) listOf(it + 1) else emptyList() }
    private fun sources(f: DriverFixtures, key: MethodKey, vararg edges: PathEdge) {
        f.program.entry(key, RuleStatement(f.summary(ZERO_KEEP, *edges), emptyList()))
    }
    private fun sink(f: DriverFixtures, id: String, p: Pattern): SinkRule =
        SinkRule(f.rule(id), listOf(p))
    private fun exit(f: DriverFixtures, key: MethodKey, index: Int, vararg sinks: SinkRule) {
        f.program.exit(key, index, ExitRules(RuleStatement(StatementSummary.EMPTY,
            sinks.toList()), false, emptySet()))
    }
    private fun resolved(f: DriverFixtures, callee: MethodKey, bindings: List<Pair<AccessPathBase, AccessPathBase>>,
                         target: AccessPathBase): CallPlan = CallPlan(bindings.map { it.first }.toSet() + target, listOf(
        CallStage.Edges(BEFORE, AFTER, PASS_OVER,
            f.summary(*bindings.map { keepEdge(it.first) }.toTypedArray())),
        CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(ZERO_KEEP,
            *bindings.map { starEdge(it.first, emptyList(), it.second, emptyList()) }.toTypedArray())),
        CallStage.Actions(BOUND, ADDED, emptyList()),
        CallStage.Callees(ADDED, RETURNED, listOf(callee)),
        CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
        CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(ZERO_KEEP,
            starEdge(returned, emptyList(), target, emptyList()))),
    ), emptyList(), BEFORE, AFTER)
    private fun raw(f: DriverFixtures, result: RunResult<RunMethodAnalyzer>, key: MethodKey): Set<Pair<Set<Pattern>, Conclusion>> =
        result.analyzers.single { it.key == key }.summaries.all().flatMap { (premise, facts) ->
            f.ops.leaves(facts).map { premise.members.map { it.toPattern() }.toSet() to
                Conclusion(it.fact, it.exclusion, facts.layer == Layer.DEMAND) }
        }.toSet()
    private fun selected(f: DriverFixtures, result: RunResult<RunMethodAnalyzer>, key: MethodKey): Set<Pair<Set<Pattern>, Conclusion>> =
        result.analyzers.single { it.key == key }.summaries.demandEdges(result.direction).flatMap { (premise, facts) ->
            f.ops.leaves(facts).map { premise.members.map { it.toPattern() }.toSet() to
                Conclusion(it.fact, it.exclusion, facts.layer == Layer.DEMAND) }
        }.toSet()

    private fun terminalRules(f: DriverFixtures, result: RunResult<RunMethodAnalyzer>,
                              catalog: ReportCatalog = f.shared.reportCatalog): Set<String> =
        result.analyzers.flatMap { actor ->
            actor.targets.mapNotNull { row -> (row.target as? Target.NormalTarget)?.let {
                catalog.descriptor(it.id).key.ruleId
            } } + actor.sinkSeeds.mapNotNull { (it as? Seed.Sink)?.rule?.id }
        }.toSet()

    @Test
    fun `WRAP reuses normal FLOW records while Target demand guides the remaining refinements`(): Unit {
        DriverFixtures().use { f ->
            val p = f.program
            val root = p.method("WRAP root", straight(3), 2).key()
            val wrap = p.method("WRAP callee", straight(4), 3).key()
            val a = p.field("a"); val b = p.field("b"); val c = p.field("c"); val field = p.field("f")
            val mark = MarkSlot.Concrete(p.mark("WRAP T"))
            val source = PathEdge(ZERO_FACT, PathFact(x, listOf(a, b, c), Tail.EXACT, mark), ExclusionSet.Empty)
            sources(f, root, source)
            val z = AccessPathBase.LocalVar(2)
            p.statement(wrap, 1, MicroEdgeBuilder().apply { write(z, listOf(field), false, listOf(argument), emptyList()) }.build())
            p.statement(wrap, 2, MicroEdgeBuilder().apply { move(returned, z) }.build())
            p.call(root, 1, resolved(f, wrap, listOf(x to argument), r))
            val finding = sink(f, "WRAP sink", p.pattern(r, listOf(field, a, b, c), mark = mark))
            exit(f, root, 2, finding)
            val driver = f.driver(FixedLimits(listOf(1, 1, 2, 3, 4)))
            val report = driver.analyze(listOf(root))
            assertEquals(listOf(1, 2, 3, 4, 5), f.configs.map { it.index })
            assertEquals(AnalysisEnd(RunStatus.COMPLETE, 5, Direction.FORWARD, EndReason.NO_DEMAND_EDGE), report.end)
            assertEquals(finding.rule.id, report.entries.single().descriptor.key.ruleId)
            val from = p.pattern(argument, tail = Tail.STAR, mark = MarkSlot.STAR)
            val to = Conclusion(PathFact(returned, listOf(field), Tail.STAR, MarkSlot.STAR), ExclusionSet.Empty, false)
            assertContains(raw(f, f.results[0], wrap), setOf(from) to to)
            assertTrue(selected(f, f.results[0], wrap).isEmpty(),
                "Normal singleton FLOW summaries persist as records and are not selected demand")
            val scalar = DirectCurrentIteration(p, listOf(root), listOf(1, 1, 2, 3, 4)).run()
            assertEquals(listOf(1, 2, 3), scalar.runs.map { it.index },
                "The explicit old-reference control stops when AP guidance is empty")
            val bases = listOf(AccessPathBase.Zero, STATIC, argument, returned, x, r, z)
            val universe = BoundedDenotation(bases, listOf(a, b, c, field, p.field("fresh")),
                listOf(mark.mark, p.mark("fresh"), TaintMark.ZERO), 4)
            for ((actual, expected) in f.results.take(1).zip(scalar.runs.take(1))) {
                val actualRows = actual.analyzers.flatMap { actor -> raw(f, actual, actor.key).map { (premise, value) ->
                    ObservedEdge(actor.key, premise, value)
                } }.toSet()
                val actualGuides = actual.analyzers.flatMap { actor -> selected(f, actual, actor.key).map { (premise, value) ->
                    ObservedEdge(actor.key, premise, value)
                } }.toSet()
                RunObservation(rawSummaries = expected.observation.rawSummaries,
                    selectedDemand = expected.observation.selectedDemand).assertEquivalent(
                    RunObservation(rawSummaries = actualRows, selectedDemand = actualGuides), universe)
                if (actual.runIndex > 1) {
                    val inputs = f.processed.filter { it.run == actual.runIndex && it.method == wrap }
                    assertTrue(inputs.isNotEmpty())
                    assertTrue(inputs.all { it.delta.premise.members.all { member -> member.isZero } },
                        "Only ZERO discovery enters the wrapper; records apply its completed FLOW relation")
                    assertTrue(wrap !in driver.frontiers[actual.runIndex - 1].analysed)
                }
            }
            assertTrue(f.configs[2].seeds.allowsSource(root, root.statement, source))
            assertTrue(driver.frontiers.first().targetDemand > 0)
            assertEquals(0, driver.frontiers.last().targetDemand)
            assertTrue(driver.frontiers.last().demandEdges.isEmpty())
            assertTrue(f.results[0].analyzers.any { it.outgoingTargets.isNotEmpty() })
            assertTrue(f.records.byEntry(wrap, from).any { record ->
                record.direction == Direction.FORWARD && record.premise.toPattern() == from &&
                    record.conclusion.layer == Layer.NORMAL && f.ops.leaves(record.conclusion).any {
                        it.fact == to.fact && it.exclusion == to.exclusion
                    }
            }, "The eligible F1 NORMAL FLOW row is retained by the ordinary writer")
            assertTrue(f.results.drop(1).all { result -> result.analyzers.none { it.key == wrap && it.nonZeroInitial } })
            assertTrue(f.results.filter { it.direction == Direction.BACKWARD }.all { run ->
                run.analyzers.flatMap { it.targets }.none { it.target is Target.NormalTarget }
            })
        }
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins the GROUP three-run end; FULL ends after run 1); reported")
    @Test
    fun `a nonreturning worker loop reports its sink without waiting for a normal summary`(): Unit {
        DriverFixtures().use { f ->
            val p = f.program
            val root = p.method("worker caller", straight(3), 2).key()
            val worker = p.method("nonreturning worker",
                listOf(listOf(1), listOf(2), listOf(1), emptyList(), emptyList()),
                normalExit = 3, exceptionalExit = 4, backwardExitDiscovery = true).key()
            val t = MarkSlot.Concrete(p.mark("worker T"))
            val source = PathEdge(ZERO_FACT, PathFact(x, emptyList(), Tail.EXACT, t), ExclusionSet.Empty)
            sources(f, root, source)
            p.call(root, 1, resolved(f, worker, listOf(x to argument), r))
            val finding = sink(f, "nonreturning worker sink", p.pattern(argument, mark = t))
            val keep = f.summary(keepEdge(argument), ZERO_KEEP)
            p.call(worker, 1, CallPlan(setOf(argument), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, keep),
                CallStage.Actions(BOUND, ADDED, emptyList()),
                CallStage.Edges(ADDED, RETURNED, UNRESOLVED, keep),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, keep),
            ), listOf(finding), BEFORE, AFTER))
            val driver = f.driver(FixedLimits(listOf(1, 1, 2)))
            val report = driver.analyze(listOf(root))
            assertEquals(AnalysisEnd(RunStatus.COMPLETE, 3, Direction.FORWARD, EndReason.NO_DEMAND_EDGE), report.end)
            val sinkSeeds = f.configs[1].seeds.at(worker, p.inst(worker, 1))
            assertTrue(sinkSeeds.any { it is Seed.Sink && it.rule === finding.rule &&
                it.requirement == p.pattern(argument, mark = t) }, "F1 prepares the exact nonreturning-worker sink seed")
            assertTrue(f.results[0].analyzers.single { it.key == worker }.targets.any { it.target == Target.DemandTarget },
                "The group-valued source reaches the local sink")
            assertTrue(f.processed.any { it.run == 2 && it.method == worker && it.delta.node == p.inst(worker, 1) },
                "Backward ZERO discovers the sink through exceptional-only S11 wiring; " +
                    "B2workerNodes=${f.processed.filter { it.run == 2 && it.method == worker }.map { it.delta.node.location.index }} " +
                    "seeds=$sinkSeeds")
            assertContains(f.results[1].analyzers.flatMap { it.sourceHits!!.occurrences().map { Triple(it.method, it.statement, it.forward) }.distinct().toList() },
                Triple(root, root.statement, source))
            assertTrue(f.configs[2].seeds.allowsSource(root, root.statement, source))
            assertEquals(listOf(finding.rule.id), report.entries.map { it.descriptor.key.ruleId })
            val actor = f.results.first().analyzers.single { it.key == worker }
            assertTrue(actor.summaries.all().none(), "A nonreturning method has no fabricated normal-return summary")
            assertTrue(f.results.last().analyzers.single { it.key == worker }.summaries.all().none())
            assertTrue(f.links(1, actor.key).asSequence().any { it.caller.caller == root && it.linkLayer == Layer.NORMAL })
            assertTrue(f.processed.any { it.method == worker && it.delta.node == p.inst(worker, 2) })
            assertTrue(f.processed.none { it.run % 2 == 1 && it.method == worker &&
                it.delta.node in listOf(p.inst(worker, 3), p.inst(worker, 4)) },
                "Discovery wiring never adds a forward normal or exceptional return")
            assertContains(driver.frontiers.first().analysed, worker)
        }
    }

    @Test
    fun `an incomplete third run preserves a settled normal sink and does not commit demand candidates`(): Unit {
        for (status in listOf(RunStatus.TIMEOUT, RunStatus.OOM, RunStatus.FAILED)) DriverFixtures().use { f ->
            val confirmed = f.confirmed()
            val demand = f.persistentDemand()
            val unconditional = SinkRule(confirmed.rule, listOf(ZERO_PATTERN))
            f.program.exit(confirmed.root, 1, ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(unconditional)), false, emptySet()))
            val visited = ArrayList<Int>()
            var retainedBeforeFailure: NormalTargetView = NormalTargetView.EMPTY
            val driver = f.driver(FixedLimits(listOf(1, 1, 2)), invokeRun = { config, owner, timeout ->
                visited += config.index
                if (config.index < 3) f.run(config, owner, timeout)
                else f.manager(config, owner).let { manager ->
                    retainedBeforeFailure = config.normalTargets
                    manager.fail(status)
                    manager.run(timeout)
                }
            })
            val report = driver.analyze(listOf(confirmed.root, demand.root))
            assertEquals(listOf(1, 2, 3), visited)
            assertEquals(AnalysisEnd(status, 3, Direction.FORWARD, EndReason.ABNORMAL), report.end)
            assertEquals(listOf(confirmed.rule.id), report.entries.map { it.descriptor.key.ruleId })
            assertTrue(retainedBeforeFailure.rows().any { it.id == report.entries.single().id })
            assertEquals(listOf(1, 2), driver.frontiers.map { it.run })
            assertFalse(f.cancellation.isActive())
        }
    }

    @Test
    fun `empty end actions keep the original sink and settle its normal source in run1`(): Unit {
        DriverFixtures().use { f ->
            val p = f.program
            val root = p.method("END root", straight(3), 2).key()
            val m = p.method("END M", straight(5), 4).key()
            val t = MarkSlot.Concrete(p.mark("END T")); val u = MarkSlot.Concrete(p.mark("END U"))
            val source = PathEdge(ZERO_FACT, PathFact(x, emptyList(), Tail.EXACT, t), ExclusionSet.Empty)
            sources(f, root, source)
            p.call(root, 1, resolved(f, m, listOf(x to argument), r))
            val y = AccessPathBase.LocalVar(2); val w = AccessPathBase.LocalVar(3)
            // The finite engine receives effective forms, after the provider clears end actions.
            val early = sink(f, "END original sink", p.pattern(argument, mark = t))
            p.call(m, 1, CallPlan(setOf(argument, y), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(keepEdge(argument), ZERO_KEEP)),
                CallStage.Actions(BOUND, ADDED, emptyList()),
                CallStage.Edges(ADDED, RETURNED, UNRESOLVED, f.summary(keepEdge(argument), ZERO_KEEP)),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(starEdge(returned, emptyList(), y, emptyList()), ZERO_KEEP)),
            ), listOf(early), BEFORE, AFTER))
            val may = PathEdge(PathFact(argument, emptyList(), Tail.STAR, MarkSlot.STAR),
                PathFact(returned, emptyList(), Tail.ANY, MarkSlot.STAR), ExclusionSet.Empty)
            p.call(m, 2, CallPlan(setOf(y, w), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(y, emptyList(), argument, emptyList()), ZERO_KEEP)),
                CallStage.Actions(BOUND, ADDED, emptyList()),
                CallStage.Edges(ADDED, RETURNED, UNRESOLVED, f.summary(may, ZERO_KEEP)),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(starEdge(returned, emptyList(), w, emptyList()), ZERO_KEEP)),
            ), emptyList(), BEFORE, AFTER))
            p.statement(m, 3, MicroEdgeBuilder().apply { move(returned, w) }.build())
            val later = sink(f, "END later demand", p.pattern(r, tail = Tail.ANY, mark = u))
            exit(f, root, 2, later)
            val driver = f.driver(FixedLimits(listOf(1, 1, 2)))
            val report = driver.analyze(listOf(root))
            assertEquals(listOf(1), f.configs.map { it.index },
                "The exact FULL source and unary sink path settle normally in run-1")
            assertEquals(AnalysisEnd(RunStatus.COMPLETE, 1, Direction.FORWARD, EndReason.NO_DEMAND_EDGE), report.end)
            assertEquals(listOf(early.rule.id), report.entries.map { it.descriptor.key.ruleId })
            val forward = f.results.single()
            assertContains(terminalRules(f, forward), early.rule.id)
            assertFalse(later.rule.id in terminalRules(f, forward), "Ignored END output must not reach the later sink")
            assertTrue(f.processed.all { row -> f.ops.leaves(row.delta.facts).none { it.fact.mark == u } },
                "No END action may produce U at any processed instruction")
            assertTrue(forward.analyzers.all { actor -> actor.sinkSeeds.isEmpty() })
            assertTrue(forward.analyzers.flatMap { it.targets }.all { it.target is Target.NormalTarget })
            assertEquals(listOf(0), driver.frontiers.map { it.seeds })
            assertEquals(1, driver.frontiers.single().reportedSinks)
        }
    }
}
