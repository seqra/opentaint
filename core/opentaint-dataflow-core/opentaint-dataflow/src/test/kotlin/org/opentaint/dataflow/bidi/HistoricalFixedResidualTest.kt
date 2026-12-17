package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.fixtures.*
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.*

/** These argued interpreter extensions are deliberately separate from the fb789d0ab Lean domain. */
class HistoricalFixedResidualTest {
    private val ret = AccessPathBase.Return
    private val x = AccessPathBase.LocalVar(0)
    private fun straight(size: Int) = List(size) { if (it + 1 < size) listOf(it + 1) else emptyList() }

    private fun normalFindings(report: Report): Set<HistoricalFinding> = report.entries.mapTo(LinkedHashSet()) {
        HistoricalFinding(it.descriptor.rule, it.descriptor.key.statement)
    }

    @Test
    fun `pre F76 R3 never fabricates a normal STAR read view from a must result with field exclusion`(): Unit = FiniteProgramFixtures().use { f ->
        val t = MarkSlot.Concrete(f.mark("old factory T")); val excluded = f.field("name")
        val premise = ZERO_PATTERN
        val must = Conclusion(PathFact(ret, emptyList(), Tail.ANY_TAINT, t), ExclusionSet.of(excluded), false)
        assertFalse(HistoricalF71.cross(premise, must), "HandoffDefs.CrossK excludes the old any/must result")
        assertNull(HistoricalF71.reverseRecord(premise, must), "ap-history.md F69 amendment R3 rejects nonempty must E")
        val empty = must.copy(exclusion = ExclusionSet.Empty)
        val old = assertNotNull(HistoricalF71.reverseRecord(premise, empty))
        assertEquals(Pattern(empty.fact.copy(tail = Tail.ANY), ExclusionSet.Empty), old.premise)
        assertEquals(Conclusion(ZERO_FACT, ExclusionSet.Empty, false), old.result)
        assertNull(HistoricalF71.reverseRecord(Pattern(empty.fact, ExclusionSet.Empty),
            Conclusion(PathFact(ret, emptyList(), Tail.EXACT, t), ExclusionSet.Empty, false)),
            "The old R3 rule also rejects a must premise")
    }

    @Test
    fun `historical and selected factory paths retain both findings with genuine strong source refinement`(): Unit = DriverFixtures().use { f ->
        val p = f.program
        val root = p.method("historical factory root", straight(9), 8).key()
        val factory = p.method("historical factory", straight(4), 3).key()
        val name = p.field("name"); val email = p.field("email"); val k = p.field("k")
        val path = listOf(p.field("a"), p.field("b"))
        val t = MarkSlot.Concrete(p.mark("factory T")); val u = MarkSlot.Concrete(p.mark("factory U"))
        val sourceT = PathEdge(ZERO_FACT, PathFact(ret, emptyList(), Tail.ANY_TAINT, t), ExclusionSet.Empty)
        val sourceU = PathEdge(ZERO_FACT, PathFact(x, emptyList(), Tail.EXACT, u), ExclusionSet.Empty)
        p.entry(factory, RuleStatement(f.summary(ZERO_KEEP, sourceT, sourceU), emptyList()))
        p.statement(factory, 1, MicroEdgeBuilder().apply { write(ret, listOf(name), false, emptyList(), emptyList()) }.build())
        p.statement(factory, 2, MicroEdgeBuilder().apply { write(ret, listOf(k), false, listOf(x), emptyList()) }.build())
        val returned = AccessPathBase.LocalVar(10); val readT = AccessPathBase.LocalVar(11)
        val readU = AccessPathBase.LocalVar(12); val blocked = AccessPathBase.LocalVar(13)
        val outU = AccessPathBase.Argument(1); val outBlocked = AccessPathBase.Argument(2)
        p.call(root, 1, CallPlan(setOf(returned), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()), CallStage.Callees(ADDED, RETURNED, listOf(factory)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(starEdge(ret, emptyList(), returned, emptyList()), ZERO_KEEP)),
        ), emptyList(), BEFORE, AFTER))
        p.statement(root, 2, MicroEdgeBuilder().apply { read(readT, returned, listOf(email)) }.build())
        p.statement(root, 3, MicroEdgeBuilder().apply { move(ret, readT, path) }.build())
        p.statement(root, 4, MicroEdgeBuilder().apply { read(readU, returned, listOf(k)) }.build())
        p.statement(root, 5, MicroEdgeBuilder().apply { move(outU, readU, path) }.build())
        p.statement(root, 6, MicroEdgeBuilder().apply { read(blocked, returned, listOf(name)) }.build())
        p.statement(root, 7, MicroEdgeBuilder().apply { move(outBlocked, blocked, path) }.build())
        val admittedT = SinkRule(f.rule("historical factory email T"), 0, listOf(p.pattern(ret, path, mark = t)))
        val admittedU = SinkRule(f.rule("historical factory exact k U"), 0, listOf(p.pattern(outU, path, mark = u)))
        val excluded = SinkRule(f.rule("historical factory excluded name"), 0, listOf(p.pattern(outBlocked, path, mark = t)))
        p.exit(root, 8, ExitRules(RuleStatement(StatementSummary.EMPTY,
            listOf(admittedT, admittedU, excluded)), false, emptySet()))
        val limits = listOf(1, 1, 2)
        val old = HistoricalConcreteIteration(p, listOf(root), limits, allowMustSources = true).run()
        val direct = DirectCurrentIteration(p, listOf(root), limits, allowMustSources = true).run()
        val report = f.driver(FixedLimits(limits)).analyze(listOf(root))
        val expected = mapOf(HistoricalFinding(admittedT.rule, p.inst(root, 8)) to HistoricalState.CONFIRMED,
            HistoricalFinding(admittedU.rule, p.inst(root, 8)) to HistoricalState.CONFIRMED)
        val label = "F69 refined must/E plus F71 concrete hand-off, prior to F76 record views; ap-history.md F69 amendment R3"
        assertEquals(expected, old.findings, label)
        assertEquals(expected.mapValues { HistoricalState.DEMAND }, direct.findings, label)
        assertEquals(expected.keys, normalFindings(report), "Both actual source paths must reach rooted NORMAL terminals: $label")
        assertEquals(listOf(1, 2, 3), old.runs.map { it.index }, label)
        assertTrue(old.runs[1].observation.initials.any { it.method == factory && it.initial.fact.base != AccessPathBase.Zero },
            "A non-reversible must/E record forces old backward callee analysis")
        assertContains(old.runs[1].observation.sourceHits, ObservedSourceHit(factory, factory.statement, sourceT))
        assertContains(old.runs[1].handOff.seeds, Seed.Source(factory, factory.statement, sourceT))
        val eligible = direct.runs[0].observation.rawSummaries.filter {
            !it.conclusion.demand && it.premise.size == 1
        }.map { RawRecord(it.method, org.opentaint.dataflow.bidi.ap.Direction.FORWARD,
            it.premise.single(), it.conclusion) }.toSet()
        assertEquals(eligible, direct.runs[0].handOff.records.toSet(), "Retain eligible NORMAL singleton summaries")
        assertTrue(direct.runs[1].observation.initials.any { it.method == factory && it.initial.fact.base != AccessPathBase.Zero })
        val hits = setOf(ObservedSourceHit(factory, factory.statement, sourceT),
            ObservedSourceHit(factory, factory.statement, sourceU))
        assertEquals(hits, direct.runs[1].observation.sourceHits)
        val sourceSeeds = setOf(Seed.Source(factory, factory.statement, sourceT),
            Seed.Source(factory, factory.statement, sourceU))
        assertEquals(sourceSeeds, direct.runs[1].handOff.seeds.toSet())
        val selectedSourceSeeds = f.configs[2].seeds.at(factory, factory.statement).toSet()
        assertContains(selectedSourceSeeds, Seed.Source(factory, factory.statement, sourceT),
            "T lost NORMAL status at the run-1 field writes and still needs a source permission")
        assertTrue(sourceSeeds.containsAll(selectedSourceSeeds))
        val run1Factory = f.results[0].analyzers.single { it.key == factory }
        assertTrue(run1Factory.summaries.all().any { (premise, facts) ->
            premise.isZero && facts.layer == Layer.NORMAL && f.ops.leaves(facts).any { leaf ->
                leaf.fact == PathFact(ret, listOf(k), Tail.EXACT, u) && leaf.exclusion == ExclusionSet.Empty
            }
        }, "The frozen run-1 result already contains NORMAL ZERO -> ret.k/U")
        val nativeU = f.configs[1].records.byEntry(factory, ZERO_PATTERN).filter {
            it.direction == org.opentaint.dataflow.bidi.ap.Direction.FORWARD && it.premise.isZero
        }.toList()
        assertTrue(nativeU.any { record -> record.conclusion.layer == Layer.NORMAL &&
            f.ops.leaves(record.conclusion).any { leaf ->
                leaf.fact == PathFact(ret, listOf(k), Tail.EXACT, u) && leaf.exclusion == ExclusionSet.Empty
            }
        }, "The selected FULL run-1 persists the exact ZERO -> ret.k/U source effect")
        assertTrue(f.results[2].recordCrossings > 0, "Saved source effects are applied before the current demand gate")
        assertTrue(f.processed.any { processed ->
            processed.run == 3 && processed.method == root && processed.delta.facts.layer == Layer.NORMAL &&
                f.ops.leaves(processed.delta.facts).any { it.fact == PathFact(returned, listOf(k), Tail.EXACT, u) }
        }, "The saved U source effect reaches the caller in run-3; no new U source seed is required")
        assertEquals(direct.runs.map { it.index }, f.configs.map { it.index })
        for ((offset, config) in f.configs.withIndex()) {
            val actualSeeds = listOf(root, factory).flatMap { key -> p.programMethod(key).successors.indices.flatMap { n ->
                config.seeds.at(key, p.inst(key, n))
            } }.toSet()
            if (config.index == 3) {
                assertContains(actualSeeds, Seed.Source(factory, factory.statement, sourceT))
                assertTrue(direct.runs[offset].inputs.seeds.toSet().containsAll(actualSeeds),
                    "FULL native U replay can remove the older reference's U source permission")
            } else assertEquals(direct.runs[offset].inputs.seeds.toSet(), actualSeeds,
                "Exact selected incoming seeds at run ${offset + 1}")
        }
        assertTrue(direct.runs[0].observation.rawSummaries.any { it.method == factory && it.conclusion ==
            Conclusion(PathFact(ret, emptyList(), Tail.ANY_TAINT,
                MarkSlot.Concrete(f.manager.marks.group(f.manager.marks.groupOf(t.mark)))), ExclusionSet.Empty, true) })
        assertTrue(direct.runs[2].observation.rawSummaries.any { it.method == factory && it.conclusion ==
            Conclusion(PathFact(ret, emptyList(), Tail.ANY_TAINT, t), ExclusionSet.of(intArrayOf(name, k)), false) })
        assertTrue(old.runs[0].observation.rawSummaries.any { it.method == factory && it.conclusion ==
            Conclusion(PathFact(ret, emptyList(), Tail.ANY_TAINT, t), ExclusionSet.of(intArrayOf(name, k)), false) })
        assertTrue(old.runs[2].observation.rawSummaries.any { it.method == factory && it.conclusion.fact.base == ret &&
            it.conclusion.fact.tail == Tail.ANY_TAINT }, "The genuine source seed permits the old forward source again")
    }
}
