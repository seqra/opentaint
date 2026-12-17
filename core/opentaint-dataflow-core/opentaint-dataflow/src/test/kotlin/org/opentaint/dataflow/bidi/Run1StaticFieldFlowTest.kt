package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.fixtures.addRootZero
import org.junit.jupiter.api.Disabled
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.SeedIndex
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.interp.*
import kotlin.test.*

/** Run-1 FIELD flows through static fields. */
class Run1StaticFieldFlowTest {
    private fun config(f: MethodAnalysisFixtures) = RunConfig(
        1, 1, null, f.records, SeedIndex.EMPTY, listOf(f.key))

    private fun operation(f: MethodAnalysisFixtures, index: Int = 0) =
        OperationId(FormKey(FormOwner(), f.key.method, f.key, f.inst(index)))

    private fun field(f: MethodAnalysisFixtures) =
        listOf(f.manager.accessors.index(ClassStaticAccessor("C")), f.field("f"))

    private fun actor(f: MethodAnalysisFixtures) = f.core(
        config(f), localFactory = MethodLocalServicesFactory(::RunMethodLocalServices),
        callFactory = MethodCallServicesFactory(::RunMethodCallServices))

    private fun writes(f: MethodAnalysisFixtures, edge: PathEdge, at: Int = 0) = MicroEdgeBuilder().apply {
        keepZero(); edge(edge)
        staticOperation(StaticOperation.Write(operation(f, at), Pattern(edge.to, ExclusionSet.Empty), edge))
    }.buildStage()

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (builds GROUP selector facts; FULL rejects them); reported")
    @Test fun `a static field write and a later read keep the flow`() {
        MethodAnalysisFixtures().use { f ->
            val path = field(f)
            val source = PathEdge(ZERO_FACT, f.run1Pattern(STATIC, path).fact, ExclusionSet.Empty)
            f.statement(0, writes(f, source))
            val read = starEdge(STATIC, path, AccessPathBase.Return, emptyList())
            f.statement(1, MicroEdgeBuilder().apply {
                keepZero(); edge(read)
                staticOperation(StaticOperation.Read(operation(f, 1), read))
            }.buildStage())
            val core = actor(f)
            core.addRootZero(); f.drain(core, quantum = 1)
            val summaries = core.summaries.all().toList()
            assertTrue(summaries.any { (_, facts) -> facts.base == STATIC })
            assertTrue(summaries.any { (premise, facts) -> premise.members.any { it.base == STATIC } &&
                facts.base == AccessPathBase.Return })
        }
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (builds GROUP selector facts; FULL rejects them); reported")
    @Test fun `a configured source on a static field read injects its local source fact`() {
        MethodAnalysisFixtures().use { f ->
            val id = RuleOccurrenceId(operation(f).form, RuleKind.FIELD_SOURCE, 0)
            val source = PathEdge(ZERO_FACT, f.run1Pattern(AccessPathBase.Return).fact, ExclusionSet.Empty)
            val read = starEdge(STATIC, field(f), AccessPathBase.Return, emptyList())
            f.statement(0, MicroEdgeBuilder().apply {
                keepZero(); edge(read); keep(AccessPathBase.Return)
                sourceEdge(source, ActionId(id, ActionRole.SOURCE, 0))
                staticOperation(StaticOperation.Read(operation(f), read))
            }.buildStage())
            f.statement(1, StatementSummary.identities(listOf(AccessPathBase.Zero, AccessPathBase.Return)))
            val core = actor(f)
            core.addRootZero(); f.drain(core)
            assertTrue(core.summaries.all().any { (_, facts) -> facts.base == AccessPathBase.Return })
        }
    }

    @Test fun `ordinary field overwrite behavior and static read assignment kills`() {
        MethodAnalysisFixtures().use { f ->
            val x = AccessPathBase.Argument(0)
            val overwritten = f.field("f"); val other = f.field("g")
            val summary = MicroEdgeBuilder().apply {
                write(x, listOf(overwritten), weak = false, values = emptyList(), aliasPaths = emptyList())
            }.buildStage()
            val initial = f.manager.initial(f.pattern(x, tail = Tail.STAR, mark = MarkSlot.STAR))
            val cases = listOf(emptyList(), listOf(overwritten), listOf(other))
            val core = actor(f)
            val results = cases.map { path ->
                val input = f.fact(x, path, Tail.STAR, MarkSlot.STAR)
                buildList {
                    core.applier.statement(summary, initial, input,
                        Place(f.inst(0), statementEdge = true, sources = false), sink = { _, facts -> add(facts) })
                }
            }
            assertTrue(results[0].isNotEmpty())
            assertTrue(results[0].all { it.layer == Layer.DEMAND })
            assertTrue(results[1].isEmpty())
            assertTrue(results[2].all { it.layer == Layer.NORMAL })
            val lhs = AccessPathBase.LocalVar(0)
            val read = MicroEdgeBuilder().apply { read(lhs, STATIC, field(f)) }.buildStage()
            val out = arrayListOf<Facts>()
            actor(f).applier.statement(read, f.manager.zero, f.run1Fact(lhs),
                Place(f.inst(0), statementEdge = true, sources = false), sink = { _, facts -> out += facts })
            assertTrue(out.isEmpty(), "The static read overwrites its lhs")
        }
    }
}
