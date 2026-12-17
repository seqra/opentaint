package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.engine.gen
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.interp.StatementSummary
import org.opentaint.dataflow.bidi.interp.MicroEdge
import org.opentaint.dataflow.bidi.interp.ZERO_FACT
import org.opentaint.dataflow.bidi.interp.keepEdge
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*

class MethodWorkTest {
    @Test fun `cancellation during final publication prevents completed work`(): Unit {
        MethodAnalysisFixtures().use { f ->
            val core = f.core()
            core.emitAfter(f.manager.zero, f.inst(2), f.fact())
            f.onPublish = { _, _ -> f.cancellation.cancel() }
            assertFailsWith<Cancellation.Cancelled> { core.work(10) }
            assertEquals(1, f.publications.size)
        }
    }

    @Test fun `GEN checks cancellation on a skipped candidate after its previous output`(): Unit {
        MethodAnalysisFixtures().use { f ->
            val core = f.core()
            val target = PathFact(AccessPathBase.Return, emptyList(), Tail.EXACT, MarkSlot.Concrete(f.mark("T")))
            val source = MicroEdge.of(PathEdge(ZERO_FACT, target, ExclusionSet.Empty))
            val skipped = MicroEdge.of(keepEdge(AccessPathBase.Argument(0)))
            var outputs = 0
            assertFailsWith<Cancellation.Cancelled> {
                core.gen(listOf(source, skipped), f.manager.zero, Reach.NORMAL) { _, _ ->
                    outputs++
                    f.cancellation.cancel()
                }
            }
            assertEquals(1, outputs)
        }
    }

    @Test fun `identity cycles terminate across quanta and completed producers do not repeat`(): Unit {
        for (index in listOf(1, 2)) MethodAnalysisFixtures(listOf(listOf(1), listOf(1, 2), emptyList())).use { f ->
            val core = f.core(index = index)
            core.addInitial(f.manager.zero) // Already-admitted ZERO for this local transfer test.
            val attempts = f.drain(core, quantum = 1)
            assertTrue(attempts >= if (index == 1) 3 else 1)
            val expected = if (index == 1) setOf(0, 1, 2) else emptySet()
            assertEquals(expected, f.processed.map { it.node.location.index }.toSet(),
                "A manually admitted restricted root ZERO grants no empty-demand child entry")
            assertTrue(f.cuts.none { it.first == Cut.STATEMENT })
            if (f.processed.isNotEmpty()) {
                val previousSteps = core.steps
                val previousDeltas = core.edgeDeltas
                val first = f.processed.first()
                val owner = f.shared.contexts.blockLayout(f.key).ownerOf(first.node.location.index)
                val producer = core.joinedBlockStates().map { it.second }.single { state ->
                    state.scope.block == owner && state.edges.edgesAt(first.node, first.premise).any {
                        it.second == first.facts
                    }
                }
                producer.emitUnchanged(first)
                f.drain(core, quantum = 1)
                assertEquals(previousSteps, core.steps)
                assertEquals(previousDeltas, core.edgeDeltas)
            }
            assertTrue(core.work(1))
        }
    }

    @Test fun `cancellation on an untouched statement stops the actor before successor propagation`(): Unit {
        MethodAnalysisFixtures().use { f ->
            // Use DATA and an explicit relevant identity. The first processed
            // packet is at entry 0; cancellation must stop it before the next point.
            val base=AccessPathBase.Argument(0)
            f.statement(1,StatementSummary.identities(listOf(base)))
            val core = f.core()
            val initial=f.manager.initial(f.pattern(base,tail=Tail.STAR,mark=MarkSlot.STAR))
            core.addInitial(initial)
            f.onProcess = { _, edge ->
                assertSame(initial,edge.premise)
                assertEquals(base,edge.facts.base)
                f.cancellation.cancel()
            }
            assertFailsWith<Cancellation.Cancelled> { core.work(1000) }
            assertEquals(1L, core.steps)
            assertEquals(listOf(0),f.processed.map { it.node.location.index })
            assertTrue(f.publications.isEmpty())
            assertFailsWith<Cancellation.Cancelled> { core.summaries.all().none() }
            f.cancellation.activate()
            assertTrue(core.summaries.all().none())
        }
    }

    @Test fun `publication failure propagates and cannot report completion or lose its pending batch`(): Unit {
        MethodAnalysisFixtures().use { f ->
            val core = f.core()
            val facts = f.run1Fact()
            val failure = AssertionError("publication")
            core.emitAfter(f.manager.zero, f.inst(2), facts)
            f.onPublish = { _, _ -> throw failure }
            assertSame(failure, assertFailsWith<AssertionError> { core.work(10) })
            assertEquals(1, f.publications.size)
            f.onPublish = null
            assertTrue(core.work(10))
            assertEquals(2, f.publications.size)
            assertEquals(facts, f.publications[0].single().conclusion)
            assertSame(f.publications[0].single(), f.publications[1].single())
            assertEquals(2L, core.edgeDeltas)
        }
    }

    @Test fun `freeze rejects pending work and work quantum is positive`(): Unit {
        MethodAnalysisFixtures().use { f ->
            val core = f.core()
            assertFailsWith<IllegalArgumentException> { core.work(0) }
            assertFailsWith<IllegalArgumentException> { core.work(-1) }
            core.addInitial(f.manager.zero) // Already-admitted ZERO for this local transfer test.
            assertFails { core.freeze() }
            f.drain(core)
            core.freeze()
            assertFalse(core.hasZeroWork)
            assertFails { core.work(1) }
            assertFails { core.runnerPort }
            assertFails { core.context }
            assertFails { core.config }
            assertFails { core.localServices }
        }
    }
}
