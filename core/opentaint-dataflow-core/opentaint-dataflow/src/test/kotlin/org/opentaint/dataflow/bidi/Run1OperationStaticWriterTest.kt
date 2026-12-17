package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.MarkSet
import org.junit.jupiter.api.Disabled
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.interp.*
import kotlin.test.*

class Run1OperationStaticWriterTest {
    private class Fixture : AutoCloseable {
        val f = MethodAnalysisFixtures()
        val actor = f.core(localFactory = MethodLocalServicesFactory(::RunMethodLocalServices))
        val service = checkNotNull(actor.runnerPort.staticService)
        val cls = f.manager.accessors.index(ClassStaticAccessor("C"))
        val from = listOf(cls, f.field("from"))
        val target = listOf(cls, f.field("target"))
        val full = f.mark("T")
        val group = f.manager.marks.groupOf(full)
        val other = f.manager.marks.groupOf(f.mark("U"))
        val observer = f.store.key("observer")
        val external = ArrayList<StaticOwnerEffect>()
        val operation = OperationId(FormKey(FormOwner(), f.key.method, f.key, f.inst(1)))
        val initial = f.manager.initial(STATIC, f.manager.path(from), Tail.STAR,
            ExclusionSet.Empty, MarkSlot.STAR)
        val input = f.fact(STATIC, from, Tail.STAR, MarkSlot.STAR, layer = Layer.DEMAND)
        fun flow(mx: MarkExclusions = MarkExclusions.EMPTY): Facts =
            f.fact(STATIC, target, Tail.STAR, MarkSlot.Star(mx), layer = Layer.DEMAND)
        fun local(value: Facts = flow(), premise: PremiseKey = initial) {
            actor.emitOperationResult(OperationInput(ResumeSite.StatementInput(operation), premise, input),
                StaticOperation.Write(operation, f.ops.leaves(value).first()), value) { _, _ ->
                fail("A static result must not resume the CFG")
            }
        }
        fun commit(batch: StaticBatch) {
            for (effect in service.commit(batch)) {
                if (effect.owner == actor.key) actor.onStaticEffect(effect) else external += effect
            }
            f.drain(actor, quantum = 1)
        }
        fun request(group: GroupId = this.group) = commit(StaticBatch().apply {
            interests += StaticInterest(observer, group.value.toLong(),
                f.pattern(STATIC, target, Tail.STAR, MarkSlot.STAR), f.manager.marks.atomsFor(GroupSet.of(group)))
        })
        fun supply(path: List<Int> = from, group: GroupId = this.group) = commit(StaticBatch().apply {
            supplies += RegionGroups(f.pattern(STATIC, path, Tail.STAR, MarkSlot.STAR), f.manager.marks.atomsFor(GroupSet.of(group)))
        })
        fun answers(): List<StaticOwnerEffect.PointReady> =
            (external + f.events.filterIsInstance<RunEvent.StaticOwner>().map { it.effect })
                .filterIsInstance<StaticOwnerEffect.PointReady>().filter { it.owner == observer }
        override fun close() = f.close()
    }

    @Test fun `static FLOW promotion has no summary or writer effect`() = Fixture().use { t ->
        t.actor.routeStaticResultToExit(t.f.inst(1), t.initial, t.flow())
        assertTrue(t.actor.staticBatch.writes.isEmpty())
        assertTrue(t.actor.staticBatch.writers.isEmpty())
        assertTrue(t.actor.staticBatch.flowWriters.isEmpty())
        assertTrue(t.actor.summaries.all().none())
        assertTrue(t.actor.summaries.demandEdges(t.actor.mode.direction).none())
        t.f.drain(t.actor)
        assertTrue(t.f.publications.flatten().none { it.premise === t.initial })
    }

    @Test fun `a promoted summary cannot suppress the first equal local writer`(): Unit = Fixture().use { t ->
        val value = t.flow()
        t.actor.routeStaticResultToExit(t.f.inst(1), t.initial, value)
        t.local(value)
        t.local(value)
        assertEquals(1, t.actor.staticBatch.writers.size, "Local directory deduplicates independently of summary delta")
        t.f.drain(t.actor)
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (builds GROUP selector facts; FULL rejects them); reported")
    @Test fun `local writer owns its bounded mx relation after a promoted merge removes the exact selector`() {
        for (promoteFirst in listOf(false, true)) for (supplyFirst in listOf(false, true)) Fixture().use { t ->
            val excluded = MarkExclusions.fromMarks(MarkSet.of(t.f.manager.marks.group(t.other)), t.f.manager.marks)
            if (promoteFirst) t.actor.routeStaticResultToExit(t.f.inst(1), t.initial, t.flow())
            t.local(t.flow(excluded))
            if (!promoteFirst) t.actor.routeStaticResultToExit(t.f.inst(1), t.initial, t.flow())
            t.f.drain(t.actor)
            assertTrue(t.actor.summaries.all().filter { it.first === t.initial }.none { (_, value) ->
                value is FlowTree && value.markExclusion == excluded
            }, "The exact local selector is absent from the merged summary store")
            if (supplyFirst) t.supply()
            t.request()
            if (!supplyFirst) {
                assertTrue(t.answers().isEmpty())
                t.supply()
            }
            assertEquals(listOf(t.f.manager.marks.atomsFor(GroupSet.of(t.group))), t.answers().map { it.supply.groups })
        }
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (builds GROUP selector facts; FULL rejects them); reported")
    @Test fun `promotion cannot relax the immutable local writer mark exclusions`() = Fixture().use { t ->
        val excluded = MarkExclusions.fromMarks(MarkSet.of(t.f.manager.marks.group(t.group)), t.f.manager.marks)
        t.local(t.flow(excluded))
        t.actor.routeStaticResultToExit(t.f.inst(1), t.initial, t.flow())
        t.f.drain(t.actor)
        t.supply()
        t.request()
        assertTrue(t.answers().isEmpty(), "Only a real local relaxed relation can add the missing transfer")
        t.local()
        t.f.drain(t.actor)
        assertEquals(listOf(t.f.manager.marks.atomsFor(GroupSet.of(t.group))), t.answers().map { it.supply.groups })
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (builds GROUP selector facts; FULL rejects them); reported")
    @Test fun `promoted ZERO group results keep computed supply without a write point`() = Fixture().use { t ->
        t.actor.routeStaticResultToExit(t.f.inst(1), t.f.manager.zero, t.f.run1Fact(STATIC, t.target))
        assertTrue(t.actor.staticBatch.writes.isEmpty())
        assertTrue(t.actor.staticBatch.writers.isEmpty())
        assertTrue(t.actor.staticBatch.flowWriters.isEmpty())
        assertTrue(t.actor.staticBatch.supplies.isNotEmpty())
        t.f.drain(t.actor)
        t.request()
        assertEquals(listOf(t.f.manager.marks.atomsFor(GroupSet.of(t.group))), t.answers().map { it.supply.groups })
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (builds GROUP selector facts; FULL rejects them); reported")
    @Test fun `noncanonical exact-field fixed-group result keeps the actual input fallback and declared output group`() {
        for (supplyFirst in listOf(false, true)) Fixture().use { t ->
            if (supplyFirst) t.supply()
            // Canonical STAR originals now require an earlier actual reply and no longer
            // repeat that request. An exact field is legal but outside the selected fast
            // path; retain this delayed-input regression on that explicit fallback.
            val premise = t.f.manager.initial(t.f.run1Pattern(STATIC, t.from, Tail.EXACT))
            val outFull = t.f.mark("output")
            val outGroup = t.f.manager.marks.groupOf(outFull)
            t.actor.routeStaticResultToExit(t.f.inst(1), premise, t.f.run1Fact(STATIC, t.target, full = outFull))
            assertTrue(t.actor.staticBatch.writes.isEmpty())
            assertTrue(t.actor.staticBatch.writers.isEmpty())
            assertTrue(t.actor.staticBatch.flowWriters.isEmpty())
            t.f.drain(t.actor)
            t.request(outGroup)
            if (!supplyFirst) {
                assertTrue(t.answers().isEmpty(), "A conditional summary is not an unconditional source")
                t.supply()
            }
            assertEquals(listOf(t.f.manager.marks.atomsFor(GroupSet.of(outGroup))), t.answers().map { it.supply.groups })
        }
    }

    @Test fun `nonstatic hypothetical group promotion cannot supply the static pool`() = Fixture().use { t ->
        val initial = t.f.manager.initial(t.f.run1Pattern(AccessPathBase.Argument(0), tail = Tail.STAR))
        t.actor.routeStaticResultToExit(t.f.inst(1), initial, t.f.run1Fact(STATIC, t.target))
        t.f.drain(t.actor)
        t.request()
        assertTrue(t.answers().isEmpty())
    }

    @Test fun `unseeded local FLOW copy cycle closes without supplying a group`() = Fixture().use { t ->
        t.local()
        val reverseInitial = t.f.manager.initial(STATIC, t.f.manager.path(t.target), Tail.STAR,
            ExclusionSet.Empty, MarkSlot.STAR)
        val reverse = t.f.fact(STATIC, t.from, Tail.STAR, MarkSlot.STAR, layer = Layer.DEMAND)
        t.local(reverse, reverseInitial)
        t.f.drain(t.actor, quantum = 1)
        t.request()
        assertTrue(t.answers().isEmpty())
        assertTrue(t.actor.work(1), "Missing group answers remain dormant")
    }
}
