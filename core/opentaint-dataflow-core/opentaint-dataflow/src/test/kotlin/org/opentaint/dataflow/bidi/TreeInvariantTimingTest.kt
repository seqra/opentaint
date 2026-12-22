package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.store.DemandStore
import kotlin.test.*

class TreeInvariantTimingTest {
    @Test
    fun `the call result keeps each mark kind for replay and for late publication`() {
        for (partition in 0..3) for (publishFirst in listOf(true, false)) for (reverse in listOf(false, true)) {
            MethodAnalysisFixtures().use { f ->
                val ap = f.manager
                val x = AccessPathBase.Argument(0)
                val ret = AccessPathBase.Return
                val t = MarkSlot.Concrete(f.mark("T"))
                val u = MarkSlot.Concrete(f.mark("U"))
                val entry = f.pattern(x, tail = Tail.ANY, mark = MarkSlot.STAR)
                val exit = f.pattern(ret, tail = Tail.ANY, mark = MarkSlot.STAR)
                val demand = DemandStore.Builder(ap).apply { add(f.key, DemandPattern(entry, exit)) }.build()
                val config = f.config(6, demand = demand)
                fun offer(mark: MarkSlot, path: List<Int>) = ap.factsOf(PathFact(x, path, Tail.ANY, mark),
                    ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO)
                val at = offer(t, emptyList())
                val below = offer(u, listOf(f.field("f")))
                val together = ap.mergeAddDelta(at, below).first
                fun keys(a: Facts) = emitRestrictedInitials(config, f.ops, f.key, a).toSet()
                assertTrue(keys(at).isNotEmpty())
                assertTrue(keys(below).isNotEmpty())
                val initials = keys(at) + keys(below)
                assertEquals(initials, keys(together))
                val j = ap.initial(f.pattern(x, tail = Tail.STAR, mark = MarkSlot.STAR))
                assertTrue(initials.any { it.initial == j })
                val row = ap.factsOf(exit.fact, exit.exclusion, Layer.DEMAND, AnyKind.RO)
                assertEquals(listOf(row), demand.intersect(f.key, j, row, config.admissionPolicy))
                val live = Publication(j, row)
                f.call(1, CallPlan(setOf(x, ret), listOf(CallStage.Callees(CallPoint.BEFORE,
                    CallPoint.AFTER, listOf(f.key))), emptyList(), CallPoint.BEFORE, CallPoint.AFTER))
                val caller = f.core(config, callFactory = MethodCallServicesFactory(::RunMethodCallServices),
                    key = f.store.key("caller"))
                val storage = SummaryStorage(f.key, ap, f.ops, ProtocolSteps.Inline)
                val deliveries = ArrayList<RunEvent.Delivery>()
                val subscriptions = SubscriptionManager(object : SubscriptionPort {
                    override val config = caller.config
                    override val ops = f.ops
                    override val steps = ProtocolSteps.Inline
                    override fun summaryStorage(key: MethodKey): SummaryStorage = storage
                    override fun applier(key: MethodKey): SummaryApplier = caller
                    override fun post(event: RunEvent.Delivery): Boolean = deliveries.add(event)
                })
                f.onSubscribe = subscriptions::subscribe
                f.onInitials = {}
                val order = if (reverse) listOf(below, at) else listOf(at, below)
                val input = when (partition) {
                    0 -> order
                    1 -> listOf(together)
                    2 -> listOf(order.first(), together)
                    else -> order + order
                }
                if (publishFirst) storage.publish(listOf(live))
                for (packet in input) {
                    caller.enqueueInput(f.inst(1), ap.zero, packet)
                    f.drain(caller)
                }
                if (!publishFirst) storage.publish(listOf(live))
                for (event in deliveries) subscriptions.onDelivery(event.callee, event.publications)
                f.drain(caller)
                assertEquals(initials, f.sentInitials.flatMap { it.initials }.toSet())
                val outputs = caller.edges.edgesAt(f.inst(1), ap.zero).flatMap { (_, facts) ->
                    f.ops.leaves(facts).map { it to facts.groupKey.anyKind }
                }.toSet()
                assertEquals(setOf(f.pattern(ret, tail = Tail.ANY, mark = t) to AnyKind.RO,
                    f.pattern(ret, tail = Tail.ANY, mark = u) to AnyKind.RW), outputs,
                    "partition=$partition publishFirst=$publishFirst reverse=$reverse")
                subscriptions.freeze()
                storage.releaseStopped()
            }
        }
    }
}
