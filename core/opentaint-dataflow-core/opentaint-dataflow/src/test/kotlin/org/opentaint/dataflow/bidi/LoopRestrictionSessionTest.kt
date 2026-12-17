package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.*
import org.opentaint.dataflow.graph.BlockId
import org.opentaint.dataflow.graph.PortId
import kotlin.test.*

class LoopRestrictionSessionTest {
    @Test
    fun `restriction keeps the native first result and complete observations`() {
        val f = StoreFixtures()
        val x = AccessPathBase.Argument(0)
        val path = listOf(f.field("f"), f.field("g"), f.field("h"), f.field("k"))
        val t = MarkSlot.Concrete(f.mark("T"))
        val demands = listOf(f.pattern(x, path.take(1), Tail.ANY, t), f.pattern(x, path.take(2), Tail.ANY, t))
        val scope = BlockScope(BlockId(1), PortId(2))
        val policy = RestrictedInitialPolicy(3, 8, Direction.FORWARD, f.manager.marks)
        fun observe(value: Facts): LoopObservation<String> {
            val initial = f.ops.leaves(value).flatMap { actual -> demands.flatMap { demand ->
                policy.emitAdmissions(demand,actual,value.layer).map { AdmittedInitial(f.manager.initial(it.pattern),it.layer) }
            }.asSequence() }.toSet()
            return LoopObservation(initial, listOf("complete enclosing result"), emptyList(), initial.map {
                LoopLabelledAdmission(scope, LoopAdmissionFamily.ADJACENT, it)
            })
        }
        val raw = f.fact(x, path, mark = t)
        val session = LoopRestrictionSession(::observe)
        val reference = LoopOutputRestriction(f.ops)
        val optimized = LoopOutputRestriction(f.ops)
        val expected = reference.restrict(false, true, raw, LoopRestrictionSession(::observe))
        assertEquals(expected, optimized.restrict(false, true, raw, session))
        assertEquals(3L, reference.statistics.trials)
        assertEquals(reference.statistics.trials, optimized.statistics.trials)
    }

    @Test
    fun `a witness already in the baseline cannot skip an earlier valid cut`() {
        val f = StoreFixtures()
        val x = AccessPathBase.Argument(0)
        val path = listOf(f.field("f"), f.field("g"))
        val t = MarkSlot.Concrete(f.mark("T"))
        val demand = f.pattern(x, path, Tail.ANY, t)
        val scope = BlockScope(BlockId(1), PortId(2))
        val policy = RestrictedInitialPolicy(3, 8, Direction.FORWARD, f.manager.marks)
        fun observe(value: Facts): LoopObservation<String> {
            val emitted = policy.emitAdmission(demand, f.ops.leaves(value).single(), value.layer)!!
            val admitted = AdmittedInitial(f.manager.initial(emitted.pattern), emitted.layer)
            return LoopObservation(listOf(admitted), emptyList(), emptyList(),
                listOf(LoopLabelledAdmission(scope, LoopAdmissionFamily.REPEAT, admitted)))
        }
        val raw = f.fact(x, path, Tail.ANY, t, layer = Layer.DEMAND)
        val session = LoopRestrictionSession(::observe)
        val optimized = LoopOutputRestriction(f.ops)
        val kept = optimized.restrict(false, true, raw, session).single()
        assertEquals(path.take(1), f.ops.leaves(kept).single().fact.path)
        assertEquals(1L, optimized.statistics.trials)
    }
}
