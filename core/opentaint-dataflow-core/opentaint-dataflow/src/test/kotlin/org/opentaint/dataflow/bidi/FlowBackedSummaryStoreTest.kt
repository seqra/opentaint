package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.RunSummaryStore
import kotlin.test.*

class FlowBackedSummaryStoreTest {
    private val fixture = StoreFixtures()
    private val v = StoreValues(fixture)
    private val m = fixture.manager

    @Test fun `covered marked outputs are removed in both arrival orders from raw and demand`(): Unit = with(v) {
        val markedInitial = premise(tail = Tail.STAR)
        val flowInitial = premise(tail = Tail.STAR, mark = MarkSlot.STAR)
        val marked = pack(leaf(p(f), Tail.ANY, layer = Layer.DEMAND, base = y))
        val flow = pack(leaf(p(), Tail.ANY, MarkSlot.STAR, Layer.DEMAND, base = y))
        for (flowFirst in listOf(false, true)) {
            val store = RunSummaryStore(m)
            for ((initial, facts) in if (flowFirst) listOf(flowInitial to flow, markedInitial to marked)
                else listOf(markedInitial to marked, flowInitial to flow)) {
                store.addAdmittedAll(initial, facts).singleOrNull()
            }
            assertEquals(listOf(flowInitial to flow), store.all().toList())
            assertEquals(listOf(flowInitial to flow), store.demandEdges(Direction.FORWARD).toList())
            assertTrue(store.borrow(markedInitial).none())
        }
    }

    @Test fun `late protection restores marked guidance after plain coverage`(): Unit = with(v) {
        val markedInitial = premise(tail = Tail.STAR)
        val flowInitial = premise(tail = Tail.STAR, mark = MarkSlot.STAR)
        val marked = pack(leaf(p(f), Tail.ANY, layer = Layer.DEMAND, base = y)) as TaintTree
        val flow = pack(leaf(p(), Tail.ANY, MarkSlot.STAR, Layer.DEMAND, base = y))
        val store = RunSummaryStore(m)
        store.addAdmittedAll(flowInitial, flow).singleOrNull()
        assertNull(store.addAdmittedAll(markedInitial, marked).singleOrNull())
        val restored = assertNotNull(store.addAdmittedAll(markedInitial, marked.withProtection(marked.root)).singleOrNull()) as TaintTree
        assertNotNull(restored.nonSubsumable)
        assertEquals(2, store.all().count())
        assertNull(store.addAdmittedAll(markedInitial, marked.withProtection(marked.root)).singleOrNull())
    }

    @Test fun `partial output and cross mark relations keep their guidance`(): Unit = with(v) {
        val markedInitial = premise(tail = Tail.STAR)
        val flowInitial = premise(tail = Tail.STAR, mark = MarkSlot.STAR)
        val marked = pack(leaf(p(f), Tail.ANY, mt, Layer.DEMAND, base = y),
            leaf(p(g), Tail.ANY, mt, Layer.DEMAND, base = y),
            leaf(p(f), Tail.ANY, mu, Layer.DEMAND, base = y))
        val flow = pack(leaf(p(f), Tail.ANY, MarkSlot.STAR, Layer.DEMAND, base = y))
        val store = RunSummaryStore(m)
        store.addAdmittedAll(flowInitial, flow).singleOrNull()
        val delta = store.addAdmittedAll(markedInitial, marked)
        assertTrue(delta.isNotEmpty())
        assertEquals(setOf(leaf(p(g), Tail.ANY, mt, Layer.DEMAND, base = y),
            leaf(p(f), Tail.ANY, mu, Layer.DEMAND, base = y)), delta.flatMap { decoded(it) }.toSet())
    }

    @Test fun `same base identity is subsumed while unsupported tails keep exact fallback`(): Unit = with(v) {
        val initial = premise(tail = Tail.STAR)
        val flowInitial = premise(tail = Tail.STAR, mark = MarkSlot.STAR)
        val store = RunSummaryStore(m)
        store.addAdmittedAll(flowInitial, pack(leaf(p(), Tail.ANY, MarkSlot.STAR, Layer.DEMAND))).singleOrNull()
        val sameBase = pack(leaf(p(), Tail.ANY, layer = Layer.DEMAND))
        assertNull(store.addAdmittedAll(initial, sameBase).singleOrNull())
        val exact = pack(leaf(p(), Tail.EXACT, layer = Layer.DEMAND, base = y))
        store.addAdmittedAll(flowInitial, pack(leaf(p(), Tail.ANY, MarkSlot.STAR, Layer.DEMAND, base = y))).singleOrNull()
        assertNotNull(store.addAdmittedAll(initial, exact).singleOrNull())
    }
}
