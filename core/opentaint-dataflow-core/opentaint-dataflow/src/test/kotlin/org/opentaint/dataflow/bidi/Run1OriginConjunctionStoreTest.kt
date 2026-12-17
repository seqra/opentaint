package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.ConjunctionStore
import org.opentaint.dataflow.bidi.store.Run1OriginConjunctionStore
import kotlin.test.*

class Run1OriginConjunctionStoreTest {
    private val f = StoreFixtures()
    private val m = f.manager
    private val node = f.inst(1)
    private fun origin(i: Int) = m.initial(f.pattern(base = AccessPathBase.Argument(i)))
    private fun input(i: Int, layer: Layer = Layer.NORMAL) = ConjunctionStore.Input(origin(i), layer)

    private fun oracle(slots: List<List<ConjunctionStore.Input>>): Set<Pair<InitialAp, Layer>> {
        val tuples = slots.fold(listOf(emptyList<ConjunctionStore.Input>())) { rows, slot ->
            rows.flatMap { row -> slot.map { row + it } }
        }
        return tuples.groupBy { row -> row.map { it.layer to it.facts?.groupKey } }.values.flatMap { bindings ->
            val layer = if (bindings.first().any { it.layer == Layer.DEMAND }) Layer.DEMAND else Layer.NORMAL
            val nonzero = bindings.flatMap { row -> row.map { it.premise as InitialAp } }.filterNot { it.isZero }.toSet()
            val arms = nonzero.map { origin -> origin to if (layer == Layer.NORMAL && bindings.any { row ->
                row.all { it.premise.isZero || it.premise == origin }
            }) Layer.NORMAL else Layer.DEMAND }
            if (bindings.any { row -> row.all { it.premise.isZero } }) arms + (m.zero to layer) else arms
        }.toSet()
    }

    @Test fun `complete origin arms equal independent scalar products after each arrival`() {
        val events = listOf(0 to input(0), 1 to input(1, Layer.DEMAND), 0 to input(2),
            0 to ConjunctionStore.Input(m.zero, Layer.NORMAL),
            1 to ConjunctionStore.Input(m.zero, Layer.DEMAND))
        for (order in listOf(events, events.reversed(), events.drop(2) + events.take(2))) {
            val store = Run1OriginConjunctionStore(m)
            val rule = Any()
            val slots = List(2) { arrayListOf<ConjunctionStore.Input>() }
            val seen = linkedSetOf<Pair<InitialAp, Layer>>()
            val expected = linkedSetOf<Pair<InitialAp, Layer>>()
            for ((slot, value) in order) {
                slots[slot] += value
                store.addProtectedOrigins(rule, node, 2, slot, value, null, null) { i, layer, _ -> seen += i to layer }
                expected += oracle(slots)
                assertEquals(expected, seen)
                val delta = arrayListOf<InitialAp>()
                store.addProtectedOrigins(rule, node, 2, slot, value, null, null) { i, _, _ -> delta += i }
                assertTrue(delta.isEmpty())
            }
        }
    }

    @Test fun `ZERO requires same complete partition and late all zero binding`() {
        val store = Run1OriginConjunctionStore(m)
        val rule = Any()
        val out = arrayListOf<InitialAp>()
        fun add(slot: Int, value: ConjunctionStore.Input) =
            store.addProtectedOrigins(rule, node, 3, slot, value, null, null) { i, _, _ -> out += i }
        val z = ConjunctionStore.Input(m.zero, Layer.NORMAL)
        add(0, z)
        add(1, z)
        assertTrue(out.isEmpty())
        add(2, input(3))
        assertEquals(listOf(origin(3)), out)
        add(2, z)
        assertEquals(listOf(origin(3), m.zero), out)
        add(2, z)
        assertEquals(2, out.size)
    }

    @Test fun `fixed independent headers emit every origin without origin products`() {
        val store = Run1OriginConjunctionStore(m)
        val rule = Any()
        val seen = hashSetOf<InitialAp>()
        // The second domain arrives first. Filling the first domain must not enumerate 40*60 bindings.
        for (i in 40 until 100) store.addProtectedOrigins(rule, node, 2, 1, input(i), null, null) { origin, _, _ -> seen += origin }
        for (i in 0 until 40) store.addProtectedOrigins(rule, node, 2, 0, input(i), null, null) { origin, _, _ -> seen += origin }
        assertEquals((0 until 100).map(::origin).toSet(), seen)
        val sets = m.javaClass.getDeclaredField("premiseSets").apply { isAccessible = true }.get(m) as Map<*, *>
        assertTrue(sets.isEmpty())
    }

    @Test fun `local field and exact class origins all contribute without a preference`() {
        val cls = m.accessors.index(ClassStaticAccessor("Owner"))
        val origins = listOf(origin(0), m.initial(f.pattern(base = AccessPathBase.This)),
            m.initial(f.pattern(base = STATIC, path = listOf(cls, f.field("shared")), tail = Tail.STAR)),
            m.initial(f.pattern(base = STATIC, path = listOf(cls))))
        val store = Run1OriginConjunctionStore(m)
        val rule = Any()
        val observed = hashSetOf<InitialAp>()
        origins.forEachIndexed { slot, initial ->
            store.addProtectedOrigins(rule, node, origins.size, slot, ConjunctionStore.Input(initial, Layer.DEMAND), null, null) { i, layer, _ ->
                assertEquals(Layer.DEMAND, layer)
                observed += i
            }
            if (slot != origins.lastIndex) assertTrue(observed.isEmpty())
        }
        assertEquals(origins.toSet(), observed)
    }

    @Test fun `distinct slots scope validation atomic inputs and cancellation remain enforced`() {
        val store = Run1OriginConjunctionStore(m)
        val rule = Any()
        val a = input(0)
        val out = arrayListOf<InitialAp>()
        val emit: (InitialAp, Layer) -> Unit = { i, _ -> out += i }
        store.addProtectedOrigins(rule, node, 3, 0, a, null, null) { i, layer, _ -> emit(i, layer) }
        store.addProtectedOrigins(rule, node, 3, 1, a, null, null) { i, layer, _ -> emit(i, layer) }
        assertTrue(out.isEmpty())
        store.addProtectedOrigins(rule, node, 3, 2, a, null, null) { i, layer, _ -> emit(i, layer) }
        assertEquals(listOf(origin(0)), out)
        assertFails { store.addProtectedOrigins(rule, node, 2, 1, a, null, null) { i, layer, _ -> emit(i, layer) } }
        assertFails { store.addProtectedOrigins(Any(), node, 1, 0, a, null, null) { i, layer, _ -> emit(i, layer) } }
        assertFails { store.addProtectedOrigins(Any(), node, 2, 2, a, null, null) { i, layer, _ -> emit(i, layer) } }
        assertFails { store.addProtectedOrigins(Any(), node, 2, 0, a.copy(premise = m.union(origin(0), origin(1))), null, null) { i, layer, _ -> emit(i, layer) } }
        assertFails { store.addProtectedOrigins(Any(), node, 2, 0, a.copy(premise = StoreFixtures().manager.zero), null, null) { i, layer, _ -> emit(i, layer) } }
        f.cancellation.cancel()
        try { assertFails { store.addProtectedOrigins(rule, node, 3, 2, input(9), null, null) { i, layer, _ -> emit(i, layer) } } }
        finally { f.cancellation.activate() }
        store.addProtectedOrigins(rule, node, 3, 2, input(9), null, null) { i, layer, _ -> emit(i, layer) }
        assertEquals(listOf(origin(0), origin(9)), out)
    }
}
