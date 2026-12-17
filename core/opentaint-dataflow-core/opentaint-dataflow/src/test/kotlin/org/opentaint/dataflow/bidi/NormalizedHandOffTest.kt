package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.fixtures.demandProbe
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.HandOff
import org.opentaint.dataflow.bidi.fixtures.HandOffFixtures
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*

class NormalizedHandOffTest {
    private val x = AccessPathBase.Argument(0)
    private val y = AccessPathBase.Argument(1)
    private val resultBase = AccessPathBase.Return

    private fun stored(h: HandOff, method: MethodKey, vararg bases: AccessPathBase): Set<DemandPattern> =
        bases.flatMap { h.demand.near(method, demandProbe(it)) }.toSet()

    @Test
    fun `forward selected abstract leaves normalize once and merge ignored STAR exit field exclusions`(): Unit {
        // Nonempty native field exclusions are legal after the E-free first run.
        HandOffFixtures(index = 3).use { f ->
            val key = f.key()
            val a = f.field("a")
            val b = f.field("b")
            val c = f.field("c")
            val t = f.mark("T")
            val u = f.mark("U")
            val mxT = MarkSlot.Star(MarkSet(intArrayOf(t.id)))
            val mxU = MarkSlot.Star(MarkSet(intArrayOf(u.id)))
            val jA = f.initial(x, listOf(a), Tail.STAR, MarkSlot.STAR, ExclusionSet.of(a))
            val jB = f.initial(x, listOf(a), Tail.STAR, MarkSlot.STAR, ExclusionSet.of(b))
            f.summary(key, jA, f.fact(resultBase, listOf(c), Tail.STAR, mxT, ExclusionSet.of(b)))
            f.summary(key, jA, f.fact(resultBase, listOf(c), Tail.ANY, mxT, layer = Layer.DEMAND))
            f.summary(key, jA, f.fact(resultBase, listOf(c), Tail.ANY, mxU, layer = Layer.DEMAND))
            f.summary(key, jB, f.fact(resultBase, listOf(c), Tail.ANY, MarkSlot.STAR, layer = Layer.DEMAND))
            val result = f.result()
            val admittedBefore = result.analyzers.single().summaries.all().toList()
            val selectedBefore = result.analyzers.single().summaries.demandEdges(result.direction).toList()
            val h = HandOff.of(f.config, result, f.shared)
            val entry = f.pattern(resultBase, listOf(c), Tail.ANY, MarkSlot.STAR)
            val expected = setOf(DemandPattern(entry, f.pattern(x, listOf(a), Tail.STAR, MarkSlot.STAR)))
            assertEquals(expected, stored(h, key, resultBase))
            assertEquals(mapOf(key to 1), h.demandEdges, "All three selected leaves normalize to one demand pair")
            assertEquals(admittedBefore, result.analyzers.single().summaries.all().toList())
            assertEquals(selectedBefore, result.analyzers.single().summaries.demandEdges(result.direction).toList())
            assertEquals(mxT, f.ops.leaves(admittedBefore.single { it.second.layer == Layer.NORMAL }.second).single().fact.mark)
            assertEquals(ExclusionSet.of(b), f.ops.leaves(admittedBefore.single { it.second.layer == Layer.NORMAL }.second).single().exclusion)
            assertEquals(ExclusionSet.of(a), jA.exclusion)
            assertEquals(ExclusionSet.of(b), jB.exclusion)
        }
    }

    @Test
    fun `forward normal multi premise must sides become may Empty E while exact and concrete marks stay distinct`(): Unit {
        HandOffFixtures(index = 3).use { f ->
            val key = f.key()
            val native = f.key("native singleton")
            val a = f.field("a")
            val b = f.field("b")
            val t = MarkSlot.Concrete(f.mark("T"))
            val u = MarkSlot.Concrete(f.mark("U"))
            val v = MarkSlot.Concrete(f.mark("V"))
            val must = f.initial(x, listOf(a), Tail.ANY_TAINT, t, ExclusionSet.of(b))
            val exact = f.initial(y, listOf(b), Tail.EXACT, u)
            val joint = f.premise(must, exact)
            for (mark in listOf(t, v)) {
                val g = f.fact(resultBase, listOf(a), Tail.ANY_TAINT, mark, ExclusionSet.of(a))
                f.summary(key, joint, g)
            }
            f.summary(native, must, f.fact(resultBase, listOf(a), Tail.ANY_TAINT, t, ExclusionSet.of(a)))
            val result = f.result()
            val admittedBefore = result.analyzers.associate { it.key to it.summaries.all().toList() }
            val h = HandOff.of(f.config, result, f.shared)
            val expected = listOf(t, v).flatMap { mark ->
                val entry = f.pattern(resultBase, listOf(a), Tail.ANY, mark)
                listOf(DemandPattern(entry, f.pattern(x, listOf(a), Tail.ANY, t)),
                    DemandPattern(entry, f.pattern(y, listOf(b), Tail.EXACT, u)))
            }.toSet()
            assertEquals(expected, stored(h, key, resultBase))
            assertEquals(mapOf(key to 4), h.demandEdges)
            assertTrue(stored(h, native, resultBase).isEmpty(), "An unselected native singleton supplies no callee demand")
            assertEquals(admittedBefore, result.analyzers.associate { it.key to it.summaries.all().toList() })
            assertEquals(Tail.ANY_TAINT, must.tail)
            assertEquals(ExclusionSet.of(b), must.exclusion)
        }
    }

    @Test
    fun `concrete selected marks remain separate and admitted normal singleton summaries never enter hand off counts`(): Unit {
        HandOffFixtures(index = 1, L = 1).use { f ->
            val key = f.key()
            val onlyRecord = f.key("record only")
            val a = f.field("a")
            val b = f.field("b")
            val t = MarkSlot.Concrete(f.mark("T"))
            val u = MarkSlot.Concrete(f.mark("U"))
            val v = MarkSlot.Concrete(f.mark("V"))
            f.summary(key, f.manager.zero, f.fact(resultBase, listOf(a), Tail.ANY, t, layer = Layer.DEMAND))
            f.summary(key, f.manager.zero, f.fact(resultBase, listOf(a), Tail.ANY, u, layer = Layer.DEMAND))
            f.summary(key, f.manager.zero, f.fact(resultBase, listOf(b), Tail.EXACT, v, layer = Layer.DEMAND))
            val concrete = f.initial(x, listOf(a), Tail.EXACT, t)
            f.summary(onlyRecord, concrete, f.fact(resultBase, listOf(a), Tail.EXACT, u))
            val result = f.result()
            val h = HandOff.of(f.config, result, f.shared)
            val zero = f.manager.zero.toPattern()
            assertEquals(setOf(DemandPattern(f.pattern(resultBase, listOf(a), Tail.ANY, t), zero),
                DemandPattern(f.pattern(resultBase, listOf(a), Tail.ANY, u), zero),
                DemandPattern(f.pattern(resultBase, listOf(b), Tail.EXACT, v), zero)), stored(h, key, resultBase))
            assertEquals(mapOf(key to 3), h.demandEdges)
            assertTrue(stored(h, onlyRecord, resultBase).isEmpty())
            assertEquals(1, result.analyzers.single { it.key == onlyRecord }.summaries.all().count())
        }
    }

    @Test
    fun `backward selected abstract leaves normalize mark exclusions and ignore STAR demand field E`(): Unit {
        HandOffFixtures(index = 2, L = 1).use { f ->
            val key = f.key()
            val a = f.field("a")
            val b = f.field("b")
            val t = f.mark("T")
            val u = f.mark("U")
            val mxT = MarkSlot.Star(MarkSet(intArrayOf(t.id)))
            val mxU = MarkSlot.Star(MarkSet(intArrayOf(u.id)))
            val j = f.initial(x, listOf(a), Tail.STAR, MarkSlot.STAR, ExclusionSet.of(b))
            f.summary(key, j, f.fact(y, listOf(b), Tail.STAR, mxT, ExclusionSet.of(a)))
            f.summary(key, j, f.fact(y, listOf(b), Tail.ANY, mxT, layer = Layer.DEMAND))
            f.summary(key, j, f.fact(y, listOf(b), Tail.ANY, mxU, layer = Layer.DEMAND))
            val result = f.result()
            val admittedBefore = result.analyzers.single().summaries.all().toList()
            val h = HandOff.of(f.config, result, f.shared)
            assertEquals(setOf(DemandPattern(f.pattern(y, listOf(b), Tail.ANY, MarkSlot.STAR),
                f.pattern(x, listOf(a), Tail.STAR, MarkSlot.STAR))), stored(h, key, y))
            assertEquals(mapOf(key to 1), h.demandEdges)
            assertEquals(admittedBefore, result.analyzers.single().summaries.all().toList())
            assertEquals(mxT, f.ops.leaves(admittedBefore.single { it.second.layer == Layer.NORMAL }.second).single().fact.mark)
            assertEquals(ExclusionSet.of(a), f.ops.leaves(admittedBefore.single { it.second.layer == Layer.NORMAL }.second).single().exclusion)
            assertEquals(ExclusionSet.of(b), j.exclusion)
        }
    }

    @Test
    fun `both handoff directions retain concrete STAR field exclusions and full mark identities`(): Unit {
        for (index in listOf(2, 3)) HandOffFixtures(index).use { f ->
            val key = f.key()
            val a = f.field("a")
            val b = f.field("b")
            val t = MarkSlot.Concrete(f.mark("T"))
            val u = MarkSlot.Concrete(f.mark("U"))
            val j = f.initial(x, listOf(a), Tail.STAR, t, ExclusionSet.of(b))
            val native = f.fact(y, listOf(b), Tail.STAR, u, ExclusionSet.of(a))
            f.summary(key, j, native)
            f.summary(key, j, f.fact(y, listOf(b), Tail.STAR, u, ExclusionSet.of(a), Layer.DEMAND))
            val result = f.result()
            val admittedBefore = result.analyzers.single().summaries.all().toList()
            val handOff = HandOff.of(f.config, result, f.shared)
            assertEquals(setOf(DemandPattern(f.pattern(y, listOf(b), Tail.STAR, u, ExclusionSet.of(a)),
                j.toPattern())), stored(handOff, key, y))
            assertEquals(mapOf(key to 1), handOff.demandEdges)
            assertEquals(admittedBefore, result.analyzers.single().summaries.all().toList())
            assertEquals(Layer.NORMAL, native.layer)
            assertEquals(ExclusionSet.of(a), f.ops.leaves(native).single().exclusion)
            assertEquals(ExclusionSet.of(b), j.exclusion)
        }
    }

    @Test
    fun `backward singleton and zero summaries retain both paired endpoints`(): Unit {
        HandOffFixtures(index = 2, L = 1).use { f ->
            val key = f.key()
            val recordOnly = f.key("record only")
            val a = f.field("a")
            val t = MarkSlot.Concrete(f.mark("T"))
            val u = MarkSlot.Concrete(f.mark("U"))
            val j = f.initial(y, listOf(a), Tail.STAR, u)
            f.summary(key, f.manager.zero, Reach.NORMAL)
            f.summary(key, f.manager.zero, f.fact(x, listOf(a), Tail.EXACT, t))
            f.summary(key, f.manager.zero, f.fact(y, tail = Tail.ANY, mark = u, layer = Layer.DEMAND))
            f.summary(key, j, Reach.DEMAND)
            val normal = f.initial(y, listOf(a), Tail.EXACT, u)
            f.summary(recordOnly, normal, f.fact(x, listOf(a), Tail.EXACT, t))
            val h = HandOff.of(f.config, f.result(), f.shared)
            val zero = f.manager.zero.toPattern()
            assertEquals(setOf(DemandPattern(f.pattern(x, listOf(a), Tail.EXACT, t), zero)), stored(h, key, x))
            assertEquals(setOf(DemandPattern(f.pattern(y, tail = Tail.ANY, mark = u), zero)), stored(h, key, y))
            assertEquals(setOf(DemandPattern(zero, zero), DemandPattern(zero, f.pattern(y, listOf(a), Tail.STAR, u))),
                stored(h, key, AccessPathBase.Zero))
            assertEquals(setOf(DemandPattern(zero, zero), DemandPattern(zero, f.pattern(y, listOf(a), Tail.STAR, u))),
                h.demand.covering(key, f.manager.zero).toSet())
            assertEquals(mapOf(key to 4), h.demandEdges)
            assertTrue(stored(h, recordOnly, x).isEmpty())
            assertTrue(stored(h, recordOnly, AccessPathBase.Zero).isEmpty())
            assertTrue(h.demand.covering(recordOnly, f.manager.zero).isEmpty())
        }
    }

    @Test
    fun `backward multi premise summaries are rejected rather than split into independent forward demand`(): Unit {
        HandOffFixtures(index = 2, L = 1).use { f ->
            val key = f.key()
            val a = f.initial()
            val b = f.initial(y, mark = MarkSlot.Concrete(f.mark("U")))
            val joint = f.premise(a, b)
            f.summary(key, joint, f.fact(resultBase, tail = Tail.ANY, layer = Layer.DEMAND))
            val result = f.result()
            val selectedBefore = result.analyzers.single().summaries.demandEdges(result.direction).toList()
            assertFails { HandOff.of(f.config, result, f.shared) }
            assertEquals(selectedBefore, result.analyzers.single().summaries.demandEdges(result.direction).toList())
        }
    }

    @Test
    fun `empty hand off construction checks cancellation before enumerating actors and remains usable after activation`(): Unit {
        for (index in listOf(1, 2, 3)) HandOffFixtures(index = index).use { f ->
            val result = f.result()
            f.cancellation.cancel()
            assertFailsWith<Cancellation.Cancelled> { HandOff.of(f.config, result, f.shared) }
            f.cancellation.activate()
            val h = HandOff.of(f.config, result, f.shared)
            assertTrue(h.demandEdges.isEmpty())
            assertEquals(0, h.seeds.size)
            assertTrue(stored(h, f.key(), AccessPathBase.Zero).isEmpty())
        }
    }

    @Test
    fun `cancelled nonempty leaf member and hit walks preserve the frozen inputs for later activation`(): Unit {
        HandOffFixtures(index = 3).use { f ->
            val key = f.key()
            val t = MarkSlot.Concrete(f.mark("T"))
            val u = MarkSlot.Concrete(f.mark("U"))
            val a = f.initial(x, tail = Tail.ANY_TAINT, mark = t, exclusion = ExclusionSet.of(f.field("blocked")))
            val b = f.initial(y, mark = u)
            val joint = f.premise(a, b)
            for (mark in listOf(t, u)) f.summary(key, joint, f.fact(resultBase, tail = Tail.ANY_TAINT, mark = mark))
            val result = f.result()
            val selectedBefore = result.analyzers.single().summaries.demandEdges(result.direction).toList()
            f.cancellation.cancel()
            assertFailsWith<Cancellation.Cancelled> { HandOff.of(f.config, result, f.shared) }
            f.cancellation.activate()
            val h = HandOff.of(f.config, result, f.shared)
            assertEquals(mapOf(key to 4), h.demandEdges)
            assertEquals(listOf(t, u).flatMap { mark ->
                val entry = f.pattern(resultBase, tail = Tail.ANY, mark = mark)
                listOf(DemandPattern(entry, f.pattern(x, tail = Tail.ANY, mark = t)),
                    DemandPattern(entry, f.pattern(y, mark = u)))
            }.toSet(), stored(h, key, resultBase))
            assertEquals(selectedBefore, result.analyzers.single().summaries.demandEdges(result.direction).toList())
        }
        HandOffFixtures(index = 2, L = 1).use { f ->
            val key = f.key()
            val t = MarkSlot.Concrete(f.mark("T"))
            val j = f.initial(x, tail = Tail.STAR, mark = t)
            f.summary(key, j, Reach.DEMAND)
            f.summary(key, f.manager.zero, f.fact(y, mark = t))
            val forward = PathEdge(f.manager.zero.toPattern().fact, f.pattern(x, mark = t).fact, ExclusionSet.Empty)
            f.hit(key, f.inst(1), forward)
            val result = f.result()
            val hitsBefore = result.analyzers.single().sourceHits!!.occurrences().map { Triple(it.method, it.statement, it.forward) }.distinct().toList()
            f.cancellation.cancel()
            assertFailsWith<Cancellation.Cancelled> { HandOff.of(f.config, result, f.shared) }
            f.cancellation.activate()
            val h = HandOff.of(f.config, result, f.shared)
            assertEquals(mapOf(key to 2), h.demandEdges)
            assertEquals(setOf(DemandPattern(f.manager.zero.toPattern(), f.pattern(x, tail = Tail.STAR, mark = t))),
                stored(h, key, AccessPathBase.Zero))
            assertEquals(setOf(DemandPattern(f.pattern(y, mark = t), f.manager.zero.toPattern())), stored(h, key, y))
            assertEquals(1, h.seeds.size)
            assertTrue(h.seeds.allowsSource(key, f.inst(1), forward))
            assertEquals(hitsBefore, result.analyzers.single().sourceHits!!.occurrences().map { Triple(it.method, it.statement, it.forward) }.distinct().toList())
        }
    }
}
