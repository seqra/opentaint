package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.RunMethodCallServices.PlanFact
import org.opentaint.dataflow.bidi.engine.compactConclusions
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*

class PassGroupingTest {
    @Test fun `the new suffix cannot consume an earlier invocation or a different identity state`() {
        MethodAnalysisFixtures().use { f ->
            val core = f.core(3)
            val a = PlanFact(f.manager.zero, f.fact(), null)
            val b = a.copy(facts = f.fact(path = listOf(f.field("b")), mark = MarkSlot.Concrete(f.mark("U"))))
            val results = arrayListOf<PlanFact>()
            core.compactConclusions(results)
            results += a
            core.compactConclusions(results)
            for (identity in listOf(null, true, false, null)) {
                results += a.copy(identityCandidate = identity)
                results += b.copy(identityCandidate = identity)
                results += a.copy(identityCandidate = identity)
            }
            core.compactConclusions(results, 1)
            assertSame(a, results.first())
            assertEquals(listOf(null, true, false, null), results.drop(1).map { it.identityCandidate })
            val members = listOf(a, b).flatMap { f.ops.leaves(it.facts) }.toSet()
            for (item in results.drop(1)) assertEquals(members, f.ops.leaves(item.facts).toSet())
        }
    }

    @Test fun `each header and each unsupported packet is a barrier`() {
        MethodAnalysisFixtures().use { f ->
            val core = f.core(3)
            val ap = f.manager
            val t = f.fact() as TaintTree
            val u = f.fact(mark = MarkSlot.Concrete(f.mark("U"))) as TaintTree
            val a = PlanFact(ap.zero, t, false)
            val tu = ap.taintAlg.mergeAdd(t.root, u.root)
            val partial = a.copy(facts = ap.taintTree(t.base, t.layer, tu, nonSubsumable = t.root))
            val other = ap.initial(f.pattern())
            val nd = ap.union(other, ap.initial(f.pattern(path = listOf(f.field("g")))))
            for (barrier in listOf(partial, a.copy(premise = nd), a.copy(facts = Reach.NORMAL))) {
                val list = arrayListOf(a, a, barrier, barrier, a, a)
                core.compactConclusions(list)
                assertEquals(listOf(a, barrier, barrier, a), list)
            }
            val any = f.fact(tail = Tail.ANY, layer = Layer.DEMAND) as TaintTree
            val typed = AnyKind.entries.map { k ->
                a.copy(facts = ap.taintTree(t.base, Layer.DEMAND, any.root, anyKind = k))
            }
            val values = listOf(a, a.copy(premise = other), a.copy(facts = t.withProtection(t.root)),
                a.copy(facts = t.withLayer(Layer.DEMAND))) + typed + a
            val list = ArrayList(values.flatMap { listOf(it, it.copy()) })
            core.compactConclusions(list)
            assertEquals(values, list)
        }
    }

    @Test fun `a protected exact-only union preserves its input tail and protects incoming leaves`() {
        MethodAnalysisFixtures().use { f ->
            val core = f.core(4)
            val trees = (1..3).map {
                val t = f.fact(path = listOf(f.field("p$it"))) as TaintTree
                TaintTree(t.base, Layer.DEMAND, t.root, anyTail = Tail.ANY, nonSubsumable = t.root)
            }
            val list = ArrayList(trees.map { PlanFact(f.manager.zero, it, true) })
            core.compactConclusions(list)
            val result = list.single().facts as TaintTree
            assertSame(result.root, result.nonSubsumable)
            assertEquals(Tail.ANY, result.anyTail)
            assertEquals(trees.flatMap { f.ops.leaves(it) }.toSet(), f.ops.leaves(result).toSet())
        }
    }

    @Test fun `FLOW keeps exclusions and all descendants even below a prefix`() {
        MethodAnalysisFixtures().use { f ->
            val core = f.core(3)
            val premise = f.manager.initial(f.pattern(tail = Tail.STAR, mark = MarkSlot.STAR))
            val field = f.field("p")
            val a = PlanFact(premise, f.fact(tail = Tail.STAR, mark = MarkSlot.STAR), null)
            val b = a.copy(facts = f.fact(path = listOf(field), tail = Tail.STAR, mark = MarkSlot.STAR))
            val blocked = a.copy(facts = f.fact(tail = Tail.STAR, mark = MarkSlot.STAR, exclusion = ExclusionSet.of(field)))
            val mx = a.copy(facts = f.fact(tail = Tail.STAR, mark = MarkSlot.Star(MarkSet.of(f.mark("T")))))
            val list = arrayListOf(a, b, blocked, mx, a)
            core.compactConclusions(list)
            assertEquals(listOf(blocked, mx, a), list.drop(1))
            assertEquals(setOf(emptyList(), listOf(field)), f.ops.leaves(list.first().facts).map { it.fact.path }.toSet())
            f.manager.cancellation.cancel()
            assertFailsWith<Cancellation.Cancelled> { core.compactConclusions(list) }
            f.manager.cancellation.activate()
        }
    }
}
