package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.driver.HandoffCompactor
import org.opentaint.dataflow.bidi.driver.HandoffOwner
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.store.DemandStore
import kotlin.test.*

class PassGroupingSubscriptionTest {
    @Test
    fun onlyTheAdmittedSiblingReturnsFromAnotherStart() {
        MethodAnalysisFixtures().use { f ->
            val ap = f.manager
            val x = AccessPathBase.This
            val y = AccessPathBase.Argument(0)
            val a = f.field("first")
            val b = f.field("second")
            val t = MarkSlot.Concrete(f.mark("T"))
            val callee = f.store.key("callee")
            // Use the ordinary projection and compaction of two forward summaries.
            val compactor = HandoffCompactor(ap)
            val owner = HandoffOwner(callee)
            val sources = listOf(
                compactor.summary(owner, ap.initial(f.pattern(y, tail = Tail.STAR, mark = MarkSlot.STAR)),
                    f.fact(x, tail = Tail.STAR, mark = MarkSlot.STAR, layer = Layer.DEMAND)),
                compactor.summary(owner, ap.initial(f.pattern(y, listOf(a), Tail.EXACT, t)),
                    f.fact(x, listOf(a), Tail.ANY, t, layer = Layer.DEMAND))
            )
            val selected = compactor.select(sources)
            assertEquals(2, selected.kept.size)
            val demand = DemandStore.Builder(ap).apply {
                for (source in selected.kept) for (row in source.rows) add(callee, row)
            }.build()
            val config = f.config(6, demand = demand)
            fun starts(value: Facts) = emitRestrictedInitials(config, f.ops, callee, value)
            // A root offer from a different caller admits an exact FLOW start.
            val start = starts(f.fact(x, tail = Tail.EXACT, mark = t)).single { it.initial.isFlow }
            assertEquals(Tail.EXACT, start.initial.tail)
            val normalized = normalizeFlowSummary(ap, start.initial,
                f.fact(y, tail = Tail.EXACT, mark = MarkSlot.STAR))
            val pub = Publication(normalized.premise,
                demand.intersect(callee, normalized.premise, normalized.facts, config.admissionPolicy).single())
            assertEquals(Tail.STAR, (pub.premise as InitialAp).tail)

            val ret = AccessPathBase.Return
            val origin = ap.initial(f.pattern(ret, tail = Tail.STAR, mark = t))
            val actual = ap.factsOf(PathFact(ret, emptyList(), Tail.ANY, t),
                ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO)
            fun sibling(field: Int): Facts {
                val out = CollectingOut()
                val copy = starEdge(x, listOf(field), ret, emptyList())
                f.ops.applyEdge(actual, origin, checkNotNull(revEdge(copy)), false,
                    config.mode, out, kindRule = KindRule.Statement)
                return out.results.single()
            }
            val left = sibling(a)
            val right = sibling(b)
            val grouped = ap.mergeAddDelta(left, right).first
            assertTrue(starts(left).isNotEmpty())
            assertTrue(starts(right).isEmpty())
            assertEquals(starts(left), starts(grouped))

            f.call(1, CallPlan(setOf(x, y), listOf(CallStage.Callees(CallPoint.BEFORE, CallPoint.AFTER,
                listOf(callee))), emptyList(), CallPoint.BEFORE, CallPoint.AFTER))
            f.onInitials = {}
            fun throughCall(vararg packets: Facts): Set<List<Int>> {
                val actor = f.core(config, callFactory = MethodCallServicesFactory(::RunMethodCallServices))
                f.onSubscribe = { sub ->
                    val matched = assertNotNull(matches(sub, pub, 0, f.ops, config.mode))
                    actor.applySummary(sub.copy(added = matched), pub, 0)
                }
                for (value in packets) actor.enqueueInput(f.inst(1), origin, value)
                f.drain(actor)
                return actor.edges.edgesAt(f.inst(1), origin).flatMap { f.ops.leaves(it.second) }
                    .filter { it.fact.base == y }.map { it.fact.path }.toSet()
            }
            assertEquals(setOf(listOf(a)), throughCall(left, right))
            assertEquals(setOf(listOf(a)), throughCall(right, left))
            assertEquals(setOf(listOf(a)), throughCall(grouped))
            assertEquals(setOf(listOf(a)), throughCall(grouped, left, right, grouped))
        }
    }
}
