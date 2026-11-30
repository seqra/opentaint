package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.ap.ExclusionSet
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.PortSummaryStores
import org.opentaint.dataflow.bidi.store.RunSummaryStore
import org.opentaint.dataflow.graph.PortId
import kotlin.test.*

/**
 * Rule HZ (spec/must-cover-apply-implementation.md II.2, C4): with `handoffCover`, the hand-off read of a store
 * (`demandEdges`) gives only the part of a DEMAND row under a non-ZERO InitialAp premise that the NORMAL rows of the
 * same store and premise do not cover. The store keeps each row. ZERO rows, PremiseSet rows, NORMAL rows, REACH rows
 * and protected rows do not change. Each case runs on the plain and on the flow-backed store (the production form).
 */
class HandoffCoverTest {
    private val fx = StoreFixtures()
    private val m = fx.manager
    private val x = AccessPathBase.Argument(0)
    private val a = AccessPathBase.Return
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val T = MarkSlot.Concrete(fx.mark("T"))
    private val U = MarkSlot.Concrete(fx.mark("U"))
    private val NONE = ExclusionSet.Empty

    /** The premise P: a non-ZERO InitialAp. */
    private val P = m.initial(x, null, Tail.EXACT, NONE, T)
    private val P2 = m.initial(x, m.path(listOf(f)), Tail.EXACT, NONE, T)

    private fun taint(path: List<Int>, tail: Tail, layer: Layer, e: ExclusionSet = NONE, mark: MarkSlot = T,
                      base: AccessPathBase = a): TaintTree =
        m.factsOf(PathFact(base, path, tail, mark), e, layer) as TaintTree
    private fun pat(path: List<Int>, tail: Tail, e: ExclusionSet = NONE, mark: MarkSlot = T,
                    base: AccessPathBase = a) = Pattern(PathFact(base, path, tail, mark), e)

    private val mustA = taint(emptyList(), Tail.ANY_TAINT, Layer.NORMAL)
    private val mayAf = taint(listOf(f), Tail.ANY, Layer.DEMAND)
    private val exactA = taint(emptyList(), Tail.EXACT, Layer.DEMAND)

    private fun rows(entries: Sequence<Pair<PremiseKey, Facts>>): Set<Triple<PremiseKey, Pattern, Layer>> =
        entries.flatMap { (premise, facts) ->
            fx.ops.leaves(facts).map { Triple(premise, it, facts.layer) }
        }.toSet()
    private fun store(flowBacked: Boolean, cover: Boolean, vararg rows: Pair<PremiseKey, Facts>): RunSummaryStore =
        RunSummaryStore(m, flowBacked, cover).also { s -> for ((premise, facts) in rows) s.addAdmittedAll(premise, facts) }
    private fun forBothStores(body: (Boolean) -> Unit) { for (flowBacked in listOf(false, true)) body(flowBacked) }

    /** NORMAL a.MUST, DEMAND a.f.[any] and DEMAND a.$ under [premise]. */
    private fun t15Rows(premise: PremiseKey) = arrayOf(premise to mustA, premise to mayAf, premise to exactA)
    private fun t15All(premise: PremiseKey) = setOf(Triple(premise, pat(emptyList(), Tail.ANY_TAINT), Layer.NORMAL),
        Triple(premise, pat(listOf(f), Tail.ANY), Layer.DEMAND), Triple(premise, pat(emptyList(), Tail.EXACT), Layer.DEMAND))
    private fun t15Demand(premise: PremiseKey) = setOf(Triple(premise, pat(listOf(f), Tail.ANY), Layer.DEMAND),
        Triple(premise, pat(emptyList(), Tail.EXACT), Layer.DEMAND))

    /** T15: the NORMAL MUST of P covers both DEMAND rows of P: the hand-off gives nothing; the store keeps them. */
    @Test fun samePremise() = forBothStores { flowBacked ->
        val s = store(flowBacked, true, *t15Rows(P))
        assertEquals(emptyList(), s.demandEdges(Direction.FORWARD).toList(), "flowBacked=$flowBacked")
        assertEquals(t15All(P), rows(s.all()), "flowBacked=$flowBacked: the store keeps each row")
        assertEquals(t15All(P), rows(s.borrow(P).map { P to it }))
        // The read does not change the store: a second read is the same.
        assertEquals(emptyList(), s.demandEdges(Direction.FORWARD).toList())
        assertEquals(t15All(P), rows(s.all()))
    }

    /** Control: without handoffCover the hand-off gives the CURRENT rows (each DEMAND row). */
    @Test fun coverOffGivesCurrentRows() = forBothStores { flowBacked ->
        val s = store(flowBacked, false, *t15Rows(P))
        assertEquals(t15Demand(P), rows(s.demandEdges(Direction.FORWARD)), "flowBacked=$flowBacked")
        assertEquals(t15All(P), rows(s.all()))
        // With the cover, the same store contents hand off the same as the CURRENT read when nothing is covered.
        val uncovered = arrayOf(P to mayAf, P to exactA, P to taint(emptyList(), Tail.ANY_TAINT, Layer.NORMAL, mark = U))
        assertEquals(store(flowBacked, false, *uncovered).demandEdges(Direction.FORWARD).toList(),
            store(flowBacked, true, *uncovered).demandEdges(Direction.FORWARD).toList())
    }

    /** T16: T15 under the ZERO premise: both DEMAND rows are handed off, as in the CURRENT read. */
    @Test fun zeroUnchanged() = forBothStores { flowBacked ->
        val zero = m.zero
        val s = store(flowBacked, true, *t15Rows(zero))
        assertEquals(t15Demand(zero), rows(s.demandEdges(Direction.FORWARD)), "flowBacked=$flowBacked")
        assertEquals(store(flowBacked, false, *t15Rows(zero)).demandEdges(Direction.FORWARD).toList(),
            s.demandEdges(Direction.FORWARD).toList())
        assertEquals(t15All(zero), rows(s.all()))
    }

    /** T17: T15 on a block port store (PortSummaryStores.at(exit)); each exit store covers only its own rows. */
    @Test fun blockStore() = forBothStores { flowBacked ->
        val ports = PortSummaryStores(m, flowBacked, handoffCover = true)
        val e1 = PortId(3)
        val e2 = PortId(4)
        val s = ports.at(e1)
        for ((premise, facts) in t15Rows(P)) s.addAdmittedAll(premise, facts)
        assertSame(s, ports.existing(e1))
        assertEquals(emptyList(), s.demandEdges(Direction.FORWARD).toList(), "flowBacked=$flowBacked")
        assertEquals(t15All(P), rows(s.all()))
        // The DEMAND row of the same premise at another exit is not covered by the NORMAL row at e1.
        ports.at(e2).addAdmittedAll(P, exactA)
        assertEquals(setOf(Triple(P, pat(emptyList(), Tail.EXACT), Layer.DEMAND)),
            rows(ports.at(e2).demandEdges(Direction.FORWARD)))
        assertEquals(emptyList(), ports.at(e1).demandEdges(Direction.FORWARD).toList())
        // Control: the port stores without the cover give the CURRENT rows.
        val off = PortSummaryStores(m, flowBacked).at(e1)
        for ((premise, facts) in t15Rows(P)) off.addAdmittedAll(premise, facts)
        assertEquals(t15Demand(P), rows(off.demandEdges(Direction.FORWARD)))
    }

    /** T18: a FLOW DEMAND row and a FLOW NORMAL MUST row of the same premise: the DEMAND row is left out. */
    @Test fun flowRow() = forBothStores { flowBacked ->
        val flowPremise = m.initial(x, null, Tail.STAR, NONE, MarkSlot.STAR)
        val must = m.factsOf(PathFact(a, emptyList(), Tail.ANY_TAINT, MarkSlot.STAR), NONE, Layer.NORMAL) as FlowTree
        val demand = m.factsOf(PathFact(a, listOf(f), Tail.ANY, MarkSlot.STAR), NONE, Layer.DEMAND) as FlowTree
        assertEquals(Tail.ANY_TAINT, must.tail)
        assertEquals(Tail.ANY, demand.tail)
        val expectedAll = setOf(Triple<PremiseKey, Pattern, Layer>(flowPremise,
            Pattern(PathFact(a, emptyList(), Tail.ANY_TAINT, MarkSlot.STAR), NONE), Layer.NORMAL),
            Triple(flowPremise, Pattern(PathFact(a, listOf(f), Tail.ANY, MarkSlot.STAR), NONE), Layer.DEMAND))
        val s = store(flowBacked, true, flowPremise to demand, flowPremise to must)
        assertEquals(emptyList(), s.demandEdges(Direction.FORWARD).toList(), "flowBacked=$flowBacked")
        assertEquals(expectedAll, rows(s.all()), "flowBacked=$flowBacked: the store keeps each row")
        val off = store(flowBacked, false, flowPremise to demand, flowPremise to must)
        assertEquals(setOf(Triple<PremiseKey, Pattern, Layer>(flowPremise,
            Pattern(PathFact(a, listOf(f), Tail.ANY, MarkSlot.STAR), NONE), Layer.DEMAND)),
            rows(off.demandEdges(Direction.FORWARD)))
        // A FLOW NORMAL MUST with a mark exclusion that the DEMAND row does not have covers nothing.
        val narrowPremise = flowPremise
        val narrowMust = m.factsOf(PathFact(a, emptyList(), Tail.ANY_TAINT,
            MarkSlot.Star(MarkSet(intArrayOf(fx.mark("T").id)))), NONE, Layer.NORMAL)
        val narrowDemand = m.factsOf(PathFact(a, listOf(f), Tail.ANY,
            MarkSlot.Star(MarkSet(intArrayOf(fx.mark("U").id)))), NONE, Layer.DEMAND)
        val kept = store(flowBacked, true, narrowPremise to narrowDemand, narrowPremise to narrowMust)
        assertEquals(store(flowBacked, false, narrowPremise to narrowDemand, narrowPremise to narrowMust)
            .demandEdges(Direction.FORWARD).toList(), kept.demandEdges(Direction.FORWARD).toList())
        assertEquals(1, kept.demandEdges(Direction.FORWARD).count())
    }

    /** HZ1: a DEMAND row loses only the covered leaves; the cover comes from the NORMAL rows of the same premise. */
    @Test fun partialAndOtherPremise() = forBothStores { flowBacked ->
        val mustAf = taint(listOf(f), Tail.ANY_TAINT, Layer.NORMAL)
        val deep = taint(listOf(f, g), Tail.EXACT, Layer.DEMAND)
        val s = store(flowBacked, true, P to exactA, P to deep, P to mustAf)
        assertEquals(setOf(Triple(P, pat(emptyList(), Tail.EXACT), Layer.DEMAND)),
            rows(s.demandEdges(Direction.FORWARD)), "flowBacked=$flowBacked: a.$ stays, a.f.g.$ is covered")
        assertEquals(setOf(Triple(P, pat(emptyList(), Tail.EXACT), Layer.DEMAND),
            Triple(P, pat(listOf(f, g), Tail.EXACT), Layer.DEMAND),
            Triple(P, pat(listOf(f), Tail.ANY_TAINT), Layer.NORMAL)), rows(s.all()))

        // The NORMAL MUST of another premise covers nothing.
        val other = store(flowBacked, true, P to mayAf, P to exactA, P2 to mustA)
        assertEquals(t15Demand(P), rows(other.demandEdges(Direction.FORWARD)))
        // A NORMAL a.MUST/{f} covers a.$, keeps a.f.[any] (excluded first step) and keeps a.[any] ({f} is not a
        // subset of the empty exclusion of [any]).
        val mustExcluded = taint(emptyList(), Tail.ANY_TAINT, Layer.NORMAL, ExclusionSet.of(f))
        val excluded = store(flowBacked, true, P to mayAf, P to exactA, P to mustExcluded)
        assertEquals(setOf(Triple(P, pat(listOf(f), Tail.ANY), Layer.DEMAND)),
            rows(excluded.demandEdges(Direction.FORWARD)), "flowBacked=$flowBacked")
        val mayA = taint(emptyList(), Tail.ANY, Layer.DEMAND)
        val atPath = store(flowBacked, true, P to mayA, P to mustExcluded)
        assertEquals(listOf<Pair<PremiseKey, Facts>>(P to mayA), atPath.demandEdges(Direction.FORWARD).toList())
        assertEquals(emptyList(), store(flowBacked, true, P to mayA, P to mustA).demandEdges(Direction.FORWARD).toList())
    }

    /** HZ2: PremiseSet rows, protected rows and REACH rows do not change. */
    @Test fun unchangedRows() = forBothStores { flowBacked ->
        val set = m.premiseOf(listOf(P, P2))
        assertIs<PremiseSet>(set)
        val onSet = arrayOf(set to mustA, set to mayAf, set to exactA)
        assertEquals(store(flowBacked, false, *onSet).demandEdges(Direction.FORWARD).toList(),
            store(flowBacked, true, *onSet).demandEdges(Direction.FORWARD).toList(), "flowBacked=$flowBacked")
        assertEquals(t15All(set), rows(store(flowBacked, true, *onSet).demandEdges(Direction.FORWARD)),
            "A PremiseSet row is handed off, NORMAL and DEMAND, with no cover")

        val protectedExact = exactA.withProtection(exactA.root)
        val p = store(flowBacked, true, P to protectedExact, P to mustA)
        val handed = p.demandEdges(Direction.FORWARD).toList()
        assertEquals(1, handed.size)
        assertEquals(protectedExact, handed.single().second)

        val r = store(flowBacked, true, P to Reach.DEMAND, P to mustA)
        assertEquals(listOf<Pair<PremiseKey, Facts>>(P to Reach.DEMAND), r.demandEdges(Direction.FORWARD).toList())
    }
}
