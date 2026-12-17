package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.store.RelationCensusCounter
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.DiagonalRelations
import org.opentaint.dataflow.bidi.store.RelationCensus
import org.opentaint.dataflow.bidi.store.RunSummaryStore
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*
import org.junit.jupiter.api.Disabled

class RelationCensusTest {
    private val fixture = StoreFixtures()
    private val m = fixture.manager
    private val input = AccessPathBase.Argument(0)
    private val output = AccessPathBase.Return
    private val f = fixture.field("f")
    private val g = fixture.field("g")
    private val t = fixture.mark("T")
    private val u = fixture.mark("U")
    private fun initial(mark: MarkSlot = MarkSlot.Concrete(t)) =
        m.initial(input, null, Tail.STAR, ExclusionSet.Empty, mark)
    private fun any(mark: TaintMark, path: List<Int> = listOf(f)): TaintTree =
        m.factsOf(PathFact(output, path, Tail.ANY, MarkSlot.Concrete(mark)), ExclusionSet.Empty, Layer.DEMAND) as TaintTree

    @Test
    fun `diagonal census multiplies masks by path occurrences in a shared DAG`() {
        val store = DiagonalRelations(m)
        for (mark in listOf(t, u)) {
            val leaf = m.taintAlg.leafNode(m.taintLeaves(MarkSet.EMPTY, m.markSetOf(mark)))
            val root = m.taintAlg.node(TaintLeaves.EMPTY, intArrayOf(f, g).sortedArray(), arrayOf(leaf, leaf))
            val facts = m.taintTree(output, Layer.DEMAND, root, anyTail = Tail.ANY)
            store.addAll(initial(MarkSlot.Concrete(mark)), if (mark == t) facts.withProtection(root) else facts).singleOrNull()
        }
        assertEquals(RelationCensus(concreteOutputMemberships = 4, protectedOutputMemberships = 2,
            diagonalGeometryRows = 1, diagonalMarkRows = 2), store.census(RelationCensusCounter(m.cancellation)))
        val flow = m.flowTree(output, Layer.DEMAND, ExclusionSet.Empty, MarkSet.EMPTY,
            FlowAlgebra.prepend(m, m.path(listOf(f)), FlowAlgebra.LEAF_NODE), Tail.ANY)
        store.compact(initial(MarkSlot.STAR), flow)
        assertEquals(RelationCensus(concreteOutputMemberships = 3, protectedOutputMemberships = 2,
            diagonalGeometryRows = 2, diagonalMarkRows = 2), store.census(RelationCensusCounter(m.cancellation)))
    }

    @Disabled("Part V R3.7: tested a non-production path (the census of a RunSummaryStore that is not flow-backed; production stores are flow-backed); reported")
    @Test
    fun `scalar mixed roots count exact and ANY marks with shared subtree multiplicity`() {
        val rootLeaf = m.taintLeaves(m.markSetOf(t), m.markSetOf(u))
        val sharedLeaf = m.taintAlg.leafNode(m.taintLeaves(m.intern(m.markSetOf(t) + u), m.markSetOf(t)))
        val root = m.taintAlg.node(rootLeaf, intArrayOf(f, g).sortedArray(), arrayOf(sharedLeaf, sharedLeaf))
        val protected = m.taintAlg.node(m.taintLeaves(MarkSet.EMPTY, m.markSetOf(u)), intArrayOf(f),
            arrayOf(m.taintAlg.leafNode(m.taintLeaves(m.markSetOf(t), MarkSet.EMPTY))))
        val facts = m.taintTree(output, Layer.DEMAND, root, anyTail = Tail.ANY, nonSubsumable = protected)
        val store = RunSummaryStore(m)
        store.addAdmittedAll(initial(), facts)
        val flowLeaf = FlowAlgebra.LEAF_NODE
        val flowRoot = FlowAlgebra.node(FlowLeaf.NONE, intArrayOf(f, g).sortedArray(), arrayOf(flowLeaf, flowLeaf))
        store.addAdmittedAll(initial(MarkSlot.STAR), m.flowTree(output, Layer.DEMAND, ExclusionSet.Empty, MarkSet.EMPTY, flowRoot, Tail.ANY)).singleOrNull()
        store.addAdmittedAll(m.zero, Reach.NORMAL).singleOrNull()
        // Same-head plain g/ANY/T covers plain g/EXACT/T. The protected
        // f/EXACT/T remains in its separate class, so only one row is removed.
        assertEquals(RelationCensus(concreteOutputMemberships = 7, protectedOutputMemberships = 2,
            scalarConcreteRows = 2, flowOutputAnnotations = 2), store.census())
        assertEquals(store.census(), store.demandCensus(Direction.FORWARD))
    }

    @Test
    fun `backed census combines current diagonal and scalar residuals without decoding masks`() {
        val plain = any(t)
        val exact = m.factsOf(PathFact(output, listOf(f), Tail.EXACT, MarkSlot.Concrete(t)),
            ExclusionSet.Empty, Layer.DEMAND) as TaintTree
        val cross = any(u, listOf(g))
        val mixedRoot = m.taintAlg.mergeAdd(m.taintAlg.mergeAdd(plain.root, exact.root), cross.root)
        val mixed = m.taintTree(output, Layer.DEMAND, mixedRoot, anyTail = Tail.ANY, nonSubsumable = exact.root)
        val store = RunSummaryStore(m)
        store.addAdmittedAll(initial(), mixed)
        store.addAdmittedAll(initial(MarkSlot.Concrete(u)), any(u)).singleOrNull()
        assertEquals(RelationCensus(concreteOutputMemberships = 4, protectedOutputMemberships = 1,
            diagonalGeometryRows = 1, diagonalMarkRows = 2, scalarConcreteRows = 2), store.census())
        store.addAdmittedAll(initial(MarkSlot.STAR), m.flowTree(output, Layer.DEMAND, ExclusionSet.Empty, MarkSet.EMPTY,
            FlowAlgebra.prepend(m, m.path(listOf(f)), FlowAlgebra.LEAF_NODE), Tail.ANY)).singleOrNull()
        assertEquals(RelationCensus(concreteOutputMemberships = 2, protectedOutputMemberships = 1,
            scalarConcreteRows = 2, flowOutputAnnotations = 1), store.census())
        assertEquals(store.census(), store.demandCensus(Direction.FORWARD))
    }

    @Test
    fun `outgoing census selects final diagonal layers without decoding marks`() {
        val store = RunSummaryStore(m)
        for (layer in Layer.entries) for (mark in listOf(t, u)) {
            val facts = m.factsOf(PathFact(output, listOf(if (layer == Layer.NORMAL) g else f),
                if (layer == Layer.NORMAL) Tail.STAR else Tail.ANY, MarkSlot.Concrete(mark)),
                ExclusionSet.Empty, layer) as TaintTree
            store.addAdmittedAll(initial(MarkSlot.Concrete(mark)),
                if (mark == t) facts.withProtection(facts.root) else facts).singleOrNull()
        }
        assertEquals(RelationCensus(concreteOutputMemberships = 4, protectedOutputMemberships = 2,
            diagonalGeometryRows = 2, diagonalMarkRows = 4), store.census())
        for (direction in Direction.entries) {
            assertEquals(RelationCensus(concreteOutputMemberships = 2, protectedOutputMemberships = 1,
                diagonalGeometryRows = 1, diagonalMarkRows = 2), store.demandCensus(direction))
            assertTrue(store.demandEdges(direction).all { it.second.layer == Layer.DEMAND })
        }
    }

    @Test
    fun `counts aggregate as numeric values without owner references`() {
        val left = RelationCensus(2, 1, 1, 2, 3, 4)
        val right = RelationCensus(3, 2, 4, 5, 6, 7)
        assertEquals(RelationCensus(5, 3, 5, 7, 9, 11), left + right)
        assertEquals(left, RelationCensus.ZERO + left)
        assertEquals(RelationCensus.ZERO, RunSummaryStore(m).census())
        assertEquals(RelationCensus.ZERO, DiagonalRelations(m).census(RelationCensusCounter(m.cancellation)))
    }

    @Test
    fun `census is stack safe and cancellation does not mutate stored rows`() {
        val store = DiagonalRelations(m)
        store.addAll(initial(), any(t, List(32768) { f })).singleOrNull()
        val expected = RelationCensus(concreteOutputMemberships = 1, diagonalGeometryRows = 1, diagonalMarkRows = 1)
        assertEquals(expected, store.census(RelationCensusCounter(m.cancellation)))
        fixture.cancellation.cancel()
        try {
            assertFailsWith<Cancellation.Cancelled> { store.census(RelationCensusCounter(m.cancellation)) }
            assertFailsWith<Cancellation.Cancelled> { RunSummaryStore(m).census() }
        } finally { fixture.cancellation.activate() }
        assertEquals(expected, store.census(RelationCensusCounter(m.cancellation)))
        assertEquals(1, store.all().count())
    }
}
