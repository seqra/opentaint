package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.MethodEdgeStore
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class PassGroupingRowTest {
    private val fx = StoreFixtures()
    private val ap = fx.manager
    private val ops = fx.ops
    private val input = AccessPathBase.Argument(0)
    private val result = AccessPathBase.Return
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val t = MarkSlot.Concrete(fx.mark("T"))
    private val u = MarkSlot.Concrete(fx.mark("U"))
    private val limit = 2
    private val mode = ApMode(false, Direction.BACKWARD, limit)
    private val start = ap.initial(fx.pattern(input, tail = Tail.STAR, mark = t))
    private val rowPremise = ap.initial(fx.pattern(input, tail = Tail.STAR, mark = MarkSlot.STAR))
    private val row = ap.factsOf(PathFact(result, emptyList(), Tail.ANY, MarkSlot.STAR),
        ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO)

    @Test
    fun `a row assigns a kind only to marks that pass the gate at that position`() {
        val at = offer(emptyList())
        val below = offer(listOf(f), u)
        val separate = setOf(leaf(result, kind = AnyKind.RO), leaf(result, mark = u))
        compare(listOf(at, below), ap.zero, ::applyRow, separate)

        // The ordinary point store itself can merge those compatible input packets.
        for (order in listOf(listOf(at, below), listOf(below, at))) {
            val storedInput = assertIs<TaintTree>(store(ap.zero, order).single())
            assertEquals(typedLeaves(order), typedLeaves(listOf(storedInput)))
            assertEquals(separate, typedLeaves(applyRow(storedInput)))
        }
    }

    @Test
    fun `only equal coordinates in the same protection class join their kinds`() {
        val at = offer(emptyList())
        val below = offer(listOf(f))
        val rw = setOf(leaf(result))
        compare(listOf(at, below), ap.zero, ::applyRow,
            rw + leaf(result, kind = AnyKind.RO), storedSeparate = rw)

        val protectedAt = at.withProtection(at.root)
        assertEquals(setOf(protectedAt, below), store(ap.zero, listOf(protectedAt, below)).toSet())
        compare(listOf(protectedAt, below), ap.zero, ::applyRow,
            rw + leaf(result, kind = AnyKind.RO, protected = true))
    }

    @Test
    fun `a RO row preserves the results of pure RO field siblings at equal depth`() {
        val expected = setOf(leaf(result))
        compare(listOf(offer(listOf(f)), offer(listOf(g))), ap.zero, ::applyRow, expected)
    }

    @Test
    fun `a mark excluded by the output cannot change another mark kind`() {
        val noU = MarkSlot.Star(ap.markSetOf(u.mark))
        val excludingRow = ap.factsOf(PathFact(result, emptyList(), Tail.ANY, noU),
            ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO)
        fun apply(value: TaintTree) = CollectingOut().also { out ->
            val selected = assertNotNull(ops.satisfying(value, rowPremise, mode))
            ops.applySummary(selected, rowPremise, excludingRow, mode, out, original = ap.zero)
            assertTrue(out.markRequests.isEmpty())
        }.results
        val at = offer(emptyList())
        val below = offer(listOf(f), u)
        assertTrue(apply(below).isEmpty())
        compare(listOf(at, below), ap.zero, ::apply, setOf(leaf(result, kind = AnyKind.RO)))
    }

    @Test fun `a concrete target and a field exclusion retain the singleton decision`() {
        val parts = listOf(offer(emptyList()), offer(listOf(f), u))
        val concrete = ap.factsOf(PathFact(result, emptyList(), Tail.ANY, u),
            ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO)
        fun apply(tree: TaintTree) = CollectingOut().also { out ->
            ops.applySummary(tree, start, concrete, mode, out, original = ap.zero)
        }.results
        compare(parts, ap.zero, ::apply, setOf(leaf(result, mark = u, kind = AnyKind.RO)))
        val exceptF = ap.initial(fx.pattern(input, tail = Tail.STAR, mark = MarkSlot.STAR,
            exclusion = ExclusionSet.of(f)))
        fun filtered(tree: TaintTree) = CollectingOut().also { out ->
            ops.applySummary(tree, exceptF, row, mode, out, original = ap.zero)
        }.results
        compare(parts, ap.zero, ::filtered, setOf(leaf(result, kind = AnyKind.RO)))
    }

    @Test fun `the key rule consumes only the must marks at the premise`() {
        val must = fx.fact(input, tail = Tail.ANY_TAINT, mark = t) as TaintTree
        val exact = fx.fact(input, tail = Tail.EXACT, mark = u) as TaintTree
        val below = fx.fact(input, listOf(f), Tail.ANY_TAINT, t) as TaintTree
        val initial = ap.initial(fx.pattern(input, tail = Tail.EXACT, mark = MarkSlot.STAR))
        val forward = ApMode(false, Direction.FORWARD, limit)
        val normal = Leaf(fx.pattern(result, tail = Tail.ANY_TAINT, mark = t), Layer.NORMAL, AnyKind.RW, false)
        fun apply(tree: TaintTree) = CollectingOut().also { out ->
            ops.applySummary(tree, rowPremise, row, forward, out, original = initial)
        }.results
        val parts = listOf(must, exact, below)
        val expected = setOf(normal, leaf(result, mark = u, kind = AnyKind.RO), leaf(result))
        assertEquals(expected, typedLeaves(parts.flatMap(::apply)))
        assertEquals(expected, typedLeaves(apply(pack(parts))))
    }

    @Test fun `FLOW contributes both kinds before the cut and registers each exclusion once`() {
        fun flow(path: List<Int>) = ap.factsOf(PathFact(input, path, Tail.ANY, MarkSlot.STAR),
            ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO)
        val at = flow(emptyList())
        val below = flow(listOf(f))
        val both = ap.mergeAddDelta(at, below).first
        fun apply(tree: Facts) = CollectingOut().also { ops.applySummary(tree, rowPremise, row, mode, it) }.results
        val output = apply(both)
        assertEquals(setOf(AnyKind.RO, AnyKind.RW), output.map { it.groupKey.anyKind }.toSet())
        assertEquals((apply(at) + apply(below)).toSet(), output.toSet())
        val excluding = ap.factsOf(PathFact(result, emptyList(), Tail.ANY, MarkSlot.Star(ap.markSetOf(u.mark))),
            ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO)
        val first = CollectingOut()
        ops.applySummary(both, rowPremise, excluding, ApMode(true, Direction.FORWARD, 1), first)
        assertEquals(listOf(u.mark), first.markRequests)
    }

    @Test fun `summary and record view keep both classes when sibling paths collapse`() {
        val left = offer(listOf(f))
        val parts = listOf(left.withProtection(left.root), offer(listOf(g)))
        val expected = setOf(leaf(result), leaf(result, protected = true))
        compare(parts, ap.zero, ::applyRow, expected)
        val view = RecordLeafView(rowPremise.toPattern(),
            Conclusion(PathFact(result, emptyList(), Tail.ANY, MarkSlot.STAR), ExclusionSet.Empty, true, AnyKind.WO))
        fun apply(tree: TaintTree) = CollectingOut().also {
            ops.applyRecordLeaf(tree, view, false, mode, it, original = ap.zero)
        }.results
        compare(parts, ap.zero, ::apply, expected)
    }

    @Test fun `a plain and a protected conclusion can graft to the same output`() {
        fun star(base: AccessPathBase, path: List<Int>, mark: MarkSlot) =
            fx.fact(base, path, Tail.STAR, mark) as TaintTree
        val at = star(input, emptyList(), t)
        val below = star(input, listOf(f), t)
        val plain = star(result, listOf(f), u)
        val root = star(result, emptyList(), u)
        val protected = root.withProtection(root.root)
        fun apply(tree: TaintTree, row: TaintTree) = CollectingOut().also {
            ops.applySummary(tree, start, row, mode, it, original = ap.zero)
        }.results
        val scalar = listOf(at, below).flatMap { apply(it, plain) + apply(it, protected) }
        val grouped = apply(pack(listOf(at, below)), pack(listOf(plain, protected)))
        val observed = typedLeaves(grouped)
        assertEquals(typedLeaves(scalar), observed)
        assertEquals(setOf(false, true), observed.filter { it.pattern.fact.path == listOf(f) }.map { it.protected }.toSet())
    }

    private data class Leaf(val pattern: Pattern, val layer: Layer, val kind: AnyKind, val protected: Boolean)

    private fun compare(
        inputs: List<TaintTree>, original: PremiseKey, operation: (TaintTree) -> List<Facts>,
        separate: Set<Leaf>, storedSeparate: Set<Leaf> = separate,
    ) {
        for (order in listOf(inputs, inputs.asReversed())) {
            val packed = pack(order)
            assertEquals(typedLeaves(order), typedLeaves(listOf(packed)))
            val separateOutput = order.flatMap(operation)
            assertEquals(separate, typedLeaves(separateOutput))
            val limited = separateOutput.flatMap(::cut)
            for (partition in listOf(listOf(packed), listOf(order.first(), packed), listOf(packed, packed))) {
                val replies = partition.flatMap(operation)
                assertEquals(separate, typedLeaves(replies))
                assertEquals(typedLeaves(limited), typedLeaves(replies.flatMap(::cut)))
                assertEquals(storedSeparate, typedLeaves(store(original, replies)))
            }
        }
    }

    private fun typedLeaves(values: List<Facts>): Set<Leaf> = buildSet {
        for (value in values) for (packet in value.membershipPackets(ap)) {
            val tree = assertIs<TaintTree>(packet)
            for (pattern in ops.leaves(tree)) {
                add(Leaf(pattern, tree.layer, tree.leafKind(pattern), tree.protectionClass()))
            }
        }
    }

    private fun store(premise: PremiseKey, packets: List<Facts>): List<Facts> {
        val store = MethodEdgeStore(ap, fx.method, fx.lm, limit)
        val point = fx.inst(1)
        for (packet in packets) store.addAll(point, premise, packet)
        return store.edgesAt(point, premise).map { it.second }.toList()
    }

    private fun cut(value: Facts): List<Facts> = CollectingOut().also { out ->
        ops.limit(value, limit, out, start)
        assertTrue(out.markRequests.isEmpty())
    }.results

    private fun applyRow(value: TaintTree): List<Facts> = CollectingOut().also { out ->
        val eligible = assertNotNull(ops.satisfying(value, rowPremise, mode))
        ops.applySummary(eligible, rowPremise, row, mode, out, original = ap.zero)
        assertTrue(out.markRequests.isEmpty())
    }.results

    private fun pack(packets: List<TaintTree>): TaintTree {
        // Exact leaves have no any-kind header of their own.
        val header = packets.firstOrNull { it.root.hasAny } ?: packets.first()
        return ap.taintTree(header.base, header.layer, packets.map { it.root }.reduce(::union), header.exclusion,
            header.anyTail, packets.mapNotNull { it.nonSubsumable }.reduceOrNull(::union), header.anyKind)
    }

    private fun union(left: TaintNode, right: TaintNode): TaintNode = ap.taintAlg.mergeAdd(left, right, ap.cancellation)

    private fun offer(path: List<Int>, mark: MarkSlot.Concrete = t): TaintTree =
        packet(path, Tail.ANY, mark, AnyKind.RO)

    private fun packet(path: List<Int>, tail: Tail, mark: MarkSlot.Concrete = t, kind: AnyKind = AnyKind.RW): TaintTree =
        assertIs<TaintTree>(ap.factsOf(PathFact(input, path, tail, mark), ExclusionSet.Empty, Layer.DEMAND, kind))

    private fun leaf(base: AccessPathBase, path: List<Int> = emptyList(), mark: MarkSlot.Concrete = t,
                     tail: Tail = Tail.ANY, kind: AnyKind = AnyKind.RW, protected: Boolean = false): Leaf =
        Leaf(fx.pattern(base, path, tail, mark), Layer.DEMAND, kind, protected)
}
