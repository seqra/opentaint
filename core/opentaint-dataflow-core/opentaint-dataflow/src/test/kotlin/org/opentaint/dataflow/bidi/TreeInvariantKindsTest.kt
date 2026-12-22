package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.MethodEdgeStore
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class TreeInvariantKindsTest {
    private val fx = StoreFixtures()
    private val ap = fx.manager
    private val ops = fx.ops
    private val x = AccessPathBase.Argument(0)
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val cls = ap.accessors.index(ClassStaticAccessor("Box"))
    private val t = MarkSlot.Concrete(fx.mark("T"))
    private val u = MarkSlot.Concrete(fx.mark("U"))
    private val starStart = ap.initial(fx.pattern(x, tail = Tail.STAR, mark = t))
    private val exactStart = ap.initial(fx.pattern(x, tail = Tail.EXACT, mark = t))

    @Test
    fun `a mixed cut gives each path its own kind before and after point admission`() {
        val retained = packet(listOf(f), Tail.STAR)
        val exact = packet(listOf(f, f, f), Tail.EXACT)
        val star = packet(listOf(g, g, g), Tail.STAR)
        val expected = listOf(retained, packet(listOf(f, f), Tail.ANY), packet(listOf(g, g), Tail.ANY, kind = AnyKind.WO))
        compare(listOf(retained, exact, star), expected, starStart, 2)
    }

    @Test
    fun `two marks at the same cut prefix keep the kind of their own source slot`() {
        val exact = packet(listOf(f, g), Tail.EXACT)
        val any = packet(listOf(f, g), Tail.ANY, u, AnyKind.RO)
        compare(listOf(exact, any), listOf(packet(listOf(f), Tail.ANY, kind = AnyKind.WO),
            packet(listOf(f), Tail.ANY, u)), exactStart, 1)
    }

    @Test
    fun `plain and protected paths that cut to the same mark both survive with or without a premise`() {
        val protected = packet(listOf(f, g), Tail.STAR).protect()
        val plain = packet(listOf(f, h), Tail.STAR)
        val together = pack(listOf(protected, plain))
        assertSame(together, cut(together, starStart, 2).single())
        for (start in listOf(starStart, null)) {
            val result = packet(listOf(f), Tail.ANY, kind = if (start == null) AnyKind.RW else AnyKind.WO)
            compare(listOf(protected, plain), listOf(result, result.protect()), start, 1)
        }
    }

    @Test
    fun `shared source slots at different remaining budgets cut after the last class edge`() {
        val shared = pack(listOf(packet(listOf(g, h), Tail.EXACT), packet(listOf(g, h), Tail.STAR, u)))
        val root = union(ap.taintAlg.prepend(ap, ap.path(listOf(cls)), shared.root),
            ap.taintAlg.prepend(ap, ap.path(listOf(f, cls)), shared.root))
        assertSame(root.child(cls), root.child(f)!!.child(cls))
        val expected = listOf(listOf(cls, g), listOf(f, cls)).flatMap {
            listOf(packet(it, Tail.ANY), packet(it, Tail.ANY, u, AnyKind.WO))
        }
        assertEquals(leaves(expected), leaves(cut(shared.withRoot(root), starStart, 1)))
    }

    @Test
    fun `one common kind needs only one overflow packet`() {
        val inputs = listOf(packet(listOf(f, g), Tail.EXACT), packet(listOf(f, h), Tail.ANY, u, AnyKind.WO))
        val expected = listOf(packet(listOf(f), Tail.ANY, t, AnyKind.WO), packet(listOf(f), Tail.ANY, u, AnyKind.WO))
        assertEquals(pack(expected), cut(pack(inputs), exactStart, 1).single())
    }

    @Test
    fun `cancellation after the first cut slot stops the second`() {
        val inputs = listOf(packet(listOf(f, g), Tail.EXACT), packet(listOf(f, h), Tail.STAR, u))
        val expected = packet(listOf(f), Tail.ANY)
        val sent = mutableListOf<Facts>()
        val out = object : ApOut {
            override fun result(f: Facts) {
                sent += f
                ap.cancellation.cancel()
            }
            override fun markRequest(mark: TaintMark) = error("No request expected")
        }
        assertFailsWith<Cancellation.Cancelled> { ops.limit(pack(inputs), 1, out, starStart) }
        assertEquals(expected, sent.single())
    }

    @Test
    fun `all protection masks agree with singleton cuts across tail kinds and run modes`() {
        val headers = AnyKind.entries.map { Tail.ANY to it } +
            listOf(Tail.STAR to AnyKind.RW, Tail.ANY_TAINT to AnyKind.RW)
        for ((tail, kind) in headers) {
            val inputs = listOf(packet(listOf(f), tail, t, kind), packet(listOf(g, cls, f, h), Tail.EXACT),
                packet(listOf(g, cls, f, h), tail, u, kind), packet(listOf(f, f, g), tail, t, kind))
            for (mask in 0 until (1 shl inputs.size)) {
                val parts = inputs.mapIndexed { i, part -> if (mask and (1 shl i) == 0) part else part.protect() }
                val packed = pack(parts)
                for (start in listOf(starStart, exactStart, null)) for (run1 in listOf(false, true)) {
                    val separate = parts.flatMap { cut(it, start, 2, run1) }
                    assertEquals(leaves(separate), leaves(cut(packed, start, 2, run1)),
                        "tail=$tail kind=$kind mask=$mask start=${start?.tail} run1=$run1")
                }
            }
        }
    }

    private fun TaintTree.protect() = withProtection(root)

    private fun packet(path: List<Int>, tail: Tail, mark: MarkSlot.Concrete = t, kind: AnyKind = AnyKind.RW) =
        assertIs<TaintTree>(ap.factsOf(PathFact(x, path, tail, mark), ExclusionSet.Empty, Layer.DEMAND, kind))

    private fun union(a: TaintNode, b: TaintNode) = ap.taintAlg.mergeAdd(a, b, ap.cancellation)

    private fun pack(inputs: List<TaintTree>): TaintTree {
        val header = inputs.firstOrNull { it.root.hasAny } ?: inputs.first()
        return ap.taintTree(x, Layer.DEMAND, inputs.map { it.root }.reduce(::union), header.exclusion,
            header.anyTail, inputs.mapNotNull { it.nonSubsumable }.reduceOrNull(::union), header.anyKind)
    }

    private fun cut(value: TaintTree, start: InitialAp?, limit: Int, run1: Boolean = false) = CollectingOut().also {
        ops.limit(value, limit, it, start, run1)
        assertTrue(it.markRequests.isEmpty())
    }.results

    private data class Leaf(val pattern: Pattern, val layer: Layer, val kind: AnyKind, val protected: Boolean)

    private fun leaves(results: List<Facts>) = buildSet {
        for (value in results) {
            val tree = assertIs<TaintTree>(value)
            for (pattern in ops.leaves(tree)) {
                add(Leaf(pattern, tree.layer, tree.leafKind(pattern), tree.protectionClass()))
            }
        }
    }

    private fun compare(inputs: List<TaintTree>, expected: List<TaintTree>, start: InitialAp?, limit: Int) {
        for (order in listOf(inputs, inputs.asReversed())) {
            val singletons = order.flatMap { cut(it, start, limit) }
            assertEquals(leaves(expected), leaves(singletons))
            for (partition in listOf(order, listOf(pack(order)), listOf(pack(order.dropLast(1)), pack(order.takeLast(2))),
                listOf(pack(order), order.first(), pack(order)))) {
                val results = partition.flatMap { cut(it, start, limit) }
                assertEquals(leaves(singletons), leaves(results))
                val store = MethodEdgeStore(ap, fx.method, fx.lm, limit)
                val point = fx.inst(1)
                val premise = start ?: ap.zero
                for (value in results) store.addAll(point, premise, value)
                assertEquals(leaves(expected), leaves(store.edgesAt(point, premise).map { it.second }.toList()))
            }
        }
    }
}
