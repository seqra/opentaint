package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.ap.ExclusionSet
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.crossLayerRemaining
import org.opentaint.dataflow.bidi.store.crossLayerRemainingAny
import org.opentaint.dataflow.bidi.store.crossLayerRemainingFlow
import kotlin.test.*

/**
 * The cross-layer cover N.6 (spec/must-cover-rules.md N.6, spec/must-cover-apply-implementation.md N.4 and C1):
 * a NORMAL leaf n covers a DEMAND leaf d of the same base; neither is protected. `null` = all of d is covered; an
 * uncovered d comes back as the same object.
 */
class CrossLayerCoverTest {
    private val fx = StoreFixtures()
    private val m = fx.manager
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val tMark = fx.mark("T")
    private val uMark = fx.mark("U")
    private val T = MarkSlot.Concrete(tMark)
    private val U = MarkSlot.Concrete(uMark)
    private val NONE = ExclusionSet.Empty

    private fun ex(vararg ids: Int): ExclusionSet = ExclusionSet.of(ids)
    private fun taint(path: List<Int>, tail: Tail, layer: Layer, e: ExclusionSet = NONE, mark: MarkSlot = T,
                      base: AccessPathBase = x): TaintTree =
        m.factsOf(PathFact(base, path, tail, mark), e, layer) as TaintTree
    private fun demand(path: List<Int>, tail: Tail, e: ExclusionSet = NONE, mark: MarkSlot = T,
                       base: AccessPathBase = x) = taint(path, tail, Layer.DEMAND, e, mark, base)
    private fun normal(path: List<Int>, tail: Tail, e: ExclusionSet = NONE, mark: MarkSlot = T,
                       base: AccessPathBase = x) = taint(path, tail, Layer.NORMAL, e, mark, base)
    private fun marks(ms: List<TaintMark>): MarkSet = MarkSet(ms.map { it.id }.toIntArray())
    private fun flow(path: List<Int>, tail: Tail, layer: Layer, e: ExclusionSet = NONE, mx: MarkSet = MarkSet.EMPTY,
                     base: AccessPathBase = x): FlowTree =
        m.factsOf(PathFact(base, path, tail, MarkSlot.Star(mx)), e, layer) as FlowTree
    /** Several single-leaf TAINT trees of one header as one tree (the tree is a set of facts). */
    private fun merged(vararg trees: TaintTree): TaintTree {
        val first = trees.first()
        val span = trees.firstOrNull { it.root.hasAny }
        return m.taintTree(first.base, first.layer,
            trees.drop(1).fold(first.root) { root, t -> m.taintAlg.mergeAdd(root, t.root) },
            span?.exclusion ?: NONE, span?.anyTail ?: Tail.ANY_TAINT)
    }
    private fun mergedFlow(vararg trees: FlowTree): FlowTree {
        val first = trees.first()
        return m.flowTree(first.base, first.layer, first.exclusion, first.markExclusion,
            trees.drop(1).fold(first.root) { root, t -> FlowAlgebra.mergeAdd(root, t.root) }, first.tail)
    }
    private fun leaves(facts: Facts?): Set<Pattern> = facts?.let { fx.ops.leaves(it).toSet() } ?: emptySet()
    private fun pat(path: List<Int>, tail: Tail, e: ExclusionSet = NONE, mark: MarkSlot = T,
                    base: AccessPathBase = x) = Pattern(PathFact(base, path, tail, mark), e)
    private fun show(t: Facts): String = leaves(t).joinToString(prefix = "{", postfix = "}") {
        "${it.fact.base}${it.fact.path}.${it.fact.tail}/${it.exclusion}(${it.fact.mark})"
    } + "," + t.layer

    private fun remaining(d: TaintTree, vararg covers: Facts) = crossLayerRemaining(m, d, covers.asSequence())
    private fun remainingFlow(d: FlowTree, vararg covers: Facts) = crossLayerRemainingFlow(m, d, covers.asSequence())

    private fun assertCovered(d: TaintTree, vararg n: Facts) =
        assertNull(remaining(d, *n), "${n.map(::show)} must cover ${show(d)}")
    private fun assertKept(d: TaintTree, vararg n: Facts) =
        assertSame(d, remaining(d, *n), "${n.map(::show)} must not cover ${show(d)}; the input object stays")
    private fun assertFlowCovered(d: FlowTree, vararg n: Facts) =
        assertNull(remainingFlow(d, *n), "${n.map(::show)} must cover ${show(d)}")
    private fun assertFlowKept(d: FlowTree, vararg n: Facts) =
        assertSame(d, remainingFlow(d, *n), "${n.map(::show)} must not cover ${show(d)}; the input object stays")

    /** T1: each TAINT row of N.6, with and without exclusions, at the base and below a field. */
    @Test fun taintRows() {
        for (p in listOf(emptyList(), listOf(h))) {
            val mustAll = normal(p, Tail.ANY_TAINT)
            val mustF = normal(p, Tail.ANY_TAINT, ex(f))
            val exact = normal(p, Tail.EXACT)

            // n = p.[any-taint]/E: d strictly below p with an admitted first step, each tail.
            for (n in listOf(mustAll, mustF)) {
                assertCovered(demand(p + g, Tail.EXACT), n)
                assertCovered(demand(p + g, Tail.ANY), n)
                assertCovered(demand(p + g, Tail.ANY_TAINT, ex(h)), n)
                assertCovered(demand(p + g, Tail.STAR, ex(h)), n)
                assertCovered(demand(p + g, Tail.STAR), n)
                assertCovered(demand(p + listOf(g, f), Tail.EXACT), n)
                assertCovered(demand(p + listOf(g, f), Tail.ANY), n)
            }
            assertCovered(demand(p + f, Tail.ANY), mustAll)
            assertCovered(demand(p + f, Tail.EXACT), mustAll)
            assertCovered(demand(p + listOf(f, g), Tail.ANY), mustAll)
            // p.[any-taint]/{f} keeps p.f.[any] and removes p.g.[any]; the excluded first step keeps each leaf below it.
            assertKept(demand(p + f, Tail.ANY), mustF)
            assertCovered(demand(p + g, Tail.ANY), mustF)
            assertKept(demand(p + f, Tail.EXACT), mustF)
            assertKept(demand(p + listOf(f, g), Tail.EXACT), mustF)
            assertKept(demand(p + f, Tail.ANY_TAINT), mustF)
            assertKept(demand(p + f, Tail.STAR), mustF)

            // n = p.[any-taint]/E: d = p.$, for every E.
            assertCovered(demand(p, Tail.EXACT), mustAll)
            assertCovered(demand(p, Tail.EXACT), mustF)
            assertCovered(demand(p, Tail.EXACT), normal(p, Tail.ANY_TAINT, ex(f, g)))

            // n = p.[any-taint]/E: d = p.tail/E' at p for tail in {[any-taint], [any], *} only when E is a subset of E'.
            assertCovered(demand(p, Tail.ANY), mustAll)                          // E' = {} for [any]
            assertCovered(demand(p, Tail.ANY_TAINT), mustAll)
            assertCovered(demand(p, Tail.ANY_TAINT, ex(g)), mustAll)
            assertCovered(demand(p, Tail.STAR), mustAll)
            assertCovered(demand(p, Tail.STAR, ex(g)), mustAll)
            assertKept(demand(p, Tail.ANY), mustF)                               // {f} is not a subset of {}
            assertCovered(demand(p, Tail.ANY_TAINT, ex(f)), mustF)
            assertCovered(demand(p, Tail.ANY_TAINT, ex(f, g)), mustF)
            assertKept(demand(p, Tail.ANY_TAINT, ex(g)), mustF)
            assertKept(demand(p, Tail.ANY_TAINT), mustF)
            assertCovered(demand(p, Tail.STAR, ex(f)), mustF)
            assertCovered(demand(p, Tail.STAR, ex(f, g)), mustF)
            assertKept(demand(p, Tail.STAR, ex(g)), mustF)
            assertKept(demand(p, Tail.STAR), mustF)

            // n = p.$ covers only d = p.$.
            assertCovered(demand(p, Tail.EXACT), exact)
            for (d in listOf(demand(p, Tail.ANY), demand(p, Tail.ANY_TAINT), demand(p, Tail.STAR),
                demand(p + f, Tail.EXACT), demand(p + f, Tail.ANY), demand(p + f, Tail.ANY_TAINT)))
                assertKept(d, exact)

            // A MUST covers nothing above or beside it, and nothing in a different base or of a different mark.
            val deep = normal(p + f, Tail.ANY_TAINT)
            assertKept(demand(p, Tail.EXACT), deep)
            assertKept(demand(p, Tail.ANY), deep)
            assertKept(demand(p + g, Tail.EXACT), deep)
            assertKept(demand(p + g, Tail.ANY), deep)
            assertKept(demand(p, Tail.EXACT), normal(p, Tail.ANY_TAINT, base = ret))
            assertKept(demand(p + f, Tail.ANY), normal(p, Tail.ANY_TAINT, base = ret))
            assertKept(demand(p, Tail.EXACT), normal(p, Tail.ANY_TAINT, mark = U))
            assertKept(demand(p + f, Tail.ANY), normal(p, Tail.ANY_TAINT, mark = U))
            assertKept(demand(p, Tail.EXACT), normal(p, Tail.EXACT, mark = U))
            assertKept(demand(p, Tail.EXACT), normal(p, Tail.EXACT, base = ret))

            // A NORMAL TAINT STAR leaf is no row of N.6: it covers nothing.
            assertKept(demand(p, Tail.EXACT), normal(p, Tail.STAR))
            assertKept(demand(p, Tail.STAR), normal(p, Tail.STAR))
            assertKept(demand(p + f, Tail.EXACT), normal(p, Tail.STAR))
        }

        // Only NORMAL TAINT trees cover: a DEMAND MUST, a FLOW MUST and REACH do not; no cover keeps the object.
        val d = demand(listOf(f), Tail.EXACT)
        assertKept(d)
        assertKept(d, demand(emptyList(), Tail.ANY_TAINT), demand(emptyList(), Tail.ANY))
        assertKept(d, flow(emptyList(), Tail.ANY_TAINT, Layer.NORMAL), Reach.NORMAL)
        assertFailsWith<IllegalStateException> { remaining(normal(listOf(f), Tail.EXACT), normal(emptyList(), Tail.ANY_TAINT)) }

        // A tree is a set of leaves: a partial cover returns a new tree with the uncovered leaves only.
        val tree = merged(demand(emptyList(), Tail.EXACT), demand(listOf(f), Tail.ANY), demand(listOf(g), Tail.ANY),
            demand(listOf(h, f), Tail.ANY))
        val reduced = assertNotNull(remaining(tree, normal(emptyList(), Tail.ANY_TAINT, ex(f))))
        assertNotSame(tree, reduced)
        assertEquals(Layer.DEMAND, reduced.layer)
        assertEquals(Tail.ANY, reduced.anyTail)
        assertEquals(setOf(pat(listOf(f), Tail.ANY)), leaves(reduced))
        // Each cover of a sequence removes its part; together they cover all.
        assertNull(remaining(tree, normal(emptyList(), Tail.ANY_TAINT, ex(f)), normal(listOf(f), Tail.ANY_TAINT)))
        // A cover with an unrelated base, mark or layer in the sequence does not stop the others.
        assertNull(remaining(tree, normal(emptyList(), Tail.ANY_TAINT, mark = U), demand(emptyList(), Tail.ANY_TAINT),
            normal(emptyList(), Tail.ANY_TAINT, base = ret), normal(emptyList(), Tail.ANY_TAINT)))

        // Marks are separate coordinates: a leaf with T and U loses only the T part.
        val twoMarks = merged(demand(listOf(f), Tail.EXACT), demand(listOf(f), Tail.EXACT, mark = U))
        val uOnly = assertNotNull(remaining(twoMarks, normal(emptyList(), Tail.ANY_TAINT)))
        assertEquals(setOf(pat(listOf(f), Tail.EXACT, mark = U)), leaves(uOnly))
    }

    /** T2: each FLOW row of N.6; the mark exclusion of n a subset of the one of d, and not a subset. */
    @Test fun flowRows() {
        val p = listOf(h)
        fun mustN(e: ExclusionSet = NONE, mx: MarkSet = MarkSet.EMPTY) = flow(p, Tail.ANY_TAINT, Layer.NORMAL, e, mx)
        fun starN(e: ExclusionSet = NONE, mx: MarkSet = MarkSet.EMPTY) = flow(p, Tail.STAR, Layer.NORMAL, e, mx)
        fun exactN(mx: MarkSet = MarkSet.EMPTY) = flow(p, Tail.EXACT, Layer.NORMAL, mx = mx)
        fun mayD(path: List<Int> = p, mx: MarkSet = MarkSet.EMPTY) = flow(path, Tail.ANY, Layer.DEMAND, mx = mx)
        fun starD(path: List<Int> = p, e: ExclusionSet = NONE, mx: MarkSet = MarkSet.EMPTY) =
            flow(path, Tail.STAR, Layer.DEMAND, e, mx)
        // A DEMAND FLOW `$` is not made by factsOf (it normalizes to [any]); the factory still builds it.
        fun exactD(path: List<Int> = p) = m.flowTree(x, Layer.DEMAND, NONE, MarkSet.EMPTY,
            FlowAlgebra.prepend(m, m.path(path), FlowAlgebra.LEAF_NODE), Tail.EXACT)
        assertEquals(Tail.ANY, flow(p, Tail.EXACT, Layer.DEMAND).tail)
        assertEquals(Tail.STAR, starD().tail)

        // n = p.[any-taint]/E: d at p, each tail, if E is a subset of exclusion(d).
        assertFlowCovered(mayD(), mustN())
        assertFlowCovered(starD(), mustN())
        assertFlowCovered(starD(e = ex(g)), mustN())
        assertFlowCovered(exactD(), mustN())
        assertFlowKept(mayD(), mustN(ex(f)))                                     // exclusion([any]) = {}
        assertFlowKept(starD(), mustN(ex(f)))
        assertFlowKept(starD(e = ex(g)), mustN(ex(f)))
        assertFlowCovered(starD(e = ex(f)), mustN(ex(f)))
        assertFlowCovered(starD(e = ex(f, g)), mustN(ex(f)))
        // n = p.[any-taint]/E: d strictly below p if E admits the first step, each tail.
        for (n in listOf(mustN(), mustN(ex(f)))) {
            assertFlowCovered(mayD(p + g), n)
            assertFlowCovered(starD(p + g), n)
            assertFlowCovered(starD(p + g, ex(h)), n)
            assertFlowCovered(mayD(p + listOf(g, f)), n)
        }
        assertFlowCovered(mayD(p + f), mustN())
        assertFlowKept(mayD(p + f), mustN(ex(f)))
        assertFlowKept(starD(p + f), mustN(ex(f)))
        assertFlowKept(mayD(p + listOf(f, g)), mustN(ex(f)))
        // Nothing above or beside n.
        assertFlowKept(mayD(emptyList()), mustN())
        assertFlowKept(mayD(listOf(g)), mustN())

        // n = p.$: d at p with the same tail.
        assertFlowCovered(exactD(), exactN())
        assertFlowKept(mayD(), exactN())
        assertFlowKept(starD(), exactN())
        assertFlowKept(mayD(p + f), exactN())
        assertFlowKept(exactD(p + f), exactN())

        // n = p.*/E: d at p with the same tail, if E is a subset of exclusion(d); nothing below.
        assertFlowCovered(starD(), starN())
        assertFlowCovered(starD(e = ex(f)), starN())
        assertFlowCovered(starD(e = ex(f)), starN(ex(f)))
        assertFlowCovered(starD(e = ex(f, g)), starN(ex(f)))
        assertFlowKept(starD(), starN(ex(f)))
        assertFlowKept(starD(e = ex(g)), starN(ex(f)))
        assertFlowKept(mayD(), starN())
        assertFlowKept(exactD(), starN())
        assertFlowKept(starD(p + g), starN())
        assertFlowKept(mayD(p + g), starN())

        // The mark exclusion: markExclusion(n) must be a subset of markExclusion(d).
        val t = marks(listOf(tMark))
        val u = marks(listOf(uMark))
        val tu = marks(listOf(tMark, uMark))
        assertFlowCovered(mayD(mx = t), mustN())                                 // {} is a subset of {T}
        assertFlowCovered(mayD(mx = t), mustN(mx = t))
        assertFlowCovered(mayD(mx = tu), mustN(mx = t))
        assertFlowCovered(mayD(p + g, mx = tu), mustN(mx = t))
        assertFlowKept(mayD(), mustN(mx = t))                                    // {T} is not a subset of {}
        assertFlowKept(mayD(mx = u), mustN(mx = t))
        assertFlowKept(mayD(p + g, mx = u), mustN(mx = t))
        assertFlowCovered(starD(mx = tu), starN(mx = u))
        assertFlowKept(starD(mx = u), starN(mx = tu))

        // Base, layer and kind: a different base, a DEMAND FLOW tree, a TAINT tree and REACH do not cover.
        assertFlowKept(mayD(), flow(p, Tail.ANY_TAINT, Layer.NORMAL, base = ret))
        assertFlowKept(mayD(p + g), mayD())
        assertFlowKept(mayD(), normal(p, Tail.ANY_TAINT), Reach.NORMAL)
        assertFlowKept(mayD())
        assertFailsWith<IllegalStateException> { remainingFlow(mustN(), mustN()) }

        // A partial cover returns a new tree with the uncovered leaves; several covers can cover all.
        val tree = mergedFlow(mayD(p + f), mayD(p + g), mayD(listOf(g)))
        val reduced = assertNotNull(remainingFlow(tree, mustN(ex(f))))
        assertNotSame(tree, reduced)
        assertEquals(setOf(Pattern(PathFact(x, p + f, Tail.ANY, MarkSlot.STAR), NONE),
            Pattern(PathFact(x, listOf(g), Tail.ANY, MarkSlot.STAR), NONE)), leaves(reduced))
        assertNull(remainingFlow(tree, mustN(ex(f)), flow(emptyList(), Tail.ANY_TAINT, Layer.NORMAL)))
    }

    /** T3: the cover uses equal protection flags. A tree with mixed protection is kept; REACH is kept and never covers. */
    @Test fun protectedAndReach() {
        val cover = normal(emptyList(), Tail.ANY_TAINT)
        val plain = merged(demand(listOf(f), Tail.EXACT), demand(listOf(g), Tail.EXACT))
        assertNull(remaining(plain, cover), "Control: the plain tree is covered")
        assertNull(crossLayerRemainingAny(m, plain, sequenceOf(cover)))

        // An unprotected NORMAL tree does not cover a protected DEMAND tree, also when only a part of it is protected.
        val whole = plain.withProtection(plain.root)
        assertEquals(whole.root, whole.nonSubsumable)
        assertSame(whole, remaining(whole, cover))
        assertSame(whole, crossLayerRemainingAny(m, whole, sequenceOf(cover)))
        val part = plain.withProtection(demand(listOf(f), Tail.EXACT).root)
        assertNotNull(part.nonSubsumable)
        assertNotEquals(part.root, part.nonSubsumable)
        assertSame(part, remaining(part, cover))
        assertSame(part, crossLayerRemainingAny(m, part, sequenceOf(cover)))

        // A protected NORMAL tree is not a cover of a plain tree; the next plain cover in the sequence still acts.
        val protectedCover = cover.withProtection(cover.root)
        assertSame(plain, remaining(plain, protectedCover))
        assertSame(plain, crossLayerRemainingAny(m, plain, sequenceOf(protectedCover)))
        assertNull(remaining(plain, protectedCover, cover))
        val protectedExact = normal(listOf(f), Tail.EXACT).let { it.withProtection(it.root) }
        val exactF = demand(listOf(f), Tail.EXACT)
        assertSame(exactF, remaining(exactF, protectedExact))

        // A protected NORMAL tree covers a protected DEMAND tree: all of it, or a part. The rest stays protected.
        assertNull(crossLayerRemainingAny(m, whole, sequenceOf(protectedCover)))
        assertNull(crossLayerRemainingAny(m, whole, sequenceOf(cover, protectedCover)))
        val rest = assertIs<TaintTree>(crossLayerRemainingAny(m, whole, sequenceOf(protectedExact)))
        assertEquals(leaves(demand(listOf(g), Tail.EXACT)), leaves(rest))
        assertEquals(rest.root, rest.nonSubsumable)
        assertSame(part, crossLayerRemainingAny(m, part, sequenceOf(protectedCover)), "mixed protection")
        // Only the protected leaves of a NORMAL tree with mixed protection cover a protected tree.
        val mixedCover = merged(normal(listOf(f), Tail.EXACT), normal(listOf(g), Tail.EXACT))
            .withProtection(normal(listOf(f), Tail.EXACT).root)
        val protectedF = exactF.withProtection(exactF.root)
        val exactG = demand(listOf(g), Tail.EXACT)
        val protectedG = exactG.withProtection(exactG.root)
        assertNull(crossLayerRemainingAny(m, protectedF, sequenceOf(mixedCover)))
        assertSame(protectedG, crossLayerRemainingAny(m, protectedG, sequenceOf(mixedCover)))

        // REACH: a REACH row is kept, and a REACH cover is not used.
        for (reach in listOf(Reach.DEMAND, Reach.NORMAL))
            assertSame(reach, crossLayerRemainingAny(m, reach, sequenceOf(Reach.NORMAL, cover)))
        val may = demand(listOf(f), Tail.ANY)
        assertSame(may, crossLayerRemainingAny(m, may, sequenceOf(Reach.NORMAL)))
        val flowMay = flow(listOf(f), Tail.ANY, Layer.DEMAND)
        assertSame(flowMay, crossLayerRemainingAny(m, flowMay, sequenceOf(Reach.NORMAL)))

        // crossLayerRemainingAny dispatches each kind to its own relation.
        assertNull(crossLayerRemainingAny(m, may, sequenceOf(cover)))
        assertNull(crossLayerRemainingAny(m, flowMay, sequenceOf(flow(emptyList(), Tail.ANY_TAINT, Layer.NORMAL))))
        assertSame(flowMay, crossLayerRemainingAny(m, flowMay, sequenceOf(cover)))
        assertSame(may, crossLayerRemainingAny(m, may, sequenceOf(flow(emptyList(), Tail.ANY_TAINT, Layer.NORMAL))))
    }
}
