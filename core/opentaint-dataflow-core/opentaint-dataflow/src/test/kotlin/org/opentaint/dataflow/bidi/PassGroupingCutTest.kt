package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.interp.starEdge
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PassGroupingCutTest {
    private val fx = StoreFixtures()
    private val manager = fx.manager
    private val ops = ApOps(manager)
    private val mark = fx.mark("T")
    private val receiver = AccessPathBase.This
    private val returned = AccessPathBase.Return
    private val fieldLimit = 3
    private val mode = ApMode(false, Direction.BACKWARD, fieldLimit)
    private val premise = manager.initial(
        AccessPathBase.Argument(0), null, Tail.STAR, ExclusionSet.Empty, MarkSlot.Concrete(mark)
    )
    private val left = fx.field("left")
    private val right = fx.field("right")
    private val field = fx.field("field")
    private val other = fx.field("other")

    @Test
    fun `grouping mixed STAR and exact getter results preserves the cut kind`() {
        val actual = manager.taintTree(
            returned, Layer.DEMAND, union(
                union(node(listOf(left, field)), node(listOf(left, other, field), exact = true)),
                node(listOf(right, field, field))
            ), anyTail = Tail.STAR
        )
        val leftResult = reversedPass(actual, listOf(left), listOf(left, field))
        val rightResult = reversedPass(actual, listOf(right), listOf(right, field))
        assertEquals(leftResult.groupKey, rightResult.groupKey)
        assertEquals(Tail.STAR, leftResult.anyTail)

        val retainedStar = conclusion(listOf(left, field, field), Tail.STAR, AnyKind.RW)
        val leftCut = conclusion(listOf(left, field, other), Tail.ANY, AnyKind.RW)
        val rightCut = conclusion(listOf(right, field, field), Tail.ANY, AnyKind.WO)
        val expected = setOf(retainedStar, leftCut, rightCut)
        assertEquals(expected, cut(leftResult) + cut(rightResult))
        assertEquals(expected, cut(leftResult.withRoot(union(leftResult.root, rightResult.root))))
        assertEquals(expected, cut(rightResult.withRoot(union(rightResult.root, leftResult.root))))
    }

    @Test
    fun `grouping pure RO getter results preserves the typed leaves after the cut`() {
        for (suffixLength in 2..3) {
            val suffix = List(suffixLength) { field }
            val actual = manager.taintTree(returned, Layer.DEMAND, node(suffix), anyKind = AnyKind.RO)
            val leftResult = reversedPass(actual, emptyList(), listOf(left))
            val rightResult = reversedPass(actual, emptyList(), listOf(right))
            assertEquals(leftResult.groupKey, rightResult.groupKey)
            assertEquals(AnyKind.RO, leftResult.anyKind)

            val kind = if (suffixLength < fieldLimit) AnyKind.RO else AnyKind.RW
            val expected = setOf(left, right).mapTo(HashSet()) { prefix ->
                conclusion((listOf(prefix) + suffix).take(fieldLimit), Tail.ANY, kind)
            }
            assertEquals(expected, cut(leftResult) + cut(rightResult))
            assertEquals(expected, cut(leftResult.withRoot(union(leftResult.root, rightResult.root))))
        }
    }

    private fun reversedPass(actual: TaintTree, returnPath: List<Int>, receiverPath: List<Int>): TaintTree {
        assertTrue(actual.root.boundedDepth <= fieldLimit)
        val forward = starEdge(receiver, receiverPath, returned, returnPath)
        val out = CollectingOut()
        ops.applyEdge(
            actual, premise, checkNotNull(revEdge(forward)), statementEdge = false, mode = mode,
            out = out, kindRule = KindRule.Statement
        )
        assertTrue(out.markRequests.isEmpty())
        return assertIs<TaintTree>(out.results.single())
    }

    private fun node(path: List<Int>, exact: Boolean = false): TaintNode {
        val marks = manager.markSetOf(mark)
        val leaf = if (exact) manager.taintLeaves(marks, MarkSet.EMPTY) else manager.taintLeaves(MarkSet.EMPTY, marks)
        return manager.taintAlg.prepend(manager, manager.path(path), manager.taintAlg.leafNode(leaf))
    }

    private fun union(left: TaintNode, right: TaintNode): TaintNode =
        manager.taintAlg.mergeAdd(left, right, manager.cancellation)

    private fun cut(value: TaintTree): Set<Conclusion> {
        val out = CollectingOut()
        ops.limit(value, fieldLimit, out, premise)
        assertTrue(out.markRequests.isEmpty())
        return out.results.flatMapTo(HashSet()) { result ->
            ops.leaves(result).map { leaf ->
                Conclusion(leaf.fact, leaf.exclusion, demand = result.layer == Layer.DEMAND, kind = result.leafKind(leaf))
            }.asIterable()
        }
    }

    private fun conclusion(path: List<Int>, tail: Tail, kind: AnyKind): Conclusion =
        Conclusion(PathFact(receiver, path, tail, MarkSlot.Concrete(mark)), ExclusionSet.Empty, demand = true, kind = kind)
}
