package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.DiagonalRelations
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

/** T-STORE, T-HEADER, T-DELIVER (implementation proposal any-kinds, Tests).
 *
 * Each test puts kinded `[any]` rows of one premise into a store and reads the stored rows and the delivered rows.
 * The expected values come from the spec table ST1-ST11 (spec any-kinds §6) and from the Lean vectors of
 * `ApSpec.AnyKindsImpl` (`rev2_vector`, `lf9_engine`, `spec_order_vector`, `after_cover_vector`,
 * `drop_first_vector`, `join_delivered`). They do not come from the current output.
 *
 * Notation in the test names: `ret.[ro-any]` is the FLOW row `x.*∕∅ → ret.[ro-any]` D; `(T)` is the TAINT row
 * `x.*(T)∕∅ → ret.[ro-any](T)` D. A FlowGroup or a TaintGroup holds the rows of one premise and one base. */
class AnyKindStoreTest {
    private val fixture = StoreFixtures()
    private val m = fixture.manager
    private val ops = fixture.ops
    private val f = fixture.field("f")
    private val g = fixture.field("g")
    private val t = fixture.mark("T")
    private val a = fixture.mark("A")
    private val b = fixture.mark("B")
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val RO = AnyKind.RO
    private val WO = AnyKind.WO
    private val RW = AnyKind.RW
    private val D = Layer.DEMAND
    private val N = Layer.NORMAL
    private val top = emptyList<Int>()
    private val retF get() = listOf(f)
    private val retG get() = listOf(g)

    /** One stored or delivered leaf. [mark] is the set of excluded marks (FLOW) or the concrete mark (TAINT). */
    private data class Leaf(val kind: AnyKind, val tail: Tail, val mark: Set<Int>, val path: List<Int>, val layer: Layer)

    // ---------------------------------------------------------------------------------------------- builders

    private fun flowRoot(paths: List<List<Int>>): FlowNode =
        paths.map { FlowAlgebra.prepend(m, m.path(it), FlowAlgebra.LEAF_NODE) }.reduce { p, q -> FlowAlgebra.mergeAdd(p, q) }

    private fun mx(mark: TaintMark) = MarkSet(intArrayOf(mark.id))

    /** The FLOW `[any]` D tree `ret.paths.[kind-any]∖excluded`. */
    private fun any(kind: AnyKind, vararg paths: List<Int>, excluded: MarkSet = MarkSet.EMPTY): FlowTree =
        m.flowTree(ret, D, ExclusionSet.Empty, excluded, flowRoot(paths.toList()), Tail.ANY, kind)

    private fun flowStar(vararg paths: List<Int>, layer: Layer = N): FlowTree =
        m.flowTree(ret, layer, ExclusionSet.Empty, MarkSet.EMPTY, flowRoot(paths.toList()), Tail.STAR)

    private fun taintRoot(paths: List<List<Int>>, exact: Boolean = false): TaintNode = paths.map {
        val marks = m.markSetOf(t)
        m.taintAlg.prepend(m, m.path(it), m.taintAlg.leafNode(
            if (exact) m.taintLeaves(marks, MarkSet.EMPTY) else m.taintLeaves(MarkSet.EMPTY, marks)))
    }.reduce { p, q -> m.taintAlg.mergeAdd(p, q) }

    /** The TAINT `[any]` D tree `ret.paths.[kind-any](T)`. */
    private fun taintAny(kind: AnyKind, vararg paths: List<Int>): TaintTree =
        m.taintTree(ret, D, taintRoot(paths.toList()), anyTail = Tail.ANY, anyKind = kind)

    /** The TAINT STAR D tree `ret.paths.*(T)/∅` (the row of a TAINT STAR start, DS1). */
    private fun taintStar(vararg paths: List<Int>): TaintTree =
        m.taintTree(ret, D, taintRoot(paths.toList()), ExclusionSet.Empty, anyTail = Tail.STAR)

    /** The TAINT `$` D tree `ret.paths.$(T)`. */
    private fun taintExact(vararg paths: List<Int>): TaintTree =
        m.taintTree(ret, D, taintRoot(paths.toList(), exact = true))

    private fun flowGroup() = FlowGroup(m, m.newInterners().flow)
    private fun taintGroup() = TaintGroup(m, m.newInterners().taint)

    // ---------------------------------------------------------------------------------------------- readers

    private fun kindOf(tree: Facts, tail: Tail): AnyKind = if (tail != Tail.ANY) RW else when (tree) {
        is FlowTree -> tree.anyKind
        is TaintTree -> tree.anyKind
        is Reach -> RW
    }

    private fun leaves(trees: Iterable<Facts>): Set<Leaf> = trees.flatMap { tree ->
        ops.leaves(tree).map { leaf ->
            val mark = when (val slot = leaf.fact.mark) {
                is MarkSlot.Star -> slot.excluded.ids.toSet()
                is MarkSlot.Concrete -> setOf(slot.mark.id)
            }
            Leaf(kindOf(tree, leaf.fact.tail), leaf.fact.tail, mark, leaf.fact.path, tree.layer)
        }.toList()
    }.toSet()

    private fun anyLeaf(kind: AnyKind, path: List<Int>, excluded: TaintMark? = null) =
        Leaf(kind, Tail.ANY, listOfNotNull(excluded).map { it.id }.toSet(), path, D)
    private fun taintLeaf(kind: AnyKind, path: List<Int>, tail: Tail = Tail.ANY) =
        Leaf(if (tail == Tail.ANY) kind else RW, tail, setOf(t.id), path, D)

    private fun FlowGroup.rows() = leaves(all().toList())
    private fun TaintGroup.rows() = leaves(all().toList())

    /** Add each tree in order; return the delivered leaves of the last step. */
    private fun FlowGroup.offer(vararg trees: FlowTree): Set<Leaf> {
        var last: List<FlowTree> = emptyList()
        for (tree in trees) last = addAll(tree)
        return leaves(last)
    }

    private fun TaintGroup.offer(vararg trees: TaintTree): Set<Leaf> {
        var last: List<TaintTree> = emptyList()
        for (tree in trees) last = addAll(tree)
        return leaves(last)
    }

    // ============================================================================ T-STORE: FLOW, spec §6 table

    @Test
    fun `ST1 a second ro derivation at one position keeps one ro row and delivers nothing`() {
        val group = flowGroup()
        assertEquals(setOf(anyLeaf(RO, top)), group.offer(any(RO, top)))
        assertEquals(emptySet(), group.offer(any(RO, top)))
        assertEquals(setOf(anyLeaf(RO, top)), group.rows())
    }

    @Test
    fun `ST2 ro then rw or wo at one position gives one rw row, delivered once (DV1)`() {
        for (second in listOf(RW, WO)) {
            val group = flowGroup()
            group.offer(any(RO, top))
            assertEquals(setOf(anyLeaf(RW, top)), group.offer(any(second, top)), "ro then $second")
            assertEquals(setOf(anyLeaf(RW, top)), group.rows(), "ro then $second")
            // A second join gives nothing new: the position is rw.
            assertEquals(emptySet(), group.offer(any(RO, top)), "ro then $second then ro")
            assertEquals(emptySet(), group.offer(any(WO, top)), "ro then $second then wo")
        }
    }

    @Test
    fun `ST3 a stored rw row takes every kind at its position without a delivery`() {
        for (second in listOf(RO, WO, RW)) {
            val group = flowGroup()
            group.offer(any(RW, top))
            assertEquals(emptySet(), group.offer(any(second, top)), "rw then $second")
            assertEquals(setOf(anyLeaf(RW, top)), group.rows(), "rw then $second")
        }
    }

    @Test
    fun `ST4 a second wo derivation keeps one wo row`() {
        val group = flowGroup()
        group.offer(any(WO, top))
        assertEquals(emptySet(), group.offer(any(WO, top)))
        assertEquals(setOf(anyLeaf(WO, top)), group.rows())
    }

    @Test
    fun `ST5 wo then ro or rw gives one rw row, delivered once (DV1)`() {
        for (second in listOf(RO, RW)) {
            val group = flowGroup()
            group.offer(any(WO, top))
            assertEquals(setOf(anyLeaf(RW, top)), group.offer(any(second, top)), "wo then $second")
            assertEquals(setOf(anyLeaf(RW, top)), group.rows(), "wo then $second")
        }
    }

    @Test
    fun `ST6 ST6a ST6b ST6c an ro or wo row above keeps the row below (Q-B, DV-K)`() {
        for ((above, below) in listOf(RO to RW, RO to RO, WO to WO, RO to WO)) {
            val group = flowGroup()
            group.offer(any(above, top))
            assertEquals(setOf(anyLeaf(below, retF)), group.offer(any(below, retF)), "$above above, $below below")
            assertEquals(setOf(anyLeaf(above, top), anyLeaf(below, retF)), group.rows(), "$above above, $below below")
        }
    }

    @Test
    fun `ST6d a stored rw row drops every row below it`() {
        for (below in listOf(RO, WO, RW)) {
            val group = flowGroup()
            group.offer(any(RW, top))
            assertEquals(emptySet(), group.offer(any(below, retF)), "rw above, $below below")
            assertEquals(setOf(anyLeaf(RW, top)), group.rows(), "rw above, $below below")
        }
    }

    @Test
    fun `ST7 ST7a ST7b an ro or wo row above does not remove the stored row below`() {
        for ((below, above) in listOf(RW to RO, WO to WO, WO to RO)) {
            val group = flowGroup()
            group.offer(any(below, retF))
            assertEquals(setOf(anyLeaf(above, top)), group.offer(any(above, top)), "$below below, $above above")
            assertEquals(setOf(anyLeaf(below, retF), anyLeaf(above, top)), group.rows(), "$below below, $above above")
        }
    }

    @Test
    fun `ST7c an rw row above removes the stored row below`() {
        for (below in listOf(RO, WO, RW)) {
            val group = flowGroup()
            group.offer(any(below, retF))
            assertEquals(setOf(anyLeaf(RW, top)), group.offer(any(RW, top)), "$below below")
            assertEquals(setOf(anyLeaf(RW, top)), group.rows(), "$below below")
        }
    }

    @Test
    fun `ST7d a join to rw drops the rows that the joined row covers`() {
        val group = flowGroup()
        group.offer(any(RO, top), any(RO, retF))
        assertEquals(setOf(anyLeaf(RO, top), anyLeaf(RO, retF)), group.rows())
        assertEquals(setOf(anyLeaf(RW, top)), group.offer(any(WO, top)))
        assertEquals(setOf(anyLeaf(RW, top)), group.rows())
    }

    @Test
    fun `ST8 an N STAR row and a D ro row at one path stay two rows`() {
        val group = flowGroup()
        group.offer(flowStar(top))
        assertEquals(setOf(anyLeaf(RO, top)), group.offer(any(RO, top)))
        assertEquals(setOf(Leaf(RW, Tail.STAR, emptySet(), top, N), anyLeaf(RO, top)), group.rows())
    }

    @Test
    fun `ST10 two ro rows with other mark exclusions join to ro with the intersection (LF9, KJ2)`() {
        val group = flowGroup()
        group.offer(any(RO, top, excluded = mx(a)))
        assertEquals(setOf(anyLeaf(RO, top)), group.offer(any(RO, top, excluded = mx(b))))
        assertEquals(setOf(anyLeaf(RO, top)), group.rows())
    }

    @Test
    fun `ST10 an ro and a wo row with other mark exclusions join to rw with the intersection (K4)`() {
        val group = flowGroup()
        group.offer(any(RO, top, excluded = mx(a)))
        assertEquals(setOf(anyLeaf(RW, top)), group.offer(any(WO, top, excluded = mx(b))))
        assertEquals(setOf(anyLeaf(RW, top)), group.rows())
    }

    @Test
    fun `ST11 an ro row with more excluded marks is dropped and the stored ro row stays (LF9)`() {
        val group = flowGroup()
        group.offer(any(RO, top))
        assertEquals(emptySet(), group.offer(any(RO, top, excluded = mx(a))))
        assertEquals(setOf(anyLeaf(RO, top)), group.rows())
    }

    // ============================================================================ T-HEADER: E0, KJ2, KJ

    @Test
    fun `E0 an ro arrival with the header of a wo tree but the kind gives two trees, then KJ gives rw`() {
        val group = flowGroup()
        group.offer(any(WO, retF))
        assertEquals(setOf(anyLeaf(RO, retG)), group.offer(any(RO, retG)))
        // Two trees: the ro leaf does not enter the wo tree.
        assertEquals(listOf(RO, WO), group.all().map { it.anyKind }.sorted().toList())
        assertEquals(setOf(anyLeaf(WO, retF), anyLeaf(RO, retG)), group.rows())
        // The ro leaf at ret.f meets the wo leaf at ret.f: KJ moves it to the rw tree.
        assertEquals(setOf(anyLeaf(RW, retF)), group.offer(any(RO, retF)))
        assertEquals(setOf(anyLeaf(RW, retF), anyLeaf(RO, retG)), group.rows())
    }

    @Test
    fun `KJ2 one root with two kinds and one mark exclusion joins the kinds`() {
        val group = flowGroup()
        group.offer(any(RO, top, excluded = mx(a)))
        assertEquals(setOf(anyLeaf(RW, top, a)), group.offer(any(WO, top, excluded = mx(a))))
        assertEquals(setOf(anyLeaf(RW, top, a)), group.rows())
    }

    @Test
    fun `rev2_vector KJ meets trees of other roots and other mark exclusions`() {
        // Lean rev2_vector: ret.[ro-any]∖{A}, ret.f.[ro-any]∖{A}, ret.[wo-any]∖{B} → runE true = [rw∖∅ {ret}].
        val group = flowGroup()
        group.offer(any(RO, top, excluded = mx(a)), any(RO, retF, excluded = mx(a)), any(WO, top, excluded = mx(b)))
        assertEquals(setOf(anyLeaf(RW, top)), group.rows())
    }

    @Test
    fun `lf9_engine the join keeps ro for other mark exclusions`() {
        // Lean lf9_engine (rev 3): [ro∖{A}, ro∖{B}] → [ro∖∅]; [ro∖∅, ro∖{A}] → [ro∖∅].
        val first = flowGroup()
        first.offer(any(RO, top, excluded = mx(a)), any(RO, top, excluded = mx(b)))
        assertEquals(setOf(anyLeaf(RO, top)), first.rows())
        val second = flowGroup()
        second.offer(any(RO, top), any(RO, top, excluded = mx(a)))
        assertEquals(setOf(anyLeaf(RO, top)), second.rows())
    }

    @Test
    fun `spec_order_vector the store of each order is the Lean engine store`() {
        // Lean spec_order_vector: first = [ro∖∅ ret.f, wo∖{A} ret.f, rw∖{A} ret] → [rw∖∅ ret.f, rw∖{A} ret];
        // second = [rw∖{A} ret, wo∖{A} ret.f, ro∖∅ ret.f] → [rw∖{A} ret, ro∖∅ ret.f].
        val first = flowGroup()
        first.offer(any(RO, retF), any(WO, retF, excluded = mx(a)), any(RW, top, excluded = mx(a)))
        assertEquals(setOf(anyLeaf(RW, retF), anyLeaf(RW, top, a)), first.rows())
        val second = flowGroup()
        second.offer(any(RW, top, excluded = mx(a)), any(WO, retF, excluded = mx(a)), any(RO, retF))
        assertEquals(setOf(anyLeaf(RW, top, a), anyLeaf(RO, retF)), second.rows())
    }

    @Test
    fun `after_cover_vector the joined rw row drops the ro row below it`() {
        // Lean after_cover_vector: [ro∖∅ ret.f, ro∖{A} ret, wo∖∅ ret] → runE = [rw∖∅ {ret}].
        val group = flowGroup()
        group.offer(any(RO, retF), any(RO, top, excluded = mx(a)))
        assertEquals(setOf(anyLeaf(RW, top)), group.offer(any(WO, top)))
        assertEquals(setOf(anyLeaf(RW, top)), group.rows())
    }

    @Test
    fun `drop_first_vector a stored rw row drops a covered arrival before the join (Q1)`() {
        // Lean drop_first_vector: [ro∖∅ ret.f, rw∖{A} ret, rw∖{A} ret.f] → runE = [ro∖∅ {ret.f}, rw∖{A} {ret}].
        val group = flowGroup()
        group.offer(any(RO, retF), any(RW, top, excluded = mx(a)))
        assertEquals(emptySet(), group.offer(any(RW, retF, excluded = mx(a))))
        assertEquals(setOf(anyLeaf(RO, retF), anyLeaf(RW, top, a)), group.rows())
    }

    // ============================================================================ T-DELIVER: DV1, P.4

    @Test
    fun `join_delivered ro then wo delivers the rw leaf, a second join delivers nothing`() {
        // Lean join_delivered: delivered (ro [0]) (ro [0], wo [0]) = [rw [0]].
        val group = flowGroup()
        assertEquals(setOf(anyLeaf(RO, retF)), group.offer(any(RO, retF)))
        assertEquals(setOf(anyLeaf(RW, retF)), group.offer(any(WO, retF)))
        assertEquals(emptySet(), group.offer(any(RO, retF)))
        assertEquals(emptySet(), group.offer(any(WO, retF)))
        assertEquals(emptySet(), group.offer(any(RW, retF)))
    }

    @Test
    fun `III5 the path-edge example rw after ro at the join point is delivered, ro after rw is not`() {
        // Implementation proposal §III.5: y.[ro-any] D, then y.[rw-any] D → deliver y.[rw-any]; other order: nothing.
        val roFirst = flowGroup()
        roFirst.offer(any(RO, top))
        assertEquals(setOf(anyLeaf(RW, top)), roFirst.offer(any(RW, top)))
        val rwFirst = flowGroup()
        rwFirst.offer(any(RW, top))
        assertEquals(emptySet(), rwFirst.offer(any(RO, top)))
        assertEquals(roFirst.rows(), rwFirst.rows())
    }

    @Test
    fun `ConclusionGroup delivers the joined rw tree once through the FLOW group`() {
        val group = ConclusionGroup(m, m.newInterners())
        group.addAll(any(RO, top))
        assertEquals(setOf(anyLeaf(RW, top)), leaves(group.addAll(any(WO, top))))
        assertEquals(emptySet(), leaves(group.addAll(any(WO, top))))
        assertEquals(setOf(anyLeaf(RW, top)), leaves(group.all().toList()))
    }

    // ============================================================================ T-STORE: TAINT, E0T, C1T, C2T, KJT

    @Test
    fun `ST1 ST4 TAINT a second derivation of one kind keeps one row`() {
        for (kind in listOf(RO, WO, RW)) {
            val group = taintGroup()
            group.offer(taintAny(kind, top))
            assertEquals(emptySet(), group.offer(taintAny(kind, top)), "$kind")
            assertEquals(setOf(taintLeaf(kind, top)), group.rows(), "$kind")
        }
    }

    @Test
    fun `ST2 ST5 TAINT two kinds at one position join to rw, delivered once (KJT)`() {
        for ((first, second) in listOf(RO to WO, WO to RO, RO to RW, WO to RW)) {
            val group = taintGroup()
            group.offer(taintAny(first, top))
            assertEquals(setOf(taintLeaf(RW, top)), group.offer(taintAny(second, top)), "$first then $second")
            assertEquals(setOf(taintLeaf(RW, top)), group.rows(), "$first then $second")
            assertEquals(emptySet(), group.offer(taintAny(first, top)), "$first then $second then $first")
        }
    }

    @Test
    fun `ST3 TAINT a stored rw row takes every kind without a delivery`() {
        for (second in listOf(RO, WO, RW)) {
            val group = taintGroup()
            group.offer(taintAny(RW, top))
            assertEquals(emptySet(), group.offer(taintAny(second, top)), "rw then $second")
            assertEquals(setOf(taintLeaf(RW, top)), group.rows(), "rw then $second")
        }
    }

    @Test
    fun `E0T an ro arrival with the header of a wo tree but the kind gives two trees, then KJT gives rw`() {
        val group = taintGroup()
        group.offer(taintAny(WO, retF))
        assertEquals(setOf(taintLeaf(RO, retG)), group.offer(taintAny(RO, retG)))
        assertEquals(listOf(RO, WO), group.all().map { it.anyKind }.sorted().toList())
        assertEquals(setOf(taintLeaf(WO, retF), taintLeaf(RO, retG)), group.rows())
        assertEquals(setOf(taintLeaf(RW, retF)), group.offer(taintAny(RO, retF)))
        assertEquals(setOf(taintLeaf(RW, retF), taintLeaf(RO, retG)), group.rows())
    }

    @Test
    fun `C1T C2T TAINT an ro or wo row above keeps the row below, an rw row above drops it`() {
        for ((above, below) in listOf(RO to RW, RO to RO, WO to WO, RO to WO, WO to RO)) {
            val group = taintGroup()
            group.offer(taintAny(above, top))
            assertEquals(setOf(taintLeaf(below, retF)), group.offer(taintAny(below, retF)), "$above above, $below below")
            assertEquals(setOf(taintLeaf(above, top), taintLeaf(below, retF)), group.rows(), "$above above, $below below")
        }
        for (below in listOf(RO, WO, RW)) {
            val group = taintGroup()
            group.offer(taintAny(RW, top))
            assertEquals(emptySet(), group.offer(taintAny(below, retF)), "rw above, $below below")
            assertEquals(setOf(taintLeaf(RW, top)), group.rows(), "rw above, $below below")
        }
    }

    @Test
    fun `ST7 ST7c TAINT an ro row above keeps the stored rows below, an rw row above removes them`() {
        val kept = taintGroup()
        kept.offer(taintAny(RW, retF), taintAny(WO, retG))
        kept.offer(taintAny(RO, top))
        assertEquals(setOf(taintLeaf(RW, retF), taintLeaf(WO, retG), taintLeaf(RO, top)), kept.rows())
        val removed = taintGroup()
        removed.offer(taintAny(RO, retF), taintAny(WO, retG))
        assertEquals(setOf(taintLeaf(RW, top)), removed.offer(taintAny(RW, top)))
        assertEquals(setOf(taintLeaf(RW, top)), removed.rows())
    }

    @Test
    fun `ST7d TAINT a join to rw drops the rows that the joined row covers`() {
        val group = taintGroup()
        group.offer(taintAny(RO, top), taintAny(RO, retF))
        assertEquals(setOf(taintLeaf(RO, top), taintLeaf(RO, retF)), group.rows())
        assertEquals(setOf(taintLeaf(RW, top)), group.offer(taintAny(WO, top)))
        assertEquals(setOf(taintLeaf(RW, top)), group.rows())
    }

    @Test
    fun `ST9 an rw TAINT row covers the STAR rows at and below it`() {
        for (path in listOf(top, retF)) {
            val group = taintGroup()
            group.offer(taintAny(RW, top))
            assertEquals(emptySet(), group.offer(taintStar(path)), "STAR at $path")
            assertEquals(setOf(taintLeaf(RW, top)), group.rows(), "STAR at $path")
        }
    }

    @Test
    fun `ST9a ST9b an ro TAINT row keeps the STAR rows at and below it (Q-B, Z2)`() {
        for (path in listOf(retF, top)) {
            val group = taintGroup()
            group.offer(taintAny(RO, top))
            assertEquals(setOf(taintLeaf(RW, path, Tail.STAR)), group.offer(taintStar(path)), "STAR at $path")
            assertEquals(setOf(taintLeaf(RO, top), taintLeaf(RW, path, Tail.STAR)), group.rows(), "STAR at $path")
        }
    }

    @Test
    fun `LJ3 an ro or wo TAINT row keeps a dollar row at its position, an rw row drops it`() {
        for (kind in listOf(RO, WO)) {
            val group = taintGroup()
            group.offer(taintAny(kind, top))
            group.offer(taintExact(top))
            assertEquals(setOf(taintLeaf(kind, top), taintLeaf(RW, top, Tail.EXACT)), group.rows(), "$kind")
        }
        val group = taintGroup()
        group.offer(taintAny(RW, top))
        assertEquals(emptySet(), group.offer(taintExact(top)))
        assertEquals(setOf(taintLeaf(RW, top)), group.rows())
    }

    // ============================================================================ DiagonalRelations: two kinds at one tail

    private fun taintInitial() = m.initial(x, null, Tail.STAR, ExclusionSet.Empty, MarkSlot.Concrete(t))
    private fun DiagonalRelations.rows() = leaves(all().map { it.second }.toList())

    @Test
    fun `T-HEADER DiagonalRelations keeps two kinds at one tail as two headers`() {
        val store = DiagonalRelations(m)
        val initial = taintInitial()
        assertTrue(store.supports(initial, taintAny(RO, top)))
        assertEquals(setOf(taintLeaf(RO, top)), leaves(store.addAll(initial, taintAny(RO, top))))
        assertEquals(setOf(taintLeaf(WO, retF)), leaves(store.addAll(initial, taintAny(WO, retF))))
        assertEquals(setOf(taintLeaf(RO, top), taintLeaf(WO, retF)), store.rows())
        // ST7d through the diagonal store: the join at ret gives rw, which drops the wo row below it.
        assertEquals(setOf(taintLeaf(RW, top)), leaves(store.addAll(initial, taintAny(WO, top))))
        assertEquals(setOf(taintLeaf(RW, top)), store.rows())
        // T-DELIVER: a second join gives nothing.
        assertEquals(emptySet(), leaves(store.addAll(initial, taintAny(RO, top))))
        assertEquals(emptySet(), leaves(store.addAll(initial, taintAny(WO, top))))
    }

    @Test
    fun `T-HEADER DiagonalRelations keeps ro and wo trees of one tail apart before a join`() {
        val store = DiagonalRelations(m)
        val initial = taintInitial()
        store.addAll(initial, taintAny(WO, retF))
        store.addAll(initial, taintAny(RO, retG))
        assertEquals(setOf(taintLeaf(WO, retF), taintLeaf(RO, retG)), store.rows())
        assertEquals(setOf(taintLeaf(RW, retF)), leaves(store.addAll(initial, taintAny(RO, retF))))
        assertEquals(setOf(taintLeaf(RW, retF), taintLeaf(RO, retG)), store.rows())
        assertEquals(setOf(taintLeaf(RW, retF), taintLeaf(RO, retG)), leaves(store.borrow(initial).toList()))
    }

    @Test
    fun `LJ4-D an ro or wo FLOW row removes no diagonal row, an rw FLOW row removes rows of each kind`() {
        val initial = taintInitial()
        val flowInitial = checkNotNull(flowInitialForCoverage(m, initial))
        for (flowKind in listOf(RO, WO)) {
            val store = DiagonalRelations(m)
            store.addAll(initial, taintAny(RO, retF))
            store.addAll(initial, taintAny(WO, retG))
            store.compact(flowInitial, any(flowKind, top))
            assertEquals(setOf(taintLeaf(RO, retF), taintLeaf(WO, retG)), store.rows(), "FLOW $flowKind")
        }
        val store = DiagonalRelations(m)
        store.addAll(initial, taintAny(RO, retF))
        store.addAll(initial, taintAny(WO, retG))
        store.compact(flowInitial, any(RW, top))
        assertEquals(emptySet(), store.rows())
    }

    @Test
    fun `LJ4-D an rw FLOW row removes the rw diagonal row as CURRENT and keeps rows outside it`() {
        val initial = taintInitial()
        val store = DiagonalRelations(m)
        store.addAll(initial, taintAny(RW, retF, retG))
        store.compact(checkNotNull(flowInitialForCoverage(m, initial)), any(RW, retF))
        assertEquals(setOf(taintLeaf(RW, retG)), store.rows())
    }

    // ============================================================================ LJ4: FlowBackedCoverage

    @Test
    fun `LJ4 an ro or wo FLOW row covers no TAINT row, an rw FLOW row covers rows of each kind`() {
        val initial = taintInitial()
        for (taintKind in listOf(RO, WO, RW)) {
            val facts = taintAny(taintKind, retF)
            for (flowKind in listOf(RO, WO)) {
                assertSame(facts, removeFlowCovered(m, initial, facts, listOf(any(flowKind, top))), "TAINT $taintKind, FLOW $flowKind")
                assertTrue(!flowCoversAny(m, any(flowKind, top), ret, intArrayOf(f), t, D), "FLOW $flowKind")
            }
            assertNull(removeFlowCovered(m, initial, facts, listOf(any(RW, top))), "TAINT $taintKind, FLOW rw")
        }
        assertTrue(flowCoversAny(m, any(RW, top), ret, intArrayOf(f), t, D))
    }

    // ============================================================================ E0I: identity images

    @Test
    fun `E0I a kinded fact is not the identity image of a start`() {
        val flowStart = m.initial(x, null, Tail.ANY, ExclusionSet.Empty, MarkSlot.STAR)
        val taintStart = m.initial(x, null, Tail.ANY, ExclusionSet.Empty, MarkSlot.Concrete(t))
        fun flowImage(kind: AnyKind) = m.flowTree(x, D, ExclusionSet.Empty, MarkSet.EMPTY, flowRoot(listOf(top)), Tail.ANY, kind)
        fun taintImage(kind: AnyKind) = m.taintTree(x, D, taintRoot(listOf(top)), anyTail = Tail.ANY, anyKind = kind)
        assertEquals(PLAIN_IDENTITY, m.identityKind(flowStart, flowImage(RW)))
        assertEquals(PLAIN_IDENTITY, m.identityKind(taintStart, taintImage(RW)))
        for (kind in listOf(RO, WO)) {
            assertEquals(NOT_IDENTITY, m.identityKind(flowStart, flowImage(kind)), "FLOW $kind")
            assertEquals(NOT_IDENTITY, m.identityKind(taintStart, taintImage(kind)), "TAINT $kind")
        }
    }

    // ============================================================================ LJ8: H1S lane normalization

    @Test
    fun `LJ8 under an ro or wo row both rows stay, an rw row removes the covered coordinate`() {
        assertEquals(listOf(true, true), subsumeTaintLane(m, listOf(taintAny(RO, top), taintStar(retF))).map { it != null })
        assertEquals(listOf(true, true), subsumeTaintLane(m, listOf(taintAny(RO, top), taintAny(RO, retF))).map { it != null })
        assertEquals(listOf(true, true), subsumeTaintLane(m, listOf(taintAny(WO, top), taintAny(RO, retF))).map { it != null })
        assertEquals(listOf(true, true), subsumeTaintLane(m, listOf(taintAny(RO, top), taintAny(WO, top))).map { it != null })
        assertEquals(listOf(true, false), subsumeTaintLane(m, listOf(taintAny(RW, top), taintStar(retF))).map { it != null })
        assertEquals(listOf(true, false), subsumeTaintLane(m, listOf(taintAny(RW, top), taintAny(RO, retF))).map { it != null })
        assertEquals(listOf(true, false), subsumeTaintLane(m, listOf(taintAny(RW, top), taintAny(WO, top))).map { it != null })
        // An ro row removes only the equal row of its own kind.
        val equal = subsumeTaintLane(m, listOf(taintAny(RO, top), taintAny(RO, top)))
        assertEquals(1, equal.count { it != null })
        assertNotNull(equal.filterNotNull().single().takeIf { it.anyKind == RO })
    }
}
