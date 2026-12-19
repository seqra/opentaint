package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * T4 (spec/focused-canonicalization-implementation.md §Tests, Part II): the landed `FlowGroup` (Q4: the call focus
 * `fresh`/`wide`, the subsumption and the compaction on the focus, `kindJoin` on the focus) gives the rows and the
 * new parts of the CURRENT copy [CurrentFlowGroupReference] for each sequence of calls.
 *
 * The principal examples E1-E6 of spec/next-iteration-q1-q2-q4.md §4.6 by name, and random sequences. After each
 * call: equal rows (values and order), equal new parts, an equal identity pattern (for each stored row, the index
 * of the same object in the rows before the call, or -1), and invariant F of the stored list with `kindJoin`.
 *
 * Fields f, g, h, k; marks A, B, C. `ro∖{A}: f.g, h` is the DEMAND FLOW row with the header `[ro-any]`, the mark
 * exclusion `{A}` and the positions `f.g` and `h`.
 */
class FocusedFlowGroupTest {
    private val fixture = StoreFixtures()
    private val m = fixture.manager
    private val f = fixture.field("f")
    private val g = fixture.field("g")
    private val h = fixture.field("h")
    private val k = fixture.field("k")
    private val markA = fixture.mark("A")
    private val markB = fixture.mark("B")
    private val markC = fixture.mark("C")
    private val x = AccessPathBase.Argument(0)
    private val RO = AnyKind.RO
    private val WO = AnyKind.WO
    private val RW = AnyKind.RW

    private fun p(vararg ids: Int): List<Int> = ids.toList()

    private fun root(paths: List<List<Int>>): FlowNode =
        paths.map { FlowAlgebra.prepend(m, m.path(it), FlowAlgebra.LEAF_NODE) }
            .reduce { a, b -> FlowAlgebra.mergeAdd(a, b, m.cancellation) }

    private fun marks(vararg excluded: Int) = MarkSet(excluded)

    /** The DEMAND FLOW row `kind∖excluded: paths`. */
    private fun any(kind: AnyKind, vararg paths: List<Int>, excluded: MarkSet = MarkSet.EMPTY): FlowTree =
        m.flowTree(x, Layer.DEMAND, ExclusionSet.Empty, excluded, root(paths.toList()), Tail.ANY, kind)

    /** The NORMAL FLOW row `[any-taint]: paths` with E = Empty. */
    private fun anyTaint(vararg paths: List<Int>): FlowTree =
        m.flowTree(x, Layer.NORMAL, ExclusionSet.Empty, MarkSet.EMPTY, root(paths.toList()), Tail.ANY_TAINT)

    private fun layerRows(rows: List<FlowTree>, layer: Layer): List<FlowTree> = rows.filter { it.layer == layer }

    /** The landed group and the CURRENT copy, fed with the same calls. */
    private inner class Twin {
        val landed = FlowGroup(m, m.newInterners().flow)
        val reference = CurrentFlowGroupReference(m, m.newInterners().flow)
        /** The calls where both groups threw the same failure. */
        var failures = 0

        fun rows(): List<FlowTree> = landed.all().toList()

        /** One call on both groups with the row objects [forLanded] and [forReference] (equal values). */
        fun add(forLanded: FlowTree, forReference: FlowTree = forLanded, label: String = "add"): List<FlowTree> {
            val landedBefore = landed.all().toList()
            val referenceBefore = reference.all().toList()
            val expected = runCatching { reference.addAll(forReference) }
            val actual = runCatching { landed.addAll(forLanded) }
            val e = expected.exceptionOrNull()
            val a = actual.exceptionOrNull()
            assertEquals(e?.javaClass, a?.javaClass, "outcome, $label: expected $e, actual $a")
            assertEquals(e?.message, a?.message, "failure message, $label")
            if (e != null) failures++
            assertEquals(expected.getOrNull(), actual.getOrNull(), "new parts, $label")
            val referenceRows = reference.all().toList()
            val landedRows = landed.all().toList()
            assertEquals(referenceRows, landedRows, "rows, $label")
            assertEquals(identity(referenceRows, referenceBefore), identity(landedRows, landedBefore), "identity pattern, $label")
            for (layer in Layer.entries) {
                assertTrue(reference.isFixpoint(layerRows(landedRows, layer)), "invariant F, $layer, $label")
            }
            return actual.getOrNull().orEmpty()
        }

        /** Write the stored list directly into both groups (E5: rows that `insert` cannot build). */
        fun store(vararg rows: FlowTree) {
            for (owner in listOf<Any>(landed, reference)) {
                val field = owner.javaClass.getDeclaredField("trees").apply { isAccessible = true }
                @Suppress("UNCHECKED_CAST")
                val trees = field.get(owner) as Array<ArrayList<FlowTree>>
                trees[rows.first().layer.ordinal].addAll(rows)
            }
        }
    }

    /** For each row of [after]: the index of the same object in [before], or -1. */
    private fun identity(after: List<FlowTree>, before: List<FlowTree>): List<Int> =
        after.map { row -> before.indexOfFirst { it === row } }

    /** S built by `addAll` of its rows in order (each call stores a fixpoint, so S has invariant F). */
    private fun stored(vararg rows: FlowTree): Twin {
        val twin = Twin()
        for (row in rows) twin.add(row, label = "S")
        assertEquals(rows.toList(), twin.rows(), "the stored list S")
        return twin
    }

    /** One call; checks the CURRENT rows and new parts (values and order). */
    private fun check(twin: Twin, packet: FlowTree, rows: List<FlowTree>, parts: List<FlowTree>, label: String): Twin {
        val delivered = twin.add(packet, label = label)
        assertEquals(rows, twin.rows(), "rows, $label")
        assertEquals(parts, delivered, "new parts, $label")
        return twin
    }

    // ---------------- E1-E6 (spec §4.6) ----------------

    @Test fun `E1 a new rw leaf above an old leaf of a clean ro row covers it`() {
        val twin = check(
            stored(any(RO, p(f, g), p(h), excluded = marks(markA.id)), any(RW, p(k))),
            any(RW, p(f)),
            rows = listOf(any(RO, p(h), excluded = marks(markA.id)), any(RW, p(k), p(f))),
            parts = listOf(any(RW, p(f))), label = "E1",
        )
        assertTrue(twin.reference.lastWide && !twin.reference.lastFull, "E1: wide = {f}, not FULL")
    }

    @Test fun `E2 a stored ro row and a changed wo row join on an old ro leaf`() {
        val twin = stored(any(RO, p(f)), any(WO, p(g)))
        val steps = twin.reference.kindJoinSteps
        check(twin, any(WO, p(f)),
            rows = listOf(any(WO, p(g)), any(RW, p(f))),
            parts = listOf(any(RW, p(f))), label = "E2")
        assertEquals(steps + 1, twin.reference.kindJoinSteps, "E2: one kindJoin step")
    }

    @Test fun `E3 a new rw leaf compacts an old leaf of its own row`() {
        val twin = check(
            stored(any(RW, p(f, g))),
            any(RW, p(f)),
            rows = listOf(any(RW, p(f))),
            parts = listOf(any(RW, p(f))), label = "E3",
        )
        assertTrue(twin.reference.lastWide && !twin.reference.lastFull, "E3: wide = {f}, not FULL")
    }

    @Test fun `E4 the second join is on a NEW position of the first insert, not of the last iteration`() {
        val twin = stored(any(RO, p(h), excluded = marks(markA.id)), any(WO, p(f), excluded = marks(markA.id)),
            any(WO, p(g), excluded = marks(markB.id)))
        val steps = twin.reference.kindJoinSteps
        check(twin, any(RO, p(f), p(g), excluded = marks(markA.id)),
            rows = listOf(any(RO, p(h), excluded = marks(markA.id)), any(RW, p(f), excluded = marks(markA.id)), any(RW, p(g))),
            parts = listOf(any(RW, p(f), excluded = marks(markA.id)), any(RW, p(g))), label = "E4")
        assertEquals(steps + 2, twin.reference.kindJoinSteps, "E4: two kindJoin steps")
    }

    @Test fun `E5 a T2 header change makes the moved leaf NEW under its new header`() {
        val twin = Twin()
        twin.store(any(RW, p(f), excluded = marks(markA.id)), any(RW, p(f), excluded = marks(markB.id)),
            any(RO, p(f, g), excluded = marks(markC.id)))
        check(twin, any(RW, p(f), excluded = marks(markC.id)),
            rows = listOf(any(RW, p(f))),
            parts = listOf(any(RW, p(f))), label = "E5")
        assertEquals(2, twin.reference.t2Changes, "E5: two T2 header changes")
    }

    /** E5 in a form that `addAll` can store: one T2 header change. */
    @Test fun `E5b one T2 header change on a stored list that addAll builds`() {
        val twin = stored(any(RW, p(f), excluded = marks(markA.id)), any(RO, p(f, g), excluded = marks(markC.id)))
        val changes = twin.reference.t2Changes
        check(twin, any(RW, p(f), excluded = marks(markC.id)),
            rows = listOf(any(RW, p(f))),
            parts = listOf(any(RW, p(f))), label = "E5b")
        assertEquals(changes + 1, twin.reference.t2Changes, "E5b: one T2 header change")
    }

    @Test fun `E6 a new any-taint leaf compacts an old leaf below it`() {
        val twin = check(
            stored(anyTaint(p(f, g))),
            anyTaint(p(f)),
            rows = listOf(anyTaint(p(f))),
            parts = listOf(anyTaint(p(f))), label = "E6",
        )
        assertTrue(twin.reference.lastWide && !twin.reference.lastFull, "E6: [any-taint] widens, not FULL")
    }

    /** A NEW leaf at the root of a widening row: `Focus.full`. */
    @Test fun `a new rw leaf at the root makes the focus FULL`() {
        val twin = check(
            stored(any(RO, p(f, g), excluded = marks(markA.id)), any(RW, p(k, h))),
            any(RW, p()),
            rows = listOf(any(RW, p())),
            parts = listOf(any(RW, p())), label = "FULL",
        )
        assertTrue(twin.reference.lastFull, "the focus is FULL")
    }

    // ---------------- random sequences ----------------

    private val fields = listOf(f, g, h, k)
    private val allMarks = listOf(markA, markB, markC)

    private fun markSet(r: Random, oneIn: Int): MarkSet =
        MarkSet(allMarks.filter { r.nextInt(oneIn) == 0 }.map { it.id }.toIntArray())

    private fun path(r: Random, maxDepth: Int, nf: Int): List<Int> = List(r.nextInt(0, maxDepth + 1)) { fields[r.nextInt(nf)] }

    private fun deepPath(r: Random, maxDepth: Int, nf: Int): List<Int> = List(r.nextInt(1, maxDepth + 1)) { fields[r.nextInt(nf)] }

    /** A row of [layer]: RO/WO/RW `[any]` (DEMAND only), `[any-taint]`, STAR or EXACT; a mark exclusion; a field
     * exclusion. */
    private fun flowRow(r: Random, layer: Layer, root: FlowNode, nf: Int): FlowTree {
        val mx = markSet(r, 3)
        val e = ExclusionSet.of(fields.take(nf).filter { r.nextInt(3) == 0 }.toIntArray())
        return when (if (layer == Layer.DEMAND) r.nextInt(9) else 4 + r.nextInt(5)) {
            in 0..3 -> m.flowTree(x, Layer.DEMAND, ExclusionSet.Empty, mx, root, Tail.ANY, listOf(RO, WO, RW)[r.nextInt(3)])
            in 4..6 -> m.flowTree(x, layer, e, mx, root, Tail.ANY_TAINT)
            7 -> m.flowTree(x, layer, e, mx, root, Tail.STAR)
            else -> m.flowTree(x, layer, e, mx, root, Tail.EXACT)
        }
    }

    private class Totals {
        var calls = 0; var nonEmpty = 0; var failures = 0
        var canonicalCalls = 0; var multiIterationCalls = 0; var kindJoinSteps = 0; var t2Changes = 0
        var mustMerges = 0; var promotions = 0; var wideCalls = 0; var fullCalls = 0
        fun add(twin: Twin) {
            val reference = twin.reference
            failures += twin.failures
            canonicalCalls += reference.canonicalCalls; multiIterationCalls += reference.multiIterationCalls
            kindJoinSteps += reference.kindJoinSteps; t2Changes += reference.t2Changes
            mustMerges += reference.mustMerges; promotions += reference.promotions
            wideCalls += reference.wideCalls; fullCalls += reference.fullCalls
        }
        override fun toString() = "calls=$calls nonEmpty=$nonEmpty failures=$failures canonicalCalls=$canonicalCalls " +
            "multiIterationCalls=$multiIterationCalls kindJoinSteps=$kindJoinSteps t2Changes=$t2Changes " +
            "mustMerges=$mustMerges promotions=$promotions wideCalls=$wideCalls fullCalls=$fullCalls"
    }

    /** One random call, as a pair of equal rows (the first for the landed group, the second for the CURRENT copy).
     * The row is one of these: an earlier root under another header (it can cause a T2 change or a `kindJoin`
     * step); an `[any-taint]` row with `E = {fld}` at `p`, or a full child at `p.fld` (it can cause a promotion);
     * a stored row again; a new row. */
    private fun randomCall(r: Random, twin: Twin, history: List<FlowTree>, layer: Layer, nf: Int, depth: Int): Pair<FlowTree, FlowTree>? =
        when {
            history.isNotEmpty() && r.nextInt(4) == 0 -> {
                val old = history[r.nextInt(history.size)]
                flowRow(r, old.layer, old.root, nf).let { it to it }
            }
            history.isNotEmpty() && r.nextInt(5) == 0 -> {
                val p = path(r, depth - 1, nf)
                val fld = fields[r.nextInt(nf)]
                val row = if (r.nextBoolean()) m.flowTree(x, layer, ExclusionSet.of(fld), markSet(r, 3), root(listOf(p)), Tail.ANY_TAINT)
                else m.flowTree(x, layer, ExclusionSet.Empty, markSet(r, 3), root(listOf(p + fld)), Tail.ANY_TAINT)
                row to row
            }
            history.isNotEmpty() && r.nextInt(5) == 0 -> {
                // A stored row object: each group gets its own object at the same index (the rows are equal).
                val landedRows = twin.landed.all().toList()
                val referenceRows = twin.reference.all().toList()
                if (landedRows.isEmpty()) null else {
                    val i = r.nextInt(landedRows.size)
                    landedRows[i] to referenceRows[i]
                }
            }
            else -> flowRow(r, if (layer == Layer.NORMAL || r.nextInt(4) == 0) layer else Layer.DEMAND,
                root(List(r.nextInt(1, 5)) { path(r, depth, nf) }), nf).let { it to it }
        }

    @Test fun `random kinded sequences give the CURRENT rows, new parts and row objects`() {
        val totals = Totals()
        for (seed in 0 until 4_000) {
            val r = Random(seed + 7_000_000)
            val nf = r.nextInt(2, 5)
            val depth = r.nextInt(1, 6)
            val twin = Twin()
            val history = ArrayList<FlowTree>()
            val layer = if (r.nextInt(3) == 0) Layer.NORMAL else Layer.DEMAND
            repeat(r.nextInt(1, 16)) { step ->
                val (forLanded, forReference) = randomCall(r, twin, history, layer, nf, depth) ?: return@repeat
                history += forLanded
                val parts = twin.add(forLanded, forReference, "seed $seed step $step")
                totals.calls++
                if (parts.isNotEmpty()) totals.nonEmpty++
            }
            totals.add(twin)
        }
        println("FocusedFlowGroupTest random: $totals")
        assertCoverage(totals)
    }

    /** The generator of FlowGroupIncrementalTest (all FLOW tails of one base, both layers), against the CURRENT copy. */
    @Test fun `random sequences of the P3 test give the CURRENT rows`() {
        val v = StoreValues(fixture)
        val totals = Totals()
        for (seed in 0 until 2_000) {
            val r = Random(seed)
            val twin = Twin()
            repeat(r.nextInt(1, 12)) { step ->
                val row = with(v) {
                    val fs = listOf(f, g, h)
                    val layer = if (r.nextBoolean()) Layer.NORMAL else Layer.DEMAND
                    val tail = when (r.nextInt(4)) {
                        0 -> Tail.STAR; 1 -> Tail.EXACT; 2 -> Tail.ANY_TAINT
                        else -> if (layer == Layer.DEMAND) Tail.ANY else Tail.STAR
                    }
                    val e = if (tail == Tail.ANY) ExclusionSet.Empty else ExclusionSet.of(fs.filter { r.nextInt(3) == 0 }.toIntArray())
                    val mx = MarkSet(listOf(t, u).filter { r.nextInt(3) == 0 }.map { it.id }.toIntArray())
                    val leaves = List(r.nextInt(1, 4)) {
                        leaf(List(r.nextInt(0, 4)) { fs[r.nextInt(fs.size)] }, tail, MarkSlot.Star(mx), layer, e)
                    }
                    try { pack(*leaves.toTypedArray()) as? FlowTree } catch (_: Throwable) { null }
                } ?: return@repeat
                if (twin.add(row, label = "P3 seed $seed step $step").isNotEmpty()) totals.nonEmpty++
                totals.calls++
            }
            totals.add(twin)
        }
        println("FocusedFlowGroupTest P3 generator: $totals")
        assertTrue(totals.calls > 5_000 && totals.mustMerges > 0 && totals.promotions > 0, "coverage: $totals")
    }

    /** Large rows first, then small calls: most positions of a row are not visible in a call. */
    @Test fun `random large rows with small calls give the CURRENT rows, new parts and row objects`() {
        val totals = Totals()
        for (seed in 0 until 1_200) {
            val r = Random(seed + 90_000_000)
            val nf = 4
            val twin = Twin()
            val layer = if (r.nextInt(3) == 0) Layer.NORMAL else Layer.DEMAND
            val history = ArrayList<FlowTree>()
            repeat(r.nextInt(2, 5)) {
                val row = flowRow(r, layer, root(List(r.nextInt(5, 25)) { deepPath(r, 5, nf) }), nf)
                history += row
                twin.add(row, label = "seed $seed big $it")
                totals.calls++
            }
            repeat(r.nextInt(5, 25)) {
                val row = when (r.nextInt(6)) {
                    0 -> flowRow(r, history[r.nextInt(history.size)].layer, history[r.nextInt(history.size)].root, nf)
                    1 -> {
                        val p = deepPath(r, 4, nf); val fld = fields[r.nextInt(nf)]
                        if (r.nextBoolean()) m.flowTree(x, layer, ExclusionSet.of(fld), markSet(r, 3), root(listOf(p)), Tail.ANY_TAINT)
                        else m.flowTree(x, layer, ExclusionSet.Empty, markSet(r, 3), root(listOf(p + fld)), Tail.ANY_TAINT)
                    }
                    else -> flowRow(r, layer, root(List(r.nextInt(1, 3)) { deepPath(r, 5, nf) }), nf)
                }
                history += row
                if (twin.add(row, label = "seed $seed small $it").isNotEmpty()) totals.nonEmpty++
                totals.calls++
            }
            totals.add(twin)
        }
        println("FocusedFlowGroupTest large rows: $totals")
        // Each path of this generator has at least one field, so no call is FULL here.
        assertCoverage(totals, full = false)
    }

    private fun assertCoverage(totals: Totals, full: Boolean = true) {
        assertTrue(totals.calls > 10_000 && totals.nonEmpty > 1_000, "coverage: calls, $totals")
        assertTrue(totals.kindJoinSteps > 0, "coverage: kindJoin steps, $totals")
        assertTrue(totals.t2Changes > 0, "coverage: T2 header changes, $totals")
        assertTrue(totals.wideCalls > 0, "coverage: calls with wide not empty, $totals")
        assertTrue(totals.wideCalls > totals.fullCalls, "coverage: calls with wide not empty and not FULL, $totals")
        if (full) assertTrue(totals.fullCalls > 0, "coverage: calls with Focus.full, $totals")
        assertTrue(totals.multiIterationCalls > 0, "coverage: calls with two or more iterations, $totals")
        assertTrue(totals.mustMerges > 0 && totals.promotions > 0, "coverage: MUST merges and promotions, $totals")
    }
}
