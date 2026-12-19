package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.DiagonalRelations
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * T3 (spec/focused-canonicalization-implementation.md §Tests, Part I): the landed `TaintGroup` (Q2: the focus of
 * the packet, FULL after a rule step, FULL on a restored lane) gives the lanes and the fresh parts of the CURRENT
 * copy [CurrentTaintGroupReference] for each sequence of `restoreCurrent` and `addAll`.
 *
 * The principal examples E1-E4 of spec/next-iteration-q1-q2-q4.md §3.5 by name, the G1 case through
 * `DiagonalRelations` (§3.8 item 3), and random sequences. After each operation both groups have equal `all()`
 * (values and order), and an `addAll` returns equal fresh parts.
 *
 * Fields f, g, h, k; marks 7, 8, 9. "exact" is the header (`[any-taint]`, RW, Empty) of a tree without any marks.
 * `x.f.[any]7` is the any mark 7 at `x.f`; `x.f.g:7` is the exact mark 7 at `x.f.g`.
 */
class FocusedTaintGroupTest {
    private val fixture = StoreFixtures()
    private val m = fixture.manager
    private val f = fixture.field("f")
    private val g = fixture.field("g")
    private val h = fixture.field("h")
    private val k = fixture.field("k")
    private val m7 = fixture.mark("M7")
    private val m8 = fixture.mark("M8")
    private val m9 = fixture.mark("M9")
    private val x = AccessPathBase.Argument(0)

    private fun p(vararg ids: Int): List<Int> = ids.toList()

    private data class Atom(val path: List<Int>, val mark: TaintMark, val any: Boolean)
    private fun exact(path: List<Int>, mark: TaintMark) = Atom(path, mark, any = false)
    private fun anyMark(path: List<Int>, mark: TaintMark) = Atom(path, mark, any = true)

    private fun root(atoms: List<Atom>): TaintNode = atoms.map { a ->
        val one = m.markSetOf(a.mark)
        m.taintAlg.prepend(m, m.path(a.path),
            m.taintAlg.leafNode(if (a.any) m.taintLeaves(MarkSet.EMPTY, one) else m.taintLeaves(one, MarkSet.EMPTY)))
    }.reduce { a, b -> m.taintAlg.mergeAdd(a, b, m.cancellation) }

    /** A DEMAND tree without any marks: the header "exact". */
    private fun exactTree(vararg atoms: Atom): TaintTree = m.taintTree(x, Layer.DEMAND, root(atoms.toList()))

    /** A DEMAND `[any]` tree of [kind]. */
    private fun anyTree(kind: AnyKind, vararg atoms: Atom): TaintTree =
        m.taintTree(x, Layer.DEMAND, root(atoms.toList()), ExclusionSet.Empty, Tail.ANY, null, kind)

    /** The landed group and the CURRENT copy, fed with the same operations. */
    private inner class Twin {
        val landed = TaintGroup(m, m.newInterners().taint)
        val reference = CurrentTaintGroupReference(m, m.newInterners().taint)
        /** The operations where both groups threw the same failure. */
        var failures = 0

        fun rows(): List<TaintTree> = landed.all().toList()

        fun restore(t: TaintTree, label: String = "restore") {
            val expected = runCatching { reference.restoreCurrent(t) }
            val actual = runCatching { landed.restoreCurrent(t) }
            assertSameOutcome(expected, actual, label)
            if (expected.isFailure) failures++
            assertEquals(reference.all().toList(), landed.all().toList(), "all() after restoreCurrent, $label")
        }

        fun add(t: TaintTree, label: String = "add"): List<TaintTree> {
            val expected = runCatching { reference.addAll(t) }
            val actual = runCatching { landed.addAll(t) }
            assertSameOutcome(expected, actual, label)
            if (expected.isFailure) failures++
            assertEquals(expected.getOrNull(), actual.getOrNull(), "fresh parts, $label")
            assertEquals(reference.all().toList(), landed.all().toList(), "all() after addAll, $label")
            return actual.getOrNull().orEmpty()
        }
    }

    private fun assertSameOutcome(expected: Result<*>, actual: Result<*>, label: String) {
        val e = expected.exceptionOrNull()
        val a = actual.exceptionOrNull()
        assertEquals(e?.javaClass, a?.javaClass, "outcome, $label: expected $e, actual $a")
        assertEquals(e?.message, a?.message, "failure message, $label")
    }

    // ---------------- E1-E4 (spec §3.5) ----------------

    @Test fun `E1 an exact packet below an old any leaf changes nothing`() {
        val twin = Twin()
        val lane = anyTree(AnyKind.RW, anyMark(p(f), m7), anyMark(p(h, k), m8))
        twin.add(lane)
        val fresh = twin.add(exactTree(exact(p(f, g), m7)), "E1")
        assertEquals(emptyList(), fresh, "E1: no fresh part")
        assertEquals(listOf(lane), twin.rows(), "E1: x.f.[any]7 covers x.f.g:7; the lane does not change")
    }

    @Test fun `E2 an any packet above old exact leaves`() {
        val twin = Twin()
        twin.add(exactTree(exact(p(f, g), m7), exact(p(h), m8)))
        val packet = anyTree(AnyKind.RW, anyMark(p(f), m7))
        val fresh = twin.add(packet, "E2")
        assertEquals(listOf(exactTree(exact(p(h), m8)), packet), twin.rows(), "E2: x.f.g:7 is on the focus and goes")
        assertEquals(listOf(packet), fresh, "E2: fresh parts")
    }

    @Test fun `E3 a rule step makes the second round FULL`() {
        val twin = Twin()
        twin.add(exactTree(exact(p(h), m9)))
        twin.add(anyTree(AnyKind.RO, anyMark(p(f), m7), exact(p(g), m8)))
        val steps = twin.reference.ruleSteps
        val packet = anyTree(AnyKind.RW, anyMark(p(f), m7))
        val fresh = twin.add(packet, "E3")
        assertTrue(twin.reference.ruleSteps > steps, "E3: mergeEqualHeaders fires")
        assertEquals(listOf(exactTree(exact(p(h), m9), exact(p(g), m8)), packet), twin.rows(), "E3: lane")
        assertEquals(listOf(exactTree(exact(p(g), m8)), packet), fresh, "E3: fresh parts")
    }

    @Test fun `E4 a restored lane that is not a fixpoint walks FULL`() {
        val twin = Twin()
        twin.restore(anyTree(AnyKind.RW, anyMark(p(f), m7), anyMark(p(f, g), m7)), "E4 restore")
        val packet = anyTree(AnyKind.RW, anyMark(p(h), m7))
        val fresh = twin.add(packet, "E4")
        assertEquals(1, twin.reference.restoredLaneCalls, "E4: one storing call on the restored lane")
        assertEquals(listOf(anyTree(AnyKind.RW, anyMark(p(f), m7), anyMark(p(h), m7))), twin.rows(),
            "E4: x.f.g.[any]7 goes (without N5 it stays, because x.f.g is off the focus)")
        assertEquals(listOf(packet), fresh, "E4: fresh parts")
        // The lane is a fixpoint now; a second packet on it is focused and gives the CURRENT lane too.
        twin.add(anyTree(AnyKind.RW, anyMark(p(f, k), m7), anyMark(p(g), m8)), "E4 second packet")
        assertEquals(1, twin.reference.restoredLaneCalls, "E4: the flag is clear after the store")
    }

    /** E4 with a packet that changes nothing first: no store, so the flag stays for the next storing packet. */
    @Test fun `E4b a packet that changes nothing keeps the restored flag`() {
        val twin = Twin()
        twin.restore(anyTree(AnyKind.RW, anyMark(p(f), m7), anyMark(p(f, g), m7)), "E4b restore")
        twin.add(anyTree(AnyKind.RW, anyMark(p(f), m7)), "E4b no change")
        assertEquals(1, twin.reference.unchangedPackets, "E4b: mergeHeader changes nothing")
        twin.add(anyTree(AnyKind.RW, anyMark(p(h), m7)), "E4b")
        assertEquals(1, twin.reference.restoredLaneCalls, "E4b: the storing call is on the restored lane")
        assertEquals(listOf(anyTree(AnyKind.RW, anyMark(p(f), m7), anyMark(p(h), m7))), twin.rows(), "E4b: lane")
    }

    // ---------------- G1 through DiagonalRelations (spec §3.8 item 3) ----------------

    /** `addDiagonal` stores the raw geometry RW `[any]` `{f, f.g}` for a fresh mark: no fixpoint. The `addAll` of
     * `x.h.[any]` restores that slice in a temporary group and adds the packet. Expected rows `{f, h}`. */
    @Test fun `G1 a restored diagonal slice gives the CURRENT rows`() {
        val markT = fixture.mark("M5")
        val base = AccessPathBase.Return
        val shape = m.initial(AccessPathBase.Argument(0), null, Tail.STAR, ExclusionSet.Empty, MarkSlot.STAR)
        val premise = m.initial(shape.base, null, shape.tail, shape.exclusion, MarkSlot.Concrete(markT))
        val geometry = listOf(p(f), p(f, g)).map { FlowAlgebra.prepend(m, m.path(it), FlowAlgebra.LEAF_NODE) }
            .reduce { a, b -> FlowAlgebra.mergeAdd(a, b, m.cancellation) }
        val store = DiagonalRelations(m)
        val admitted = store.addDiagonal(DiagonalDelta(shape, base, Layer.DEMAND, geometry, m.markSetOf(markT), false,
            Tail.ANY, ExclusionSet.Empty, AnyKind.RW))
        assertEquals(1, admitted?.size, "the fresh mark is admitted with its raw geometry")

        fun tree(vararg paths: List<Int>): TaintTree = m.taintTree(base, Layer.DEMAND,
            root(paths.map { anyMark(it, markT) }), ExclusionSet.Empty, Tail.ANY, null, AnyKind.RW)
        val packet = tree(p(h))
        val fresh = store.addAll(premise, packet)
        val expected = tree(p(f), p(h))
        assertEquals(listOf(packet), fresh, "G1: fresh parts")
        assertEquals(listOf<Facts>(expected), store.all().map { it.second }.toList(), "G1: rows {f, h}")

        // The same slice and packet on the CURRENT copy give the same lane.
        val reference = CurrentTaintGroupReference(m, m.newInterners().taint)
        reference.restoreCurrent(tree(p(f), p(f, g)))
        assertEquals(listOf(packet), reference.addAll(packet))
        assertEquals(listOf(expected), reference.all().toList())
    }

    // ---------------- random sequences ----------------

    private val fields = listOf(f, g, h, k)
    private val marks = listOf(m7, m8, m9)
    private val exclusions = listOf(ExclusionSet.Empty, ExclusionSet.of(f), ExclusionSet.of(g), ExclusionSet.of(intArrayOf(f, g)))

    private fun markSet(r: Random, oneIn: Int): MarkSet = MarkSet(marks.filter { r.nextInt(oneIn) == 0 }.map { it.id }.toIntArray())

    private fun path(r: Random, maxDepth: Int, nf: Int): List<Int> = List(r.nextInt(0, maxDepth + 1)) { fields[r.nextInt(nf)] }

    private fun taintRoot(r: Random, maxLeaves: Int, maxDepth: Int, nf: Int, anyOneIn: Int): TaintNode? {
        var result: TaintNode? = null
        repeat(r.nextInt(1, maxLeaves + 1)) {
            val exactMarks = markSet(r, 2)
            val anyMarks = if (r.nextInt(anyOneIn) == 0) markSet(r, 2) else MarkSet.EMPTY
            if (exactMarks.isEmpty && anyMarks.isEmpty) return@repeat
            val n = m.taintAlg.prepend(m, m.path(path(r, maxDepth, nf)), m.taintAlg.leafNode(m.taintLeaves(exactMarks, anyMarks)))
            result = result?.let { m.taintAlg.mergeAdd(it, n, m.cancellation) } ?: n
        }
        return result
    }

    /** STAR, RO/WO/RW `[any]` or `[any-taint]`; a field exclusion; no protection, full protection or a partial
     * protection (two membership packets). */
    private fun taintTree(r: Random, layer: Layer, maxLeaves: Int, maxDepth: Int, nf: Int, anyOneIn: Int = 0): TaintTree? {
        val tail = listOf(Tail.STAR, Tail.ANY, Tail.ANY_TAINT)[r.nextInt(3)]
        val kind = if (tail == Tail.ANY) listOf(AnyKind.RO, AnyKind.WO, AnyKind.RW)[r.nextInt(3)] else AnyKind.RW
        val e = exclusions[r.nextInt(exclusions.size)]
        val root = taintRoot(r, maxLeaves, maxDepth, nf, if (anyOneIn > 0) anyOneIn else if (r.nextBoolean()) 1 else 3)
            ?: return null
        val protection = when (r.nextInt(6)) {
            0 -> root
            1 -> taintRoot(r, maxLeaves, maxDepth, nf, 1)
            else -> null
        }
        return m.taintTree(x, layer, root, e, tail, protection, kind)
    }

    /** True when the lane of [t] in [rows] has a tree with the header of [t] (then `restoreCurrent` must not run). */
    private fun hasHeader(rows: List<TaintTree>, t: TaintTree): Boolean = rows.any {
        it.layer == t.layer && (it.nonSubsumable != null) == (t.nonSubsumable != null) &&
            it.anyTail == t.anyTail && it.exclusion == t.exclusion && it.anyKind == t.anyKind
    }

    private class Totals {
        var operations = 0; var restores = 0; var adds = 0; var failures = 0
        var ruleSteps = 0; var compactions = 0; var restoredLaneCalls = 0; var anyMarkPackets = 0
        var unchangedPackets = 0; var storingPackets = 0
        fun add(twin: Twin) {
            val reference = twin.reference
            failures += twin.failures
            ruleSteps += reference.ruleSteps; compactions += reference.compactions
            restoredLaneCalls += reference.restoredLaneCalls; anyMarkPackets += reference.anyMarkPackets
            unchangedPackets += reference.unchangedPackets; storingPackets += reference.storingPackets
        }
        override fun toString() = "operations=$operations restores=$restores adds=$adds failures=$failures " +
            "storingPackets=$storingPackets ruleSteps=$ruleSteps compactions=$compactions " +
            "restoredLaneCalls=$restoredLaneCalls anyMarkPackets=$anyMarkPackets unchangedPackets=$unchangedPackets"
    }

    /** A restored tree: plain or fully protected (one protection class), with a header that its lane has not. */
    private fun restoredTree(r: Random, twin: Twin, layer: Layer, nf: Int): TaintTree? {
        val t = taintTree(r, layer, r.nextInt(1, 5), 3, nf) ?: return null
        val one = if (r.nextInt(4) == 0) t.withProtection(t.root, m.cancellation) else t.withoutProtection()
        return one.takeIf { !hasHeader(twin.reference.all().toList(), it) }
    }

    @Test fun `random restore and addAll sequences give the CURRENT lanes and fresh parts`() {
        val totals = Totals()
        for (seed in 0 until 12_000) {
            val r = Random(seed)
            val nf = r.nextInt(2, 5)
            val depth = r.nextInt(1, 5)
            val twin = Twin()
            val history = ArrayList<TaintTree>()
            val layer = if (r.nextBoolean()) Layer.NORMAL else Layer.DEMAND
            // Some sequences start with restores, as the temporary group of DiagonalRelations does.
            if (r.nextInt(3) == 0) repeat(r.nextInt(1, 4)) {
                val t = restoredTree(r, twin, layer, nf) ?: return@repeat
                twin.restore(t, "seed $seed restore $it"); totals.restores++; totals.operations++
            }
            repeat(r.nextInt(1, 16)) { step ->
                val label = "seed $seed step $step"
                if (r.nextInt(8) == 0) {
                    val t = restoredTree(r, twin, if (r.nextInt(5) == 0) Layer.DEMAND else layer, nf) ?: return@repeat
                    twin.restore(t, "$label restore"); totals.restores++; totals.operations++
                    return@repeat
                }
                val packet = if (history.isNotEmpty() && r.nextInt(4) == 0) {
                    // The same header and related paths: a sub-packet, a repeat or an extension of an earlier packet.
                    val old = history[r.nextInt(history.size)]
                    val extra = taintRoot(r, 2, depth, nf, 2)
                    val root = if (extra == null || r.nextBoolean()) old.root else m.taintAlg.mergeAdd(old.root, extra, m.cancellation)
                    m.taintTree(x, old.layer, root, old.exclusion, old.anyTail,
                        if (r.nextInt(4) == 0) root else null, old.anyKind)
                } else taintTree(r, if (r.nextInt(5) == 0) Layer.DEMAND else layer, r.nextInt(1, 6), depth, nf)
                packet ?: return@repeat
                history += packet
                twin.add(packet, label)
                totals.adds++; totals.operations++
            }
            totals.add(twin)
        }
        println("FocusedTaintGroupTest random: $totals")
        assertTrue(totals.operations > 50_000, "coverage: $totals")
        assertTrue(totals.ruleSteps > 0, "coverage: rule steps, $totals")
        assertTrue(totals.restoredLaneCalls > 0, "coverage: restored-lane calls, $totals")
        assertTrue(totals.anyMarkPackets > 0, "coverage: packets with an any mark, $totals")
        assertTrue(totals.unchangedPackets > 0, "coverage: packets that change nothing, $totals")
        assertTrue(totals.compactions > 0, "coverage: compactions, $totals")
    }

    /** Large lanes and small packets: most of each lane is off the focus of a packet. */
    @Test fun `random large lanes with small packets give the CURRENT lanes and fresh parts`() {
        val totals = Totals()
        for (seed in 0 until 2_500) {
            val r = Random(seed + 50_000_000)
            val nf = 4
            val twin = Twin()
            val layer = if (r.nextBoolean()) Layer.NORMAL else Layer.DEMAND
            val headers = List(r.nextInt(1, 5)) {
                val tail = listOf(Tail.STAR, Tail.ANY, Tail.ANY_TAINT)[r.nextInt(3)]
                Triple(tail, exclusions[r.nextInt(exclusions.size)],
                    if (tail == Tail.ANY) listOf(AnyKind.RO, AnyKind.WO, AnyKind.RW)[r.nextInt(3)] else AnyKind.RW)
            }
            fun offer(maxLeaves: Int, anyOneIn: Int, label: String) {
                val (tail, e, kind) = headers[r.nextInt(headers.size)]
                val root = taintRoot(r, maxLeaves, 5, nf, anyOneIn) ?: return
                val protection = if (r.nextInt(5) == 0) root else null
                twin.add(m.taintTree(x, layer, root, e, tail, protection, kind), label)
                totals.adds++; totals.operations++
            }
            repeat(r.nextInt(2, 6)) { offer(30, 3, "seed $seed big $it") }
            if (r.nextInt(4) == 0) {
                val t = restoredTree(r, twin, layer, nf)
                if (t != null) { twin.restore(t, "seed $seed restore"); totals.restores++; totals.operations++ }
            }
            repeat(r.nextInt(5, 30)) { offer(3, if (r.nextInt(4) == 0) 1 else 4, "seed $seed small $it") }
            totals.add(twin)
        }
        println("FocusedTaintGroupTest large lanes: $totals")
        assertTrue(totals.ruleSteps > 0 && totals.anyMarkPackets > 0 && totals.unchangedPackets > 0, "coverage: $totals")
    }
}
