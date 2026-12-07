package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.DiagonalRelations
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/** T-ORDER, P.1-P.4 (implementation proposal any-kinds, Part VIII and Proofs).
 *
 * The test runs every sequence of three single-leaf arrivals through the engine stores and compares the result with
 * a Kotlin copy of the Lean spec store. The copy follows `ApSpec.AnyKindsOps.insertNew` (`insertWith mergeEqual
 * dropsCovered`), `ApSpec.AnyKindsImpl.ks`, `claimCovers`, `rwMarkCover`, `sameClaimsPM` and `sameClaims` line by
 * line. The expected values come from these definitions, not from the current output.
 *
 * The bounds are the bounds of the Lean checks: FLOW rows `x.*∕∅ → ret.p.[k-any]∖mx` D with p in {ret, ret.f},
 * mx in {∅, {A}, {B}} and the three kinds (18 arrivals, 5,832 sequences); single-mark rows with p in {ret, ret.f,
 * ret.f.g, ret.g} (12 arrivals, 1,728 sequences). */
class AnyKindOrderTest {
    private val fixture = StoreFixtures()
    private val m = fixture.manager
    private val ops = fixture.ops
    private val f = fixture.field("f")
    private val g = fixture.field("g")
    private val t = fixture.mark("T")
    private val a = fixture.mark("A")
    private val b = fixture.mark("B")
    private val other = fixture.mark("Fresh")
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val RW = AnyKind.RW
    private val kinds = listOf(AnyKind.RO, AnyKind.WO, AnyKind.RW)

    /** A spec row `x.*∕∅ → ret.path.[kind-any]∖mx` D of one premise (Lean `leafRow`, `taintRow`). */
    private data class Row(val kind: AnyKind, val mx: Set<Int>, val path: List<Int>) {
        override fun toString() = "${path}.[${kind.name.lowercase()}-any]∖$mx"
    }

    // ============================================================================ the Lean spec store

    private fun List<Int>.startsWithPath(prefix: List<Int>) = size >= prefix.size && subList(0, prefix.size) == prefix

    /** Lean `samePos`: FLOW `[any]` rows of one path meet whatever their mark exclusions (`posKey`). */
    private fun samePos(stored: Row, row: Row) = stored.path == row.path

    /** Lean `rowCovers` (`subsumes` on `forget`): an `[any]` row covers the rows at and below its path whose mark
     * exclusion holds its own. */
    private fun rowCovers(stored: Row, row: Row) = row.path.startsWithPath(stored.path) && row.mx.containsAll(stored.mx)

    /** Lean `dropsCovered`: only an `rw` row drops a covered row (Q-B). */
    private fun drops(stored: Row, row: Row) = rowCovers(stored, row) && stored.kind == RW

    /** Lean `mergeEqual` (round 41, LF9): the kinds join and the mark exclusions intersect. */
    private fun merge(stored: Row, row: Row) = Row(stored.kind.join(row.kind), stored.mx intersect row.mx, stored.path)

    /** Lean `insertWith mergeEqual dropsCovered` (`insertNew`). */
    private fun insertNew(store: List<Row>, row: Row): List<Row> {
        if (store.any { samePos(it, row) }) {
            val merged = store.map { if (samePos(it, row)) merge(it, row) else it }
            val raised = store.filter { samePos(it, row) && it.kind != RW && merge(it, row).kind == RW }
                .map { it to merge(it, row) }
            return merged.filter { candidate ->
                raised.none { (before, after) -> candidate != after && rowCovers(before, candidate) && drops(after, candidate) }
            }
        }
        if (store.any { drops(it, row) }) return store
        return store.filter { !drops(row, it) } + row
    }

    private fun runSpec(arrivals: List<List<Row>>): List<Row> =
        arrivals.fold(emptyList()) { store, tree -> tree.fold(store, ::insertNew) }

    /** Lean `marksU`: A and B occur in mark exclusions; `other` stands for every other mark. */
    private val marksU get() = listOf(a.id, b.id, other.id)

    /** Lean `ks`: an `ro` or `wo` leaf has the kind of every arrival at its path that shares a mark with it, unless a
     * stored `rw` leaf at a strict prefix holds that arrival. */
    private fun ks(arrivals: List<Row>, store: List<Row>): Boolean = store.all { leaf ->
        leaf.kind == RW || marksU.all { mark ->
            mark in leaf.mx || arrivals.all { arrival ->
                arrival.path != leaf.path || mark in arrival.mx || arrival.kind == leaf.kind ||
                    store.any { s -> s.kind == RW && arrival.mx.containsAll(s.mx) &&
                        arrival.path.startsWithPath(s.path) && s.path != arrival.path }
            }
        }
    }

    private fun kindLe(kind1: AnyKind, kind2: AnyKind) = kind1 == kind2 || kind2 == RW

    /** Lean `claimCovers`. */
    private fun claimCovers(stored: Row, row: Row) = stored == row || drops(stored, row) ||
        (samePos(stored, row) && kindLe(row.kind, stored.kind) && row.mx.containsAll(stored.mx))

    /** Lean `rwMarkCover`. */
    private fun rwMarkCover(store: List<Row>, row: Row) = row.kind == RW && marksU.all { mark ->
        mark in row.mx || store.any { s -> s.kind == RW && row.path.startsWithPath(s.path) && mark !in s.mx }
    }

    private fun sameClaimsPM(store1: List<Row>, store2: List<Row>) =
        store1.all { row -> store2.any { claimCovers(it, row) } || rwMarkCover(store2, row) } &&
            store2.all { row -> store1.any { claimCovers(it, row) } || rwMarkCover(store1, row) }

    private fun sameClaims(store1: List<Row>, store2: List<Row>) =
        store1.all { row -> store2.any { claimCovers(it, row) } } && store2.all { row -> store1.any { claimCovers(it, row) } }

    private fun <T> orders(arrivals: List<T>): List<List<T>> {
        val (p, q, r) = arrivals
        return listOf(listOf(p, q, r), listOf(p, r, q), listOf(q, p, r), listOf(q, r, p), listOf(r, p, q), listOf(r, q, p))
    }

    // ============================================================================ the engine stores

    private fun flowRoot(paths: List<List<Int>>): FlowNode =
        paths.map { FlowAlgebra.prepend(m, m.path(it), FlowAlgebra.LEAF_NODE) }.reduce { p, q -> FlowAlgebra.mergeAdd(p, q) }

    private fun flowTree(tree: List<Row>): FlowTree {
        val head = tree.first()
        check(tree.all { it.kind == head.kind && it.mx == head.mx })
        return m.flowTree(ret, Layer.DEMAND, ExclusionSet.Empty, MarkSet(head.mx.toIntArray()),
            flowRoot(tree.map { it.path }), Tail.ANY, head.kind)
    }

    private fun taintTree(tree: List<Row>): TaintTree {
        val head = tree.first()
        check(tree.all { it.kind == head.kind && it.mx.isEmpty() })
        val root = tree.map {
            m.taintAlg.prepend(m, m.path(it.path), m.taintAlg.leafNode(m.taintLeaves(MarkSet.EMPTY, m.markSetOf(t))))
        }.reduce { p, q -> m.taintAlg.mergeAdd(p, q) }
        return m.taintTree(ret, Layer.DEMAND, root, anyTail = Tail.ANY, anyKind = head.kind)
    }

    /** The rows of engine trees. Every tree of these tests is an `[any]` tree. */
    private fun rows(trees: Iterable<Facts>): List<Row> = trees.flatMap { tree ->
        ops.leaves(tree).map { leaf ->
            check(leaf.fact.tail == Tail.ANY) { "Only [any] rows arrive: $tree" }
            val kind = when (tree) { is FlowTree -> tree.anyKind; is TaintTree -> tree.anyKind; is Reach -> RW }
            val mx = (leaf.fact.mark as? MarkSlot.Star)?.excluded?.ids?.toSet() ?: emptySet()
            Row(kind, mx, leaf.fact.path)
        }.toList()
    }.distinct()

    /** One engine run: the store after each step and the rows delivered at each step. */
    private class Trace(val stores: List<List<Row>>, val delivered: List<List<Row>>)

    private fun runFlow(arrivals: List<List<Row>>): Trace {
        val group = FlowGroup(m, m.newInterners().flow)
        val stores = ArrayList<List<Row>>()
        val delivered = ArrayList<List<Row>>()
        for (tree in arrivals) {
            delivered += rows(group.addAll(flowTree(tree)))
            stores += rows(group.all().toList())
        }
        return Trace(stores, delivered)
    }

    private fun runTaint(arrivals: List<List<Row>>): Trace {
        val group = TaintGroup(m, m.newInterners().taint)
        val stores = ArrayList<List<Row>>()
        val delivered = ArrayList<List<Row>>()
        for (tree in arrivals) {
            delivered += rows(group.addAll(taintTree(tree)))
            stores += rows(group.all().toList())
        }
        return Trace(stores, delivered)
    }

    private fun runDiagonal(arrivals: List<List<Row>>): Trace {
        val store = DiagonalRelations(m)
        val initial = m.initial(x, null, Tail.STAR, ExclusionSet.Empty, MarkSlot.Concrete(t))
        val stores = ArrayList<List<Row>>()
        val delivered = ArrayList<List<Row>>()
        for (tree in arrivals) {
            delivered += rows(store.addAll(initial, taintTree(tree)))
            stores += rows(store.all().map { it.second }.toList())
        }
        return Trace(stores, delivered)
    }

    private fun sameSet(rows1: List<Row>, rows2: List<Row>) = rows1.toSet() == rows2.toSet()

    // ============================================================================ the arrival sets

    /** Lean `AnyKindsImpl.singles` on one mark (exclusion) : the paths ret, ret.f, ret.f.g, ret.g. */
    private val singles: List<List<Row>> get() = kinds.flatMap { kind ->
        listOf(emptyList(), listOf(f), listOf(f, g), listOf(g)).map { path -> listOf(Row(kind, emptySet(), path)) }
    }

    /** Lean `AnyKindsImpl.doubles`: one tree with two leaves. */
    private val doubles: List<List<Row>> get() = kinds.flatMap { kind ->
        listOf(emptyList<Int>() to listOf(f), listOf(f) to listOf(f, g), listOf(f, g) to listOf(g), emptyList<Int>() to listOf(g))
            .map { (p1, p2) -> listOf(Row(kind, emptySet(), p1), Row(kind, emptySet(), p2)) }
    }

    /** Lean `AnyKindsImpl.flowSingles`: two paths, three mark exclusions, three kinds. */
    private val flowSingles: List<Row> get() = kinds.flatMap { kind ->
        listOf(emptySet(), setOf(a.id), setOf(b.id)).flatMap { mx ->
            listOf(emptyList<Int>(), listOf(f)).map { path -> Row(kind, mx, path) }
        }
    }

    /** Lean `AnyKindsImpl.flowPlain`: no `rw` arrival with a mark exclusion. */
    private val flowPlain: List<Row> get() = flowSingles.filter { !(it.kind == RW && it.mx.isNotEmpty()) }

    private inline fun every3(arrivals: List<Row>, check: (List<Row>) -> Unit) {
        for (p in arrivals) for (q in arrivals) for (r in arrivals) check(listOf(p, q, r))
    }

    // ============================================================================ P.1: one header modulo the kind

    @Test
    fun `P1 group_eq_spec FlowGroup holds the spec rows for every sequence of three single-leaf arrivals`() {
        val failures = ArrayList<String>()
        for (p in singles) for (q in singles) for (r in singles) {
            val arrivals = listOf(p, q, r)
            val engine = runFlow(arrivals).stores.last()
            val spec = runSpec(arrivals)
            if (!sameSet(engine, spec)) failures += "$arrivals: engine $engine, spec $spec"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences differ, first: ${failures.take(5)}")
    }

    @Test
    fun `P1 group_eq_spec_multi FlowGroup holds the spec rows for two arrivals of one or two leaves`() {
        val failures = ArrayList<String>()
        val all = singles + doubles
        for (p in all) for (q in all) {
            val arrivals = listOf(p, q)
            val engine = runFlow(arrivals).stores.last()
            val spec = runSpec(arrivals)
            if (!sameSet(engine, spec)) failures += "$arrivals: engine $engine, spec $spec"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences differ, first: ${failures.take(5)}")
    }

    @Test
    fun `P1 taint_group_eq_insertNew TaintGroup holds the insertNew rows for every sequence of three arrivals`() {
        val failures = ArrayList<String>()
        for (p in singles) for (q in singles) for (r in singles) {
            val arrivals = listOf(p, q, r)
            val engine = runTaint(arrivals).stores.last()
            val spec = runSpec(arrivals)
            if (!sameSet(engine, spec)) failures += "$arrivals: engine $engine, spec $spec"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences differ, first: ${failures.take(5)}")
    }

    @Test
    fun `P1 TaintGroup holds the spec rows for two arrivals of one or two leaves`() {
        val failures = ArrayList<String>()
        val all = singles + doubles
        for (p in all) for (q in all) {
            val arrivals = listOf(p, q)
            val engine = runTaint(arrivals).stores.last()
            val spec = runSpec(arrivals)
            if (!sameSet(engine, spec)) failures += "$arrivals: engine $engine, spec $spec"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences differ, first: ${failures.take(5)}")
    }

    @Test
    fun `P1 DiagonalRelations holds the insertNew rows for every sequence of three arrivals (E0T, restoreCurrent)`() {
        val failures = ArrayList<String>()
        for (p in singles) for (q in singles) for (r in singles) {
            val arrivals = listOf(p, q, r)
            val engine = runDiagonal(arrivals).stores.last()
            val spec = runSpec(arrivals)
            if (!sameSet(engine, spec)) failures += "$arrivals: engine $engine, spec $spec"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences differ, first: ${failures.take(5)}")
    }

    // ============================================================================ P.4: the delivery

    @Test
    fun `P4 delivery_eq_spec each step of FlowGroup TaintGroup and DiagonalRelations delivers the rows the spec store gains`() {
        val failures = ArrayList<String>()
        for (p in singles) for (q in singles) for (r in singles) {
            val arrivals = listOf(p, q, r)
            val before = runSpec(arrivals.take(2))
            val gained = runSpec(arrivals).filter { it !in before }
            for ((name, trace) in listOf("flow" to runFlow(arrivals), "taint" to runTaint(arrivals),
                    "diagonal" to runDiagonal(arrivals))) {
                if (!sameSet(trace.delivered.last(), gained))
                    failures += "$name $arrivals: delivered ${trace.delivered.last()}, spec gains $gained"
            }
        }
        assertTrue(failures.isEmpty(), "${failures.size} steps differ, first: ${failures.take(5)}")
    }

    @Test
    fun `P4 deliveries_le_two over four arrivals a position is delivered at most twice`() {
        val small = kinds.flatMap { kind -> listOf(emptyList(), listOf(f), listOf(f, g)).map { listOf(Row(kind, emptySet(), it)) } }
        val failures = ArrayList<String>()
        for (p in small) for (q in small) for (r in small) for (s in small) {
            val arrivals = listOf(p, q, r, s)
            val delivered = runFlow(arrivals).delivered.flatten()
            for (path in listOf(emptyList(), listOf(f), listOf(f, g))) {
                val count = delivered.count { it.path == path }
                if (count > 2) failures += "$arrivals: $path delivered $count times"
            }
        }
        assertTrue(failures.isEmpty(), "${failures.size} positions, first: ${failures.take(5)}")
    }

    @Test
    fun `P4 flow_delivered every final leaf of FlowGroup was delivered with its final header`() {
        val failures = ArrayList<String>()
        every3(flowSingles) { arrivals ->
            val trace = runFlow(arrivals.map { listOf(it) })
            val delivered = trace.delivered.flatten().toSet()
            val missing = trace.stores.last().filter { it !in delivered }
            if (missing.isNotEmpty()) failures += "$arrivals: not delivered $missing"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences, first: ${failures.take(5)}")
    }

    // ============================================================================ P.2, P.3: FLOW with mark exclusions

    @Test
    fun `P3 flow_ks KS holds after each step of each order, for FlowGroup and for the spec store`() {
        val engineFailures = ArrayList<String>()
        val specFailures = ArrayList<String>()
        every3(flowSingles) { arrivals ->
            val trace = runFlow(arrivals.map { listOf(it) })
            for (steps in 1..3) {
                val prefix = arrivals.take(steps)
                if (!ks(prefix, trace.stores[steps - 1])) engineFailures += "$prefix: engine ${trace.stores[steps - 1]}"
                val spec = runSpec(prefix.map { listOf(it) })
                if (!ks(prefix, spec)) specFailures += "$prefix: spec $spec"
            }
        }
        assertTrue(specFailures.isEmpty(), "the Kotlin model of the spec store fails KS: ${specFailures.take(5)}")
        assertTrue(engineFailures.isEmpty(), "${engineFailures.size} engine stores fail KS, first: ${engineFailures.take(5)}")
    }

    @Test
    fun `P2 flow_engine_spec_order the FlowGroup store has the claims of the spec store of some order`() {
        val failures = ArrayList<String>()
        every3(flowSingles) { arrivals ->
            val engine = runFlow(arrivals.map { listOf(it) }).stores.last()
            if (orders(arrivals).none { order -> sameClaimsPM(engine, runSpec(order.map { listOf(it) })) })
                failures += "$arrivals: engine $engine, spec ${runSpec(arrivals.map { listOf(it) })}"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences, first: ${failures.take(5)}")
    }

    @Test
    fun `P2 flow_eq_spec_plain without an rw row with a mark exclusion the claims are those of the same order`() {
        val failures = ArrayList<String>()
        every3(flowPlain) { arrivals ->
            val engine = runFlow(arrivals.map { listOf(it) }).stores.last()
            val spec = runSpec(arrivals.map { listOf(it) })
            if (!sameClaims(engine, spec)) failures += "$arrivals: engine $engine, spec $spec"
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences, first: ${failures.take(5)}")
    }

    @Test
    fun `P2 flow_order_free_plain without an rw row with a mark exclusion the FlowGroup store does not depend on the order`() {
        val failures = ArrayList<String>()
        every3(flowPlain) { arrivals ->
            val engine = runFlow(arrivals.map { listOf(it) }).stores.last()
            for (order in orders(arrivals)) {
                val reordered = runFlow(order.map { listOf(it) }).stores.last()
                if (!sameClaims(reordered, engine)) { failures += "$arrivals vs $order: $engine, $reordered"; break }
            }
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences, first: ${failures.take(5)}")
    }

    @Test
    fun `T-ORDER every order of three arrivals at ret and ret_f gives a claim set of some spec order`() {
        // The request form of T-ORDER: for each set of three arrivals, every engine order is a spec order (claims).
        val failures = ArrayList<String>()
        every3(flowSingles) { arrivals ->
            val specStores = orders(arrivals).map { runSpec(it.map { row -> listOf(row) }) }
            for (order in orders(arrivals)) {
                val engine = runFlow(order.map { listOf(it) }).stores.last()
                if (specStores.none { sameClaimsPM(engine, it) }) { failures += "$order: engine $engine"; break }
            }
        }
        assertTrue(failures.isEmpty(), "${failures.size} sequences, first: ${failures.take(5)}")
    }

    @Test
    fun `the Kotlin model reproduces the Lean vectors spec_order_vector after_cover_vector drop_first_vector`() {
        // These checks pin the Kotlin copy of insertNew to the values that Lean states.
        val ro = AnyKind.RO
        val wo = AnyKind.WO
        fun one(row: Row) = listOf(row)
        val fRow = listOf(f)
        assertEquals(setOf(Row(RW, emptySet(), fRow), Row(RW, setOf(a.id), emptyList())),
            runSpec(listOf(one(Row(ro, emptySet(), fRow)), one(Row(wo, setOf(a.id), fRow)), one(Row(RW, setOf(a.id), emptyList())))).toSet())
        assertEquals(setOf(Row(RW, setOf(a.id), emptyList()), Row(ro, emptySet(), fRow)),
            runSpec(listOf(one(Row(RW, setOf(a.id), emptyList())), one(Row(wo, setOf(a.id), fRow)), one(Row(ro, emptySet(), fRow)))).toSet())
        assertEquals(setOf(Row(ro, emptySet(), fRow), Row(RW, emptySet(), emptyList())),
            runSpec(listOf(one(Row(ro, emptySet(), fRow)), one(Row(ro, setOf(a.id), emptyList())), one(Row(wo, emptySet(), emptyList())))).toSet())
        assertEquals(setOf(Row(RW, emptySet(), fRow), Row(RW, setOf(a.id), emptyList())),
            runSpec(listOf(one(Row(ro, emptySet(), fRow)), one(Row(RW, setOf(a.id), emptyList())), one(Row(RW, setOf(a.id), fRow)))).toSet())
    }
}
