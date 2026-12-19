package org.opentaint.dataflow.bidi.ap

import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * T5 (spec/focused-canonicalization-implementation.md §Tests, Part III): the walk [subtractOn] against CURRENT
 * [subtract] on random FLOW and TAINT tries with shared sub-tries.
 *
 * (a) The focus is the target itself and no node widens: the result equals [subtract], and at each path the result
 *     node is the input object exactly where [subtract] keeps the input object.
 * (b) A random focus (a trie, so it is closed upward) that holds each path that [subtract] changes: each skipped
 *     subtree is one that [subtract] keeps. The result equals [subtract], with the same kept objects. Also with the
 *     widening functions of the two callers.
 * (c) A widening at the root: the result equals [subtract], with the same kept objects.
 *
 * The `at`, `below` and `admits` functions are the forms of the callers: the cover and the compaction of
 * `FlowGroup` and of `TaintGroup`, with random flags and a random field exclusion.
 */
class SubtractOnTest {
    private val fixture = StoreFixtures()
    private val m = fixture.manager
    private val fields = listOf("f", "g", "h", "k").map { fixture.field(it) }.sorted()
    private val marks = listOf("A", "B", "C").map { fixture.mark(it) }

    /** One case of the walk: the target, the stored trie, `above` and the three functions. */
    private class Case<P : TrieLeaf>(
        val n: TrieNode<P>, val s: TrieNode<P>?, val above: P,
        val at: (P) -> P, val below: (P) -> P, val admits: (Int) -> Boolean, val label: String,
    )

    /** A random trie generator with a pool of nodes. A new node can take a node of the pool as a child, so the
     * tries share sub-tries, also between the target, the stored trie and the focus. */
    private class Gen<P : TrieLeaf>(
        val r: Random, val alg: LeafAlgebra<P>, val fields: List<Int>, val leaf: () -> P, val fullLeaf: () -> P,
    ) {
        val pool = ArrayList<TrieNode<P>>()

        fun trie(depth: Int): TrieNode<P> {
            if (pool.isNotEmpty() && r.nextInt(4) == 0) return pool[r.nextInt(pool.size)]
            val accessors = if (depth == 0) emptyList() else fields.filter { r.nextInt(3) == 0 }
            val children = accessors.map { trie(depth - 1) }
            var value = leaf()
            if (accessors.isEmpty() && value.isEmpty) value = fullLeaf()
            val node = alg.node(value, accessors.toIntArray(), children.toTypedArray())
            pool += node
            return node
        }
    }

    // ---------------- leaves and caller functions ----------------

    private fun markSet(r: Random): MarkSet = m.intern(MarkSet(marks.filter { r.nextInt(2) == 0 }.map { it.id }.toIntArray()))

    private fun flowGen(r: Random) = Gen(r, FlowAlgebra, fields,
        leaf = { if (r.nextInt(3) == 0) FlowLeaf.NONE else FlowLeaf.LEAF }, fullLeaf = { FlowLeaf.LEAF })

    private fun taintLeaf(r: Random): TaintLeaves = m.taintLeaves(markSet(r), if (r.nextInt(3) == 0) markSet(r) else MarkSet.EMPTY)

    private fun taintGen(r: Random) = Gen(r, m.taintAlg, fields, leaf = { taintLeaf(r) }, fullLeaf = {
        m.taintLeaves(m.markSetOf(marks[r.nextInt(marks.size)]), if (r.nextBoolean()) markSet(r) else MarkSet.EMPTY)
    })

    private fun exclusion(r: Random): ExclusionSet = ExclusionSet.of(fields.filter { r.nextInt(3) == 0 }.toIntArray())

    /** The FLOW forms: the cover of `FlowGroup.subtractSubsumed` (random `atOk`, `belowOk`), or the compaction
     * form (`at` NONE, `below` the leaf) with the target as the stored trie, or no stored trie. */
    private fun flowCase(r: Random, gen: Gen<FlowLeaf>): Case<FlowLeaf> {
        val n = gen.trie(r.nextInt(1, 5))
        val e = exclusion(r)
        return when (r.nextInt(4)) {
            0 -> Case(n, n, FlowLeaf.NONE, { FlowLeaf.NONE }, { it }, e::admits, "flow compaction")
            1 -> Case(n, null, FlowLeaf.LEAF, { it }, { it }, e::admits, "flow no stored, above LEAF")
            else -> {
                val atOk = r.nextInt(4) != 0
                val belowOk = r.nextBoolean()
                Case(n, gen.trie(r.nextInt(0, 5)), if (r.nextInt(8) == 0) FlowLeaf.LEAF else FlowLeaf.NONE,
                    { if (atOk) it else FlowLeaf.NONE }, { if (belowOk) it else FlowLeaf.NONE }, e::admits,
                    "flow cover atOk=$atOk belowOk=$belowOk")
            }
        }
    }

    /** The TAINT forms: the cover of `TaintGroup.subtractSubsumed` (random flags), or the compaction of an RW
     * `[any]` or `[any-taint]` tree (the target as the stored trie). */
    private fun taintCase(r: Random, gen: Gen<TaintLeaves>): Case<TaintLeaves> {
        val alg = m.taintAlg
        val n = gen.trie(r.nextInt(1, 5))
        val e = exclusion(r)
        return if (r.nextInt(3) == 0) {
            val may = r.nextBoolean()
            Case(n, n, TaintLeaves.EMPTY,
                { leaf -> if (may) m.taintLeaves(leaf.any, MarkSet.EMPTY) else TaintLeaves.EMPTY },
                { leaf -> m.taintLeaves(if (may) leaf.any else MarkSet.EMPTY, leaf.any) }, e::admits,
                "taint compaction may=$may")
        } else {
            val may = r.nextBoolean()
            val kinded = !may && r.nextInt(3) == 0
            val star = !may && !kinded && r.nextInt(3) == 0
            val coversAny = may || r.nextBoolean()
            val atAny = coversAny && (may || r.nextBoolean())
            Case(n, gen.trie(r.nextInt(0, 5)), if (r.nextInt(8) == 0) taintLeaf(r) else TaintLeaves.EMPTY,
                { alg.leaves(if (may) it.exact + it.any else it.exact, if (atAny) it.any else MarkSet.EMPTY) },
                { alg.leaves(if (may) it.any else MarkSet.EMPTY, if (coversAny && !star && !kinded) it.any else MarkSet.EMPTY) },
                e::admits, "taint cover may=$may kinded=$kinded star=$star coversAny=$coversAny atAny=$atAny")
        }
    }

    // ---------------- the checks ----------------

    private fun <P : TrieLeaf> LeafAlgebra<P>.reference(c: Case<P>): TrieNode<P>? =
        subtract(c.n, c.s, c.above, c.at, c.below, c.admits, m.cancellation)

    private fun <P : TrieLeaf> LeafAlgebra<P>.focused(
        c: Case<P>, on: TrieNode<P>, wide: TrieNode<P>?, widens: (TrieNode<P>, TrieNode<P>?) -> Boolean,
    ): TrieNode<P>? = subtractOn(c.n, c.s, c.above, on, wide, widens, c.at, c.below, c.admits, m.cancellation)

    /** Equal values, and at each path of the input: the actual node is the input object exactly where the
     * expected node is the input object. */
    private fun <P : TrieLeaf> assertSameKeeps(input: TrieNode<P>, expected: TrieNode<P>?, actual: TrieNode<P>?, label: String) {
        assertEquals(expected, actual, "value, $label")
        if (expected == null || actual == null) return
        fun visit(n: TrieNode<P>, e: TrieNode<P>, a: TrieNode<P>, path: List<Int>) {
            assertEquals(e === n, a === n, "the input object at $path, $label")
            if (e === n) return
            n.accessorData?.forEachIndexed { i, accessor ->
                val ec = e.child(accessor) ?: return@forEachIndexed
                visit(n.childData!![i], ec, checkNotNull(a.child(accessor)), path + accessor)
            }
        }
        visit(input, expected, actual, emptyList())
    }

    /** The paths of [n] where [result] is not the input object (a changed or removed node). The set is closed
     * upward: a changed child makes a new parent. */
    private fun <P : TrieLeaf> changedPaths(n: TrieNode<P>, result: TrieNode<P>?): List<List<Int>> {
        val out = ArrayList<List<Int>>()
        fun visit(node: TrieNode<P>, kept: TrieNode<P>?, path: List<Int>) {
            if (kept === node) return
            out += path
            node.accessorData?.forEachIndexed { i, accessor -> visit(node.childData!![i], kept?.child(accessor), path + accessor) }
        }
        visit(n, result, emptyList())
        return out
    }

    /** All paths of [n] (with sharing, one entry per path). */
    private fun <P : TrieLeaf> paths(n: TrieNode<P>): List<List<Int>> {
        val out = ArrayList<List<Int>>()
        fun visit(node: TrieNode<P>, path: List<Int>) {
            out += path
            node.accessorData?.forEachIndexed { i, accessor -> visit(node.childData!![i], path + accessor) }
        }
        visit(n, emptyList())
        return out
    }

    /** A trie with a node at each path of [paths] (and so at each prefix); [leaf] gives the leaf of a path end. */
    private fun <P : TrieLeaf> LeafAlgebra<P>.trieOf(paths: Collection<List<Int>>, leaf: (List<Int>) -> P): TrieNode<P> =
        paths.map { prepend(m, m.path(it), leafNode(leaf(it))) }.reduce { a, b -> mergeAdd(a, b, m.cancellation) }

    private fun randomPath(r: Random): List<Int> = List(r.nextInt(0, 5)) { fields[r.nextInt(fields.size)] }

    /** (b): the changed paths, some other paths of the target and some paths that the target does not have. */
    private fun <P : TrieLeaf> focusPaths(r: Random, c: Case<P>, expected: TrieNode<P>?): List<List<Int>> {
        val target = paths(c.n)
        val chosen = LinkedHashSet<List<Int>>(changedPaths(c.n, expected))
        chosen += emptyList<Int>()
        for (p in target) if (r.nextInt(4) == 0) chosen += p
        repeat(r.nextInt(0, 3)) { chosen += randomPath(r) }
        return chosen.toList()
    }

    private fun <P : TrieLeaf> runCases(
        seeds: IntRange, makeGen: (Random) -> Gen<P>, makeCase: (Random, Gen<P>) -> Case<P>,
        focusLeaf: (Random) -> P, widenLeaf: (Random) -> P, alg: LeafAlgebra<P>,
        callerWidens: (TrieNode<P>, TrieNode<P>?) -> Boolean, callerUsesWide: Boolean, name: String,
    ): IntArray {
        val never: (TrieNode<P>, TrieNode<P>?) -> Boolean = { _, _ -> false }
        val always: (TrieNode<P>, TrieNode<P>?) -> Boolean = { _, _ -> true }
        var changed = 0
        var skipped = 0
        var shared = 0
        for (seed in seeds) {
            val r = Random(seed)
            val gen = makeGen(r)
            val c = makeCase(r, gen)
            val label = "$name seed $seed ${c.label}"
            val expected = alg.reference(c)
            if (expected !== c.n) changed++
            if (paths(c.n).size > paths(c.n).toSet().size || c.s === c.n ||
                c.s != null && paths(c.n).any { p -> c.n.walk(p.toIntArray()) === c.s.walk(p.toIntArray()) }) shared++

            // (a) the focus is the target; no node widens.
            assertSameKeeps(c.n, expected, alg.focused(c, c.n, null, never), "(a) $label")

            // (b) a random focus that holds each changed path, with no widening and with the widening of the caller.
            val focus = focusPaths(r, c, expected)
            if (paths(c.n).any { it !in focus }) skipped++
            val on = alg.trieOf(focus) { focusLeaf(r) }
            assertSameKeeps(c.n, expected, alg.focused(c, on, null, never), "(b) $label focus=$focus")
            val wide = if (callerUsesWide) focus.filter { r.nextInt(3) == 0 }.takeIf { it.isNotEmpty() }
                ?.let { alg.trieOf(it) { widenLeaf(r) } } else null
            assertSameKeeps(c.n, expected, alg.focused(c, on, wide, callerWidens), "(b, caller widening) $label focus=$focus")

            // (c) a widening at the root: FULL below the root, for any focus.
            val small = alg.trieOf(listOf(randomPath(r))) { focusLeaf(r) }
            assertSameKeeps(c.n, expected, alg.focused(c, small, null, always), "(c) $label")
        }
        return intArrayOf(changed, skipped, shared)
    }

    @Test fun `FLOW subtractOn equals subtract on random tries`() {
        val (changed, skipped, shared) = runCases(0 until 4000, ::flowGen, ::flowCase,
            focusLeaf = { FlowLeaf.LEAF }, widenLeaf = { r -> if (r.nextInt(3) == 0) FlowLeaf.LEAF else FlowLeaf.NONE },
            alg = FlowAlgebra, callerWidens = { _, wide -> wide?.leaf?.isEmpty == false }, callerUsesWide = true,
            name = "FLOW").toList()
        assertTrue(changed > 500 && skipped > 500 && shared > 500,
            "coverage: $changed changed, $skipped with a skipped subtree, $shared with shared sub-tries")
    }

    @Test fun `TAINT subtractOn equals subtract on random tries`() {
        val (changed, skipped, shared) = runCases(0 until 4000, ::taintGen, ::taintCase,
            focusLeaf = { r -> taintLeaf(r).takeIf { !it.isEmpty } ?: m.taintLeaves(markSet(r), m.markSetOf(marks[0])) },
            widenLeaf = { TaintLeaves.EMPTY }, alg = m.taintAlg, callerWidens = { on, _ -> on.leaf.hasAny },
            callerUsesWide = false, name = "TAINT").toList()
        assertTrue(changed > 500 && skipped > 500 && shared > 500,
            "coverage: $changed changed, $skipped with a skipped subtree, $shared with shared sub-tries")
    }

    /** (c) with the widening of each caller at the root: a TAINT focus root with an any mark, a FLOW `wide` root
     * leaf. */
    @Test fun `a caller widening at the root equals subtract`() {
        var cases = 0
        for (seed in 0 until 1000) {
            val r = Random(seed + 500_000)
            val fg = flowGen(r)
            val fc = flowCase(r, fg)
            val fe = FlowAlgebra.reference(fc)
            val fOn = FlowAlgebra.trieOf(listOf(emptyList<Int>(), randomPath(r))) { FlowLeaf.LEAF }
            val fWide = FlowAlgebra.leafNode(FlowLeaf.LEAF)
            assertSameKeeps(fc.n, fe, FlowAlgebra.focused(fc, fOn, fWide) { _, wide -> wide?.leaf?.isEmpty == false },
                "FLOW seed $seed ${fc.label}")
            val tg = taintGen(r)
            val tc = taintCase(r, tg)
            val te = m.taintAlg.reference(tc)
            val tOn = m.taintAlg.trieOf(listOf(emptyList<Int>(), randomPath(r))) { path ->
                if (path.isEmpty()) m.taintLeaves(MarkSet.EMPTY, m.markSetOf(marks[1])) else taintLeaf(r)
            }
            check(tOn.leaf.hasAny)
            assertSameKeeps(tc.n, te, m.taintAlg.focused(tc, tOn, null) { on, _ -> on.leaf.hasAny },
                "TAINT seed $seed ${tc.label}")
            cases += 2
        }
        assertEquals(2000, cases)
    }

    /** A small fixed case with a shared sub-trie: `x.f` and `x.g` hold one object. The stored leaf at `f` covers
     * `f` and `f.h` (the changed paths). The focus `{f.h}` holds them and skips `g`, so the `g` child stays the same
     * object. The focus `{f}` is too small: it skips `f.h`, which [subtract] removes, so the result differs. */
    @Test fun `a shared sub-trie off the focus stays the same object`() {
        val (f, g, h) = fields
        val shared = FlowAlgebra.node(FlowLeaf.LEAF, intArrayOf(h), arrayOf(FlowAlgebra.LEAF_NODE))
        val n = FlowAlgebra.node(FlowLeaf.NONE, intArrayOf(f, g), arrayOf(shared, shared))
        val s = FlowAlgebra.node(FlowLeaf.NONE, intArrayOf(f), arrayOf(FlowAlgebra.LEAF_NODE))
        val c = Case(n, s, FlowLeaf.NONE, { it }, { it }, { true }, "fixed")
        val expected = FlowAlgebra.reference(c)
        val on = FlowAlgebra.trieOf(listOf(listOf(f, h))) { FlowLeaf.LEAF }
        val actual = FlowAlgebra.focused(c, on, null) { _, _ -> false }
        assertSameKeeps(n, expected, actual, "fixed")
        assertTrue(actual!!.child(g) === shared, "the child off the focus is the input object")
        assertEquals(null, actual.child(f), "the stored leaf at f covers the f subtree")
        val small = FlowAlgebra.trieOf(listOf(listOf(f))) { FlowLeaf.LEAF }
        assertTrue(FlowAlgebra.focused(c, small, null) { _, _ -> false } != expected,
            "a focus that skips a changed path gives another result (Lean bFocG_differs)")
    }
}
