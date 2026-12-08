package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.DemandStore
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import kotlin.test.fail

/**
 * T-ORACLE of the `[any]` kinds implementation proposal (spec/any-kinds-implementation.md, Tests): a differential test
 * of the engine against the Lean operations.
 *
 * For small facts and rows, the engine results (with their kinds) must equal the Lean values of `emitNew` (C2),
 * `applyNew` (summary application), `restrictNew` (the exit restriction) and `c2New` (`buildNew` of the pairs, then
 * `emitNew`; the engine builds a [DemandStore] and asks it for the starts). The engine store after a sequence of
 * arrivals must have the claims (`sameClaimsPM`) of the spec store (`insertNew`) of some order of the same arrivals
 * (P.2). The Lean values are the constants of [AnyKindOracleData]; its header holds the Lean program.
 *
 * The test reads all cases and reports all differences at the end.
 */
class AnyKindOracleTest {
    private val fx = StoreFixtures()
    private val m = fx.manager
    private val ops = fx.ops
    private val accessors = mapOf("f" to fx.field("f"), "g" to fx.field("g"), "h" to fx.field("h"))
    private val accessorNames = accessors.entries.associate { (name, id) -> id to name }
    private val marks = listOf("T", "U", "A", "B").associateWith { fx.mark(it) }
    private val markNames = marks.entries.associate { (name, mark) -> mark.id to name }
    private val bases = mapOf("x" to AccessPathBase.Argument(0), "ret" to AccessPathBase.Return,
        "p" to AccessPathBase.Argument(1))
    private val baseNames = bases.entries.associate { (name, base) -> base to name }

    // ---- The notation of the Lean output: `base.path.tail(mark)/{exclusion} layer`. ----

    private data class Item(val pattern: Pattern, val layer: Layer?, val kind: AnyKind?)

    private fun parse(text: String): Item {
        val open = text.indexOf('(')
        val close = text.indexOf(')', open)
        val head = text.substring(0, open).split('.')
        val base = bases[head.first()] ?: error("base of $text")
        val path = head.subList(1, head.size - 1).map { accessors[it] ?: error("accessor $it of $text") }
        val (tail, kind) = when (val tailText = head.last()) {
            "$" -> Tail.EXACT to null
            "*" -> Tail.STAR to null
            "[any]" -> Tail.ANY to null
            "[any-taint]" -> Tail.ANY_TAINT to null
            "[ro-any]" -> Tail.ANY to AnyKind.RO
            "[wo-any]" -> Tail.ANY to AnyKind.WO
            "[rw-any]" -> Tail.ANY to AnyKind.RW
            else -> error("tail $tailText of $text")
        }
        val markText = text.substring(open + 1, close)
        val mark = when {
            markText == "*" -> MarkSlot.STAR
            markText.startsWith("*-") ->
                MarkSlot.Star(MarkSet(markText.drop(2).map { marks.getValue(it.toString()).id }.sorted().toIntArray()))
            else -> MarkSlot.Concrete(marks[markText] ?: error("mark $markText of $text"))
        }
        val rest = text.substring(close + 1)
        check(rest.startsWith("/{")) { "exclusion of $text" }
        val end = rest.indexOf('}')
        val excludedNames = rest.substring(2, end).split(',').filter { it.isNotEmpty() }
        val exclusion = if (excludedNames.isEmpty()) ExclusionSet.Empty
            else ExclusionSet.of(excludedNames.map { accessors.getValue(it) }.sorted().toIntArray())
        val layer = when (rest.substring(end + 1).trim()) { "" -> null; "N" -> Layer.NORMAL; "D" -> Layer.DEMAND
            else -> error("layer of $text") }
        return Item(Pattern(PathFact(base, path, tail, mark), exclusion), layer, kind)
    }

    private fun show(pattern: Pattern, layer: Layer?, kind: AnyKind?): String {
        val fact = pattern.fact
        val tail = when (fact.tail) {
            Tail.EXACT -> "$"; Tail.STAR -> "*"; Tail.ANY_TAINT -> "[any-taint]"
            Tail.ANY -> if (kind == null) "[any]" else "[${kind.name.lowercase()}-any]"
        }
        val mark = when (val slot = fact.mark) {
            is MarkSlot.Concrete -> markNames[slot.mark.id] ?: "M${slot.mark.id}"
            is MarkSlot.Star -> {
                val excluded = slot.excluded.ids.map { markNames[it] ?: "M$it" }.sorted()
                if (excluded.isEmpty()) "*" else "*-" + excluded.joinToString("")
            }
        }
        val exclusion = when (val e = pattern.exclusion) {
            is ExclusionSet.Concrete -> e.ids.map { accessorNames[it] ?: "F$it" }.sorted().joinToString(",")
            else -> ""
        }
        val path = fact.path.joinToString("") { "." + (accessorNames[it] ?: "F$it") }
        return "${baseNames[fact.base] ?: fact.base}$path.$tail($mark)/{$exclusion}" +
            (layer?.let { if (it == Layer.NORMAL) " N" else " D" } ?: "")
    }

    /** The canonical form of a Lean result list (the order of the facts and of the names in a set is not read). */
    private fun canonical(results: String): Set<String> =
        results.split(';').filter { it.isNotEmpty() }.map { parse(it).let { item -> show(item.pattern, item.layer, item.kind) } }.toSet()

    private fun leaves(facts: Facts): Set<String> =
        ops.leaves(facts).map { show(it, facts.layer, if (it.fact.tail == Tail.ANY) facts.leafKind(it) else null) }.toSet()

    private fun facts(item: Item): Facts =
        m.factsOf(item.pattern.fact, item.pattern.exclusion, item.layer!!, item.kind ?: AnyKind.RW)

    private fun policy(run: Int) = RestrictedInitialPolicy(run, 5,
        if (run % 2 == 0) Direction.BACKWARD else Direction.FORWARD, m.marks)

    /** A C2 entry of the engine: a FLOW STAR entry keeps its exclusion in the payload, not in the pattern (`EntryInfo`,
     * EE1, `normalizeDemandFieldExclusion`). */
    private fun entry(item: Item, kind: AnyKind): Pair<Pattern, EntryInfo> {
        val p = item.pattern
        return if (p.fact.tail == Tail.STAR && p.fact.mark is MarkSlot.Star)
            p.copy(exclusion = ExclusionSet.Empty) to EntryInfo.of(kind, p.exclusion)
        else p to EntryInfo.of(if (p.fact.tail == Tail.ANY) kind else AnyKind.RW, ExclusionSet.Empty)
    }

    private fun kind(text: String) = AnyKind.valueOf(text.uppercase())

    private fun compare(name: String, cases: List<Pair<String, String>>, engine: (List<String>) -> Set<String>) {
        val failures = ArrayList<String>()
        for ((input, expected) in cases) {
            val actual = try { engine(input.split('|')) } catch (e: Throwable) { setOf("ERROR ${e::class.simpleName}: ${e.message}") }
            val lean = canonical(expected)
            if (actual != lean) failures += "$input\n      Lean:   ${lean.sorted()}\n      engine: ${actual.sorted()}"
        }
        assertTrue(cases.isNotEmpty())
        if (failures.isNotEmpty())
            fail("$name: ${failures.size} of ${cases.size} cases differ from Lean:\n  " + failures.joinToString("\n  "))
    }

    // ---- emitNew (C2, spec §4) ----

    private fun emit(fields: List<String>): Set<String> {
        val (run, entryText, kindText, addedText) = fields
        val (pattern, info) = entry(parse(entryText), kind(kindText))
        val added = parse(addedText)
        return policy(run.toInt()).emitAdmissions(pattern, added.pattern, added.layer!!, info)
            .map { show(it.pattern, it.layer, null) }.toSet()
    }

    @Test fun `emitNew run 3 - the C2 starts equal Lean polF emitNew`() = compare("emitNew run 3", AnyKindOracleData.emitRun3(), ::emit)
    @Test fun `emitNew run 4 - the C2 starts equal Lean polB emitNew`() = compare("emitNew run 4", AnyKindOracleData.emitRun4(), ::emit)
    @Test fun `emitNew run 2 - the C2 starts equal Lean pol2 emitNew`() = compare("emitNew run 2", AnyKindOracleData.emitRun2(), ::emit)

    // ---- applyNew (summary application at a call, spec §2) ----

    private fun context(name: String): Pair<ApMode, Pattern> {
        val p = AccessPathBase.Argument(1)
        val star = Pattern(PathFact(p, emptyList(), Tail.STAR, MarkSlot.STAR), ExclusionSet.Empty)
        return when (name) {
            "F" -> ApMode(false, Direction.FORWARD, 5) to star
            "B" -> ApMode(false, Direction.BACKWARD, 5) to star
            "R1" -> ApMode(true, Direction.FORWARD, 5) to star
            "TS" -> ApMode(false, Direction.FORWARD, 5) to
                Pattern(PathFact(p, emptyList(), Tail.STAR, MarkSlot.Concrete(marks.getValue("T"))), ExclusionSet.Empty)
            else -> error("context $name")
        }
    }

    private fun apply(fields: List<String>): Set<String> {
        val (ctx, callerText, premiseText, conclusionText) = fields
        val (mode, start) = context(ctx)
        val premise = m.initial(parse(premiseText).pattern)
        val selected = ops.satisfying(facts(parse(callerText)), premise, mode) ?: return emptySet()
        val out = CollectingOut()
        ops.applySummary(selected, premise, facts(parse(conclusionText)), mode, out, original = m.initial(start))
        return out.results.flatMap(::leaves).toSet()
    }

    /** A must premise (`[any-taint]`) occurs only in a forward restricted run (ap.md W8 (c)): the start of run 1 and the
     * starts of a backward run are never must starts (EX5). Lean `applyNew` has no such domain, so the grid also has
     * the must row in the contexts B and R1. For these cases the engine must refuse the premise (W8 (c)). */
    private fun outsideW8(fields: List<String>) = fields[0] in setOf("B", "R1") && fields[2].contains(".[any-taint](")

    @Test fun `applyNew - the call results and kinds equal Lean applyNew`() =
        compare("applyNew", AnyKindOracleData.apply().filterNot { outsideW8(it.first.split('|')) }, ::apply)

    @Test fun `applyNew - the engine refuses a must premise outside a forward restricted run (W8 c)`() {
        val cases = AnyKindOracleData.apply().filter { outsideW8(it.first.split('|')) }
        assertTrue(cases.size == 28, "the B and R1 cases of the must row: ${cases.size}")
        for ((input, _) in cases) {
            val error = assertFailsWith<IllegalStateException>(input) { apply(input.split('|')) }
            assertTrue(error.message.orEmpty().startsWith("W8 (c)"), "$input: ${error.message}")
        }
    }

    // ---- restrictNew (the exit restriction, spec §5) ----

    private fun restrict(fields: List<String>): Set<String> {
        val (scText, exitText) = fields
        val sc = parse(scText)
        val exit = parse(exitText).pattern
        val source = Conclusion(sc.pattern.fact, sc.pattern.exclusion, sc.layer == Layer.DEMAND)
        val result = restrictConclusionOnly(source, exit, m.marks)
            ?.let { restrictedKind(it, source, sc.kind ?: AnyKind.RW, exit) } ?: return emptySet()
        return setOf(show(Pattern(result.fact, result.exclusion), if (result.demand) Layer.DEMAND else Layer.NORMAL,
            if (result.fact.tail == Tail.ANY) result.kind else null))
    }

    @Test fun `restrictNew - the restricted result and kind equal Lean restrictNew`() =
        compare("restrictNew", AnyKindOracleData.restrict(), ::restrict)

    // ---- buildNew and c2New (the pair payload and the C2 entry index, spec §7.3, PD1, PD5) ----

    private fun c2(fields: List<String>): Set<String> {
        val (run, pairsText, addedText) = fields
        val store = DemandStore.Builder(m).apply {
            for (pairText in pairsText.split('+')) {
                val (entryText, exitText, kindText) = pairText.split('>')
                val (pattern, info) = entry(parse(entryText), kind(kindText))
                add(fx.method, DemandPattern(pattern, parse(exitText).pattern), info)
            }
        }.build()
        val added = parse(addedText)
        return store.initials(fx.method, facts(added), policy(run.toInt()))
            .map { show(it.initial.toPattern(), it.layer, null) }.toSet()
    }

    @Test fun `c2New run 3 - the starts of the built store equal Lean polF c2New`() = compare("c2New run 3", AnyKindOracleData.c2Run3(), ::c2)
    @Test fun `c2New run 4 - the starts of the built store equal Lean polB c2New`() = compare("c2New run 4", AnyKindOracleData.c2Run4(), ::c2)

    // ---- The store (insertNew, sameClaimsPM; spec §6, P.2) ----

    /** A spec row `x.*∕∅ → ret.path.[kind-any]∖mx` D (Lean `leafRow`). */
    private data class Row(val kind: AnyKind, val mx: Set<Int>, val path: List<Int>)

    private fun row(text: String): Row {
        val (kindText, mxText, pathText) = text.split(':')
        return Row(kind(kindText), mxText.map { marks.getValue(it.toString()).id }.toSet(),
            if (pathText == ".") emptyList() else pathText.split('.').map { accessors.getValue(it) })
    }

    private fun List<Int>.startsWithPath(prefix: List<Int>) = size >= prefix.size && subList(0, prefix.size) == prefix
    // Kotlin copies of the Lean definitions `samePos`, `rowCovers`, `dropsCovered`, `claimCovers`, `rwMarkCover` and
    // `sameClaimsPM` (AnyKindsOps, AnyKindsImpl) for these rows (as AnyKindOrderTest).
    private fun samePos(stored: Row, row: Row) = stored.path == row.path
    private fun rowCovers(stored: Row, row: Row) = row.path.startsWithPath(stored.path) && row.mx.containsAll(stored.mx)
    private fun drops(stored: Row, row: Row) = rowCovers(stored, row) && stored.kind == AnyKind.RW
    private fun claimCovers(stored: Row, row: Row) = stored == row || drops(stored, row) ||
        (samePos(stored, row) && (row.kind == stored.kind || stored.kind == AnyKind.RW) && row.mx.containsAll(stored.mx))
    /** Lean `marksU`: A and B occur in mark exclusions; a third mark stands for every other mark. */
    private val marksU = listOf(marks.getValue("A").id, marks.getValue("B").id, fx.mark("Fresh").id)
    private fun rwMarkCover(store: List<Row>, row: Row) = row.kind == AnyKind.RW && marksU.all { mark ->
        mark in row.mx || store.any { s -> s.kind == AnyKind.RW && row.path.startsWithPath(s.path) && mark !in s.mx }
    }
    private fun sameClaimsPM(store1: List<Row>, store2: List<Row>) =
        store1.all { row -> store2.any { claimCovers(it, row) } || rwMarkCover(store2, row) } &&
            store2.all { row -> store1.any { claimCovers(it, row) } || rwMarkCover(store1, row) }

    private fun flowTree(text: String): FlowTree {
        val (kindText, mxText, pathsText) = text.split(':')
        val root = pathsText.split(',').map { path ->
            val ids = if (path == ".") emptyList() else path.split('.').map { accessors.getValue(it) }
            FlowAlgebra.prepend(m, m.path(ids), FlowAlgebra.LEAF_NODE)
        }.reduce { p, q -> FlowAlgebra.mergeAdd(p, q) }
        val mx = MarkSet(mxText.map { marks.getValue(it.toString()).id }.sorted().toIntArray())
        return m.flowTree(AccessPathBase.Return, Layer.DEMAND, ExclusionSet.Empty, mx, root, Tail.ANY, kind(kindText))
    }

    private fun engineRows(trees: Sequence<FlowTree>): List<Row> = trees.flatMap { tree ->
        ops.leaves(tree).map { leaf ->
            Row(tree.anyKind, (leaf.fact.mark as? MarkSlot.Star)?.excluded?.ids?.toSet() ?: emptySet(), leaf.fact.path)
        }
    }.toList().distinct()

    @Test fun `store - the FlowGroup claims equal the insertNew claims of some order of the arrivals`() {
        val failures = ArrayList<String>()
        val cases = AnyKindOracleData.store()
        for ((arrivals, expected) in cases) {
            val group = FlowGroup(m, m.newInterners().flow)
            for (tree in arrivals.split(';')) group.addAll(flowTree(tree))
            val engine = engineRows(group.all())
            val stores = expected.split('|').map { store -> store.split(',').filter { it.isNotEmpty() }.map(::row) }
            check(stores.size == 6)
            if (stores.none { sameClaimsPM(engine, it) }) failures += "$arrivals\n      Lean orders: $stores\n      engine: $engine"
        }
        assertTrue(cases.size > 100)
        if (failures.isNotEmpty()) fail("store: ${failures.size} of ${cases.size} sequences differ:\n  " + failures.joinToString("\n  "))
    }
}
