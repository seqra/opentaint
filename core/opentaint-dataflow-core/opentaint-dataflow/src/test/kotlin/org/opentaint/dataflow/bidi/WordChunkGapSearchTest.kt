package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.fixtures.TerminationBaselinePolicy
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.*
import kotlin.time.Duration.Companion.seconds

/** Gap search (proto/dtest-word-20261210): variants of the WordChunk writer/reader recursion with a TRUE route.
 * The program builder is the one of [WordChunkWriteReadTerminationTest] (every path symbol is one ordinary
 * instruction). No hand-off adapter, the run-101 baseline policy, a wall limit. Each test asserts that the true route
 * is confirmed (1 normal report); the head value is in the README of the gap search
 * (`sapp-20261208/dtests/wordchunk/README.md`). The line `GAP_SEARCH` gives the end and the confirmed count. */
class WordChunkGapSearchTest {
    private sealed interface Op {
        data class Move(val from: AccessPathBase, val read: List<Int>, val to: AccessPathBase, val write: List<Int>) : Op
        data class Call(val from: AccessPathBase, val to: AccessPathBase) : Op
    }

    private fun run(name: String, wbase: List<Int>, rbase: List<Int>, repeat: List<List<Int>>,
                    mutual: Boolean = false, writerBefore: List<Int> = emptyList(),
                    readerAround: List<Pair<List<Int>, List<Int>>> = repeat.map { it to emptyList() },
                    wallSeconds: Int = 30, expectedConfirmed: Int = 1,
                    mutualWriter: Boolean = mutual, mutualReader: Boolean = mutual,
                    repeat2: List<List<Int>> = repeat) {
        DriverFixtures().use { f ->
            val p = f.program
            val symbols = (1..3).associateWith { p.field("field$it") }
            fun map(word: List<Int>) = word.map(symbols::getValue)
            val wb = map(wbase); val rb = map(rbase)
            val main = p.method("word main", listOf(listOf(1), listOf(2), listOf(3), emptyList()), 3).key()
            val arg = AccessPathBase.Argument(0); val ret = AccessPathBase.Return
            val x = AccessPathBase.LocalVar(0); val y = AccessPathBase.LocalVar(1); val z = AccessPathBase.LocalVar(2)
            fun body(writer: Boolean, base: List<Int>, repeats: List<List<Int>>): List<List<Op>> {
                fun branch(word: List<Int>, recursive: Boolean, eachSide: List<Int> = emptyList()): List<Op> {
                    val out = arrayListOf<Op>(); var value: AccessPathBase = arg; var local = 10
                    if (writer && recursive) {
                        for (symbol in map(writerBefore).asReversed()) {
                            val target = AccessPathBase.LocalVar(local++)
                            out += Op.Move(value, emptyList(), target, listOf(symbol))
                            value = target
                        }
                        val next = AccessPathBase.LocalVar(local++); out += Op.Call(value, next); value = next
                    }
                    for (symbol in if (writer) word.reversed() else word) {
                        val next = AccessPathBase.LocalVar(local++)
                        out += if (writer) Op.Move(value, emptyList(), next, listOf(symbol)) else Op.Move(value, listOf(symbol), next, emptyList())
                        value = next
                    }
                    if (!writer && recursive && eachSide.isEmpty()) {
                        out += Op.Call(value, ret)
                        return out
                    }
                    if (!writer && recursive) {
                        val result = AccessPathBase.LocalVar(local++)
                        out += Op.Call(value, result)
                        value = result
                        for (symbol in eachSide) {
                            val target = AccessPathBase.LocalVar(local++)
                            out += Op.Move(value, listOf(symbol), target, emptyList())
                            value = target
                        }
                    }
                    out += Op.Move(value, emptyList(), ret, emptyList())
                    return out
                }
                return listOf(branch(base, false)) + if (writer) repeats.map { branch(it, true) }
                    else readerAround.map { (before, after) -> branch(map(before), true, map(after)) }
            }
            data class Built(val key: MethodKey, val install: (MethodKey) -> Unit)
            fun call(from: AccessPathBase, to: AccessPathBase, callee: MethodKey) = CallPlan(setOf(from), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(ZERO_KEEP, starEdge(from, emptyList(), arg, emptyList()))),
                CallStage.Actions(BOUND, ADDED, emptyList()), CallStage.Callees(ADDED, RETURNED, listOf(callee)),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(ZERO_KEEP, starEdge(ret, emptyList(), to, emptyList())))
            ), emptyList(), BEFORE, AFTER)
            fun build(name: String, writer: Boolean, base: List<Int>, repeats: List<List<Int>> = repeat.map(::map)): Built {
                val branches = body(writer, base, repeats)
                val exit = branches.sumOf { it.size } + 1
                val graph = MutableList(exit + 1) { emptyList<Int>() }
                val placements = arrayListOf<Pair<Int, Op>>()
                val starts = arrayListOf<Int>(); var next = 1
                for (branch in branches) {
                    starts += next
                    branch.forEachIndexed { index, op ->
                        placements += next to op
                        graph[next] = listOf(if (index == branch.lastIndex) exit else next + 1)
                        next++
                    }
                }
                graph[0] = starts
                val key = p.method(name, graph, exit).key()
                return Built(key) { callee -> for ((at, op) in placements) when (op) {
                    is Op.Call -> p.call(key, at, call(op.from, op.to, callee))
                    is Op.Move -> p.statement(key, at, StatementSummary(setOf(AccessPathBase.Zero, op.from, op.to),
                        listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(keepEdge(op.from)),
                            MicroEdge.of(starEdge(op.from, op.read, op.to, op.write))), emptyList(), emptyMap()))
                } }
            }
            val writer = build("word writer", true, wb); val reader = build("word reader", false, rb)
            val writer2 = if (mutualWriter) build("other word writer", true, wb, repeat2.map(::map)) else null
            val reader2 = if (mutualReader) build("other word reader", false, rb) else null
            writer.install(writer2?.key ?: writer.key); writer2?.install?.invoke(writer.key)
            reader.install(reader2?.key ?: reader.key); reader2?.install?.invoke(reader.key)
            val mark = MarkSlot.Concrete(p.mark("T"))
            p.entry(main, RuleStatement(f.summary(ZERO_KEEP, PathEdge(ZERO_FACT, PathFact(x, emptyList(), Tail.EXACT, mark), ExclusionSet.Empty)), StatementSummary.EMPTY, emptyList()))
            p.call(main, 1, call(x, y, writer.key)); p.call(main, 2, call(y, z, reader.key))
            p.exit(main, 3, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(
                SinkRule(f.rule("word observer"), 0, listOf(p.pattern(z, tail = Tail.EXACT, mark = mark)), emptyList()))), false, emptySet()))
            val driver = f.driver(TerminationBaselinePolicy, wallSeconds.seconds, run1MarkMode = MarkMode.FULL)
            val report = driver.analyze(listOf(main))
            val confirmed = report.entries.count { !it.provisional }
            println("GAP_SEARCH name=$name end=${report.end} confirmed=$confirmed")
            assertEquals(expectedConfirmed, confirmed, "the true route of $name must be confirmed")
        }
    }

    // Shared word (22)^k 1 with k = 1, 2: the writer wraps by (2 2) per level, the reader reads (2 2) per level.
    @Test fun `g1 short shared word k1`() = run("g1", listOf(1), listOf(2, 2, 1), listOf(listOf(2, 2)))
    @Test fun `g2 shared word k2`() = run("g2", listOf(1), listOf(2, 2, 2, 2, 1), listOf(listOf(2, 2)))
    // One field per level: the route depth is 4 (2 2 2 1).
    @Test fun `g3 one field per level depth4`() = run("g3", listOf(1), listOf(2, 2, 2, 1), listOf(listOf(2)))
    // The mutual form of the long shared word (two writers and two readers that call each other).
    @Test fun `g4 mutual long shared word`() = run("g4", listOf(1), listOf(2, 2, 2, 2, 2, 2, 1), listOf(listOf(2, 2)), mutual = true)
    @Test fun `g5 mutual short shared word`() = run("g5", listOf(1), listOf(2, 2, 1), listOf(listOf(2, 2)), mutual = true)
    // A writer with an identity recursion branch and a wrapping branch (the EA1 start reads ret.* as N at the head).
    @Test fun `g6 identity and wrap recursion`() = run("g6", listOf(1), listOf(2, 1), listOf(emptyList(), listOf(2)))
    // The two-sided writer (writerBefore) with a reader of its depth-3 word: ret.2.1.1 = arg.
    @Test fun `g7 two sided writer positive`() = run("g7", listOf(1), listOf(2, 1, 1), listOf(listOf(2)), writerBefore = listOf(1))
    // A reader that reads one field per level from a writer that writes two per level: the route (2 2 2 2 1), depth 5.
    @Test fun `g8 reader one per level writer two per level`() = run("g8", listOf(1), listOf(2, 2, 2, 2, 1), listOf(listOf(2, 2)),
        readerAround = listOf(listOf(2) to emptyList()))
    // Mutual writers with different words (W wraps by 2, W2 by 3), a non-recursive reader of the depth-3 word 2 3 1.
    @Test fun `g9 mutual writers different words depth3`() = run("g9", listOf(1), listOf(2, 3, 1), listOf(listOf(2)),
        readerAround = emptyList(), mutualWriter = true, mutualReader = false, repeat2 = listOf(listOf(3)))
    // The same writers, the depth-5 word 2 3 2 3 1.
    @Test fun `g10 mutual writers different words depth5`() = run("g10", listOf(1), listOf(2, 3, 2, 3, 1), listOf(listOf(2)),
        readerAround = emptyList(), mutualWriter = true, mutualReader = false, repeat2 = listOf(listOf(3)))
    // Mutual pass-through recursion (W2 returns W(arg) unchanged) and a wrapping branch in W; reader of 2 2 1.
    @Test fun `g11 mutual pass-through and wrap`() = run("g11", listOf(1), listOf(2, 2, 1), listOf(listOf(2)),
        readerAround = emptyList(), mutualWriter = true, mutualReader = false, repeat2 = listOf(emptyList()))
}
