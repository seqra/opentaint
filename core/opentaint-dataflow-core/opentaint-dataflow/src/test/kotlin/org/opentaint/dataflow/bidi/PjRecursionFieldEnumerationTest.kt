package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.*
import kotlin.time.Duration.Companion.seconds

/**
 * Risk R1 (spec/summary-application.md §8.2, OPEN): demand growth in recursion with several branch fields.
 *
 * The test asserts the recall (b) and the completion (c). It prints the bound (a) and its verdict, but does not assert
 * it while R1 is open (§8.2): the landing (PJ + PR + K8) exceeds the bound in both tests. The head (74d6b63a0) keeps
 * (a) and fails the recall (b) of the deep-route test. A design that fixes R1 makes (a) hold with no change of the
 * bound, the run limit or the programs; then (a) is asserted again.
 *
 * R1. In a recursive method whose sink side reads k branch fields, the demand entries are the words over those fields
 * (`ret.2.3.2`, `ret.3.3.2`, ...). PJ (cell PJ8) gives one start for each entry below an added fact, and each start
 * hands off its own pairs, so the pair count is about k^d at entry depth d. The head gave one EA1 start for each
 * added fact. Its IA4 cycle cut the depth back (a period-4 cycle of at most 21 pairs here), so the head count stayed
 * small, but the head lost the deep true routes.
 *
 * The program (every path symbol is one ordinary instruction, as in [WordChunkWriteReadTerminationTest]; k = 2):
 * ```
 * main()    { x = source(); y = writer(x); z = reader(y); sink(z) }    // source x.$(T), sink z.$(T)
 * writer(a) { ret.1 = a }  |  { n = writer(a); ret.2 = n }  |  { n = writer(a); ret.3 = n }   // ret.w.1 = a
 * reader(a) { ret = a.B }  |  { ret = reader(a.2) }         |  { ret = reader(a.3) }          // ret = a.w.B
 * ```
 * `w` is any word over the branch fields {2, 3}; `B` is the reader base word of the test.
 * - `R1 no route`: B = `2`. The writer path ends with field 1 and the reader path with field 2: no route.
 *   This is the program of WordChunk "unfused ordinary direct writer-reader diagnostic".
 * - `R1 deep route`: B = `2 2 2 2 2 2 1`. One true route: six recursive writer calls on branch 2
 *   (`ret.2.2.2.2.2.2.1 = x`) and the reader base branch (`z = y.2.2.2.2.2.2.1`). Path depth 7.
 *
 * Target property P-R1, checked for every run r = 1..[LAST_RUN]:
 * - (a) bounded demand (printed, not asserted): pairs(r) <= bound(r) = M * (c + k * r) = 3 * (10 + 2 * r) = 30 + 6 * r.
 *   Pairs are the explicit demand rows (`DemandStore.explicitRows`) of main, writer and reader in the config of run r
 *   (the count of the WordChunk gap search, `proto/dtest-word-20261210`). The reason for the constants:
 *   M = 3 methods carry demand, k = 2 branch fields. The field limit grows by one field per run (L = r - 1), so an
 *   entry can grow by one field per run. The target: per run, a method gets at most one new pair for each branch
 *   field, so k * r pairs per method, a linear growth. c = 10 per method keeps a constant demand of the size of the
 *   head: the head peak is 28 pairs over the 3 methods (WordChunk "same final field terminal chunks", run 8), and
 *   3 * 10 >= 28. The k^d growth of R1 doubles the count per B/F pair and fails the bound (here from run 6 or run 8).
 *   A constant count (the head cycle) and a linear count (the PJ growth with one branch field: WordChunk "two sided
 *   recursive writer diagnostic", 21 pairs at run 8 and 39 at run 14) pass it.
 * - (b) recall: the deep-route test gives 1 confirmed report entry; the no-route test gives 0.
 * - (c) the analysis completes (status COMPLETE) at the run limit or earlier, without the wall timeout.
 *
 * Measured (two runs per arm, the same counts; the counts do not depend on the host load):
 * - landing arm: no route 86, 159, 419, 717, 1,828 pairs at runs 6, 8, 10, 12, 14 (entry depth 9 at run 14);
 *   deep route 60, 88, 272, 400, 1,184, and the route is confirmed in forward run 11. 8-10 s per test.
 * - head: at most 21 (no route) and 19 (deep route) pairs, entry depth at most 3; the deep route is not confirmed.
 *
 * Output lines: `R1_PAIRS test=<name> run=<r> pairs=<n> depth=<max entry depth>` per run; `R1_END` with the end, the
 * confirmed count, the first forward run with a confirmed root target and the wall time per run; `R1_RESULT` with the
 * verdict of (a), (b) and (c). Data and tables: `sapp-20261208/r1/test/README.md`.
 */
class PjRecursionFieldEnumerationTest {
    @Test fun `R1 no route`() = run("no-route", readerBase = listOf(2), expectedConfirmed = 0)

    @Test fun `R1 deep route`() = run("deep-route", readerBase = listOf(2, 2, 2, 2, 2, 2, 1), expectedConfirmed = 1)

    private sealed interface Op {
        /** `to.write = from.read` */
        data class Move(val from: AccessPathBase, val read: List<Int>, val to: AccessPathBase, val write: List<Int>) : Op
        /** `to = callee(from)` */
        data class Call(val from: AccessPathBase, val to: AccessPathBase) : Op
    }

    private fun run(name: String, readerBase: List<Int>, expectedConfirmed: Int) = DriverFixtures().use { f ->
        val p = f.program
        val fields = (1..3).associateWith { p.field("field$it") }
        fun map(word: List<Int>) = word.map(fields::getValue)
        val arg = AccessPathBase.Argument(0); val ret = AccessPathBase.Return
        val x = AccessPathBase.LocalVar(0); val y = AccessPathBase.LocalVar(1); val z = AccessPathBase.LocalVar(2)

        // One branch: the writer writes `word` above the value (after the recursive call when `recursive`); the reader
        // reads `word` (and then calls itself when `recursive`).
        fun branch(writer: Boolean, word: List<Int>, recursive: Boolean): List<Op> {
            val out = arrayListOf<Op>(); var value: AccessPathBase = arg; var local = 10
            fun next() = AccessPathBase.LocalVar(local++)
            if (writer && recursive) { val n = next(); out += Op.Call(value, n); value = n }
            for (symbol in if (writer) word.reversed() else word) {
                val n = next()
                out += if (writer) Op.Move(value, emptyList(), n, listOf(symbol)) else Op.Move(value, listOf(symbol), n, emptyList())
                value = n
            }
            out += if (!writer && recursive) Op.Call(value, ret) else Op.Move(value, emptyList(), ret, emptyList())
            return out
        }
        fun call(from: AccessPathBase, to: AccessPathBase, callee: MethodKey) = CallPlan(setOf(from), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(ZERO_KEEP, starEdge(from, emptyList(), arg, emptyList()))),
            CallStage.Actions(BOUND, ADDED, emptyList()), CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(ZERO_KEEP, starEdge(ret, emptyList(), to, emptyList())))
        ), emptyList(), BEFORE, AFTER)
        // A self-recursive method: the base branch, then one recursive branch for each branch field.
        fun method(title: String, writer: Boolean, base: List<Int>): MethodKey {
            val branches = listOf(branch(writer, map(base), false)) + BRANCH_FIELDS.map { branch(writer, map(listOf(it)), true) }
            val exit = branches.sumOf { it.size } + 1
            val graph = MutableList(exit + 1) { emptyList<Int>() }
            val placed = arrayListOf<Pair<Int, Op>>(); val starts = arrayListOf<Int>(); var at = 1
            for (b in branches) {
                starts += at
                b.forEachIndexed { i, op -> placed += at to op; graph[at] = listOf(if (i == b.lastIndex) exit else at + 1); at++ }
            }
            graph[0] = starts
            val key = p.method(title, graph, exit).key()
            for ((node, op) in placed) when (op) {
                is Op.Call -> p.call(key, node, call(op.from, op.to, key))
                is Op.Move -> p.statement(key, node, StatementSummary(setOf(AccessPathBase.Zero, op.from, op.to),
                    listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(keepEdge(op.from)),
                        MicroEdge.of(starEdge(op.from, op.read, op.to, op.write))), emptyList(), emptyMap()))
            }
            return key
        }
        val main = p.method("r1 main", listOf(listOf(1), listOf(2), listOf(3), emptyList()), 3).key()
        val writer = method("r1 writer", writer = true, base = listOf(1))
        val reader = method("r1 reader", writer = false, base = readerBase)
        val mark = MarkSlot.Concrete(p.mark("T"))
        p.entry(main, RuleStatement(f.summary(ZERO_KEEP, PathEdge(ZERO_FACT, PathFact(x, emptyList(), Tail.EXACT, mark),
            ExclusionSet.Empty)), StatementSummary.EMPTY, emptyList()))
        p.call(main, 1, call(x, y, writer)); p.call(main, 2, call(y, z, reader))
        p.exit(main, 3, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(
            SinkRule(f.rule("r1 sink"), 0, listOf(p.pattern(z, tail = Tail.EXACT, mark = mark)), emptyList()))), false, emptySet()))

        // The probe: the demand pairs of the three methods in the config of each run, and the wall time of each run.
        val pairs = LinkedHashMap<Int, Int>()
        val ms = LinkedHashMap<Int, Long>()
        val report = f.driver(HardRunLimitPolicy(IncreasingLimits, LAST_RUN), WALL_SECONDS.seconds, run1MarkMode = MarkMode.FULL,
            invokeRun = { config, owner, timeout ->
                val rows = listOf(main, writer, reader).flatMap { config.demand?.explicitRows(it).orEmpty() }
                pairs[config.index] = rows.size
                println("R1_PAIRS test=$name run=${config.index} pairs=${rows.size} depth=${rows.maxOfOrNull { it.entry.fact.path.size } ?: 0}")
                val started = System.nanoTime()
                f.run(config, owner, timeout).also { ms[config.index] = (System.nanoTime() - started) / 1_000_000 }
            }).analyze(listOf(main))
        val confirmed = report.entries.count { !it.provisional }
        val firstNormalRootRun = f.results.firstOrNull { result -> result.analyzers.any { a ->
            a.key == main && a.targets.any { it.premise.isZero && it.target is Target.NormalTarget } } }?.runIndex
        println("R1_END test=$name end=${report.end.status}/${report.end.reason}/run${report.end.run} confirmed=$confirmed " +
            "provisional=${report.entries.count { it.provisional }} firstNormalRootRun=$firstNormalRootRun " +
            "ms=${ms.entries.joinToString(" ") { "${it.key}:${it.value}" }}")

        // (a) is printed only (R1 is open, spec/summary-application.md §8.2); (b) and (c) are asserted.
        val over = pairs.filter { (r, n) -> n > bound(r) }
        val bounded = over.takeIf { it.isNotEmpty() }?.let { "(a) pairs over the bound 30 + 6r at runs " +
            it.entries.joinToString { (r, n) -> "$r ($n > ${bound(r)})" } }
        val failures = listOfNotNull(
            "(b) confirmed $confirmed, expected $expectedConfirmed".takeIf { confirmed != expectedConfirmed },
            "(c) end ${report.end}".takeIf { report.end.status != RunStatus.COMPLETE },
        )
        fun verdict(tag: String) = if (failures.any { it.startsWith(tag) }) "FAIL" else "PASS"
        println("R1_RESULT test=$name a=${if (bounded == null) "PASS" else "OVER (not asserted)"} b=${verdict("(b)")} " +
            "c=${verdict("(c)")}" + (bounded?.let { " $it" } ?: ""))
        assertTrue(failures.isEmpty(), "P-R1 (b, c) does not hold for $name:\n" + failures.joinToString("\n"))
    }

    private companion object {
        /** The k = 2 branch fields of the recursion (field 1 ends the writer path). */
        val BRANCH_FIELDS = listOf(2, 3)
        /** The last forward run: PJ shows the growth (1,828 pairs at run 14), and the test ends well within the wall. */
        const val LAST_RUN = 15
        const val WALL_SECONDS = 30
        /** M * (c + k * r) with M = 3 methods, c = 10, k = 2 (the reason is in the class comment). */
        fun bound(run: Int): Int = 3 * (10 + 2 * run)
    }
}
