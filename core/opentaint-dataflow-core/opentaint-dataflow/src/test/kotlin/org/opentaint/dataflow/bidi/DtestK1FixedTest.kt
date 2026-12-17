package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.fixtures.TerminationBaselinePolicy
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds

/**
 * dtest ES-S5 follow-up (10 Dec 2026; `sapp-20261208/dtests/ess5/README.md` §8). The K1 whole-driver
 * families G and H of `DtestK1Test` (`proto/dtest-k1-20261210`, 3ba2bf2d8), copied without change except the call
 * helper. The K1 helper binds `from → to` with a summary that does not touch `to`; its reversal adds an identity for
 * `to`, so in B the callee results of `x` appear as the caller's own `x`, and `back` keeps its demand across the call.
 * The fixed helper gives the BIND_IN and BIND_BACK summaries explicit touched sets (`{from, to, 0}`, `{ret, back, 0}`),
 * as in [DtestEss5Test]. `leaky = true` runs the K1 helper for a direct comparison.
 *
 * Question 2 (H family): the line `K1Q2` lists, for `m`, the B rows whose leaf holds `x.g` (a record `ret.* → x.g…` N,
 * or an entry D that contains `x.g`), and the F starts and links of `m`, and flags any F start or link at `x.f`.
 */
class DtestK1FixedTest {
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val r = AccessPathBase.LocalVar(0)

    private var leaky = false

    private data class Leaf(val pattern: Pattern, val layer: Layer, val kind: AnyKind)

    private class Names(val fields: Map<Int, String>, val marks: Map<Int, String>) {
        fun fact(p: Pattern): String {
            val f = p.fact
            val sb = StringBuilder(when (val b = f.base) {
                AccessPathBase.Return -> "ret"; AccessPathBase.Zero -> "0"; else -> b.toString()
            })
            f.path.forEach { sb.append('.').append(fields[it] ?: "#$it") }
            sb.append('.').append(when (f.tail) {
                Tail.STAR -> "*"; Tail.EXACT -> "$"; Tail.ANY -> "[any]"; Tail.ANY_TAINT -> "[any-taint]"
            })
            (f.mark as? MarkSlot.Concrete)?.let { sb.append('(').append(marks[it.mark.id] ?: "m${it.mark.id}").append(')') }
            val e = p.exclusion
            if (f.tail == Tail.STAR || f.tail == Tail.ANY_TAINT || e != ExclusionSet.Empty)
                sb.append('/').append(if (e is ExclusionSet.Concrete) e.ids.joinToString(",", "{", "}") {
                    fields[it] ?: "#$it" } else "∅")
            return sb.toString()
        }
        fun leaf(l: Leaf): String = fact(l.pattern).let {
            if (l.pattern.fact.tail == Tail.ANY) it.replace("[any]", "[${l.kind.name.lowercase()}-any]") else it
        } + if (l.layer == Layer.NORMAL) " N" else " D"
        fun premise(k: PremiseKey): String = k.members.joinToString("&") { fact(it.toPattern()) }
    }

    private fun leaves(f: DriverFixtures, facts: Facts): List<Leaf> =
        f.ops.leaves(facts).map { Leaf(it, facts.layer, facts.leafKind(it)) }.toList()

    private fun leaf(base: AccessPathBase, tail: Tail, layer: Layer, kind: AnyKind = AnyKind.RW,
                     path: List<Int> = emptyList()) =
        Leaf(Pattern(PathFact(base, path, tail, MarkSlot.STAR), ExclusionSet.Empty), layer, kind)

    private fun call(f: DriverFixtures, method: MethodKey, index: Int, callee: MethodKey,
                     from: AccessPathBase, to: AccessPathBase, back: AccessPathBase) =
        if (leaky) f.program.call(method, index, CallPlan(setOf(from, back), listOf(   // the K1 helper (3ba2bf2d8)
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(from, emptyList(), to, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, f.summary(ZERO_KEEP, starEdge(ret, emptyList(), back, emptyList()))),
        ), emptyList(), BEFORE, AFTER))
        else f.program.call(method, index, CallPlan(setOf(from, back), listOf(          // the fixed helper (DtestEss5Test)
            CallStage.Edges(BEFORE, BOUND, BIND_IN, StatementSummary(setOf(from, to, AccessPathBase.Zero),
                listOf(MicroEdge.of(starEdge(from, emptyList(), to, emptyList())), MicroEdge.of(ZERO_KEEP)), emptyList(), emptyMap())),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, StatementSummary(setOf(ret, back, AccessPathBase.Zero),
                listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(starEdge(ret, emptyList(), back, emptyList()))),
                emptyList(), emptyMap())),
        ), emptyList(), BEFORE, AFTER))

    /** The diagnostic lines of one run: starts, links, rows (premise → leaf) of the methods; leaves at `r` in `w`. */
    private fun dump(tag: String, f: DriverFixtures, n: Names, run: Int, methods: List<Pair<String, MethodKey>>,
                     w: MethodKey?) {
        for ((name, key) in methods) {
            val starts = f.processed.filter { it.run == run && it.method == key }
                .flatMap { it.delta.premise.members }.map { n.fact(it.toPattern()) }.toSortedSet()
            val links = f.links(run, key).map { "${n.fact(it.addedFact)}@${it.linkLayer.name.first()}" }.toSortedSet()
            val rows = f.results.getOrNull(f.configs.indexOfFirst { it.index == run })?.analyzers
                ?.filter { it.key == key }?.flatMap { a -> a.summaries.all().toList() }
                ?.flatMap { (pr, facts) -> leaves(f, facts).map { "${n.premise(pr)} -> ${n.leaf(it)}" } }?.toSortedSet()
            val targets = f.results.getOrNull(f.configs.indexOfFirst { it.index == run })?.analyzers
                ?.filter { it.key == key }?.flatMap { it.outgoingTargets }
                ?.map { "${n.premise(it.premise)} -> ${it.target}" }?.toSortedSet()
            println("$tag run=$run $name starts=$starts")
            println("$tag run=$run $name links=$links")
            println("$tag run=$run $name rows=$rows targets=$targets")
        }
        if (w != null) at(tag, f, n, run, "w.atR", w, r)
    }

    /** The leaves at [base] in [key] in one run, by premise (every processed delta, at every node). */
    private fun at(tag: String, f: DriverFixtures, n: Names, run: Int, name: String, key: MethodKey, base: AccessPathBase,
                   node: Int? = null) {
        val rows = f.processed.filter { it.run == run && it.method == key &&
            (node == null || it.delta.node == f.program.inst(key, node)) }.flatMap { row ->
            leaves(f, row.delta.facts).filter { it.pattern.fact.base == base }.map { "${n.premise(row.delta.premise)} -> ${n.leaf(it)}" }
        }.toSortedSet()
        println("$tag run=$run $name=$rows")
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Q1: the program of the K1 test, seeded run 3.


    // ---------------------------------------------------------------------------------------------------------------
    // Q4: gap search, whole driver runs. The B shape of `AltEa1Sample` M1-M4 (`k(a) { r = m(a); w = new; w.f = r;
    // return w; }`): the B added fact `r.*` is above the B entry of `m` below `ret`, so EA1 (head) or PJ acts in B run 2
    // and the D rows of `m` and `k` differ. The source is a MUST source on `v` (K1 is F only); the sink reads `x1`.
    //
    // root():  [source rule] v.<mustPaths>.[any-taint](T), v.<exactPaths>.$(T); u.$(T) when `may`
    //          c = may(u);  x1 = k(v);  x2 = k(c);     sink v on x1.[any](T), sink c on x2.[any](T)
    // k(a):    r = m(a);  w = new; w.f = r;  return w;      (kWrap = false: return r)
    // m(y):    ret = new;  ret.<q> = y.<p>  for each (p, q) of mMoves

    private data class GCase(
        val name: String,
        val mustPaths: List<List<String>>,
        val may: Boolean,
        val mMoves: List<Pair<List<String>, List<String>>>,
        val kWrap: Boolean = true,
        val exactPaths: List<List<String>> = emptyList(),
    )

    private fun gRun(case: GCase) = DriverFixtures().use { f ->
        val p = f.program
        val fields = listOf("f", "g", "h", "k", "q").associateBy(p::field)
        val tMark = p.mark("T")
        val t = MarkSlot.Concrete(tMark); val none = ExclusionSet.Empty
        val n = Names(fields, mapOf(tMark.id to "T"))
        fun path(names: List<String>) = names.map(p::field)
        val y = x
        // m(y)
        val mExit = 2 + 2 * case.mMoves.size
        val m = p.method("g m", List(mExit + 1) { if (it == mExit) emptyList() else listOf(it + 1) }, mExit).key()
        p.statement(m, 1, MicroEdgeBuilder().apply { keepZero(); move(ret, null) }.build())
        case.mMoves.forEachIndexed { i, (from, to) ->
            val tmp = AccessPathBase.LocalVar(i)
            p.statement(m, 2 + 2 * i, MicroEdgeBuilder().apply {
                keepZero(); if (from.isEmpty()) move(tmp, y) else read(tmp, y, path(from)) }.build())
            p.statement(m, 3 + 2 * i, MicroEdgeBuilder().apply {
                keepZero(); if (to.isEmpty()) move(ret, tmp) else write(ret, path(to), weak = false, values = listOf(tmp),
                    aliasPaths = emptyList()) }.build())
        }
        // k(a)
        val kr = AccessPathBase.LocalVar(0); val kw = AccessPathBase.LocalVar(1)
        val k = p.method("g k", listOf(listOf(1), listOf(2), listOf(3), listOf(4), emptyList()), 4).key()
        call(f, k, 1, m, x, x, kr)
        if (case.kWrap) {
            p.statement(k, 2, MicroEdgeBuilder().apply {
                keepZero(); write(kw, path(listOf("f")), weak = false, values = listOf(kr), aliasPaths = emptyList()) }.build())
            p.statement(k, 3, MicroEdgeBuilder().apply { keepZero(); move(ret, kw) }.build())
        } else p.statement(k, 3, MicroEdgeBuilder().apply { keepZero(); move(ret, kr) }.build())
        // root()
        val v = AccessPathBase.LocalVar(0); val c = AccessPathBase.LocalVar(1); val u = AccessPathBase.LocalVar(2)
        val x1 = AccessPathBase.LocalVar(3); val x2 = AccessPathBase.LocalVar(4)
        val root = p.method("g root", listOf(listOf(1), listOf(2), listOf(3), listOf(4), emptyList()), 4).key()
        val sources = case.mustPaths.map { PathEdge(ZERO_FACT, PathFact(v, path(it), Tail.ANY_TAINT, t), none) } +
            case.exactPaths.map { PathEdge(ZERO_FACT, PathFact(v, path(it), Tail.EXACT, t), none) } +
            (if (case.may) listOf(PathEdge(ZERO_FACT, PathFact(u, emptyList(), Tail.EXACT, t), none)) else emptyList())
        p.entry(root, RuleStatement(f.summary(ZERO_KEEP, *sources.toTypedArray()), StatementSummary.EMPTY, emptyList()))
        p.statement(root, 1, f.summary(ZERO_KEEP, keepEdge(v),
            PathEdge(PathFact(u, emptyList(), Tail.EXACT, t), PathFact(c, emptyList(), Tail.ANY, t), none)))
        call(f, root, 2, k, v, x, x1)
        call(f, root, 3, k, c, x, x2)
        val sinkV = SinkRule(f.rule("sink v"), 0, listOf(p.pattern(x1, tail = Tail.ANY, mark = t)), emptyList())
        val sinkC = SinkRule(f.rule("sink c"), 0, listOf(p.pattern(x2, tail = Tail.ANY, mark = t)), emptyList())
        p.exit(root, 4, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(sinkV, sinkC)),
            false, emptySet()))
        val driver = f.driver(TerminationBaselinePolicy, 60.seconds, run1MarkMode = MarkMode.FULL)
        val report = driver.analyze(listOf(root))
        val entries = report.entries.map { "${it.descriptor.rule.id}:${if (it.provisional) "prov" else "conf"}" }.sorted()
        // The first run with an N leaf of x1 at the exit of root (the run that confirms `sink v`).
        val firstN = (1..report.end.run).firstOrNull { run -> f.processed.any { it.run == run && it.method == root &&
            it.delta.node == p.inst(root, 4) && it.delta.facts.layer == Layer.NORMAL &&
            f.ops.leaves(it.delta.facts).any { l -> l.fact.base == x1 } } }
        println("${tagG} ${case.name} end=${report.end.run}/${report.end.reason}/${report.end.status} " +
            "entries=$entries firstNAtX1=$firstN")
        for (run in 1..minOf(report.end.run, 9)) {
            dump("${tagG} ${case.name}", f, n, run, listOf("k" to k, "m" to m), null)
            at("${tagG} ${case.name}", f, n, run, "k.atR", k, kr)
            at("${tagG} ${case.name}", f, n, run, "root.x1", root, x1, node = 4)
        }
        assertEquals(RunStatus.COMPLETE, report.end.status)
    }

    private val h = listOf("h"); private val kk = listOf("k"); private val ff = listOf("f"); private val gg = listOf("g")

    // M1: m moves y.h into ret.f (B: the entry ret.f; EA1 ret.*, PJ ret.f.$).
    @Test fun `G1 - M1, must v`() { gRun(GCase("G1", listOf(emptyList()), false, listOf(h to ff))) }
    @Test fun `G1h - M1, must v_h`() { gRun(GCase("G1h", listOf(h), false, listOf(h to ff))) }
    @Test fun `G1m - M1, must v, may`() { gRun(GCase("G1m", listOf(emptyList()), true, listOf(h to ff))) }
    // M3: two entries ret.f, ret.g below one added fact.
    @Test fun `G3 - M3, must v`() { gRun(GCase("G3", listOf(emptyList()), false, listOf(h to ff, kk to gg))) }
    @Test fun `G3k - M3, must v_k`() { gRun(GCase("G3k", listOf(kk), false, listOf(h to ff, kk to gg))) }
    @Test fun `G3m - M3, must v, may`() { gRun(GCase("G3m", listOf(emptyList()), true, listOf(h to ff, kk to gg))) }
    // M2-like: a deeper read (B cut at L = 1) and a deeper write.
    @Test fun `G2 - deep read, must v`() { gRun(GCase("G2", listOf(emptyList()), false, listOf(listOf("h", "q") to ff))) }
    @Test fun `G2w - deep write, must v`() { gRun(GCase("G2w", listOf(emptyList()), false, listOf(h to listOf("f", "g")))) }
    @Test fun `G2m - deep read and write, must v, may`() {
        gRun(GCase("G2m", listOf(emptyList()), true, listOf(listOf("h", "q") to listOf("f", "g"), kk to gg))) }
    // No wrapper in k: the B added fact at the call is the sink literal (no STAR fact above the entry).
    @Test fun `G1n - M1 without wrapper, must v`() { gRun(GCase("G1n", listOf(emptyList()), false, listOf(h to ff), kWrap = false)) }
    // A whole move ret.f = y (no read below the start).
    @Test fun `G5 - whole move, must v`() { gRun(GCase("G5", listOf(emptyList()), false, listOf(emptyList<String>() to ff, h to gg))) }

    // Q4, F side: the caller holds a STAR (or must) fact strictly above the F entry of the callee, in a whole run. The
    // F entries come from B D rows; a read of depth 2 in `m` is cut at L = 1 in B run 2 (CT8), so `m` gets the F entry
    // `y.g.[wo-any]`, and `k` reads `a.h` before the call, so its STAR fact `t.*` is above that entry.
    //
    // root():  [source rule] v.<mustPaths>.[any-taint](T); u.$(T) when `may`
    //          c = may(u);  x1 = k(v);  x2 = k(c);     sink v on x1.[any](T), sink c on x2.[any](T)
    // k(a):    t = a.<kRead>;  r = m(t);  return r;
    // m(y):    one branch for each read: ret = y.<read>;

    private data class HCase(val name: String, val mustPaths: List<List<String>>, val may: Boolean,
                             val kRead: List<String>, val mReads: List<List<String>>)

    private fun hRun(case: HCase) = DriverFixtures().use { f ->
        val p = f.program
        val fields = listOf("f", "g", "h", "k", "q").associateBy(p::field)
        val tMark = p.mark("T")
        val t = MarkSlot.Concrete(tMark); val none = ExclusionSet.Empty
        val n = Names(fields, mapOf(tMark.id to "T"))
        fun path(names: List<String>) = names.map(p::field)
        // m(y): 0 -> 1..B (one branch each) -> B+1 exit
        val b = case.mReads.size
        val m = p.method("h m", listOf((1..b).toList()) + List(b) { listOf(b + 1) } + listOf(emptyList()), b + 1).key()
        case.mReads.forEachIndexed { i, read ->
            p.statement(m, 1 + i, MicroEdgeBuilder().apply { keepZero(); if (read.isEmpty()) move(ret, x) else read(ret, x, path(read)) }.build())
        }
        // k(a): t = a.<kRead>; r = m(t); return r;
        val kt = AccessPathBase.LocalVar(1); val kr = AccessPathBase.LocalVar(0)
        val k = p.method("h k", listOf(listOf(1), listOf(2), listOf(3), emptyList()), 3).key()
        p.statement(k, 1, MicroEdgeBuilder().apply { keepZero(); if (case.kRead.isEmpty()) move(kt, x) else read(kt, x, path(case.kRead)) }.build())
        call(f, k, 2, m, kt, x, kr)
        p.statement(k, 3, MicroEdgeBuilder().apply { keepZero(); move(ret, kr) }.build())
        // root()
        val v = AccessPathBase.LocalVar(0); val c = AccessPathBase.LocalVar(1); val u = AccessPathBase.LocalVar(2)
        val x1 = AccessPathBase.LocalVar(3); val x2 = AccessPathBase.LocalVar(4)
        val root = p.method("h root", listOf(listOf(1), listOf(2), listOf(3), listOf(4), emptyList()), 4).key()
        val sources = case.mustPaths.map { PathEdge(ZERO_FACT, PathFact(v, path(it), Tail.ANY_TAINT, t), none) } +
            (if (case.may) listOf(PathEdge(ZERO_FACT, PathFact(u, emptyList(), Tail.EXACT, t), none)) else emptyList())
        p.entry(root, RuleStatement(f.summary(ZERO_KEEP, *sources.toTypedArray()), StatementSummary.EMPTY, emptyList()))
        p.statement(root, 1, f.summary(ZERO_KEEP, keepEdge(v),
            PathEdge(PathFact(u, emptyList(), Tail.EXACT, t), PathFact(c, emptyList(), Tail.ANY, t), none)))
        call(f, root, 2, k, v, x, x1)
        call(f, root, 3, k, c, x, x2)
        val sinkV = SinkRule(f.rule("sink v"), 0, listOf(p.pattern(x1, tail = Tail.ANY, mark = t)), emptyList())
        val sinkC = SinkRule(f.rule("sink c"), 0, listOf(p.pattern(x2, tail = Tail.ANY, mark = t)), emptyList())
        p.exit(root, 4, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(sinkV, sinkC)),
            false, emptySet()))
        val driver = f.driver(TerminationBaselinePolicy, 60.seconds, run1MarkMode = MarkMode.FULL)
        val report = driver.analyze(listOf(root))
        val entries = report.entries.map { "${it.descriptor.rule.id}:${if (it.provisional) "prov" else "conf"}" }.sorted()
        fun firstN(base: AccessPathBase) = (1..report.end.run).firstOrNull { run -> f.processed.any { it.run == run &&
            it.method == root && it.delta.node == p.inst(root, 4) && it.delta.facts.layer == Layer.NORMAL &&
            f.ops.leaves(it.delta.facts).any { l -> l.fact.base == base } } }
        println("${tagH} ${case.name} end=${report.end.run}/${report.end.reason}/${report.end.status} " +
            "entries=$entries firstNAtX1=${firstN(x1)} firstNAtX2=${firstN(x2)}")
        for (run in 1..minOf(report.end.run, 9)) {
            dump("${tagH} ${case.name}", f, n, run, listOf("k" to k, "m" to m), null)
            at("${tagH} ${case.name}", f, n, run, "k.atR", k, kr)
            at("${tagH} ${case.name}", f, n, run, "root.x1", root, x1, node = 4)
            at("${tagH} ${case.name}", f, n, run, "root.x2", root, x2, node = 4)
        }
        q2(case.name, f, n, m, report.end.run, p.field("g"), p.field("f"))
        assertEquals(RunStatus.COMPLETE, report.end.status)
    }

    /** Question 2: the B rows of `m` whose leaf holds `x.g` (leaf base `x`, path empty or starting with `g`), split N
     * (records) and D (entries); the F starts and links of `m` (runs 3, 5, ...); the F starts and links at `x.f`. */
    private fun q2(name: String, f: DriverFixtures, n: Names, m: MethodKey, end: Int, g: Int, fld: Int) {
        val bN = ArrayList<String>(); val bD = ArrayList<String>(); val fs = ArrayList<String>(); val xf = ArrayList<String>()
        for (run in 1..end) {
            val res = f.results.getOrNull(f.configs.indexOfFirst { it.index == run }) ?: continue
            if (run % 2 == 0) {
                res.analyzers.filter { it.key == m }.flatMap { a -> a.summaries.all().toList() }.forEach { (pr, facts) ->
                    leaves(f, facts).filter { it.pattern.fact.base == x && (it.pattern.fact.path.isEmpty() || it.pattern.fact.path[0] == g) }
                        .forEach { l -> (if (l.layer == Layer.NORMAL) bN else bD) += "r$run:${n.premise(pr)} -> ${n.leaf(l)}" }
                }
            } else if (run >= 3) {
                val starts = f.processed.filter { it.run == run && it.method == m }.flatMap { it.delta.premise.members }
                    .map { it.toPattern() }.toSet()
                val links = f.links(run, m).map { it.addedFact }.toSet()
                for (s in starts) { fs += "r$run:start ${n.fact(s)}"; if (s.fact.base == x && s.fact.path.firstOrNull() == fld) xf += "r$run:start ${n.fact(s)}" }
                for (l in links) { fs += "r$run:link ${n.fact(l)}"; if (l.fact.base == x && l.fact.path.firstOrNull() == fld) xf += "r$run:link ${n.fact(l)}" }
            }
        }
        println("K1Q2 $name helper=${if (leaky) "leaky" else "fixed"} bN=${bN.toSortedSet()} bD=${bD.toSortedSet()} " +
            "fStartsLinks=${fs.toSortedSet()} atXf=${xf.toSortedSet()}")
    }

    private val gq = listOf("g", "q")
    @Test fun `H1 - k reads a_h, m reads y_g_q, must v`() { hRun(HCase("H1", listOf(emptyList()), false, h, listOf(gq))) }
    @Test fun `H1m - k reads a_h, m reads y_g_q, must v, may`() { hRun(HCase("H1m", listOf(emptyList()), true, h, listOf(gq))) }
    @Test fun `H1x - k reads a_h, m reads y_g_q, must v_h_g`() { hRun(HCase("H1x", listOf(listOf("h", "g")), true, h, listOf(gq))) }
    // Two branches in m: y.g.q (cut: an F entry y.g) and y.k (an N record, outside the entry y.g).
    @Test fun `H2 - two branches, must v`() { hRun(HCase("H2", listOf(emptyList()), false, h, listOf(gq, kk))) }
    @Test fun `H2m - two branches, must v, may`() { hRun(HCase("H2m", listOf(emptyList()), true, h, listOf(gq, kk))) }
    @Test fun `H2k - two branches, must v_h_k only, may`() { hRun(HCase("H2k", listOf(listOf("h", "k")), true, h, listOf(gq, kk))) }
    // Two cut branches: y.g.q and y.k.q (two F entries y.g, y.k), and a whole move ret = y.
    @Test fun `H3m - two cut branches and a move, must v, may`() {
        hRun(HCase("H3m", listOf(emptyList()), true, h, listOf(gq, listOf("k", "q"), emptyList()))) }
    @Test fun `H3k - two cut branches and a move, must v_h_k, may`() {
        hRun(HCase("H3k", listOf(listOf("h", "k")), true, h, listOf(gq, listOf("k", "q"), emptyList()))) }

    private val tagG get() = if (leaky) "K1G-leaky" else "K1G"
    private val tagH get() = if (leaky) "K1H-leaky" else "K1H"

    /** Every G and H case in one test (fixed helper unless [leakyRun]); each case prints its own lines. */
    private fun all(leakyRun: Boolean) {
        leaky = leakyRun
        val failed = ArrayList<String>()
        val cases: List<Pair<String, () -> Unit>> = listOf(
            "G1" to { `G1 - M1, must v`() }, "G1h" to { `G1h - M1, must v_h`() }, "G1m" to { `G1m - M1, must v, may`() },
            "G3" to { `G3 - M3, must v`() }, "G3k" to { `G3k - M3, must v_k`() }, "G3m" to { `G3m - M3, must v, may`() },
            "G2" to { `G2 - deep read, must v`() }, "G2w" to { `G2w - deep write, must v`() },
            "G2m" to { `G2m - deep read and write, must v, may`() }, "G1n" to { `G1n - M1 without wrapper, must v`() },
            "G5" to { `G5 - whole move, must v`() },
            "H1" to { `H1 - k reads a_h, m reads y_g_q, must v`() }, "H1m" to { `H1m - k reads a_h, m reads y_g_q, must v, may`() },
            "H1x" to { `H1x - k reads a_h, m reads y_g_q, must v_h_g`() }, "H2" to { `H2 - two branches, must v`() },
            "H2m" to { `H2m - two branches, must v, may`() }, "H2k" to { `H2k - two branches, must v_h_k only, may`() },
            "H3m" to { `H3m - two cut branches and a move, must v, may`() },
            "H3k" to { `H3k - two cut branches and a move, must v_h_k, may`() },
        )
        for ((name, run) in cases) runCatching(run).exceptionOrNull()?.let { failed += "$name: ${it.message?.take(200)}" }
        assertEquals(emptyList(), failed)
    }

    @Test fun `families G and H, fixed helper`() = all(false)
    @Test fun `families G and H, K1 helper (leaky)`() = all(true)
}
