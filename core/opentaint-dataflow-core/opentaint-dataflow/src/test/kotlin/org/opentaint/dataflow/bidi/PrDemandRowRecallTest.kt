package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.Report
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
 * Recall tests of PR on D rows (spec/summary-application.md §5.2, CEX1-CEX3; from `S1NprnCexTest` of the R1 KEEP
 * reset, 17 Dec 2026, `sapp-20261208/r1/reset/s1/README.md`). In each program the caller reads a D row of its PJ start
 * only by PR; without the PR read of D rows (a PR read of N rows only) the sink is not confirmed. Each test asserts that
 * the sink is confirmed. The program language, the call helper and the driver setup are those of [DtestEss5Test]
 * (copied). Each program prints one `PRD <name> END ..` line.
 */
class PrDemandRowRecallTest {

    sealed interface Op
    data class Rd(val to: String, val base: String, val path: List<String>) : Op
    data class Wr(val base: String, val path: List<String>, val value: String) : Op
    data class Mv(val to: String, val from: String?) : Op
    data class Cl(val callee: String, val arg: String, val back: String) : Op
    data class Br(val arms: List<List<Op>>) : Op

    enum class SrcTail { MUST, EXACT, STAR }
    data class Src(val v: String, val path: List<String>, val tail: SrcTail, val m: String = "root")
    data class Snk(val name: String, val v: String, val path: List<String>, val m: String = "root")
    data class Prog(val name: String, val methods: Map<String, List<Op>>, val root: List<Op>, val sources: List<Src>,
                    val sinks: List<Snk>)

    private class Built(val f: DriverFixtures, val keys: Map<String, MethodKey>, val vars: Map<String, Map<String, AccessPathBase>>,
                        val rootExit: Int)

    private fun compile(body: List<Op>): Pair<List<List<Int>>, List<Pair<Int, Op>>> {
        val succ = ArrayList<LinkedHashSet<Int>>(); val ops = ArrayList<Pair<Int, Op>>()
        fun node(op: Op?): Int { succ += LinkedHashSet<Int>(); val n = succ.lastIndex; if (op != null) ops += n to op; return n }
        node(null)
        var frontier = listOf(0)
        for (op in body) {
            if (op is Br) {
                val next = ArrayList<Int>()
                for (armOps in op.arms) {
                    var fr = frontier
                    for (o in armOps) { val n = node(o); fr.forEach { succ[it] += n }; fr = listOf(n) }
                    next += fr
                }
                frontier = next.distinct()
            } else { val n = node(op); frontier.forEach { succ[it] += n }; frontier = listOf(n) }
        }
        val exit = node(null); frontier.forEach { succ[it] += exit }
        return succ.map { it.toList() } to ops
    }

    /** `back = callee(from)`, as `DtestEss5Test.call`. */
    private fun call(f: DriverFixtures, method: MethodKey, index: Int, callee: MethodKey,
                     from: AccessPathBase, to: AccessPathBase, back: AccessPathBase) =
        f.program.call(method, index, CallPlan(setOf(from, back), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, StatementSummary(setOf(from, to, AccessPathBase.Zero),
                listOf(MicroEdge.of(starEdge(from, emptyList(), to, emptyList())), MicroEdge.of(ZERO_KEEP)), emptyList(), emptyMap())),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, StatementSummary(setOf(AccessPathBase.Return, back, AccessPathBase.Zero),
                listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(starEdge(AccessPathBase.Return, emptyList(), back, emptyList()))),
                emptyList(), emptyMap())),
        ), emptyList(), BEFORE, AFTER))

    private fun build(f: DriverFixtures, prog: Prog): Built {
        val p = f.program
        listOf("f", "g", "h", "k", "q").forEach { p.field(it) }   // the field order of the S1 programs
        val tMark = p.mark("T"); val t = MarkSlot.Concrete(tMark); val none = ExclusionSet.Empty
        fun path(ns: List<String>) = ns.map(p::field)
        val all = prog.methods + ("root" to prog.root)
        val compiled = all.mapValues { compile(it.value) }
        val keys = compiled.mapValues { (name, c) -> p.method("s1 ${prog.name} $name", c.first, c.first.lastIndex).key() }
        val vars = HashMap<String, Map<String, AccessPathBase>>()
        for ((name, c) in compiled) {
            val local = LinkedHashMap<String, AccessPathBase>()
            fun v(s: String): AccessPathBase = when (s) {
                "x" -> AccessPathBase.Argument(0); "ret" -> AccessPathBase.Return
                else -> local.getOrPut(s) { AccessPathBase.LocalVar(local.count { it.value is AccessPathBase.LocalVar }) }
            }
            if (name == "root") (prog.sources.filter { it.m == name }.map { it.v } + prog.sinks.filter { it.m == name }.map { it.v }).forEach { v(it) }
            val key = keys.getValue(name)
            for ((index, op) in c.second) when (op) {
                is Rd -> p.statement(key, index, MicroEdgeBuilder().apply { keepZero(); read(v(op.to), v(op.base), path(op.path)) }.build())
                is Wr -> p.statement(key, index, MicroEdgeBuilder().apply { keepZero()
                    write(v(op.base), path(op.path), weak = false, values = listOf(v(op.value)), aliasPaths = emptyList()) }.build())
                is Mv -> p.statement(key, index, MicroEdgeBuilder().apply { keepZero(); move(v(op.to), op.from?.let(::v)) }.build())
                is Cl -> call(f, key, index, keys.getValue(op.callee), v(op.arg), AccessPathBase.Argument(0), v(op.back))
                is Br -> error("nested")
            }
            val mySources = prog.sources.filter { it.m == name }
            if (mySources.isNotEmpty()) {
                val sources = mySources.map { s -> PathEdge(ZERO_FACT, PathFact(v(s.v), path(s.path), when (s.tail) {
                    SrcTail.MUST -> Tail.ANY_TAINT; SrcTail.EXACT -> Tail.EXACT; SrcTail.STAR -> Tail.STAR }, t), none) }
                p.entry(key, RuleStatement(f.summary(ZERO_KEEP, *sources.toTypedArray()), StatementSummary.EMPTY, emptyList()))
            }
            val mySinks = prog.sinks.filter { it.m == name }
            if (mySinks.isNotEmpty()) {
                val sinks = mySinks.map { s -> SinkRule(f.rule("sink ${s.name}"), 0,
                    listOf(p.pattern(v(s.v), path(s.path), Tail.ANY, t)), emptyList()) }
                p.exit(key, c.first.lastIndex, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, sinks),
                    false, emptySet()))
            }
            vars[name] = local
        }
        return Built(f, keys, vars, compiled.getValue("root").first.lastIndex)
    }

    private fun runProg(prog: Prog, budgetSeconds: Int = 20): Report = DriverFixtures().use { f ->
        val b = build(f, prog)
        val driver = f.driver(TerminationBaselinePolicy, budgetSeconds.seconds, run1MarkMode = MarkMode.FULL)
        val report = driver.analyze(listOf(b.keys.getValue("root")))
        val entries = report.entries.map { "${it.descriptor.rule.id}:${if (it.provisional) "prov" else "conf"}" }.sorted()
        val root = b.keys.getValue("root")
        val firstN = prog.sinks.filter { it.m == "root" }.associate { s ->
            val base = b.vars.getValue("root").getValue(s.v)
            s.name to (1..report.end.run).firstOrNull { run -> f.processed.any { it.run == run && it.method == root &&
                it.delta.node == f.program.inst(root, b.rootExit) && it.delta.facts.layer == Layer.NORMAL &&
                f.ops.leaves(it.delta.facts).any { l -> l.fact.base == base } } }
        }
        println("PRD ${prog.name} END end=${report.end.run}/${report.end.reason}/${report.end.status} entries=$entries firstN=$firstN")
        report
    }

    private fun opText(o: Op): String = when (o) {
        is Rd -> "${o.to} = ${(listOf(o.base) + o.path).joinToString(".")}"
        is Wr -> "${(listOf(o.base) + o.path).joinToString(".")} = ${o.value}"
        is Mv -> "${o.to} = ${o.from ?: "new"}"
        is Cl -> "${o.back} = ${o.callee}(${o.arg})"
        is Br -> o.arms.joinToString(" | ", "if { ", " }") { a -> a.joinToString("; ") { opText(it) } }
    }

    private fun progText(p: Prog): String = (p.methods + ("root" to p.root)).entries.joinToString("  ") { (n, b) ->
        "$n(x){ ${b.joinToString("; ") { opText(it) }} }" } +
        "  src=" + p.sources.joinToString(",") { "${it.m}:${(listOf(it.v) + it.path).joinToString(".")}.${it.tail}" } +
        "  sinks=" + p.sinks.joinToString(",") { "${it.m}:${(listOf(it.v) + it.path).joinToString(".")}" }

    private fun l(vararg s: String) = s.toList()
    private fun pathName(p: List<String>) = p.joinToString("").ifEmpty { "0" }

    // ---------------------------------------------------------------------------------------------------------------
    // The program families of CEX1-CEX3 (S1 families D, M and MT).
    //   Family D (the family S shape of DtestEss5Test with deeper paths and outer wrappers):
    //     w(z):  ret = z;  if (*) { t2 = z.P; ret.Q = t2; }
    //     m(y):  s = y.A;  t = w(s);  ret = new;  ret.B = t;        (A empty: s = y; B empty: ret = t)
    //     k(a):  r = m(a); c = new; c.W = r; ret = c               (W empty: ret = r)
    //     o_i(a): r = o_{i-1}(a); c = new; c.f = r; ret = c         (outer B wrappers, i = 1..outer)
    //     root:  source v.A.P; x1 = top(v); sinks x1.<outer f's>.W.B.Q (nonmoved) and .W.B.P (moved)
    //   Family M (one sink on x1 itself):
    //     m(y):  ret = new;  s = y.R;  ret.H = s          (R empty: ret.H = y)
    //     k(a):  r = m(a);  c = new;  c.W = r;  ret = c   (B wrap)    or
    //     k(a):  b = new;  b.W = a;  r = m(b);  ret = r   (F wrap; m then reads y.W.R)
    //     root:  source v.R (v whole for R empty); x1 = k(v); sink on x1
    //   Family MT: a family M program (B wrap) plus a second caller k2 of m.
    //     k2(a): r = m(a); s = r.<P2>; ret = s     (P2 empty: ret = r)
    //     root:  ... x2 = k2(<arg>) (arg w with its own source, or u = new); sinks on x2.<S2>

    data class DCase(val a: List<String>, val b: List<String>, val p: List<String>, val q: List<String>, val w: List<String>,
                     val outer: Int, val tail: SrcTail) {
        val name: String get() = "D" + listOf(a, b, p, q, w).joinToString("_") { it.joinToString("").ifEmpty { "0" } } +
            "_o$outer" + (if (tail == SrcTail.MUST) "_must" else "_exact")
    }

    private fun dProg(c: DCase): Prog {
        val methods = linkedMapOf<String, List<Op>>()
        methods["w"] = listOf(Mv("ret", "x"), Br(listOf(emptyList(), listOf(Rd("t2", "x", c.p), Wr("ret", c.q, "t2")))))
        val sRead = if (c.a.isEmpty()) listOf<Op>(Mv("s", "x")) else listOf(Rd("s", "x", c.a))
        val mTail = if (c.b.isEmpty()) listOf<Op>(Mv("ret", "t")) else listOf(Mv("ret", null), Wr("ret", c.b, "t"))
        methods["m"] = sRead + listOf(Cl("w", "s", "t")) + mTail
        methods["k"] = if (c.w.isEmpty()) listOf(Cl("m", "x", "r"), Mv("ret", "r"))
            else listOf(Cl("m", "x", "r"), Mv("c", null), Wr("c", c.w, "r"), Mv("ret", "c"))
        var top = "k"
        for (i in 1..c.outer) {
            val name = "o$i"
            methods[name] = listOf(Cl(top, "x", "r"), Mv("c", null), Wr("c", l("f"), "r"), Mv("ret", "c"))
            top = name
        }
        val out = List(c.outer) { "f" } + c.w + c.b
        return Prog(c.name, methods, listOf(Cl(top, "v", "x1")), listOf(Src("v", c.a + c.p, c.tail)),
            listOf(Snk("nonmoved", "x1", out + c.q), Snk("moved", "x1", out + c.p)))
    }

    data class MCase(val r: List<String>, val h: List<String>, val w: List<String>, val fwrap: Boolean, val tail: SrcTail) {
        val name: String get() = "M" + listOf(r, h, w).joinToString("_") { it.joinToString("").ifEmpty { "0" } } +
            (if (fwrap) "_F" else "_B") + (if (tail == SrcTail.MUST) "_must" else "_exact")
    }

    private fun mProg(c: MCase): Prog {
        val methods = linkedMapOf<String, List<Op>>()
        val read = if (c.fwrap) c.w + c.r else c.r
        methods["m"] = listOf(Mv("ret", null)) + (if (read.isEmpty()) listOf(Wr("ret", c.h, "x"))
            else listOf(Rd("s", "x", read), Wr("ret", c.h, "s")))
        methods["k"] = if (c.fwrap) listOf(Mv("b", null), Wr("b", c.w, "x"), Cl("m", "b", "r"), Mv("ret", "r"))
            else listOf(Cl("m", "x", "r"), Mv("c", null), Wr("c", c.w, "r"), Mv("ret", "c"))
        return Prog(c.name, methods, listOf(Cl("k", "v", "x1")), listOf(Src("v", c.r, c.tail)), listOf(Snk("x1", "x1", emptyList())))
    }

    data class MTCase(val m: MCase, val p2: List<String>, val arg: String, val s2: List<String>) {
        val name: String get() = "MT_" + m.name + "_" + p2.joinToString("").ifEmpty { "0" } + "_" + arg + "_" + s2.joinToString("").ifEmpty { "0" }
    }

    private fun mtProg(c: MTCase): Prog {
        val base = mProg(c.m)
        val methods = LinkedHashMap(base.methods)
        methods["k2"] = if (c.p2.isEmpty()) listOf(Cl("m", "x", "r"), Mv("ret", "r")) else listOf(Cl("m", "x", "r"), Rd("s", "r", c.p2), Mv("ret", "s"))
        // arg w: k2 gets its own source object w (EXACT w); one source object passed to two calls of root loses the
        // sink of one call on every arm of the S1 search (its family Z).
        val root = base.root + (if (c.arg == "u") listOf(Mv("u", null)) else emptyList()) + listOf(Cl("k2", c.arg, "x2"))
        val src2 = if (c.arg == "w") listOf(Src("w", emptyList(), SrcTail.EXACT)) else emptyList()
        return Prog(c.name, methods, root, base.sources + src2, base.sinks + Snk("x2" + pathName(c.s2), "x2", c.s2))
    }

    // ---------------------------------------------------------------------------------------------------------------
    // CEX1-CEX3: each test asserts that the sink is confirmed. Without the PR read of D rows the sink is lost.

    private fun assertConfirmed(prog: Prog, sink: String) {
        println("GENP ${prog.name} ${progText(prog)}")
        val report = runProg(prog, budgetSeconds = 60)
        assertEquals(RunStatus.COMPLETE, report.end.status)
        val confirmed = report.entries.filter { !it.provisional }.map { it.descriptor.rule.id }.toSet()
        assertTrue("sink $sink" in confirmed, "${prog.name}: sink $sink is not confirmed (end=${report.end.run})")
    }

    /** CEX1 (`M0_hgk_f_B_exact`). m writes its argument three fields deep; k puts the result of m one field deep.
     *    m(x){ ret = new; ret.h.g.k = x }   k(x){ r = m(x); c = new; c.f = r; ret = c }   root: x1 = k(v)
     *  source v (EXACT), sink on x1. B4: k (start ret.f.h.*) reads the D row `ret.h.g.* -> a0.[ro-any]` of its PJ start
     *  `m: ret.h.g.*` (PJ-only key) only by PR. Without the read, k has no D row, no hand-off pair, and F5 starts nothing. */
    @Test fun `CEX1 deep write in m and one-field wrap in k`() =
        assertConfirmed(mProg(MCase(l(), l("h", "g", "k"), l("f"), false, SrcTail.EXACT)), "x1")

    /** CEX2 (`D0_f_k_gq_fh_o0_exact`): the family S shape of DtestEss5Test (the non-moved path through w) with a
     *  two-field write in w and a two-field wrap in k.
     *    w(x){ ret = x; if (*) { t2 = x.k; ret.g.q = t2 } }   m(x){ s = x; t = w(s); ret = new; ret.f = t }
     *    k(x){ r = m(x); c = new; c.f.h = r; ret = c }        root: x1 = k(v)
     *  source v.k (EXACT), sink on x1.f.h.f.g.q (non-moved). B4: k (start ret.f.h.f.*) reads the D row
     *  `ret.f.g.* -> a0.k.[ro-any]` of its PJ start `m: ret.f.g.*` (PJ-only key) only by PR. */
    @Test fun `CEX2 family S shape with a two-field write and wrap`() =
        assertConfirmed(dProg(DCase(l(), l("f"), l("k"), l("g", "q"), l("f", "h"), 0, SrcTail.EXACT)), "nonmoved")

    /** CEX3 (`MT_M0_hgk_fq_B_exact_hg_w_0`): CEX1 with a two-field wrap, plus a second caller k2 that reads r.h.g.
     *    m(x){ ret = new; ret.h.g.k = x }   k(x){ r = m(x); c = new; c.f.q = r; ret = c }   k2(x){ r = m(x); s = r.h.g; ret = s }
     *    root: x1 = k(v); x2 = k2(w)
     *  sources v, w (EXACT), sinks on x1 and x2. B4: k2 gives m the real start `ret.h.g.*`, the key of the PJ start of
     *  k (a twin key). k reads the D row `ret.h.g.* -> a0.[ro-any]` only by PR. */
    @Test fun `CEX3 twin key`() =
        assertConfirmed(mtProg(MTCase(MCase(l(), l("h", "g", "k"), l("f", "q"), false, SrcTail.EXACT), l("h", "g"), "w", l())), "x1")
}
