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
import kotlin.time.Duration.Companion.seconds

/**
 * dtest ES-S5 (10 Dec 2026; `sapp-20261208/dtests/ess5/README.md`, docs/design/dataflow-test-changes-20261210.md §5).
 * Whole driver runs that probe ES-S5 (`spec/any-kinds.md` §4.1, B23) under PJ: a `$` start (ES1 at the head for an
 * added fact at an `[ro-any]` entry; PJ1, PJ3, PJ4, PJ6 for a STAR added fact strictly above the entry) serves only the
 * moved flows of its root, where a STAR start (EA1 at the head) also reads below. The family S tests assert that every
 * sink is confirmed (the head, PJ and PJ + PR + K8 lost none).
 *
 * A program is a set of methods in a small statement language (read, strong write, move, call, two-arm branch), a
 * root with a source rule at its entry and sinks at its exit. The driver runs the production schedule
 * ([TerminationBaselinePolicy], run 1 FULL marks).
 */
class DtestEss5Test {
    // ---------------------------------------------------------------------------------------------------------------
    // The statement language.

    sealed interface Op
    /** `to = base.path` */
    data class Rd(val to: String, val base: String, val path: List<String>) : Op
    /** `base.path = value` (strong) */
    data class Wr(val base: String, val path: List<String>, val value: String) : Op
    /** `to = from` (`from` null: `to = new`) */
    data class Mv(val to: String, val from: String?) : Op
    /** `back = callee(arg)` */
    data class Cl(val callee: String, val arg: String, val back: String) : Op
    /** `if (*) arm0 else arm1 ...` (arms without nested branches) */
    data class Br(val arms: List<List<Op>>) : Op
    /** `to = may(from)`: the root only, `to.[any](T)` from `from.$(T)` */
    data class May(val to: String, val from: String) : Op

    enum class SrcTail { MUST, EXACT, STAR }
    /** A source rule at the entry of method [m]: `ZERO -> v.path.tail(T)`. */
    data class Src(val v: String, val path: List<String>, val tail: SrcTail, val m: String = "root")
    /** A sink rule at the exit of method [m] on `v.path.[any](T)`. */
    data class Snk(val name: String, val v: String, val path: List<String>, val m: String = "root")

    data class Prog(
        val name: String,
        /** Callee methods by name; each body ends with `return ret`. */
        val methods: Map<String, List<Op>>,
        val root: List<Op>,
        val sources: List<Src>,
        val sinks: List<Snk>,
        /** Methods to dump. */
        val show: List<String> = methods.keys.toList(),
        val dumpRuns: Int = 9,
    )

    private class Names(val fields: Map<Int, String>, val marks: Map<Int, String>) {
        fun fact(p: Pattern): String {
            val f = p.fact
            val sb = StringBuilder(when (val b = f.base) {
                AccessPathBase.Return -> "ret"; AccessPathBase.Zero -> "0"
                is AccessPathBase.Argument -> "x"; else -> b.toString()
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
        fun leaf(p: Pattern, layer: Layer, kind: AnyKind): String = fact(p).let {
            if (p.fact.tail == Tail.ANY) it.replace("[any]", "[${kind.name.lowercase()}-any]") else it
        } + if (layer == Layer.NORMAL) " N" else " D"
        fun premise(k: PremiseKey): String = k.members.joinToString("&") { fact(it.toPattern()) }
    }

    private class Built(val f: DriverFixtures, val keys: Map<String, MethodKey>, val vars: Map<String, Map<String, AccessPathBase>>,
                        val rootExit: Int, val names: Names)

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

    /** `back = callee(from)`. The bind summaries touch the formal and the result variable, so that their reversal
     * adds no identity: the K1 probe helper (`DtestK1Test.call`) keeps `to` and `back` untouched, and in a backward
     * run the callee formal then leaks into the caller's own base of the same name (`x`), and `back` keeps its
     * demand across the call. */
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
        val fieldNames = listOf("f", "g", "h", "k", "q")
        val fields = fieldNames.associateBy(p::field)
        val tMark = p.mark("T"); val t = MarkSlot.Concrete(tMark); val none = ExclusionSet.Empty
        val names = Names(fields, mapOf(tMark.id to "T"))
        fun path(ns: List<String>) = ns.map(p::field)
        val all = prog.methods + ("root" to prog.root)
        val compiled = all.mapValues { compile(it.value) }
        val keys = compiled.mapValues { (name, c) -> p.method("ess5 ${prog.name} $name", c.first, c.first.lastIndex).key() }
        val vars = HashMap<String, Map<String, AccessPathBase>>()
        for ((name, c) in compiled) {
            val local = LinkedHashMap<String, AccessPathBase>()
            fun v(s: String): AccessPathBase = when (s) {
                "x" -> AccessPathBase.Argument(0); "ret" -> AccessPathBase.Return
                else -> local.getOrPut(s) { AccessPathBase.LocalVar(local.count { it.value is AccessPathBase.LocalVar }) }
            }
            // Pre-assign the root variables in a fixed order.
            if (name == "root") (prog.sources.filter { it.m == name }.map { it.v } + prog.sinks.filter { it.m == name }.map { it.v }).forEach { v(it) }
            val key = keys.getValue(name)
            for ((index, op) in c.second) when (op) {
                is Rd -> p.statement(key, index, MicroEdgeBuilder().apply { keepZero(); read(v(op.to), v(op.base), path(op.path)) }.build())
                is Wr -> p.statement(key, index, MicroEdgeBuilder().apply { keepZero()
                    write(v(op.base), path(op.path), weak = false, values = listOf(v(op.value)), aliasPaths = emptyList()) }.build())
                is Mv -> p.statement(key, index, MicroEdgeBuilder().apply { keepZero(); move(v(op.to), op.from?.let(::v)) }.build())
                is Cl -> call(f, key, index, keys.getValue(op.callee), v(op.arg), AccessPathBase.Argument(0), v(op.back))
                is May -> p.statement(key, index, f.summary(ZERO_KEEP, keepEdge(v(op.from)),
                    PathEdge(PathFact(v(op.from), emptyList(), Tail.EXACT, t), PathFact(v(op.to), emptyList(), Tail.ANY, t), none)))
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
        return Built(f, keys, vars, compiled.getValue("root").first.lastIndex, names)
    }

    private fun dump(tag: String, b: Built, run: Int, prog: Prog) {
        val f = b.f; val n = b.names
        for (name in prog.show) {
            val key = b.keys.getValue(name)
            val starts = f.processed.filter { it.run == run && it.method == key }
                .flatMap { it.delta.premise.members }.map { n.fact(it.toPattern()) }.toSortedSet()
            val links = f.links(run, key).map { "${n.fact(it.addedFact)}@${it.linkLayer.name.first()}" }.toSortedSet()
            val res = f.results.getOrNull(f.configs.indexOfFirst { it.index == run })
            val rows = res?.analyzers?.filter { it.key == key }?.flatMap { a -> a.summaries.all().toList() }
                ?.flatMap { (pr, facts) -> f.ops.leaves(facts).map { "${n.premise(pr)} -> ${n.leaf(it, facts.layer, facts.leafKind(it))}" } }
                ?.toSortedSet()
            val targets = res?.analyzers?.filter { it.key == key }?.flatMap { it.outgoingTargets }
                ?.map { "${n.premise(it.premise)} -> ${it.target}" }?.toSortedSet()
            if (starts.isEmpty() && links.isEmpty() && rows.isNullOrEmpty() && targets.isNullOrEmpty()) continue
            println("$tag run=$run $name starts=$starts")
            println("$tag run=$run $name links=$links")
            println("$tag run=$run $name rows=$rows")
            if (!targets.isNullOrEmpty()) println("$tag run=$run $name targets=$targets")
        }
        // the leaves of the sink variables at the root exit
        val root = b.keys.getValue("root")
        for (s in prog.sinks.filter { it.m == "root" }) {
            val base = b.vars.getValue("root").getValue(s.v)
            val at = f.processed.filter { it.run == run && it.method == root && it.delta.node == f.program.inst(root, b.rootExit) }
                .flatMap { row -> f.ops.leaves(row.delta.facts).filter { it.fact.base == base }
                    .map { "${n.premise(row.delta.premise)} -> ${n.leaf(it, row.delta.facts.layer, row.delta.facts.leafKind(it))}" } }
                .toSortedSet()
            if (at.isNotEmpty()) println("$tag run=$run root.exit.${s.v}=$at")
        }
    }

    private fun runProg(prog: Prog, quiet: Boolean = false, budgetSeconds: Int = 60): Report = DriverFixtures().use { f ->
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
        val tag = "ESS5 ${prog.name}"
        println("$tag END end=${report.end.run}/${report.end.reason}/${report.end.status} entries=$entries firstN=$firstN")
        if (quiet) {
            // One line: the starts of every method in every run (to see where the arms differ).
            val sig = (1..minOf(report.end.run, 12)).joinToString(" ") { run ->
                "r$run{" + b.keys.entries.filter { it.key != "root" }.joinToString(";") { (name, key) ->
                    name + ":" + f.processed.filter { it.run == run && it.method == key }
                        .flatMap { it.delta.premise.members }.map { b.names.fact(it.toPattern()) }.toSortedSet().joinToString(",")
                } + "}"
            }
            println("$tag STARTS $sig")
            return@use report
        }
        for (run in 1..minOf(report.end.run, prog.dumpRuns)) dump(tag, b, run, prog)
        assertEquals(RunStatus.COMPLETE, report.end.status)
        report
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Programs.

    private fun l(vararg s: String) = s.toList()

    /** `w(z): ret = z; if (*) ret.g = z.<from>;` (two paths: a move, and a move with a write below; MR1 keeps the first) */
    private fun twoPath(from: List<String> = l("k"), to: List<String> = l("g")) = listOf<Op>(
        Mv("ret", "x"), Br(listOf(emptyList(), listOf(Rd("tmp", "x", from), Wr("ret", to, "tmp")))))

    // E0: ESE5 at equal paths, F consumer. B producer of m reads w; F consumer r = m(a) with the added fact at the entry.
    //   w(z): ret = z; if (*) ret.g = z.k;
    //   m(x): t = w(x); u = new; u.f = t; ret = u;
    //   k(a): r = m(a); ret = r;
    //   root: v = src at v.k; x1 = k(v); sink on x1.f.g (path 2 only)
    private fun e0(name: String, src: Src, sinkPath: List<String> = l("f", "g")) = Prog(name,
        mapOf(
            "w" to twoPath(),
            "m" to listOf(Cl("w", "x", "t"), Mv("u", null), Wr("u", l("f"), "t"), Mv("ret", "u")),
            "k" to listOf(Cl("m", "x", "r"), Mv("ret", "r")),
        ),
        root = listOf(Cl("k", "v", "x1")),
        sources = listOf(src), sinks = listOf(Snk("g", "x1", sinkPath)))

    @Test fun `E0 must v_k`() { runProg(e0("E0", Src("v", l("k"), SrcTail.MUST))) }
    @Test fun `E0x exact v_k`() { runProg(e0("E0x", Src("v", l("k"), SrcTail.EXACT))) }
    @Test fun `E0w must v whole`() { runProg(e0("E0w", Src("v", l(), SrcTail.MUST))) }

    // E1: one field down, F consumer: k reads a.h first? No: k passes a under a field, so the added fact x.* is above the
    // F entry x.f of m.
    //   w(z): ret = z; if (*) ret.g = z.k;
    //   m(x): s = x.f; t = w(s); u = new; u.f = t; ret = u;     (B: ret.* -> x.f.[ro-any])
    //   k(a): r = m(a); ret = r;                                 (F: the added a.* above the entry x.f)
    //   root: src at v.f.k; x1 = k(v); sink on x1.f.g
    private fun e1(name: String, src: Src, sinkPath: List<String> = l("f", "g")) = Prog(name,
        mapOf(
            "w" to twoPath(),
            "m" to listOf(Rd("s", "x", l("f")), Cl("w", "s", "t"), Mv("u", null), Wr("u", l("f"), "t"), Mv("ret", "u")),
            "k" to listOf(Cl("m", "x", "r"), Mv("ret", "r")),
        ),
        root = listOf(Cl("k", "v", "x1")),
        sources = listOf(src), sinks = listOf(Snk("g", "x1", sinkPath)))

    @Test fun `E1 must v_f_k`() { runProg(e1("E1", Src("v", l("f", "k"), SrcTail.MUST))) }
    @Test fun `E1x exact v_f_k`() { runProg(e1("E1x", Src("v", l("f", "k"), SrcTail.EXACT))) }
    @Test fun `E1w must v whole`() { runProg(e1("E1w", Src("v", l(), SrcTail.MUST))) }

    // G: B consumer (the M1 shape of AltEa1 / DtestK1Test G1): the B added fact r.* is above the B entry ret.f of m.
    //   w(z): ret = z; if (*) ret.g = z.k;
    //   m(y): s = y.h; t = w(s); ret = new; ret.f = t;            (ret.f <- y.h moved; ret.f.g <- y.h.k not moved)
    //   k(a): r = m(a); w2 = new; w2.f = r; ret = w2;
    //   root: src; x1 = k(v); sink on x1.f.f.g (path 2 only)
    private fun g(name: String, src: Src, sinkPath: List<String> = l("f", "f", "g")) = Prog(name,
        mapOf(
            "w" to twoPath(),
            "m" to listOf(Rd("s", "x", l("h")), Cl("w", "s", "t"), Mv("ret", null), Wr("ret", l("f"), "t")),
            "k" to listOf(Cl("m", "x", "r"), Mv("w2", null), Wr("w2", l("f"), "r"), Mv("ret", "w2")),
        ),
        root = listOf(Cl("k", "v", "x1")),
        sources = listOf(src), sinks = listOf(Snk("g", "x1", sinkPath)))

    @Test fun `G must v_h_k`() { runProg(g("G", Src("v", l("h", "k"), SrcTail.MUST))) }
    @Test fun `Gx exact v_h_k`() { runProg(g("Gx", Src("v", l("h", "k"), SrcTail.EXACT))) }
    @Test fun `Gw must v whole`() { runProg(g("Gw", Src("v", l(), SrcTail.MUST))) }
    @Test fun `Gh must v_h`() { runProg(g("Gh", Src("v", l("h"), SrcTail.MUST))) }

    // ---------------------------------------------------------------------------------------------------------------
    // Program text (for the README and for a re-run of a seed).

    private fun opText(o: Op): String = when (o) {
        is Rd -> "${o.to} = ${(listOf(o.base) + o.path).joinToString(".")}"
        is Wr -> "${(listOf(o.base) + o.path).joinToString(".")} = ${o.value}"
        is Mv -> "${o.to} = ${o.from ?: "new"}"
        is Cl -> "${o.back} = ${o.callee}(${o.arg})"
        is May -> "${o.to} = may(${o.from})"
        is Br -> o.arms.joinToString(" | ", "if { ", " }") { a -> a.joinToString("; ") { opText(it) } }
    }

    private fun progText(p: Prog): String = (p.methods + ("root" to p.root)).entries.joinToString("  ") { (n, b) ->
        "$n(x){ ${b.joinToString("; ") { opText(it) }} }" } +
        "  src=" + p.sources.joinToString(",") { "${it.m}:${(listOf(it.v) + it.path).joinToString(".")}.${it.tail}" } +
        "  sinks=" + p.sinks.joinToString(",") { "${it.m}:${(listOf(it.v) + it.path).joinToString(".")}" }

    // ---------------------------------------------------------------------------------------------------------------
    // Generator: root -> k -> m -> w (and m -> n when [twoCallees]); random reads, strong writes, moves, two-arm
    // branches; one call to the callee in each method; sources on `v` in root; sinks on every path of depth 1 and 2
    // of `x1 = k(v)` in root. The seed fixes the program.

    /** Generator modes. [inner]: also sinks inside `w` or `m` (TAINT entries in callees: PJ4, PJ6). [may]: the root
     * also passes `c = may(u)` (an `[any](T)` fact: a STAR added fact in F) to `k`, with its own sinks. [deep]: sources
     * of depth up to 3 (cut at the field limit: `[any]` added facts). [four]: the fields f, g, h, k. */
    data class GenMode(val twoCallees: Boolean = false, val inner: Boolean = false, val may: Boolean = false,
                       val deep: Boolean = false, val four: Boolean = false) {
        val suffix: String get() = (if (twoCallees) "n" else "") + (if (inner) "t" else "") + (if (may) "m" else "") +
            (if (deep) "d" else "") + (if (four) "4" else "")
    }

    private fun genBody(r: kotlin.random.Random, callees: List<String>, size: Int, genFields: List<String>): List<Op> {
        val defined = linkedSetOf("x")
        val locals = listOf("a", "b", "c")
        fun pick(s: Collection<String>) = s.elementAt(r.nextInt(s.size))
        fun fpath(max: Int) = List(1 + r.nextInt(max)) { pick(genFields) }
        val ops = ArrayList<Op>()
        if (r.nextBoolean()) ops += Mv("ret", null) else ops += Mv("ret", "x")
        defined += "ret"
        fun simple(allowCall: Boolean): Op {
            val choice = r.nextInt(if (allowCall && callees.isNotEmpty()) 8 else 7)
            return when (choice) {
                0, 1 -> { val to = pick(locals); val op = Rd(to, pick(defined.filter { it != "ret" } + "x"), fpath(2)); defined += to; op }
                2 -> Wr("ret", fpath(2), pick(defined.filter { it != "ret" }))
                3 -> { val base = pick(defined.filter { it != "x" }); Wr(base, fpath(1), pick(defined.filter { it != base })) }
                4 -> { val to = pick(locals); val op = Mv(to, pick(defined)); defined += to; op }
                5 -> Mv("ret", pick(defined))
                6 -> { val to = pick(locals); val op = Mv(to, null); defined += to; op }
                else -> { val to = pick(locals); val op = Cl(pick(callees), pick(defined.filter { it != "ret" } + "x"), to); defined += to; op }
            }
        }
        repeat(size) {
            if (r.nextInt(4) == 0) ops += Br(listOf(List(r.nextInt(3)) { simple(false) }, List(1 + r.nextInt(2)) { simple(false) }))
            else ops += simple(true)
        }
        for (c in callees) if (ops.none { it is Cl && it.callee == c }) {
            val to = pick(locals)
            ops.add(1 + r.nextInt(ops.size), Cl(c, pick(listOf("x") + defined.filter { it != "ret" && it != "x" }), to))
            defined += to
        }
        if (r.nextBoolean()) ops += Mv("ret", pick(defined))
        return ops
    }

    private fun genProg(seed: Int, mode: GenMode): Prog {
        val r = kotlin.random.Random(seed)
        val genFields = if (mode.four) listOf("f", "g", "h", "k") else listOf("f", "g", "h")
        fun fl() = genFields[r.nextInt(genFields.size)]
        val methods = linkedMapOf("w" to genBody(r, emptyList(), 2 + r.nextInt(3), genFields))
        if (mode.twoCallees) methods["n"] = genBody(r, emptyList(), 2 + r.nextInt(2), genFields)
        methods["m"] = genBody(r, if (mode.twoCallees) listOf("w", "n") else listOf("w"), 2 + r.nextInt(3), genFields)
        // k: a wrapper template that puts a STAR added fact above or below an entry of m, or a random body.
        methods["k"] = when (r.nextInt(5)) {
            0 -> listOf(Rd("a", "x", listOf(fl())), Cl("m", "a", "b"), Mv("ret", "b"))                       // F: below
            1 -> listOf(Mv("b", null), Wr("b", listOf(fl()), "x"), Cl("m", "b", "c"), Mv("ret", "c"))         // F: above
            2 -> listOf(Cl("m", "x", "b"), Mv("c", null), Wr("c", listOf(fl()), "b"), Mv("ret", "c"))         // B: above
            3 -> listOf(Cl("m", "x", "b"), Rd("ret", "b", listOf(fl())))                                      // B: below
            else -> genBody(r, listOf("m"), 1 + r.nextInt(3), genFields)
        }
        val sources = List(1 + r.nextInt(2)) {
            Src("v", List(r.nextInt(if (mode.deep) 4 else 3)) { fl() }, if (r.nextInt(3) == 0) SrcTail.EXACT else SrcTail.MUST)
        }.distinct()
        val sinkPaths = genFields.map { listOf(it) } + genFields.flatMap { a -> genFields.map { b -> listOf(a, b) } }
        val inner = if (!mode.inner) emptyList() else List(1 + r.nextInt(2)) {
            Snk("in$it", if (r.nextBoolean()) "x" else "ret", List(1 + r.nextInt(2)) { fl() },
                m = if (r.nextBoolean()) "w" else "m")
        }
        val root = if (!mode.may) listOf<Op>(Cl("k", "v", "x1"))
            else listOf(May("c", "u"), Cl("k", "v", "x1"), Cl("k", "c", "x2"))
        val maySources = if (mode.may) listOf(Src("u", emptyList(), SrcTail.EXACT)) else emptyList()
        val maySinks = if (mode.may) sinkPaths.filter { it.size == 2 }.map { Snk("c" + it.joinToString(""), "x2", it) } else emptyList()
        return Prog("gen$seed${mode.suffix}", methods, root, sources + maySources,
            sinkPaths.map { Snk(it.joinToString(""), "x1", it) } + maySinks + inner)
    }

    private fun genBatch(from: Int, to: Int, mode: GenMode = GenMode(), budget: Int = 20) {
        for (seed in from until to) {
            val prog = genProg(seed, mode)
            println("GENP ${prog.name} ${progText(prog)}")
            val rep = runCatching { runProg(prog, quiet = true, budgetSeconds = budget) }
            rep.exceptionOrNull()?.let { println("ESS5 ${prog.name} ERROR ${it.javaClass.simpleName}: ${it.message?.take(300)}") }
        }
    }

    @Test fun `gen 0-100`() = genBatch(0, 100)
    @Test fun `gen 100-200`() = genBatch(100, 200)
    @Test fun `gen 200-300`() = genBatch(200, 300)
    @Test fun `gen 300-400`() = genBatch(300, 400)
    @Test fun `gen two callees 0-200`() = genBatch(0, 200, GenMode(twoCallees = true))
    @Test fun `gen inner sinks 0-200`() = genBatch(0, 200, GenMode(inner = true))
    @Test fun `gen deep four 0-200`() = genBatch(0, 200, GenMode(deep = true, four = true))
    @Test fun `gen deep inner 0-200`() = genBatch(0, 200, GenMode(deep = true, inner = true))
    @Test fun `gen may 0-60`() = genBatch(0, 60, GenMode(may = true), budget = 30)
    @Test fun `gen may deep 0-60`() = genBatch(0, 60, GenMode(may = true, deep = true), budget = 30)

    // ---------------------------------------------------------------------------------------------------------------
    // Family S (structured ES-S5 shapes). The finding needs the non-moved path only:
    //
    //   w(z):  ret = z;  if (*) { t = z.P; ret.Q = t; }          (inline = true: the same two paths in m itself)
    //   m(y):  s = y.<pre>A;  t = w(s);  ret = new;  ret.B = t;   (B empty: ret = t)
    //   k(a):  wrap NONE: r = m(a); ret = r
    //          wrap F:    b = new; b.f = a; r = m(b); ret = r     (F: the added fact y.* above the entry y.f... of m)
    //          wrap B:    r = m(a); c = new; c.f = r; ret = c     (B: the added fact ret.* above the entry ret.B... of m)
    //          wrap FX:   as F, then b.f.g = new before the call  (F: the added fact y.f.*/{g}, an exclusion off the route)
    //          wrap BX:   as B, then c.f.h = new after the write  (B: the added fact ret.*/{h})
    //   root:  source on v.A.P (EXACT or MUST); x1 = k(v); sink on x1.<wrapB>.B.Q (the non-moved route only) and a
    //          decoy sink on x1.<wrapB>.B.P (the moved route).

    enum class Wrap { NONE, F, B, FX, BX }
    data class SCase(val a: List<String>, val b: List<String>, val p: List<String>, val q: List<String>, val wrap: Wrap,
                     val tail: SrcTail, val inline: Boolean, val inner: Boolean = false) {
        val name: String get() = "S" + listOf(a, b, p, q).joinToString("_") { it.joinToString("").ifEmpty { "0" } } +
            "_" + wrap.name.lowercase() + "_" + (if (tail == SrcTail.MUST) "must" else "exact") + (if (inline) "_in" else "") +
            (if (inner) "_T" else "")
    }

    private fun sProg(c: SCase): Prog {
        val two = listOf<Op>(Br(listOf(emptyList(), listOf(Rd("t2", "x", c.p), Wr("ret", c.q, "t2")))))
        val pre = if (c.wrap == Wrap.F || c.wrap == Wrap.FX) listOf("f") else emptyList()
        val sRead = if (pre.isEmpty() && c.a.isEmpty()) listOf<Op>(Mv("s", "x")) else listOf(Rd("s", "x", pre + c.a))
        val mTail = if (c.b.isEmpty()) listOf<Op>(Mv("ret", "t")) else listOf(Mv("ret", null), Wr("ret", c.b, "t"))
        val methods = linkedMapOf<String, List<Op>>()
        val m = if (c.inline) sRead + listOf(Mv("t", "s"), Br(listOf(emptyList(), listOf(Rd("t2", "s", c.p), Wr("t", c.q, "t2"))))) + mTail
            else { methods["w"] = listOf<Op>(Mv("ret", "x")) + two; sRead + listOf(Cl("w", "s", "t")) + mTail }
        methods["m"] = m
        methods["k"] = when (c.wrap) {
            Wrap.NONE -> listOf(Cl("m", "x", "r"), Mv("ret", "r"))
            Wrap.F -> listOf(Mv("b", null), Wr("b", listOf("f"), "x"), Cl("m", "b", "r"), Mv("ret", "r"))
            Wrap.B -> listOf(Cl("m", "x", "r"), Mv("c", null), Wr("c", listOf("f"), "r"), Mv("ret", "c"))
            Wrap.FX -> listOf(Mv("b", null), Wr("b", listOf("f"), "x"), Mv("n", null), Wr("b", listOf("f", "g"), "n"),
                Cl("m", "b", "r"), Mv("ret", "r"))
            Wrap.BX -> listOf(Cl("m", "x", "r"), Mv("c", null), Wr("c", listOf("f"), "r"), Mv("n", null),
                Wr("c", listOf("f", "h"), "n"), Mv("ret", "c"))
        }
        val out = (if (c.wrap == Wrap.B || c.wrap == Wrap.BX) listOf("f") else emptyList()) + c.b
        return Prog(c.name, methods, listOf(Cl("k", "v", "x1")), listOf(Src("v", c.a + c.p, c.tail)),
            listOf(Snk("nonmoved", "x1", out + c.q), Snk("moved", "x1", out + c.p)) +
                (if (c.inner) listOf(Snk("in_nonmoved", "ret", c.b + c.q, "m"), Snk("in_moved", "ret", c.b + c.p, "m")) else emptyList()))
    }

    private fun sCases(): List<SCase> {
        val out = ArrayList<SCase>()
        for (a in listOf(emptyList(), listOf("h"))) for (b in listOf(emptyList(), listOf("f")))
            for (p in listOf(listOf("k"), listOf("k", "q"))) for (q in listOf(listOf("g"), listOf("g", "q")))
                for (wrap in Wrap.values()) for (tail in listOf(SrcTail.EXACT, SrcTail.MUST)) for (inline in listOf(false, true))
                    out += SCase(a, b, p, q, wrap, tail, inline)
        return out
    }

    /** Runs the cases; every sink must be confirmed (the verdict of the README: no loss). */
    private fun sFamily(cases: List<SCase>) {
        val lost = ArrayList<String>()
        for (c in cases) {
            val prog = sProg(c)
            println("GENP ${prog.name} ${progText(prog)}")
            val rep = runCatching { runProg(prog, quiet = true, budgetSeconds = 20) }
            rep.exceptionOrNull()?.let { println("ESS5 ${prog.name} ERROR ${it.javaClass.simpleName}: ${it.message?.take(300)}") }
            val confirmed = rep.getOrNull()?.entries?.filter { !it.provisional }?.map { it.descriptor.rule.id }?.toSet().orEmpty()
            val missing = prog.sinks.map { "sink ${it.name}" }.filter { it !in confirmed }
            if (missing.isNotEmpty()) lost += "${prog.name}: $missing"
        }
        assertEquals(emptyList(), lost, "programs with a sink that is not confirmed")
    }

    @Test fun `family S`() = sFamily(sCases().filter { it.wrap != Wrap.FX && it.wrap != Wrap.BX })

    @Test fun `family S exclusion wrappers`() = sFamily(sCases().filter { it.wrap == Wrap.FX || it.wrap == Wrap.BX })

    /** TAINT entries: sinks also at the exit of m on ret.B.Q and ret.B.P (the B demand in m and w has the mark T). */
    @Test fun `family S taint`() = sFamily(sCases()
        .filter { !it.inline && (it.wrap == Wrap.NONE || it.wrap == Wrap.F || it.wrap == Wrap.B) }.map { it.copy(inner = true) })

    /** Full dumps of chosen family S programs (the README traces). */
    @Test fun `family S traces`() {
        val pick = setOf("Sh_0_k_g_f_exact", "Sh_0_k_g_f_must", "S0_0_k_g_b_exact", "Sh_f_kq_g_b_exact",
            "S0_f_kq_gq_b_exact_in", "Sh_0_k_g_fx_exact", "S0_0_k_g_bx_exact")
        for (c in sCases().filter { it.name in pick }) runProg(sProg(c).copy(dumpRuns = 7))
    }
}
