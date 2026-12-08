package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.time.Duration.Companion.seconds

/**
 * Rules SA, SA7, HZ and H1S on whole driver runs (spec/must-cover-apply-implementation.md, tests T21 and T22).
 *
 * Each case analyzes a small program with [IterationDriver] and observes: the end of the analysis (reason and run),
 * the report entries (rule id, C = confirmed, P = provisional), the routes at the observer (the NORMAL leaves at the
 * observer of each forward run whose rule fires, as `base.pathLength.tail`) and the hand-off rows of each run (the sum of
 * the frontier `demandEdges`). The native values were obtained by running the same cases on the parent commit e79ecdf43
 * (before rules SA, SA7, HZ and H1S) and are hard-coded here.
 */
class MustCoverApplyPairTest {
    /** [watched]: the frontier `demandEdges` of the watched method per run; [owner]: per forward run of the watched
     * method, its rows, the CURRENT hand-off read (`all().filter(selectedForHandoff)`) and the landed read
     * (`demandEdges`, rule HZ). */
    private data class Outcome(val end: String, val entries: List<String>, val routes: Map<Int, List<String>>,
                               val handoff: Map<Int, Int>, val watched: Map<Int, Int> = emptyMap(),
                               val owner: Map<Int, Owner> = emptyMap())
    private data class Owner(val rows: List<String>, val nativeRead: List<String>, val handoff: List<String>)

    private fun transfer(f: DriverFixtures, from: AccessPathBase, to: AccessPathBase, path: List<Int>) = StatementSummary(
        setOf(AccessPathBase.Zero, from, to),
        listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(keepEdge(from)), MicroEdge.of(starEdge(from, path, to, emptyList()))),
        emptyList(), emptyMap())

    private fun call(f: DriverFixtures, method: MethodKey, index: Int, callee: MethodKey,
                     from: AccessPathBase, to: AccessPathBase, back: AccessPathBase,
                     backFrom: AccessPathBase = AccessPathBase.Return) =
        f.program.call(method, index, CallPlan(setOf(from, back), listOf(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(starEdge(from, emptyList(), to, emptyList()), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK,
                f.summary(ZERO_KEEP, starEdge(backFrom, emptyList(), back, emptyList()))),
        ), emptyList(), BEFORE, AFTER))

    /** Analyze [root] with [observer] at its exit [exit]; routes = NORMAL leaves at the observer per forward run;
     * handoff = the hand-off rows of each run (frontier); owner = the rows of [watched] per forward restricted run. */
    private fun observe(f: DriverFixtures, root: MethodKey, exit: Int, observer: SinkRule, policy: IterationPolicy,
                        watched: MethodKey? = null): Outcome {
        val p = f.program
        val end = p.inst(root, exit)
        p.exit(root, exit, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(observer)),
            false, emptySet()))
        val routes = sortedMapOf<Int, MutableSet<String>>()
        val owner = sortedMapOf<Int, Owner>()
        val driver = f.driver(policy, 20.seconds, invokeRun = { config, shared, timeout ->
            val factory = RunMethodHandlers(MethodLocalServicesFactory { core ->
                val native = RunMethodLocalServices(core)
                object : MethodLocalServices by native {
                    override fun checkSinksAt(premise: PremiseKey, node: org.opentaint.ir.api.common.cfg.CommonInst,
                                              facts: Facts, sinks: List<SinkRule>, at: OperationInput): Triggers {
                        val result = native.checkSinksAt(premise, node, facts, sinks, at)
                        if (config.direction == Direction.FORWARD && node == end && facts.layer == Layer.NORMAL &&
                            result.fired.any { it.second == Layer.NORMAL })
                            for (leaf in f.ops.leaves(facts)) routes.getOrPut(config.index, ::sortedSetOf) +=
                                "${leaf.fact.base}.${leaf.fact.path.size}.${leaf.fact.tail}"
                        return result
                    }
                }
            }, MethodCallServicesFactory(::RunMethodCallServices))
            f.configs += config
            RunManager(config, shared, org.opentaint.dataflow.bidi.fixtures.StartAudit.factory(factory), quantum = 1).run(timeout).also(f.results::add).also { result ->
                val actor = result.analyzers.singleOrNull { it.key == watched }
                if (actor != null && config.direction == Direction.FORWARD) {
                    fun show(fact: PathFact): String {
                        val tail = when (fact.tail) { Tail.EXACT -> "$"; Tail.ANY_TAINT -> "MUST"; Tail.STAR -> "*"; Tail.ANY -> "MAY" }
                        val mark = when (val m = fact.mark) { is MarkSlot.Concrete -> "${m.mark.id}"; is MarkSlot.Star -> "★" }
                        return "${fact.base}${fact.path.joinToString("") { ".$it" }}.$tail($mark)"
                    }
                    fun show(rows: Sequence<Pair<PremiseKey, Facts>>) = rows.map { (premise, facts) ->
                        "${(premise as? InitialAp)?.toPattern()?.fact?.let(::show) ?: premise} -> " +
                            f.ops.leaves(facts).map { "${show(it.fact)}/${facts.layer.name[0]}" }.toList() }.toList().sorted()
                    val all = actor.summaries.all()
                    owner[config.index] = Owner(show(all),
                        show(all.filter { (pr, facts) -> selectedForHandoff(pr, facts.layer, config.direction) }),
                        show(actor.summaries.demandEdges(config.direction)))
                }
            }
        }, run1MarkMode = MarkMode.FULL)
        val report = driver.analyze(listOf(root))
        return Outcome("${report.end.reason}@${report.end.run}",
            report.entries.map { "${it.descriptor.key.ruleId}:${if (it.provisional) "P" else "C"}" }.sorted(),
            routes.mapValues { it.value.toList() },
            driver.frontiers.associate { it.run to it.demandEdges.values.sum() },
            if (watched == null) emptyMap() else driver.frontiers.associate { it.run to (it.demandEdges[watched] ?: 0) }, owner)
    }

    /**
     * Prototype case (af275706c): two sources under the ZERO premise of the root, one call. Source 1 gives
     * `m.[any-taint](T)`, source 2 gives `m.f.f.f.f.$(T)` on another branch. Both reach the call `r = pass(m)`.
     * `pass` reads three fields of its argument and returns the value. The observer is
     * `ContainsMarkOnAnyField(r, T)` at the root exit.
     */
    private fun twoSourcesOneCall(f: DriverFixtures): Outcome {
        val p = f.program
        val field = p.field("f")
        val mark = MarkSlot.Concrete(p.mark("T"))
        val x = AccessPathBase.Argument(0)
        val a = AccessPathBase.LocalVar(0); val b = AccessPathBase.LocalVar(1); val c = AccessPathBase.LocalVar(2)
        val pass = p.method("sa pass", listOf(listOf(1), listOf(2), listOf(3), listOf(4), listOf(5), emptyList()), 5).key()
        p.statement(pass, 1, transfer(f, x, a, listOf(field)))
        p.statement(pass, 2, transfer(f, a, b, listOf(field)))
        p.statement(pass, 3, transfer(f, b, c, listOf(field)))
        p.statement(pass, 4, transfer(f, c, AccessPathBase.Return, emptyList()))
        val m = AccessPathBase.LocalVar(0); val r = AccessPathBase.LocalVar(1)
        val root = p.method("sa two sources", listOf(listOf(1, 2), listOf(3), listOf(3), listOf(4), emptyList()), 4).key()
        p.statement(root, 1, f.summary(ZERO_KEEP,
            PathEdge(ZERO_FACT, PathFact(m, emptyList(), Tail.ANY_TAINT, mark), ExclusionSet.Empty)))
        p.statement(root, 2, f.summary(ZERO_KEEP,
            PathEdge(ZERO_FACT, PathFact(m, List(4) { field }, Tail.EXACT, mark), ExclusionSet.Empty)))
        call(f, root, 3, pass, m, x, r)
        val observer = SinkRule(f.rule("sa pair observer"), 0, listOf(p.pattern(r, tail = Tail.ANY, mark = mark)), emptyList())
        return observe(f, root, 4, observer, IncreasingLimits)
    }

    /**
     * Prototype case (af275706c), reviewer attack 1 (copy record): s1 gives `m.[any-taint](T)`, s2 gives `m.f.$(T)`;
     * both merge in one actual of `r = pass(m)`. `pass(x)`: `ret = x` (a copy record) or `t.g.h = x.f; ret = t`. The
     * observer is `ContainsMarkOnAnyField(r.g, T)`.
     */
    private fun copyCover(f: DriverFixtures): Outcome {
        val p = f.program
        val ff = p.field("f"); val g = p.field("g"); val h = p.field("h")
        val mark = MarkSlot.Concrete(p.mark("T"))
        val x = AccessPathBase.Argument(0); val t = AccessPathBase.LocalVar(0)
        val pass = p.method("sa copy pass", listOf(listOf(1, 2), listOf(4), listOf(3), listOf(4), emptyList()), 4).key()
        p.statement(pass, 1, transfer(f, x, AccessPathBase.Return, emptyList()))
        p.statement(pass, 2, StatementSummary(setOf(AccessPathBase.Zero, x, t), listOf(MicroEdge.of(ZERO_KEEP),
            MicroEdge.of(keepEdge(x)), MicroEdge.of(starEdge(x, listOf(ff), t, listOf(g, h)))), emptyList(), emptyMap()))
        p.statement(pass, 3, transfer(f, t, AccessPathBase.Return, emptyList()))
        val m = AccessPathBase.LocalVar(0); val r = AccessPathBase.LocalVar(1)
        val root = p.method("sa copy root", listOf(listOf(1, 2), listOf(3), listOf(3), listOf(4), emptyList()), 4).key()
        p.statement(root, 1, f.summary(ZERO_KEEP,
            PathEdge(ZERO_FACT, PathFact(m, emptyList(), Tail.ANY_TAINT, mark), ExclusionSet.Empty)))
        p.statement(root, 2, f.summary(ZERO_KEEP,
            PathEdge(ZERO_FACT, PathFact(m, listOf(ff), Tail.EXACT, mark), ExclusionSet.Empty)))
        call(f, root, 3, pass, m, x, r)
        val observer = SinkRule(f.rule("sa copy observer"), 0, listOf(p.pattern(r, listOf(g), Tail.ANY, mark)), emptyList())
        return observe(f, root, 4, observer, IncreasingLimits)
    }

    /** The §I.4 per-leaf program: as [copyCover], but the second branch of `pass` is a MAY write
     * `t.g = wrapH(x.f)` (`x.f.* -> t.g.[any]`), so its reply is DEMAND. The observer is `sink(r.g)`. */
    private fun perLeaf(f: DriverFixtures): Outcome {
        val p = f.program
        val ff = p.field("f"); val g = p.field("g")
        val mark = MarkSlot.Concrete(p.mark("T"))
        val x = AccessPathBase.Argument(0); val t = AccessPathBase.LocalVar(0)
        val pass = p.method("sa leaf pass", listOf(listOf(1, 2), listOf(4), listOf(3), listOf(4), emptyList()), 4).key()
        p.statement(pass, 1, transfer(f, x, AccessPathBase.Return, emptyList()))
        p.statement(pass, 2, StatementSummary(setOf(AccessPathBase.Zero, x, t), listOf(MicroEdge.of(ZERO_KEEP),
            MicroEdge.of(keepEdge(x)), MicroEdge.of(PathEdge(starSide(x, listOf(ff)),
                PathFact(t, listOf(g), Tail.ANY, MarkSlot.STAR), ExclusionSet.Empty))), emptyList(), emptyMap()))
        p.statement(pass, 3, transfer(f, t, AccessPathBase.Return, emptyList()))
        val m = AccessPathBase.LocalVar(0); val r = AccessPathBase.LocalVar(1)
        val root = p.method("sa leaf root", listOf(listOf(1, 2), listOf(3), listOf(3), listOf(4), emptyList()), 4).key()
        p.statement(root, 1, f.summary(ZERO_KEEP,
            PathEdge(ZERO_FACT, PathFact(m, emptyList(), Tail.ANY_TAINT, mark), ExclusionSet.Empty)))
        p.statement(root, 2, f.summary(ZERO_KEEP,
            PathEdge(ZERO_FACT, PathFact(m, listOf(ff), Tail.EXACT, mark), ExclusionSet.Empty)))
        call(f, root, 3, pass, m, x, r)
        val observer = SinkRule(f.rule("sa leaf observer"), 0, listOf(p.pattern(r, listOf(g), Tail.ANY, mark)), emptyList())
        return observe(f, root, 4, observer, HardRunLimitPolicy(IncreasingLimits, 9), watched = pass)
    }

    /** The P.7 program (Conductor `ParametersUtils#replace`): `replace(arg0)` keeps `arg0` (NORMAL `arg0.MUST`
     * under the premise of its MUST input) and has two MAY effects on it: a coarse `arg0.* -> arg0.[any]` and a finer
     * `arg0.* -> arg0.h.[any]`. In one layer the coarse DEMAND row absorbs the finer one (one DEMAND row). The root:
     * `m = source()` (`m.MUST`), `replace(m)`, then `sink(m.h)`. */
    private fun conductorVector(f: DriverFixtures): Outcome {
        val p = f.program
        val h = p.field("h")
        val mark = MarkSlot.Concrete(p.mark("T"))
        val x = AccessPathBase.Argument(0)
        val replace = p.method("sa replace", listOf(listOf(1), listOf(2), listOf(3), emptyList()), 3).key()
        p.statement(replace, 1, StatementSummary(setOf(x), listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(keepEdge(x)),
            MicroEdge.of(PathEdge(starSide(x), PathFact(x, emptyList(), Tail.ANY, MarkSlot.STAR), ExclusionSet.Empty))),
            emptyList(), emptyMap()))
        p.statement(replace, 2, StatementSummary(setOf(x), listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(keepEdge(x)),
            MicroEdge.of(PathEdge(starSide(x), PathFact(x, listOf(h), Tail.ANY, MarkSlot.STAR), ExclusionSet.Empty))),
            emptyList(), emptyMap()))
        val m = AccessPathBase.LocalVar(0)
        val root = p.method("sa replace root", listOf(listOf(1), listOf(2), listOf(3), emptyList()), 3).key()
        p.statement(root, 1, f.summary(ZERO_KEEP,
            PathEdge(ZERO_FACT, PathFact(m, emptyList(), Tail.ANY_TAINT, mark), ExclusionSet.Empty)))
        call(f, root, 2, replace, m, x, m, backFrom = x)
        val observer = SinkRule(f.rule("sa replace observer"), 0, listOf(p.pattern(m, listOf(h), Tail.ANY, mark)), emptyList())
        return observe(f, root, 3, observer, HardRunLimitPolicy(IncreasingLimits, 5), watched = replace)
    }

    /** T22, prototype case: the native outcome (e79ecdf43). */
    @Test fun `T22 twoSourcesOneCall - the native outcome`() {
        assertEquals(Outcome("NO_DEMAND_EDGE@5", listOf("sa pair observer:C"),
            mapOf(3 to listOf("var(1).0.ANY_TAINT"), 5 to listOf("var(1).0.ANY_TAINT", "var(1).1.EXACT")),
            mapOf(1 to 2, 2 to 3, 3 to 2, 4 to 2, 5 to 0)), DriverFixtures().use(::twoSourcesOneCall))
    }

    /** T22, prototype case (copy record): the native outcome (e79ecdf43). */
    @Test fun `T22 copyCover - the native outcome`() {
        assertEquals(Outcome("NO_DEMAND_EDGE@3", listOf("sa copy observer:C"),
            mapOf(1 to listOf("var(1).0.ANY_TAINT", "var(1).1.EXACT"), 3 to listOf("var(1).0.ANY_TAINT", "var(1).2.EXACT")),
            mapOf(1 to 2, 2 to 3, 3 to 0)), DriverFixtures().use(::copyCover))
    }

    /** T22, the §I.4 per-leaf program: the native outcome (e79ecdf43). The landed code does not end this program by
     * demand (without a run limit it runs to the driver timeout; the forward runs hand off the same 2 rows), so the run
     * limit is 9. */
    @Test fun `T22 perLeaf - the native outcome`() {
        val outcome = DriverFixtures().use(::perLeaf)
        assertEquals(Outcome("RUN_LIMIT@9", listOf("sa leaf observer:C"),
            mapOf(1 to listOf("var(1).0.ANY_TAINT", "var(1).1.EXACT")) + (3..9 step 2).associateWith { listOf("var(1).0.ANY_TAINT") },
            mapOf(1 to 2, 2 to 3, 3 to 2, 4 to 3, 5 to 2, 6 to 3, 7 to 2, 8 to 3, 9 to 2)),
            outcome.copy(watched = emptyMap(), owner = emptyMap()))
    }

    /** T21 (rule HZ, the P.7 vector): in each restricted forward run `replace` holds, under its premise `arg0.MUST(★)`,
     * the NORMAL row `arg0.MUST(★)` and the DEMAND row `arg0.MAY(★)`. The CURRENT read hands off the DEMAND row (1 row);
     * HZ covers it by the NORMAL row of the same premise (0 rows), so the analysis ends by empty demand at run 3. Native
     * (e79ecdf43, run limit 5): `replace` hands off 1 row at runs 1, 3 and 5 and the analysis ends by the run limit
     * (without the limit it never ends). The report entries and the observer routes are the native ones. */
    @Test fun `T21 conductorVector - HZ drops the covered DEMAND row, the report is equal`() {
        val outcome = DriverFixtures().use(::conductorVector)
        val nativeEntries = listOf("sa replace observer:C")
        val nativeRoutes = mapOf(1 to listOf("var(0).0.ANY_TAINT"), 3 to listOf("var(0).0.ANY_TAINT"), 5 to listOf("var(0).0.ANY_TAINT"))
        assertEquals("NO_DEMAND_EDGE@3", outcome.end)
        assertEquals(nativeEntries, outcome.entries)
        assertEquals(nativeRoutes.filterKeys { it <= 3 }, outcome.routes)
        val run3 = checkNotNull(outcome.owner[3])
        assertEquals(listOf("arg(0).MUST(★) -> [arg(0).MAY(★)/D]", "arg(0).MUST(★) -> [arg(0).MUST(★)/N]"), run3.rows)
        assertEquals(listOf("arg(0).MUST(★) -> [arg(0).MAY(★)/D]"), run3.nativeRead, "The CURRENT read hands off 1 DEMAND row")
        assertEquals(emptyList(), run3.handoff, "HZ: the NORMAL row of the same premise covers it")
        // Native (e79ecdf43): `replace` hands off 1 row in each forward run and 2 in each backward run.
        val nativeWatched = mapOf(1 to 1, 2 to 2, 3 to 1, 4 to 2, 5 to 1)
        assertEquals(nativeWatched.filterKeys { it < 3 } + (3 to 0), outcome.watched,
            "Runs 1 and 2 are not forward restricted runs: HZ does not act there")
    }
}
