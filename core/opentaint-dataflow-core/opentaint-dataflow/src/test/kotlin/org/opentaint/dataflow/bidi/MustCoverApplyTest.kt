package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.SeedIndex
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.interp.CallPoint.*
import org.opentaint.dataflow.bidi.interp.StageKind.*
import org.opentaint.dataflow.bidi.store.*
import kotlin.test.*

/**
 * Rules SA1, SA3 and SA7 at the method cover point (spec/must-cover-apply-implementation.md Part I, tests T4-T10) and
 * rules SA2 and SA4 at the block cover point (tests T11-T14).
 *
 * Harness: one real [RunMethodAnalyzer] with [RunMethodCallServices] (MethodAnalysisFixtures). The caller calls
 * `callee` at instruction 1; the plan binds `arg0 -> arg0` in and `ret -> r` back (`r = var(1)`). A test plays the
 * engine order of one offer: saved replay first ([RunMethodAnalyzer.applyRecord], F1 `enterCallees`), then the current
 * publication ([RunMethodAnalyzer.applySummary], F2). The observer is the set of facts that the call stages emit
 * at the plan exit (`Cut.CALL`), with their layers.
 *
 * Native arm (no flag in the landed code): CURRENT `applySummary` never reads the record store; the landed SA reads it
 * only through `savedCoverSet`, and with an empty cover set for each leaf it takes the CURRENT whole-input
 * application (O1). So the same actor with a record store WITHOUT the cover record runs the CURRENT code path. The
 * saved replay of F1 is played with [RunMethodAnalyzer.applyRecord] in both arms, so both arms see the same saved
 * results. Both arms of each method case were also run on the parent commit e79ecdf43 (before SA): each gave the native
 * value asserted here, with and without the cover record in the store.
 *
 * Block cases (T11-T14): [loopCase] reads the saved block records in every arm, so they have no native arm in this
 * code; their native values come from running [loopCase] on the parent commit e79ecdf43 and are hard-coded.
 */
class MustCoverApplyTest {
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val r = AccessPathBase.LocalVar(1)
    private val y = AccessPathBase.LocalVar(2)

    private class Ctx(val f: MethodAnalysisFixtures) {
        val names = HashMap<Int, String>()
        fun field(name: String): Int = f.field(name).also { names[it] = name }
        val t = MarkSlot.Concrete(f.mark("T"))
        val u = MarkSlot.Concrete(f.mark("U"))
        val callee: MethodKey = f.store.key("callee")
        fun show(facts: Facts): Set<String> = f.ops.leaves(facts).map { show(it, facts.layer) }.toSet()
        fun show(p: Pattern, layer: Layer): String {
            val tail = when (p.fact.tail) { Tail.EXACT -> "$"; Tail.ANY_TAINT -> "MUST"; Tail.STAR -> "*"; Tail.ANY -> "MAY" }
            val mark = when (val m = p.fact.mark) { is MarkSlot.Concrete -> f.manager.marks.name(m.mark); is MarkSlot.Star -> "★" }
            val e = (p.exclusion as? ExclusionSet.Concrete)?.ids?.joinToString(",", "/{", "}") { names[it] ?: "$it" } ?: ""
            return "${p.fact.base}${p.fact.path.joinToString("") { "." + (names[it] ?: "$it") }}.$tail($mark)$e/${layer.name[0]}"
        }
        /** The facts the call emits at the plan exit, in emission order. */
        fun cuts(): List<Set<String>> = f.cuts.filter { it.first == Cut.CALL }.map { show(it.second) }
        fun emitted(): Set<String> = cuts().flatten().toSet()
        fun pattern(base: AccessPathBase, path: List<Int> = emptyList(), tail: Tail = Tail.EXACT, mark: MarkSlot = t,
                    exclusion: ExclusionSet = ExclusionSet.Empty) = f.pattern(base, path, tail, mark, exclusion)
        fun fact(base: AccessPathBase, path: List<Int> = emptyList(), tail: Tail = Tail.EXACT, mark: MarkSlot = t,
                 layer: Layer = Layer.NORMAL, exclusion: ExclusionSet = ExclusionSet.Empty) =
            f.fact(base, path, tail, mark, exclusion, layer)
        fun merge(vararg values: Facts): Facts = values.reduce { a, b -> f.manager.mergeAddDelta(a, b).first }
        fun initial(base: AccessPathBase, path: List<Int> = emptyList(), tail: Tail = Tail.EXACT, mark: MarkSlot = t) =
            f.manager.initial(pattern(base, path, tail, mark))
        fun record(premise: InitialAp, conclusion: Facts, direction: Direction = Direction.FORWARD) =
            Record(callee, direction, premise, conclusion)
        fun sub(added: Facts, premise: PremiseKey = f.manager.zero, zeroOnly: Boolean = false, call: Int = 1) =
            Subscription(callee, CallerRef(f.key, premise, Layer.NORMAL, f.inst(call)), added.layer, added, zeroOnly)
    }

    private fun summary(vararg edges: PathEdge): StatementSummary =
        StatementSummary(edges.map { it.from.base }.toSet(), edges.map(MicroEdge::of), emptyMap())

    /** The call plan of the harness; the ALIASES stage is the one of JIRCallPlanBuilder :139 (Guard.MemoryEffect). */
    private fun plan(c: Ctx, bindBack: StatementSummary = summary(starEdge(ret, emptyList(), r, emptyList())),
                     aliases: StatementSummary? = null): CallPlan {
        val stages = arrayListOf<CallStage>(
            CallStage.Edges(BEFORE, BOUND, BIND_IN, summary(keepEdge(x), ZERO_KEEP)),
            CallStage.Actions(BOUND, ADDED, emptyList()),
            CallStage.Callees(ADDED, RETURNED, listOf(c.callee)),
            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, bindBack))
        if (aliases != null) stages += CallStage.Edges(REWRITTEN, AFTER, ALIASES, aliases, Guard.MemoryEffect)
        return CallPlan(setOf(x, ret), stages, emptyList(), BEFORE, AFTER)
    }

    private fun actor(c: Ctx, records: List<Record>, index: Int = 5, demand: DemandStore? = null): RunMethodAnalyzer {
        val store = PersistentRecordStore(c.f.manager)
        records.forEach(store::add)
        return c.f.core(RunConfig(index, maxOf(1, index - 1),
            if (index == 1) null else demand ?: DemandStore.Builder(c.f.manager).build(),
            store, SeedIndex.EMPTY, listOf(c.f.key)),
            MethodLocalServicesFactory(::RunMethodLocalServices), MethodCallServicesFactory(::RunMethodCallServices))
    }

    /** One offer in engine order: the saved results resume first (F1), then each current publication (F2). */
    private fun offer(c: Ctx, coverInStore: Boolean, saved: List<Record>, sub: Subscription, vararg pubs: Publication,
                      index: Int = 5): Set<String> {
        val actor = actor(c, if (coverInStore) saved else emptyList(), index)
        for (record in saved) actor.applyRecord(sub, record)
        for (pub in pubs) actor.applySummary(sub, pub, 0)
        return c.emitted()
    }

    /** Both arms of one case on fresh fixtures: (native, landed). */
    private fun arms(body: (Ctx, Boolean) -> Set<String>): Pair<Set<String>, Set<String>> {
        val native = MethodAnalysisFixtures().use { body(Ctx(it), false) }
        val landed = MethodAnalysisFixtures().use { body(Ctx(it), true) }
        return native to landed
    }

    @Test fun `SA1 a saved cover for U keeps the singleton kind for both U and T`() {
        for (protectT in listOf(false, true)) MethodAnalysisFixtures().use { f ->
            val c = Ctx(f)
            f.call(1, plan(c))
            val saved = c.record(c.initial(x, mark = c.u), c.fact(y, mark = c.u))
            val store = PersistentRecordStore(f.manager).apply { add(saved) }
            val lookups = ArrayList<Pattern>()
            val counted = object : RecordStore by store.view() {
                override fun view(): RecordStore = this
                override fun byEntry(method: MethodKey, addedFact: Pattern): Sequence<Record> {
                    lookups += addedFact
                    return store.byEntry(method, addedFact)
                }
            }
            val actor = f.core(RunConfig(5, 4, DemandStore.Builder(f.manager).build(),
                counted, SeedIndex.EMPTY, listOf(f.key)), MethodLocalServicesFactory(::RunMethodLocalServices),
                MethodCallServicesFactory(::RunMethodCallServices))
            fun any(base: AccessPathBase, mark: MarkSlot, kind: AnyKind = AnyKind.RO) =
                f.manager.factsOf(PathFact(base, emptyList(), Tail.ANY, mark), ExclusionSet.Empty, Layer.DEMAND, kind)
            val row = Publication(c.initial(x, tail = Tail.STAR, mark = MarkSlot.STAR), any(ret, MarkSlot.STAR))
            fun input(kind: AnyKind): TaintTree {
                val t = any(x, c.t, kind) as TaintTree
                val both = c.merge(t, any(x, c.u, kind)) as TaintTree
                return if (protectT) both.withProtection(t.root) else both
            }
            val combined = input(AnyKind.RO)
            val t = (any(x, c.t) as TaintTree).withProtection(combined.nonSubsumable)
            val u = any(x, c.u)
            actor.applyRecord(c.sub(combined), saved)
            fun live(vararg inputs: Facts): Set<Triple<MarkSlot, AnyKind, Boolean>> {
                val first = f.cuts.size
                for (value in inputs) actor.applySummary(c.sub(value), row, 0)
                return f.cuts.drop(first).filter { it.first == Cut.CALL }.flatMap { (_, result) ->
                    val packet = assertIs<TaintTree>(result)
                    assertEquals(r, packet.base)
                    assertEquals(Layer.DEMAND, packet.layer)
                    f.ops.leaves(packet).map { Triple(it.fact.mark, packet.leafKind(it), packet.protectionClass()) }
                }.toSet()
            }
            val expected = setOf(Triple<MarkSlot, AnyKind, Boolean>(c.t, AnyKind.RO, protectT),
                Triple(c.u, AnyKind.RW, false))
            assertEquals(expected, live(t) + live(u))
            assertEquals(expected, live(u, t))
            assertEquals(expected, live(combined))
            assertEquals(expected, live(t, combined, u))
            assertEquals(expected.map { it.copy(second = AnyKind.RW) }.toSet(), live(input(AnyKind.RW)))
            // SA3 uses its original RW keys for both RO and RW inputs. Each scalar needs one lookup.
            assertEquals(f.ops.leaves(t).toList() + f.ops.leaves(u).toList(), lookups)
        }
    }

    /** T4: ZERO caller premise, one leaf `arg0.MUST`, the saved record gives `ret.MUST`, the current DEMAND reply is
     * `ret.g.MAY`. SA removes the reply; the NORMAL result of the saved record is the same in both arms. */
    @Test fun `T4 methodReplyCovered - the covered DEMAND reply is removed, the NORMAL results do not change`() {
        val (native, landed) = arms { c, sa ->
            val g = c.field("g")
            c.f.call(1, plan(c))
            val j = c.initial(x, tail = Tail.ANY_TAINT)
            val saved = c.record(j, c.fact(ret, tail = Tail.ANY_TAINT))
            offer(c, sa, listOf(saved), c.sub(c.fact(x, tail = Tail.ANY_TAINT)),
                Publication(j, c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND)))
        }
        assertEquals(setOf("var(1).MUST(T)/N", "var(1).g.MAY(T)/D"), native)
        assertEquals(setOf("var(1).MUST(T)/N"), landed)
    }

    /** T5: a reply with a covered leaf and an uncovered leaf; only the uncovered leaf resumes. Two forms: a MUST
     * cover below which one MAY leaf lies (`ret.f.MUST` covers `ret.f.g.MAY`, not `ret.h.MAY`), and an EXACT cover of
     * the same EXACT leaf (`ret.f.$` covers `ret.f.$`, not `ret.h.$`). */
    @Test fun `T5 methodReplyReduced - only the uncovered leaf of a reply resumes`() {
        val (nativeMay, landedMay) = arms { c, sa ->
            val ff = c.field("f"); val g = c.field("g"); val h = c.field("h")
            c.f.call(1, plan(c))
            val j = c.initial(x, tail = Tail.ANY_TAINT)
            val saved = c.record(j, c.fact(ret, listOf(ff), Tail.ANY_TAINT))
            offer(c, sa, listOf(saved), c.sub(c.fact(x, tail = Tail.ANY_TAINT)), Publication(j, c.merge(
                c.fact(ret, listOf(ff, g), Tail.ANY, layer = Layer.DEMAND), c.fact(ret, listOf(h), Tail.ANY, layer = Layer.DEMAND))))
        }
        assertEquals(setOf("var(1).f.MUST(T)/N", "var(1).f.g.MAY(T)/D", "var(1).h.MAY(T)/D"), nativeMay)
        assertEquals(setOf("var(1).f.MUST(T)/N", "var(1).h.MAY(T)/D"), landedMay)

        val (nativeExact, landedExact) = arms { c, sa ->
            val ff = c.field("f"); val h = c.field("h")
            c.f.call(1, plan(c))
            val j = c.initial(x)
            val saved = c.record(j, c.fact(ret, listOf(ff)))
            offer(c, sa, listOf(saved), c.sub(c.fact(x)), Publication(j, c.merge(
                c.fact(ret, listOf(ff), layer = Layer.DEMAND), c.fact(ret, listOf(h), layer = Layer.DEMAND))))
        }
        assertEquals(setOf("var(1).f.$(T)/N", "var(1).f.$(T)/D", "var(1).h.$(T)/D"), nativeExact)
        assertEquals(setOf("var(1).f.$(T)/N", "var(1).h.$(T)/D"), landedExact)
    }

    /** T6: T4 under a non-ZERO caller premise P. SA does not act (SA5): the reply resumes as natively. The caller
     * maps the reply to its own `ret`, so at its exit the store holds, under P, the NORMAL row `ret.MUST` and the
     * DEMAND row `ret.g.MAY`; rule HZ leaves the DEMAND row out of the forward hand-off read. The store keeps both
     * rows (HZ2). Native hand-off = the CURRENT read `all().filter(selectedForHandoff)` (RunSummaries.kt, before HZ). */
    @Test fun `T6 methodNonZeroUnchanged - the reply resumes and HZ leaves its exit row out`() {
        val (native, landed) = arms { c, sa ->
            val g = c.field("g")
            c.f.call(1, plan(c))
            val callerPremise = c.f.manager.initial(c.pattern(AccessPathBase.Argument(3), mark = c.u))
            val j = c.initial(x, tail = Tail.ANY_TAINT)
            val saved = c.record(j, c.fact(ret, tail = Tail.ANY_TAINT))
            offer(c, sa, listOf(saved), c.sub(c.fact(x, tail = Tail.ANY_TAINT), premise = callerPremise),
                Publication(j, c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND)))
        }
        assertEquals(setOf("var(1).MUST(T)/N", "var(1).g.MAY(T)/D"), native)
        assertEquals(native, landed)

        MethodAnalysisFixtures().use { f ->
            val c = Ctx(f)
            val g = c.field("g")
            c.f.call(1, plan(c, bindBack = summary(starEdge(ret, emptyList(), ret, emptyList()))))
            val callerPattern = c.pattern(AccessPathBase.Argument(3), mark = c.u)
            val callerPremise = f.manager.initial(callerPattern)
            val demand = DemandStore.Builder(f.manager).apply {
                add(f.key, DemandPattern(callerPattern, c.pattern(ret, tail = Tail.ANY)))
            }.build()
            val j = c.initial(x, tail = Tail.ANY_TAINT)
            val saved = c.record(j, c.fact(ret, tail = Tail.ANY_TAINT))
            val actor = actor(c, listOf(saved), demand = demand)
            f.submitRestricted(actor, c.fact(AccessPathBase.Argument(3), mark = c.u))
            f.drain(actor)
            val sub = c.sub(c.fact(x, tail = Tail.ANY_TAINT), premise = callerPremise)
            actor.applyRecord(sub, saved)
            actor.applySummary(sub, Publication(j, c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND)), 0)
            f.drain(actor)
            val rows = actor.summaries.all().filter { it.first === callerPremise || it.first == callerPremise }
                .map { c.show(it.second) }.toList()
            val nativeHandoff = actor.summaries.all()
                .filter { (p, facts) -> selectedForHandoff(p, facts.layer, Direction.FORWARD) }.map { c.show(it.second) }.toList()
            val handoff = actor.summaries.demandEdges(Direction.FORWARD).map { c.show(it.second) }.toList()
            val message = "rows=$rows nativeHandoff=$nativeHandoff handoff=$handoff"
            assertEquals(setOf("ret.MUST(T)/N", "ret.g.MAY(T)/D"), rows.flatten().toSet(), message)
            assertEquals(listOf(setOf("ret.g.MAY(T)/D")), nativeHandoff, message)
            assertEquals(emptyList(), handoff, message)
        }
    }

    /** T7: the §I.4 per-leaf example. One input tree {A = `arg0.MUST` (source 1), B = `arg0.f.$` (source 2)} under
     * ZERO. Saved R1 `arg0.* -> ret.*` (a copy): cover `ret.MUST` for A, `ret.f.$` for B. Current R2
     * `arg0.f.* -> ret.g.MAY` (DEMAND): the same reply `ret.g.MAY` for A and for B. SA per leaf removes the reply of
     * A (its own MUST cover) and keeps the reply of B, so source 2 still reaches `r.g` through `r.g.MAY` and source 1
     * through `r.MUST`. The merged form (prototype) would remove the reply of B too (Lean `Vec.merged_loses_pair`). */
    @Test fun `T7 mustLeafDoesNotCoverOtherLeaf - the reply of A is removed, the reply of B stays`() {
        fun case(leaves: String) = arms { c, sa ->
            val ff = c.field("f"); val g = c.field("g")
            c.f.call(1, plan(c))
            val a = c.fact(x, tail = Tail.ANY_TAINT)
            val b = c.fact(x, listOf(ff))
            val input = when (leaves) { "A" -> a; "B" -> b; else -> c.merge(a, b) }
            assertEquals(if (leaves == "AB") 2 else 1, c.f.ops.leaves(input).count())
            val r1 = c.record(c.initial(x, tail = Tail.STAR, mark = MarkSlot.STAR), c.fact(ret, tail = Tail.STAR, mark = MarkSlot.STAR))
            offer(c, sa, listOf(r1), c.sub(input), Publication(c.initial(x, listOf(ff), Tail.STAR),
                c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND)))
        }
        val (nativeA, landedA) = case("A")
        assertEquals(setOf("var(1).MUST(T)/N", "var(1).g.MAY(T)/D"), nativeA)
        assertEquals(setOf("var(1).MUST(T)/N"), landedA, "Leaf A: its own MUST cover removes its reply")
        val (nativeB, landedB) = case("B")
        assertEquals(setOf("var(1).f.$(T)/N", "var(1).g.MAY(T)/D"), nativeB)
        assertEquals(nativeB, landedB, "Leaf B: ret.f.\$ does not cover ret.g.MAY; the reply stays")
        val (nativeAB, landedAB) = case("AB")
        assertEquals(setOf("var(1).MUST(T)/N", "var(1).f.$(T)/N", "var(1).g.MAY(T)/D"), nativeAB)
        assertEquals(nativeAB, landedAB, "One input tree {A, B}: the reply of B reaches r.g (source 2); r.MUST carries source 1")
    }

    /** T8 (A-LEAF): with no cover, the union of the per-leaf applications equals the CURRENT whole-input application,
     * for each input and publication of the fixture. Three values per case: (a) native, the whole input on an actor
     * without records; (b) landed with a cover set that covers nothing (records `arg0.* -> ret.k.$` for each mark,
     * so `applyPerLeaf` takes its per-leaf branch and `coverReplies` removes nothing); (c) the union of single-leaf
     * offers on a native actor. */
    @Test fun `T8 perLeafEqualsWholeInput - the per-leaf branch equals the CURRENT whole-input application`() {
        var nonEmpty = 0
        for (inputCase in 0 until 4) for (pubCase in 0 until 4) {
            val values = (0 until 3).map { arm -> MethodAnalysisFixtures().use { f ->
                val c = Ctx(f)
                val ff = c.field("f"); val g = c.field("g"); val h = c.field("h"); val k = c.field("k")
                c.f.call(1, plan(c))
                val input = when (inputCase) {
                    0 -> c.merge(c.fact(x, tail = Tail.ANY_TAINT), c.fact(x, listOf(ff)))
                    1 -> c.merge(c.fact(x), c.fact(x, listOf(ff)), c.fact(x, listOf(g)))
                    2 -> c.merge(c.fact(x, tail = Tail.ANY_TAINT, exclusion = ExclusionSet.of(ff)),
                        c.fact(x, tail = Tail.ANY_TAINT, mark = c.u, exclusion = ExclusionSet.of(ff)))
                    else -> c.merge(c.fact(x, listOf(ff)), c.fact(x, listOf(g), mark = c.u))
                }
                val pub = when (pubCase) {
                    0 -> Publication(c.initial(x, listOf(ff), Tail.STAR), c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND))
                    1 -> Publication(c.initial(x, tail = Tail.STAR), c.fact(ret, tail = Tail.STAR, layer = Layer.DEMAND))
                    2 -> Publication(c.initial(x), c.fact(ret, tail = Tail.ANY, layer = Layer.DEMAND))
                    else -> Publication(c.initial(x, tail = Tail.STAR, mark = MarkSlot.STAR),
                        c.fact(ret, listOf(h), Tail.ANY, MarkSlot.STAR, layer = Layer.DEMAND))
                }
                val nonCovering = listOf(
                    c.record(c.initial(x, tail = Tail.STAR, mark = MarkSlot.STAR), c.fact(ret, listOf(k), Tail.STAR, MarkSlot.STAR)))
                when (arm) {
                    0 -> { actor(c, emptyList()).applySummary(c.sub(input), pub, 0); c.emitted() }
                    1 -> {
                        // The cover set of a leaf is not empty: the same record resumes a result on this input.
                        val probe = MethodAnalysisFixtures().use { pf ->
                            val pc = Ctx(pf); pc.field("f"); pc.field("g"); pc.field("h"); pc.field("k")
                            pf.call(1, plan(pc))
                            val a = actor(pc, emptyList())
                            for (rec in nonCovering) a.applyRecord(pc.sub(input), rec)
                            pc.emitted()
                        }
                        assertTrue(probe.isNotEmpty(), "case $inputCase/$pubCase: the non-covering records apply")
                        actor(c, nonCovering).applySummary(c.sub(input), pub, 0); c.emitted()
                    }
                    else -> {
                        val a = actor(c, emptyList())
                        for (leaf in annotatedLoopScalars(c.f.ops, input).toList()) a.applySummary(c.sub(leaf), pub, 0)
                        c.emitted()
                    }
                }
            } }
            val message = "input $inputCase, publication $pubCase: native=${values[0]} perLeafBranch=${values[1]} union=${values[2]}"
            assertEquals(values[0], values[1], message)
            assertEquals(values[0], values[2], message)
            if (values[0].isNotEmpty()) nonEmpty++
        }
        assertTrue(nonEmpty >= 8, "Most cases apply ($nonEmpty of 16)")
    }

    /** T9: the cases that SA does not change (SA5). Each case has a cover record in the store that would remove the
     * reply in a forward restricted run under ZERO (T4); here the reply resumes as natively. */
    @Test fun `T9 unchangedCases - protected reply, zero-only offer, run 1 and a backward run`() {
        // A protected reply (nonSubsumable != null) is never covered.
        val (nativeProtected, landedProtected) = arms { c, sa ->
            val g = c.field("g")
            c.f.call(1, plan(c))
            val j = c.initial(x, tail = Tail.ANY_TAINT)
            val reply = c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND) as TaintTree
            offer(c, sa, listOf(c.record(j, c.fact(ret, tail = Tail.ANY_TAINT))), c.sub(c.fact(x, tail = Tail.ANY_TAINT)),
                Publication(j, reply.withProtection(reply.root)))
        }
        assertEquals(setOf("var(1).MUST(T)/N", "var(1).g.MAY(T)/D"), nativeProtected)
        assertEquals(nativeProtected, landedProtected)

        // A zero-only offer: the CURRENT zero-only branch resumes the conclusion as it is (no saved replay there).
        val (nativeZero, landedZero) = arms { c, sa ->
            val g = c.field("g")
            c.f.call(1, plan(c))
            val actor = actor(c, if (sa) listOf(c.record(c.f.manager.zero, c.fact(ret, tail = Tail.ANY_TAINT))) else emptyList())
            actor.applySummary(c.sub(Reach.NORMAL, zeroOnly = true),
                Publication(c.f.manager.zero, c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND)), 0)
            c.emitted()
        }
        assertEquals(setOf("var(1).g.MAY(T)/D"), nativeZero)
        assertEquals(nativeZero, landedZero)

        // Run 1 (not restricted): the premises are abstract (`arg0.*`); the saved copy `arg0.* -> ret.*` gives `ret.MUST(T)`.
        val (nativeRun1, landedRun1) = arms { c, sa ->
            val g = c.field("g")
            c.f.call(1, plan(c))
            val j = c.initial(x, tail = Tail.STAR, mark = MarkSlot.STAR)
            offer(c, sa, listOf(c.record(j, c.fact(ret, tail = Tail.STAR, mark = MarkSlot.STAR))), c.sub(c.fact(x, tail = Tail.ANY_TAINT)),
                Publication(j, c.fact(ret, listOf(g), Tail.ANY, MarkSlot.STAR, layer = Layer.DEMAND)), index = 1)
        }
        assertTrue(nativeRun1.contains("var(1).g.MAY(T)/D"), "$nativeRun1")
        assertEquals(nativeRun1, landedRun1)

        // A backward run: the offer is at the callee exit (`ret`), the reply at its entry (`arg0`), the plan is reversed.
        val (nativeBackward, landedBackward) = arms { c, sa ->
            val g = c.field("g")
            c.f.call(1, plan(c))
            val j = c.initial(ret)
            val saved = c.record(j, c.fact(x), Direction.BACKWARD)
            val actor = actor(c, if (sa) listOf(saved) else emptyList(), index = 4)
            actor.applySummary(c.sub(c.fact(ret)), Publication(j, c.fact(x, layer = Layer.DEMAND)), 0)
            c.emitted()
        }
        assertEquals(setOf("arg(0).$(T)/D"), nativeBackward)
        assertEquals(nativeBackward, landedBackward)
    }

    /** T9, the PremiseSet reply: an ND publication joins two offers of one call (members `arg0.$/T` and `arg1.$/U`);
     * SA does not act on it (`ndMatch` :661). */
    @Test fun `T9 unchangedCases - PremiseSet reply`() {
        val (native, landed) = arms { c, sa ->
            val g = c.field("g")
            val a1 = AccessPathBase.Argument(1)
            c.f.call(1, CallPlan(setOf(x, a1, ret), listOf(
                CallStage.Edges(BEFORE, BOUND, BIND_IN, summary(keepEdge(x), keepEdge(a1), ZERO_KEEP)),
                CallStage.Actions(BOUND, ADDED, emptyList()),
                CallStage.Callees(ADDED, RETURNED, listOf(c.callee)),
                CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
                CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, summary(starEdge(ret, emptyList(), r, emptyList())))),
                emptyList(), BEFORE, AFTER))
            val m0 = c.initial(x); val m1 = c.initial(a1, mark = c.u)
            val saved = c.record(m0, c.fact(ret, tail = Tail.ANY_TAINT))
            val actor = actor(c, if (sa) listOf(saved) else emptyList())
            val premise = c.f.manager.premiseOf(listOf(m0, m1))
            val pub = Publication(premise, c.fact(ret, listOf(g), Tail.ANY, layer = Layer.DEMAND))
            actor.applySummary(c.sub(c.fact(x)), pub, 0)
            actor.applySummary(c.sub(c.fact(a1, mark = c.u)), pub, 1)
            c.emitted()
        }
        assertEquals(setOf("var(1).g.MAY(T)/D"), native)
        assertEquals(native, landed)
    }

    /** T10 (SA7, the §I.4 example): `x.MUST` under ZERO; `y` aliases `x`; the callee writes `x.g`. Saved record
     * `arg0 -> arg0.MUST` is an identity (resumed with identityCandidate = true, so the ALIASES guard stops it); the
     * current replies `x.g.MAY` and `x.h.MAY` are DEMAND (they pass the guard). Native after ALIASES: `y.g.MAY`,
     * `y.h.MAY` (DEMAND). SA + SA7: both replies are removed by the identity cover `x.MUST`, which goes to the
     * ALIASES stage once more with the flag false: `y.MUST` (NORMAL), once for the two replies (O3). */
    @Test fun `T10 identityCoverPassesAliases - the used identity cover passes ALIASES once`() {
        fun yCuts(c: Ctx): List<Set<String>> = c.cuts().map { s -> s.filter { it.startsWith("var(2)") }.toSet() }.filter { it.isNotEmpty() }
        var nativeY: List<Set<String>> = emptyList(); var landedY: List<Set<String>> = emptyList()
        val (native, landed) = arms { c, sa ->
            val g = c.field("g"); val h = c.field("h")
            c.f.call(1, plan(c, bindBack = summary(keepEdge(x)), aliases = summary(starEdge(x, emptyList(), y, emptyList()))))
            val j = c.initial(x, tail = Tail.ANY_TAINT)
            val identity = c.record(j, c.fact(x, tail = Tail.ANY_TAINT))
            offer(c, sa, listOf(identity), c.sub(c.fact(x, tail = Tail.ANY_TAINT)),
                Publication(j, c.fact(x, listOf(g), Tail.ANY, layer = Layer.DEMAND)),
                Publication(j, c.fact(x, listOf(h), Tail.ANY, layer = Layer.DEMAND)))
                .also { if (sa) landedY = yCuts(c) else nativeY = yCuts(c) }
        }
        assertEquals(setOf("arg(0).MUST(T)/N", "arg(0).g.MAY(T)/D", "arg(0).h.MAY(T)/D", "var(2).g.MAY(T)/D",
            "var(2).h.MAY(T)/D"), native)
        assertEquals(setOf("arg(0).MUST(T)/N", "var(2).MUST(T)/N"), landed)
        assertEquals(listOf(setOf("var(2).g.MAY(T)/D"), setOf("var(2).h.MAY(T)/D")), nativeY)
        assertEquals(listOf(setOf("var(2).MUST(T)/N")), landedY, "The ALIASES stage gets the cover once (O3)")
    }

    private enum class Loop { COVERED, OTHER_EXIT, OTHER_LEAF, GATE_ON, NON_ZERO }

    /** What a block case observes: the local inputs of each child scope (`Z:` or `P:` = the link premise is ZERO or
     * not) and the root summary rows of the method. */
    private data class BlockOutcome(val inputs: Map<String, Set<String>>, val root: Set<String>)

    /**
     * The loop program of T11-T14: `x = source(); while (choose()) { keep(x); x.[any] = may(x) }; return x`.
     * Nodes 0 -> 1 -> 2 (the loop head), 2 -> 3 (the body) -> 2, 2 -> 4 (`ret = x`) -> 5 (the normal exit). The blocks
     * are `before` (entry `entry`), `loop` (entries `input` and `repeat`) and `after` (entry `leave`). The body has a
     * keep edge and the MAY edge `x.* -> x.[any]` ([Loop.GATE_ON]: `x.* -> x.f.[any]`), so in a restricted forward run
     * each loop scope completes at `repeat` and at `leave` with the NORMAL `x.MUST(T)` and a current DEMAND value
     * `x.MAY(T)`.
     *
     * The run is forward and restricted (run 5) and reads saved block records (the store of an earlier barrier):
     * `before@entry -> input`: ZERO -> `x.MUST(★)` ([Loop.NON_ZERO]: `arg0.* -> x.MUST(★)` under the input
     * `arg0` of the method); `loop@{input, repeat} -> {repeat, leave}`: `x.* -> x.*` (a copy; the row gate is off) —
     * [Loop.OTHER_EXIT]: exit `leave` only; [Loop.GATE_ON]: `x.* -> x.f.*` (the row grows the loop field length, the
     * gate is on); `after@leave -> exit`: `x.* -> ret.*`. [Loop.OTHER_LEAF] adds a second input leaf `x.g.$(T)`. The
     * local demand rows ask for `x.[any]` at each loop entry and exit, the method row for `ret.[any]`.
     */
    private fun loopCase(variant: Loop): BlockOutcome = MethodAnalysisFixtures(
        listOf(listOf(1), listOf(2), listOf(3, 4), listOf(2), listOf(5), emptyList(), emptyList()),
        normalExit = 5, exceptionalExit = 6).use { f ->
        val c = Ctx(f)
        val xv = AccessPathBase.LocalVar(0)
        val pv = AccessPathBase.Argument(0)
        val ff = c.field("f"); val g = c.field("g")
        f.statement(3, StatementSummary(setOf(xv), listOf(MicroEdge.of(keepEdge(xv)), MicroEdge.of(PathEdge(starSide(xv),
            PathFact(xv, if (variant == Loop.GATE_ON) listOf(ff) else emptyList(), Tail.ANY, MarkSlot.STAR), ExclusionSet.Empty))), emptyMap()))
        f.statement(4, MicroEdgeBuilder().apply { move(ret, xv) }.build())
        val layout = f.contexts.blockLayout(f.key)
        val tree = layout[layout.root]
        val before = checkNotNull(tree.before); val loop = checkNotNull(tree.loop); val after = checkNotNull(tree.after)
        val entry = org.opentaint.dataflow.graph.PortId.ROOT_ENTRY
        val exit = org.opentaint.dataflow.graph.PortId.ROOT_EXIT
        val input = checkNotNull(layout.port(1, 2)).id
        val repeat = checkNotNull(layout.port(3, 2)).id
        val leave = checkNotNull(layout.normalExitForRoute(checkNotNull(layout.port(2, 4)).id)).id
        val names = mapOf(input to "input", repeat to "repeat", leave to "leave")
        fun scopeName(s: BlockScope) =
            (when (s.block) { before -> "before"; loop -> "loop"; after -> "after"; else -> "${s.block}" }) + "@" + (names[s.entry] ?: "${s.entry}")
        fun flow(base: AccessPathBase, path: List<Int> = emptyList()) = f.pattern(base, path, Tail.STAR, MarkSlot.STAR)
        fun flowFact(base: AccessPathBase, path: List<Int> = emptyList(), tail: Tail = Tail.STAR) = f.fact(base, path, tail, MarkSlot.STAR)
        val records = PersistentRecordStore(f.manager)
        fun save(scope: BlockScope, to: org.opentaint.dataflow.graph.PortId, premise: Pattern, conclusion: Facts) =
            records.add(Record(f.key, Direction.FORWARD, f.manager.initial(premise), conclusion, scope, to))
        if (variant == Loop.NON_ZERO) save(BlockScope(before, entry), input, flow(pv), flowFact(xv, tail = Tail.ANY_TAINT))
        else save(BlockScope(before, entry), input, f.manager.zero.toPattern(),
            if (variant == Loop.OTHER_LEAF) c.merge(c.fact(xv, tail = Tail.ANY_TAINT), c.fact(xv, listOf(g)))
            else c.fact(xv, tail = Tail.ANY_TAINT))
        for (from in listOf(input, repeat)) for (to in if (variant == Loop.OTHER_EXIT) listOf(leave) else listOf(repeat, leave))
            save(BlockScope(loop, from), to, flow(xv), flowFact(xv, if (variant == Loop.GATE_ON) listOf(ff) else emptyList()))
        save(BlockScope(after, leave), exit, flow(xv), flowFact(ret))
        fun may(base: AccessPathBase) = c.pattern(base, tail = Tail.ANY)
        val demand = DemandStore.Builder(f.manager).apply {
            if (variant == Loop.NON_ZERO) add(f.key, DemandPattern(c.pattern(pv, tail = Tail.STAR), may(ret)))
            else add(f.key, PairedDemand(DemandEntry.Zero, DemandExit.Data(may(ret))))
            for (from in listOf(input, repeat)) for (to in listOf(repeat, leave))
                add(f.key, BlockScope(loop, from), to, DemandPattern(may(xv), may(xv)))
        }.build()
        val actor = f.core(RunConfig(5, 4, demand, records, SeedIndex.EMPTY, listOf(f.key)))
        if (variant == Loop.NON_ZERO) f.submitRestricted(actor, c.fact(pv, tail = Tail.ANY_TAINT)) else f.submitRestricted(actor, Reach.NORMAL)
        f.drain(actor)
        val runtime = checkNotNull(actor.blockRuntime)
        val inputs = sortedMapOf<String, MutableSet<String>>()
        for ((scope, _) in runtime.states()) if (scope != BlockScope.ROOT) runtime.forEachLocalInput(scope) { link, value ->
            inputs.getOrPut(scopeName(scope), ::sortedSetOf) += c.show(value).map { "${if (link.original.isZero) "Z" else "P"}:$it" }
        }
        BlockOutcome(inputs, actor.summaries.all().flatMap { c.show(it.second) }.toSortedSet())
    }

    /** T11 (SA2): ZERO link premise, one input leaf `x.MUST(T)`. The saved loop records give `x.MUST(T)` (gate off) at
     * `repeat` and at `leave`; SA2 removes the current DEMAND value `x.MAY(T)` at the loop completions, so the `repeat`
     * scope gets no DEMAND input and the method has no DEMAND row `ret.MAY(T)`. The NORMAL values do not change.
     * Native: running [loopCase] on the parent commit e79ecdf43 gives [nativeCovered]. */
    @Test fun `T11 blockRowCovered - the covered DEMAND loop value is removed at the completion`() {
        val landed = loopCase(Loop.COVERED)
        assertEquals(BlockOutcome(mapOf("loop@input" to setOf("Z:var(0).MUST(T)/N"), "loop@repeat" to setOf("Z:var(0).MUST(T)/N")),
            setOf("ret.MUST(T)/N")), landed)
        assertEquals(nativeCovered.inputs.mapValues { (_, v) -> v - "Z:var(0).MAY(T)/D" }, landed.inputs)
        assertEquals(nativeCovered.root - "ret.MAY(T)/D", landed.root)
    }

    /** The native (e79ecdf43) outcome of [Loop.COVERED]; it is also the native and the landed outcome of
     * [Loop.OTHER_EXIT]. */
    private val nativeCovered = BlockOutcome(mapOf("loop@input" to setOf("Z:var(0).MUST(T)/N"),
        "loop@repeat" to setOf("Z:var(0).MAY(T)/D", "Z:var(0).MUST(T)/N")), setOf("ret.MAY(T)/D", "ret.MUST(T)/N"))

    /** T12 (SA4): the cover set is per exit and per input leaf. (a) [Loop.OTHER_EXIT]: the saved loop records reach only
     * `leave`; the DEMAND value at `repeat` stays although the cover at `leave` would cover it. (b) [Loop.OTHER_LEAF]:
     * a second input leaf `x.g.$(T)` has its own saved values (`x.g.$`), which cover only `x.g.$`; the DEMAND value
     * `x.MAY(T)` of that leaf stays although the saved `x.MUST(T)` of the other leaf would cover it. Both outcomes equal
     * the native ones (e79ecdf43). */
    @Test fun `T12 blockCoverPerExitAndLeaf - a cover at another exit or of another leaf does not remove the value`() {
        assertEquals(nativeCovered, loopCase(Loop.OTHER_EXIT))
        assertEquals(BlockOutcome(mapOf("loop@input" to setOf("Z:var(0).MUST(T)/N", "Z:var(0).g.$(T)/N"),
            "loop@repeat" to setOf("Z:var(0).MAY(T)/D", "Z:var(0).MUST(T)/N", "Z:var(0).g.$(T)/N")),
            setOf("ret.MAY(T)/D", "ret.MUST(T)/N", "ret.g.$(T)/N")), loopCase(Loop.OTHER_LEAF))
    }

    /** T13 (SA4): the saved loop records grow the loop field length (`x.* -> x.f.*`, gate on); their value `x.f.MUST(T)`
     * is not a cover, so the current DEMAND value `x.f.MAY(T)` stays. Equal to the native outcome (e79ecdf43). */
    @Test fun `T13 blockGateOnCoverNotUsed - a gate-on saved value does not cover`() {
        assertEquals(BlockOutcome(mapOf("loop@input" to setOf("Z:var(0).MUST(T)/N"),
            "loop@repeat" to setOf("Z:var(0).MUST(T)/N", "Z:var(0).f.MAY(T)/D", "Z:var(0).f.MUST(T)/N")),
            setOf("ret.MUST(T)/N", "ret.f.MAY(T)/D")), loopCase(Loop.GATE_ON))
    }

    /** T14 (SA5 for blocks): as T11, but the link premise is the method input `arg0` (non-ZERO); SA2 does not act and
     * the DEMAND value at `repeat` stays. Equal to the native outcome (e79ecdf43). */
    @Test fun `T14 blockNonZeroUnchanged - a non-ZERO link premise keeps its DEMAND value`() {
        assertEquals(BlockOutcome(mapOf("loop@input" to setOf("P:var(0).MUST(T)/N"),
            "loop@repeat" to setOf("P:var(0).MAY(T)/D", "P:var(0).MUST(T)/N")),
            setOf("ret.MAY(T)/D", "ret.MUST(T)/N")), loopCase(Loop.NON_ZERO))
    }
}
