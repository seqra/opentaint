package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.engine.decode
import org.junit.jupiter.api.Disabled
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.Accessor
import org.opentaint.dataflow.ap.ifds.ElementAccessor
import org.opentaint.dataflow.ap.ifds.FactTypeChecker
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.NeutralRelationBatch
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.AddedFactAccumulator
import org.opentaint.dataflow.bidi.store.CallerInputValues
import org.opentaint.dataflow.bidi.store.CallerRef
import org.opentaint.dataflow.bidi.store.DiagonalRelations
import org.opentaint.dataflow.bidi.store.MethodEdgeStore
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/**
 * T-TRANSPORT and the creation kinds of the `[any]` kinds (spec/any-kinds.md §1, §3.3; implementation proposal
 * §I.3, §II.2, §II.3, §V.2). Each expected kind comes from a spec row or a Lean definition (`stepKind`, `cutKind`,
 * `restrictNew`). No expected value comes from the output of the code.
 *
 * Notation in the test names: a rule id of the spec (TR1, CT4, CL10, ...) or a transport site of §I.3 (rule K: the site
 * keeps the kind of the source tree; rule C: the site computes the spec kind; rule R: the site gives RW).
 */
class AnyKindTransportTest {
    private val fx = StoreFixtures()
    private val m = fx.manager
    private val ops = ApOps(m)
    private val x = AccessPathBase.Argument(0)
    private val z = AccessPathBase.Argument(1)
    private val y = AccessPathBase.Return
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val element = m.accessors.index(ElementAccessor)
    private val t = fx.mark("T")
    private val u = fx.mark("U")
    private val mt = MarkSlot.Concrete(t)
    private val star = MarkSlot.STAR
    private val none = ExclusionSet.Empty
    private val forward = ApMode(false, Direction.FORWARD, Int.MAX_VALUE)
    private val backward = ApMode(false, Direction.BACKWARD, Int.MAX_VALUE)
    private val run1 = ApMode(true, Direction.FORWARD, Int.MAX_VALUE)
    private val RO = AnyKind.RO
    private val WO = AnyKind.WO
    private val RW = AnyKind.RW

    private fun ex(vararg ids: Int): ExclusionSet = ExclusionSet.of(ids)
    private fun p(vararg ids: Int): List<Int> = ids.toList()

    // ---- Builders. They state the input facts directly. ----

    private fun flowNode(vararg paths: List<Int>): FlowNode =
        paths.map { FlowAlgebra.prepend(m, m.path(it), FlowAlgebra.LEAF_NODE) }
            .reduce { a, b -> FlowAlgebra.mergeAdd(a, b, m.cancellation) }

    private fun taintNode(mark: TaintMark, exact: Boolean, vararg paths: List<Int>): TaintNode {
        val leaf = if (exact) m.taintLeaves(m.markSetOf(mark), MarkSet.EMPTY)
            else m.taintLeaves(MarkSet.EMPTY, m.markSetOf(mark))
        return paths.map { m.taintAlg.prepend(m, m.path(it), m.taintAlg.leafNode(leaf)) }
            .reduce { a, b -> m.taintAlg.mergeAdd(a, b, m.cancellation) }
    }

    /** `base.path.[kind-any]` D (FLOW, mark `*`). */
    private fun anyFlow(base: AccessPathBase, kind: AnyKind, vararg paths: List<Int>, mx: MarkSet = MarkSet.EMPTY) =
        m.flowTree(base, Layer.DEMAND, none, mx, flowNode(*paths), Tail.ANY, kind)

    // `base.path.*/excl` (FLOW, mark `*`) in [layer].
    private fun starFlow(base: AccessPathBase, excl: ExclusionSet, layer: Layer, vararg paths: List<Int>) =
        m.flowTree(base, layer, excl, MarkSet.EMPTY, flowNode(*paths), Tail.STAR)

    /** `base.path.$/excl` (FLOW, mark `*`) in [layer]. */
    private fun exactFlow(base: AccessPathBase, excl: ExclusionSet, layer: Layer, vararg paths: List<Int>) =
        m.flowTree(base, layer, excl, MarkSet.EMPTY, flowNode(*paths), Tail.EXACT)

    /** `base.path.[kind-any](mark)` D (TAINT). */
    private fun anyTaint(base: AccessPathBase, mark: TaintMark, kind: AnyKind, vararg paths: List<Int>) =
        m.taintTree(base, Layer.DEMAND, taintNode(mark, false, *paths), none, Tail.ANY, null, kind)

    /** `base.path.*(mark)/excl` (TAINT) in [layer]. */
    private fun starTaint(base: AccessPathBase, mark: TaintMark, excl: ExclusionSet, layer: Layer,
                          vararg paths: List<Int>) =
        m.taintTree(base, layer, taintNode(mark, false, *paths), excl, Tail.STAR)

    /** `base.path.$(mark)` (TAINT) in [layer]. */
    private fun exactTaint(base: AccessPathBase, mark: TaintMark, layer: Layer, vararg paths: List<Int>) =
        m.taintTree(base, layer, taintNode(mark, true, *paths))

    private fun flowStart(base: AccessPathBase, tail: Tail = Tail.STAR, excl: ExclusionSet = none): InitialAp =
        m.initial(base, null, tail, excl, star)

    private fun taintStart(base: AccessPathBase, mark: TaintMark = t, tail: Tail = Tail.STAR,
                           excl: ExclusionSet = none): InitialAp = m.initial(base, null, tail, excl, MarkSlot.Concrete(mark))

    private fun edge(fromBase: AccessPathBase, fromPath: List<Int>, toBase: AccessPathBase, toPath: List<Int>,
                     excl: ExclusionSet = none, fromTail: Tail = Tail.STAR, toTail: Tail = Tail.STAR) =
        PathEdge(PathFact(fromBase, fromPath, fromTail, star), PathFact(toBase, toPath, toTail, star), excl)

    // ---- The observation: one row per leaf, with its kind. ----

    private data class K(val base: AccessPathBase, val path: List<Int>, val tail: Tail, val mark: Int?,
                         val excl: ExclusionSet, val demand: Boolean, val kind: AnyKind)

    private fun k(base: AccessPathBase, path: List<Int>, tail: Tail = Tail.ANY, kind: AnyKind = RW,
                  mark: TaintMark? = null, excl: ExclusionSet = none, demand: Boolean = true) =
        K(base, path, tail, mark?.id, excl, demand, kind)

    private fun kinded(results: Iterable<Facts>): Set<K> = results.flatMap { facts ->
        ops.leaves(facts).map { leaf ->
            K(leaf.fact.base, leaf.fact.path, leaf.fact.tail, (leaf.fact.mark as? MarkSlot.Concrete)?.mark?.id,
                leaf.exclusion, facts.layer == Layer.DEMAND, facts.leafKind(leaf))
        }.toList()
    }.toSet()

    private fun kindOf(facts: Facts): AnyKind = when (facts) {
        is FlowTree -> facts.anyKind
        is TaintTree -> facts.anyKind
        is Reach -> RW
    }

    private fun apply(c: Facts, e: PathEdge, mode: ApMode, rule: KindRule = KindRule.Statement,
                      may: Boolean = false): Set<K> {
        val premise = if (c is TaintTree) taintStart(c.base) else flowStart(c.base)
        val out = CollectingOut()
        ops.applyEdge(c, premise, e, true, mode, out, may, kindRule = rule)
        return kinded(out.results)
    }

    // ==== 1. Statement kinds (spec §1; Lean `stepKind`) ====

    @Test
    fun `TR1 a read from above of an N STAR fact gives ro`() {
        val read = edge(x, p(f), y, p())                                   // y = x.f;
        assertEquals(setOf(k(y, p(), kind = RO)), apply(starFlow(x, none, Layer.NORMAL, p()), read, forward))
        assertEquals(setOf(k(y, p(), kind = RO)), apply(starFlow(x, ex(g), Layer.NORMAL, p()), read, forward))
    }

    @Test
    fun `TR2 a read through an excluded accessor gives no fact`() {
        assertEquals(emptySet(), apply(starFlow(x, ex(f), Layer.NORMAL, p()), edge(x, p(f), y, p()), forward))
    }

    @Test
    fun `TR3 a read from above of a TAINT D STAR start in a restricted run gives ro`() {
        val read = edge(x, p(f), y, p())
        assertEquals(setOf(k(y, p(), kind = RO, mark = t)),
            apply(starTaint(x, t, ex(g), Layer.DEMAND, p()), read, forward))
    }

    @Test
    fun `TR3a' a read from above of a run-1 D STAR fact gives rw`() {
        val read = edge(x, p(f), y, p())
        assertEquals(setOf(k(y, p(), kind = RW)), apply(starFlow(x, none, Layer.DEMAND, p()), read, run1))
        assertEquals(setOf(k(y, p(), kind = RW, mark = t)),
            apply(starTaint(x, t, none, Layer.DEMAND, p()), read, run1))
    }

    @Test
    fun `TR3c a read from above of a FLOW D STAR fact in a restricted run gives ro`() {
        assertEquals(setOf(k(y, p(), kind = RO)),
            apply(starFlow(x, ex(g), Layer.DEMAND, p()), edge(x, p(f), y, p()), forward))
    }

    @Test
    fun `TR4 and TR5 a read from above of an any fact keeps only ro`() {
        val read = edge(x, p(f), y, p())
        assertEquals(setOf(k(y, p(), kind = RO)), apply(anyFlow(x, RO, p()), read, forward))
        assertEquals(setOf(k(y, p(), kind = RW)), apply(anyFlow(x, WO, p()), read, forward))
        assertEquals(setOf(k(y, p(), kind = RW)), apply(anyFlow(x, RW, p()), read, forward))
    }

    @Test
    fun `TR6 and TR14 a copy keeps the kind at and below the source`() {
        val copy = edge(x, p(), y, p())                                     // y = x;
        assertEquals(setOf(k(y, p(), kind = RO)), apply(anyFlow(x, RO, p()), copy, forward))
        assertEquals(setOf(k(y, p(), kind = WO)), apply(anyFlow(x, WO, p()), copy, forward))
        assertEquals(setOf(k(y, p(g), kind = RW)), apply(anyFlow(x, RW, p(g)), copy, forward))
        assertEquals(setOf(k(y, p(g), kind = RO)), apply(anyFlow(x, RO, p(g)), copy, forward))
    }

    @Test
    fun `TR6' a write of the whole value moves the kind below the field`() {
        val write = edge(x, p(), y, p(g))                                   // y.g = x;
        assertEquals(setOf(k(y, p(g), kind = RO)), apply(anyFlow(x, RO, p()), write, forward))
        assertEquals(setOf(k(y, p(g), kind = WO)), apply(anyFlow(x, WO, p()), write, forward))
    }

    @Test
    fun `TR7 the keep of a field write gives rw`() {
        val keep = edge(x, p(), x, p(), excl = ex(g))                      // x.g = z; keep x.* -> x.*/{g}
        assertEquals(setOf(k(x, p(), kind = RW)), apply(anyFlow(x, RO, p()), keep, forward))
        assertEquals(setOf(k(x, p(), kind = RW)), apply(anyFlow(x, WO, p()), keep, forward))
    }

    @Test
    fun `BR1 a backward read from above of an N STAR fact gives ro`() {
        val reversed = edge(y, p(f), x, p())                               // y.f = x; reversed y.f.* -> x.*
        assertEquals(setOf(k(x, p(), kind = RO)), apply(starFlow(y, none, Layer.NORMAL, p()), reversed, backward))
    }

    @Test
    fun `BR4 and BR4' a backward copy keeps the kind`() {
        val copy = edge(y, p(), z, p())                                     // y = z; reversed y.* -> z.*
        assertEquals(setOf(k(z, p(), kind = RO)), apply(anyFlow(y, RO, p()), copy, backward))
        assertEquals(setOf(k(z, p(g), kind = WO)), apply(anyFlow(y, WO, p(g)), copy, backward))
        val readField = edge(y, p(), x, p(f))                               // y = x.f; reversed y.* -> x.f.*
        assertEquals(setOf(k(x, p(f), kind = RO)), apply(anyFlow(y, RO, p()), readField, backward))
        assertEquals(setOf(k(x, p(f), kind = RW)), apply(anyFlow(y, RW, p()), readField, backward))
    }

    @Test
    fun `BR5 a backward read from above of an any fact keeps only ro`() {
        val reversed = edge(y, p(f), x, p())                               // y.f = x; reversed y.f.* -> x.*
        assertEquals(setOf(k(x, p(), kind = RO)), apply(anyFlow(y, RO, p()), reversed, backward))
        assertEquals(setOf(k(x, p(), kind = RW)), apply(anyFlow(y, WO, p()), reversed, backward))
        assertEquals(setOf(k(x, p(), kind = RW)), apply(anyFlow(y, RW, p()), reversed, backward))
    }

    @Test
    fun `BR6 the backward keep of a field write gives rw`() {
        val keep = edge(y, p(), y, p(), excl = ex(f))                      // y.f = x; keep y.* -> y.*/{f}
        assertEquals(setOf(k(y, p(), kind = RW)), apply(anyFlow(y, RO, p()), keep, backward))
        assertEquals(setOf(k(y, p(), kind = RW)), apply(anyFlow(y, WO, p()), keep, backward))
    }

    @Test
    fun `BR7 and BR7c a backward read from above of a D STAR fact in a restricted run gives ro`() {
        val reversed = edge(y, p(f), x, p())
        assertEquals(setOf(k(x, p(), kind = RO, mark = t)),
            apply(starTaint(y, t, ex(g), Layer.DEMAND, p()), reversed, backward))
        assertEquals(setOf(k(x, p(), kind = RO)), apply(starFlow(y, ex(g), Layer.DEMAND, p()), reversed, backward))
    }

    @Test
    fun `TR10 a rule edge with an any target gives rw`() {
        val rule = edge(x, p(), y, p(), toTail = Tail.ANY)                // CopyAllMarks(arg(0) -> result.<any>)
        for (input in listOf(starFlow(x, none, Layer.NORMAL, p()), anyFlow(x, RO, p()))) {
            assertEquals(setOf(k(y, p(), kind = RW)), apply(input, rule, forward, KindRule.Rule), "Rule")
            assertEquals(setOf(k(y, p(), kind = RW)), apply(input, rule, forward, KindRule.Statement, may = true), "may")
        }
    }

    @Test
    fun `TR10 a rule edge with a STAR target gives rw where a statement edge keeps the kind`() {
        val rule = edge(x, p(), y, p())
        assertEquals(setOf(k(y, p(), kind = RW)), apply(anyFlow(x, RO, p()), rule, forward, KindRule.Rule))
        assertEquals(setOf(k(y, p(g), kind = RW)), apply(anyFlow(x, WO, p(g)), rule, forward, KindRule.Rule))
    }

    @Test
    fun `BR9 a reversed rule edge gives rw`() {
        val reversed = edge(y, p(), x, p(), fromTail = Tail.ANY, toTail = Tail.ANY)   // y.[any] -> x.[any]
        assertEquals(setOf(k(x, p(), kind = RW)), apply(anyFlow(y, RO, p()), reversed, backward, KindRule.Rule, true))
        assertEquals(setOf(k(x, p(), kind = RW)),
            apply(starFlow(y, none, Layer.NORMAL, p()), reversed, backward, KindRule.Rule, true))
    }

    // ==== 2. Cut kinds (spec CT1-CT10; Lean `cutKind`, AnyKindsOps.lean) ====

    private val b = AccessPathBase.Argument(1)

    private fun cut(c: Facts, premise: InitialAp?, run1: Boolean = false, limit: Int = 1): Set<K> {
        val out = CollectingOut()
        ops.limit(c, limit, out, premise, run1)
        return kinded(out.results)
    }

    @Test
    fun `CT1 and CT8 a STAR leaf with an exclusion inside the premise exclusion cuts to wo`() {
        assertEquals(setOf(k(b, p(f), kind = WO)), cut(starFlow(b, none, Layer.NORMAL, p(f, g)), flowStart(x)))
        // TAINT D STAR fact in a restricted run (DS1).
        assertEquals(setOf(k(b, p(f), kind = WO, mark = t)),
            cut(starTaint(b, t, none, Layer.DEMAND, p(f, g)), taintStart(x)))
        // CT8: the same rule for a backward start; the cut does not read the direction.
        assertEquals(setOf(k(b, p(f), kind = WO)), cut(starFlow(b, none, Layer.NORMAL, p(f, g)), flowStart(y)))
    }

    @Test
    fun `CT2 and CT9 a lost exclusion or a run-1 D STAR leaf cuts to rw`() {
        assertEquals(setOf(k(b, p(f), kind = RW)), cut(starFlow(b, ex(h), Layer.NORMAL, p(f, g)), flowStart(x)))
        assertEquals(setOf(k(b, p(f), kind = RW)),
            cut(starFlow(b, none, Layer.DEMAND, p(f, g)), flowStart(x), run1 = true))
        // The premise exclusion holds the leaf exclusion: wo.
        assertEquals(setOf(k(b, p(f), kind = WO)),
            cut(starFlow(b, ex(h), Layer.NORMAL, p(f, g)), flowStart(x, excl = ex(h))))
    }

    @Test
    fun `CT3 CT4 CT5 CT10 an any leaf keeps only wo`() {
        assertEquals(setOf(k(b, p(f), kind = RW)), cut(anyFlow(b, RO, p(f, g)), flowStart(x)))
        assertEquals(setOf(k(b, p(f), kind = WO)), cut(anyFlow(b, WO, p(f, g)), flowStart(x)))
        assertEquals(setOf(k(b, p(f), kind = RW)), cut(anyFlow(b, RW, p(f, g)), flowStart(x)))
        assertEquals(setOf(k(b, p(f), kind = WO, mark = t)), cut(anyTaint(b, t, WO, p(f, g)), taintStart(x)))
        assertEquals(setOf(k(b, p(f), kind = RW, mark = t)), cut(anyTaint(b, t, RO, p(f, g)), taintStart(x)))
    }

    @Test
    fun `CT6 CT6x CT6' a dollar leaf cuts to wo only in a dollar start without a lost exclusion`() {
        // CT6, CT8: a FLOW `$` start, no exclusion: wo.
        assertEquals(setOf(k(b, p(f), kind = WO)),
            cut(exactFlow(b, none, Layer.NORMAL, p(f, g)), flowStart(x, Tail.EXACT)))
        // CT6x, CT8x: a FLOW `$` start, the leaf excludes h: rw.
        assertEquals(setOf(k(b, p(f), kind = RW)),
            cut(exactFlow(b, ex(h), Layer.NORMAL, p(f, g)), flowStart(x, Tail.EXACT)))
        // CT6': a `$` leaf of a STAR start: rw.
        assertEquals(setOf(k(b, p(f), kind = RW, mark = t)),
            cut(exactTaint(b, t, Layer.DEMAND, p(f, g)), taintStart(z)))
        // A TAINT `$` start (instance Root): wo.
        assertEquals(setOf(k(b, p(f), kind = WO, mark = t)),
            cut(exactTaint(b, t, Layer.NORMAL, p(f, g)), taintStart(x, tail = Tail.EXACT)))
    }

    @Test
    fun `CT7 a must leaf cuts to rw`() {
        val must = m.taintTree(b, Layer.NORMAL, taintNode(t, false, p(f, g)), ex(h), Tail.ANY_TAINT)
        assertEquals(setOf(k(b, p(f), kind = RW, mark = t)), cut(must, taintStart(x)))
        val flowMust = m.flowTree(b, Layer.NORMAL, ex(h), MarkSet.EMPTY, flowNode(p(f, g)), Tail.ANY_TAINT)
        assertEquals(setOf(k(b, p(f), kind = RW)), cut(flowMust, flowStart(x)))
    }

    @Test
    fun `cut without a premise gives rw`() {
        assertEquals(setOf(k(b, p(f), kind = RW)), cut(starFlow(b, none, Layer.NORMAL, p(f, g)), null))
        assertEquals(setOf(k(b, p(f), kind = RW)), cut(anyFlow(b, WO, p(f, g)), null))
    }

    @Test
    fun `K4 a cut passes both kinds to the store for a join at the same coordinate`() {
        // A STAR leaf (wo) and a `$` leaf (rw) of a STAR start meet at b.f: wo join rw = rw.
        val root = m.taintAlg.mergeAdd(taintNode(t, false, p(f, g)), taintNode(t, true, p(f, h)), m.cancellation)
        val tree = m.taintTree(b, Layer.DEMAND, root, none, Tail.STAR)
        val start = taintStart(x)
        val out = CollectingOut()
        ops.limit(tree, 1, out, start)
        val rw = k(b, p(f), kind = RW, mark = t)
        assertEquals(setOf(k(b, p(f), kind = WO, mark = t), rw), kinded(out.results))
        for (order in listOf(out.results, out.results.asReversed())) {
            val store = MethodEdgeStore(m, fx.method, fx.lm, 1)
            val point = fx.inst(1)
            for (packet in order) store.addAll(point, start, packet)
            assertEquals(setOf(rw), kinded(store.edgesAt(point, start).map { it.second }.asIterable()))
        }
    }

    @Test
    fun `CT1 a kept dollar leaf above the cut does not join the cut kind`() {
        val root = m.taintAlg.mergeAdd(taintNode(t, false, p(f, g)), taintNode(t, true, p()), m.cancellation)
        val tree = m.taintTree(b, Layer.DEMAND, root, none, Tail.STAR)
        val result = cut(tree, taintStart(x))
        assertTrue(k(b, p(), Tail.EXACT, mark = t) in result, "the kept `$` leaf stays")
        assertTrue(k(b, p(f), kind = WO, mark = t) in result, "the cut STAR leaf is wo")
    }

    // ==== 3. The restriction kind (spec §5; Lean `restrictNew`) ====

    private fun restricted(source: Conclusion, kind: AnyKind, exit: Pattern): Conclusion? =
        restrictConclusionOnly(source, exit, m.marks)?.let { restrictedKind(it, source, kind, exit) }

    private fun conclusion(base: AccessPathBase, path: List<Int>, tail: Tail, mark: MarkSlot = star,
                           excl: ExclusionSet = none, demand: Boolean = true) =
        Conclusion(PathFact(base, path, tail, mark), excl, demand)

    private fun pattern(base: AccessPathBase, path: List<Int>, tail: Tail, mark: MarkSlot = star,
                        excl: ExclusionSet = none) = Pattern(PathFact(base, path, tail, mark), excl)

    @Test
    fun `restrictNew at or below the exit keeps the row kind`() {
        val exit = pattern(y, p(), Tail.STAR)
        for (kind in AnyKind.entries) {
            assertEquals(kind, restricted(conclusion(y, p(), Tail.ANY), kind, exit)?.kind, "at, $kind")
            assertEquals(kind, restricted(conclusion(y, p(f), Tail.ANY), kind, exit)?.kind, "below, $kind")
        }
        // A mark-`*` STAR exit loses its exclusion first (normalizeDemandFieldExclusion).
        assertEquals(WO, restricted(conclusion(y, p(f, g), Tail.ANY), WO, pattern(y, p(f), Tail.STAR, excl = ex(g)))?.kind)
    }

    @Test
    fun `restrictNew above the exit keeps ro and gives rw for wo`() {
        val exit = pattern(y, p(f), Tail.STAR)
        val ro = assertNotNull(restricted(conclusion(y, p(), Tail.ANY), RO, exit))
        assertEquals(p(f), ro.fact.path)
        assertEquals(RO, ro.kind)
        assertEquals(RW, restricted(conclusion(y, p(), Tail.ANY), WO, exit)?.kind)
        assertEquals(RW, restricted(conclusion(y, p(), Tail.ANY), RW, exit)?.kind)
    }

    @Test
    fun `restrictNew a dollar result has no kind`() {
        val exit = pattern(y, p(f), Tail.EXACT, mt)
        val result = assertNotNull(restricted(conclusion(y, p(), Tail.ANY, mt), RO, exit))
        assertEquals(Tail.EXACT, result.fact.tail)
        assertEquals(RW, result.kind)
    }

    @Test
    fun `NZ5 the entry ticket keeps the restricted kind in the packed facts`() {
        val policy = RestrictedInitialPolicy(run = 3, direction = Direction.FORWARD, catalog = m.marks)
        val entry = pattern(x, p(), Tail.ANY)
        val initial = pattern(x, p(), Tail.STAR)
        fun restrict(exit: Pattern, raw: Facts): Set<K> {
            val ticket = assertNotNull(EntryRestrictionTicket.prepare(ops, initial, DemandPattern(entry, exit), policy))
            return kinded(ticket.restrict(raw))
        }
        assertEquals(setOf(k(y, p(f), kind = RO)), restrict(pattern(y, p(), Tail.STAR), anyFlow(y, RO, p(f))))
        assertEquals(setOf(k(y, p(f), kind = WO)), restrict(pattern(y, p(), Tail.STAR), anyFlow(y, WO, p(f))))
        assertEquals(setOf(k(y, p(f), kind = RO)), restrict(pattern(y, p(f), Tail.STAR), anyFlow(y, RO, p())))
        assertEquals(setOf(k(y, p(f), kind = RW)), restrict(pattern(y, p(f), Tail.STAR), anyFlow(y, WO, p())))
    }

    // ==== 4. Cleaners (spec §3.3) ====

    private fun clean(c: Facts, cl: Cleaner, mode: ApMode = forward): Set<K> {
        val premise = if (c is TaintTree) taintStart(c.base) else flowStart(c.base)
        val out = CollectingOut()
        ops.clean(c, cl, mode, out)
        return kinded(out.results)
    }

    private fun removeAll(base: AccessPathBase, vararg path: Int) =
        Cleaner(base, m.path(path.toList()), CleanReach.AT_AND_BELOW, null)

    private fun removeMark(base: AccessPathBase, mark: TaintMark, vararg path: Int) =
        Cleaner(base, m.path(path.toList()), CleanReach.EXACT, mark)

    @Test
    fun `CL2 a cleaner of another base keeps the fact and its kind`() {
        assertEquals(setOf(k(y, p(), kind = RO)), clean(anyFlow(y, RO, p()), removeAll(z)))
        assertEquals(setOf(k(y, p(), kind = WO, mark = t)), clean(anyTaint(y, t, WO, p()), removeAll(z)))
    }

    @Test
    fun `CL3 an all-marks element cleaner below an ro or wo fact gives rw`() {
        val cl = removeAll(y, f, element)                                   // RemoveAllMarks(arg(0).f[*])
        assertEquals(setOf(k(y, p(), kind = RW)), clean(anyFlow(y, RO, p()), cl))
        assertEquals(setOf(k(y, p(), kind = RW)), clean(anyFlow(y, WO, p()), cl))
    }

    @Test
    fun `CL4 the residual of a FLOW STAR fact is rw`() {
        val cl = removeAll(y, f, element)
        assertEquals(setOf(k(y, p(), Tail.STAR, excl = ex(f), demand = false), k(y, p(f), kind = RW)),
            clean(starFlow(y, none, Layer.NORMAL, p()), cl))
    }

    @Test
    fun `CL6 a root mark cleaner on an ro TAINT any fact gives rw`() {
        assertEquals(setOf(k(y, p(), kind = RW, mark = t)), clean(anyTaint(y, t, RO, p()), removeMark(y, t)))
    }

    @Test
    fun `CL7 a root mark cleaner on a TAINT STAR fact gives rw`() {
        assertEquals(setOf(k(y, p(), kind = RW, mark = t)),
            clean(starTaint(y, t, none, Layer.DEMAND, p()), removeMark(y, t)))
    }

    @Test
    fun `CL10 an all-marks element cleaner below a TAINT STAR fact adds the exclusion and an rw residual`() {
        assertEquals(setOf(k(x, p(), Tail.STAR, mark = t, excl = ex(g, f)), k(x, p(f), kind = RW, mark = t)),
            clean(starTaint(x, t, ex(g), Layer.DEMAND, p()), removeAll(x, f, element)))
        // One accessor below: no residual.
        assertEquals(setOf(k(x, p(), Tail.STAR, mark = t, excl = ex(g, element))),
            clean(starTaint(x, t, ex(g), Layer.DEMAND, p()), removeAll(x, element)))
    }

    // CL8 (F, B): `clean(y);` with RemoveAllMarks(arg(0).f[*]) on `y.$` (mark `*`, a `$` start).
    // Spec: `y.$` + residual `y.f.[any]` D; NEW: the residual is `y.f.[rw-any]` (`empty_conn_rw`).
    // The spec row states the kept `$` fact without its exclusion, so the test reads only its path, tail and layer.
    @Test
    fun `CL8 the residual of a FLOW dollar fact under an element cleaner is rw`() {
        val cl = removeAll(y, f, element)
        for (mode in listOf(forward, backward)) {
            val out = CollectingOut()
            ops.clean(exactFlow(y, none, Layer.NORMAL, p()), cl, mode, out)
            val result = kinded(out.results)
            assertTrue(k(y, p(f), kind = RW) in result, "CL8 ${mode.direction}: the residual y.f.[rw-any] D, got $result")
            val rest = result - k(y, p(f), kind = RW)
            assertEquals(1, rest.size, "CL8 ${mode.direction}: one kept fact, got $result")
            val kept = rest.single()
            assertEquals(Triple(y, p(), Tail.EXACT), Triple(kept.base, kept.path, kept.tail),
                "CL8 ${mode.direction}: the kept fact is y.$")
            assertFalse(kept.demand, "CL8 ${mode.direction}: the kept y.$ stays N")
            assertTrue(result.none { it.tail == Tail.ANY && it.kind != RW }, "CL8 ${mode.direction}: no ro or wo fact")
        }
    }

    // CL11 and CL12 (F, B): `clean(x);` with RemoveAllMarks(arg(0).f.g). The transfer lowers the rule (S16) to a read of
    // `x.f.g`, a clean and a write-back. The write-back keeps the proper prefixes (`strongKeep(x, [f, g])`):
    // `x.* → x.*/{f}` and `x.f.* → x.f.*/{g}`. These are statement edges (`KindRule.Statement`).
    private fun writeBackKeeps(): List<PathEdge> = listOf(
        edge(x, p(), x, p(), ex(f)),                // x.* → x.*/{f}
        edge(x, p(f), x, p(f), ex(g)),              // x.f.* → x.f.*/{g}
    )

    private fun applyAll(c: Facts, start: InitialAp, edges: List<PathEdge>, mode: ApMode): Set<K> {
        val out = CollectingOut()
        for (e in edges) ops.applyEdge(c, start, e, true, mode, out, false, kindRule = KindRule.Statement)
        return kinded(out.results)
    }

    @Test
    fun `CL11 the keep of the write-back read from above by a STAR fact gives rw`() {
        // Spec CL11: `x.*/∅` N → `x.*/{f}` N + `x.f.[any]` D; NEW: `x.f.[rw-any]` (the keep has an exclusion).
        for (mode in listOf(forward, backward)) assertEquals(
            setOf(k(x, p(), Tail.STAR, excl = ex(f), demand = false), k(x, p(f), kind = RW)),
            applyAll(starFlow(x, none, Layer.NORMAL, p()), flowStart(x), writeBackKeeps(), mode),
            "CL11 ${mode.direction}")
    }

    @Test
    fun `CL12 the excluded identity keep of a FLOW dollar start gives rw`() {
        // Spec CL12: `x.$` N (mark `*`, a `$` start) → `x.$/{f}` N, `x.f.[any]` D (the excluded identity keep);
        // NEW: `x.f.[rw-any]` (`empty_conn_rw`: no location below x.f is connected to the premise root).
        for (mode in listOf(forward, backward)) assertEquals(
            setOf(k(x, p(), Tail.EXACT, excl = ex(f), demand = false), k(x, p(f), kind = RW)),
            applyAll(exactFlow(x, none, Layer.NORMAL, p()), flowStart(x, Tail.EXACT), writeBackKeeps(), mode),
            "CL12 ${mode.direction}")
    }

    // The spec has no row for a cleaner at a disjoint path of the same base. The cleaner does not touch y.g, so the
    // spec value comes from CL2 (the fact is unchanged) and from §1 (NEW is the maximal sound kind).
    @Test
    fun `CL2 a TAINT cleaner at a disjoint path keeps the kind of the untouched leaves`() {
        assertEquals(setOf(k(y, p(g), kind = RO, mark = t)), clean(anyTaint(y, t, RO, p(g)), removeMark(y, t, f)))
    }

    @Test
    fun `CL2 a FLOW cleaner at a disjoint path keeps the kind of the untouched leaves`() {
        assertEquals(setOf(k(y, p(g), kind = RO)), clean(anyFlow(y, RO, p(g)), removeAll(y, f, element)))
    }

    @Test
    fun `selected-mark FLOW cleaner keeps the kind of the other marks`() {
        val out = CollectingOut()
        ops.clean(anyFlow(y, RO, p()), removeMark(y, u), forward, out)
        val tree = assertIs<FlowTree>(out.results.single())
        assertTrue(u in tree.markExclusion)
        assertEquals(RO, tree.anyKind)
    }

    // ==== 5. Rule K sites (implementation proposal §I.3) ====

    @Test
    fun `K withRoot keeps the kind and a root without any marks has none`() {
        val flow = anyFlow(x, RO, p(f), p(g))
        assertEquals(RO, flow.withRoot(flowNode(p(f))).anyKind)
        val taint = anyTaint(x, t, WO, p(f), p(g))
        assertEquals(WO, taint.withRoot(taintNode(t, false, p(f))).anyKind)
        val exactOnly = taint.withRoot(taintNode(t, true, p(f)))
        assertEquals(RW, exactOnly.anyKind)
        assertEquals(Tail.ANY_TAINT, exactOnly.anyTail)
    }

    @Test
    fun `K withLayer keeps the kind`() {
        val taint = anyTaint(x, t, RO, p(f))
        assertEquals(RO, (taint.withLayer(Layer.NORMAL) as TaintTree).anyKind)
        val flow = anyFlow(x, WO, p(f))
        assertEquals(WO, (flow.withLayer(Layer.DEMAND) as FlowTree).anyKind)
    }

    @Test
    fun `K the run-1 cover keeps the kind`() {
        for (fact in listOf<Facts>(anyFlow(x, RO, p(f)), anyTaint(x, t, WO, p(f)))) {
            val emitted = ArrayList<Facts>()
            run1CoverFacts(m, fact) { emitted += it }
            assertEquals(listOf(kindOf(fact)), emitted.map(::kindOf))
        }
    }

    @Test
    fun `K mergeAddDelta keeps the kind and refuses two kinds`() {
        val (merged, delta) = m.mergeAddDelta(anyFlow(x, RO, p(f)), anyFlow(x, RO, p(g)))
        assertEquals(setOf(k(x, p(f), kind = RO), k(x, p(g), kind = RO)), kinded(listOf(merged)))
        assertEquals(setOf(k(x, p(g), kind = RO)), kinded(listOfNotNull(delta)))
        val (tMerged, tDelta) = m.mergeAddDelta(anyTaint(x, t, WO, p(f)), anyTaint(x, t, WO, p(g)))
        assertEquals(WO, kindOf(tMerged))
        assertEquals(WO, kindOf(assertNotNull(tDelta)))
        assertFails { m.mergeAddDelta(anyFlow(x, RO, p(f)), anyFlow(x, WO, p(g))) }
    }

    private fun rejecting(field: Int) = object : FactTypeChecker.FactApFilter {
        override fun check(accessor: Accessor): FactTypeChecker.FilterResult =
            if (m.accessors.index(accessor) == field) FactTypeChecker.FilterResult.Reject
            else FactTypeChecker.FilterResult.Accept
    }

    @Test
    fun `K the type filter keeps the kind`() {
        val flow = assertNotNull(ops.filter(anyFlow(x, RO, p(f), p(g)), TypeFilter(rejecting(g))))
        assertEquals(setOf(k(x, p(f), kind = RO)), kinded(listOf(flow)))
        val taint = assertNotNull(ops.filter(anyTaint(x, t, WO, p(f), p(g)), TypeFilter(rejecting(g)) { _, _ -> true }))
        assertEquals(setOf(k(x, p(f), kind = WO, mark = t)), kinded(listOf(taint)))
    }

    @Test
    fun `K the mark check keeps the kind`() {
        val literal = pattern(x, p(), Tail.ANY, mt)
        val result = ops.checkMark(anyTaint(x, t, RO, p()), literal, forward)
        val holds = assertIs<MarkCheck.Holds>(result)
        assertEquals(RO, kindOf(holds.facts))
    }

    @Test
    fun `K the protection transport keeps the kind`() {
        val tree = anyTaint(x, t, RO, p(f), p(g))
        val protected = tree.withProtection(tree.root, m.cancellation)
        assertEquals(RO, protected.anyKind)
        assertEquals(RO, protected.withoutProtection().anyKind)
        assertEquals(RO, assertNotNull(protected.protectedPart()).anyKind)
        val partial = tree.withProtection(taintNode(t, false, p(f)), m.cancellation)
        val packets = partial.membershipPackets(m)
        assertEquals(2, packets.size)
        assertTrue(packets.all { kindOf(it) == RO })
    }

    @Test
    fun `K the summary graft keeps the result kind of a FLOW row`() {
        val caller = starFlow(x, none, Layer.NORMAL, p())                  // x.*/∅ N at the premise (CA1, CA7)
        val premise = flowStart(x)
        for (rowKind in listOf(RO, WO)) {
            val out = CollectingOut()
            ops.applySummary(caller, premise, anyFlow(y, rowKind, p(f), p(g)), forward, out, original = premise)
            assertEquals(setOf(k(y, p(f), kind = rowKind), k(y, p(g), kind = rowKind)), kinded(out.results), "$rowKind")
            assertEquals(1, out.results.size, "one tree for one kind")
        }
    }

    @Test
    fun `K the summary graft keeps the result kind of a TAINT row`() {
        val caller = starTaint(x, t, none, Layer.DEMAND, p())              // a TAINT STAR start (DS1)
        val premise = taintStart(x)
        val out = CollectingOut()
        ops.applySummary(caller, premise, anyTaint(y, t, RO, p(f), p(g)), forward, out, original = premise)
        assertEquals(setOf(k(y, p(f), kind = RO, mark = t), k(y, p(g), kind = RO, mark = t)), kinded(out.results))
    }

    @Test
    fun `K the neutral batch keeps the kind and the kind is in its geometry key`() {
        val ro = assertNotNull(NeutralRelationBatch.from(m, taintStart(x, t), anyTaint(y, t, RO, p(f))))
        assertEquals(listOf(RO), ro.decode().map { kindOf(it.second) }.toList())
        val roU = assertNotNull(NeutralRelationBatch.from(m, taintStart(x, u), anyTaint(y, u, RO, p(f))))
        val wo = assertNotNull(NeutralRelationBatch.from(m, taintStart(x, u), anyTaint(y, u, WO, p(f))))
        assertFalse(ro.mergeIfSameGeometry(wo), "two kinds are two geometries")
        assertTrue(ro.mergeIfSameGeometry(roU), "one kind merges")
        assertEquals(listOf(RO, RO), ro.decode().map { kindOf(it.second) }.toList())
    }

    @Test
    fun `K the diagonal delta and its batch keep the kind`() {
        val shape = flowStart(x)
        val delta = assertNotNull(NeutralRelationBatch.toDiagonal(m, shape, anyTaint(y, t, WO, p(f)), m.markSetOf(t)))
        assertEquals(WO, delta.anyKind)
        val batch = assertNotNull(NeutralRelationBatch.fromDiagonal(m, delta))
        assertEquals(listOf(WO), batch.decode().map { kindOf(it.second) }.toList())
        val decoded = ArrayList<Facts>()
        NeutralRelationBatch.decodePacked(m, shape, anyTaint(y, t, WO, p(f)), m.markSetOf(t)) { _, facts -> decoded += facts }
        assertEquals(listOf(WO), decoded.map(::kindOf))
    }

    @Test
    fun `K DiagonalRelations decode gives the tree the header kind`() {
        val scalar = DiagonalRelations(m)
        assertNotNull(scalar.addAll(taintStart(x), anyTaint(y, t, RO, p(f))).singleOrNull())
        assertEquals(listOf(RO), scalar.all().map { kindOf(it.second) }.toList())
        val packed = DiagonalRelations(m)
        val delta = DiagonalDelta(flowStart(x), y, Layer.DEMAND, flowNode(p(f)), m.markSetOf(t), false, Tail.ANY,
            none, WO)
        assertEquals(1, assertNotNull(packed.addDiagonal(delta)).size)
        assertEquals(listOf(WO), packed.all().map { kindOf(it.second) }.toList())
    }

    @Test
    fun `K CallerInputValues keeps the kind in the header and its snapshot`() {
        val values = CallerInputValues(m)
        val ref = CallerRef(fx.key("caller"), taintStart(x), Layer.NORMAL, fx.inst(1), 0)
        val ro: AddedFactAccumulator.Update = assertNotNull(values.add(ref, Layer.DEMAND, anyTaint(y, t, RO, p(f))))
        val wo: AddedFactAccumulator.Update = assertNotNull(values.add(ref, Layer.DEMAND, anyTaint(y, t, WO, p(f))))
        assertTrue(ro.handle != wo.handle, "two kinds are two native keys")
        assertEquals(RO, kindOf(values.snapshot(ro.handle).facts))
        assertEquals(WO, kindOf(values.snapshot(wo.handle).facts))
    }

    // ==== 6. The Results keys (ApOut.kt; LJ7) ====

    @Test
    fun `LJ7 Results merges contributions of one kind and keeps two kinds apart`() {
        val results = Results(m, y)
        results.flow(Layer.DEMAND, none, MarkExclusions.EMPTY, flowNode(p(f)), Tail.ANY, RO)
        results.flow(Layer.DEMAND, none, MarkExclusions.EMPTY, flowNode(p(g)), Tail.ANY, RO)
        results.flow(Layer.DEMAND, none, MarkExclusions.EMPTY, flowNode(p(h)), Tail.ANY, WO)
        results.taint(Layer.DEMAND, taintNode(t, false, p(f)), none, Tail.ANY, WO)
        results.taint(Layer.DEMAND, taintNode(t, false, p(g)), none, Tail.ANY, WO)
        results.taint(Layer.DEMAND, taintNode(t, false, p(h)), none, Tail.ANY, RO)
        val out = CollectingOut()
        results.flush(out)
        assertEquals(4, out.results.size)
        assertEquals(setOf(
            k(y, p(f), kind = RO), k(y, p(g), kind = RO), k(y, p(h), kind = WO),
            k(y, p(f), kind = WO, mark = t), k(y, p(g), kind = WO, mark = t), k(y, p(h), kind = RO, mark = t),
        ), kinded(out.results))
    }

    @Test
    fun `R a tree without an any tail has no kind`() {
        val results = Results(m, y)
        results.flow(Layer.NORMAL, none, MarkExclusions.EMPTY, flowNode(p(f)), Tail.STAR, RO)
        results.flow(Layer.NORMAL, none, MarkExclusions.EMPTY, flowNode(p(g)), Tail.STAR, WO)
        val out = CollectingOut()
        results.flush(out)
        val tree = assertIs<FlowTree>(out.results.single())
        assertEquals(RW, tree.anyKind)
        assertEquals(RW, m.flowTree(y, Layer.NORMAL, none, MarkSet.EMPTY, flowNode(p(f)), Tail.STAR, RO).anyKind)
    }

    @Test fun `E0T and C1T - withoutPart removes the any marks of a TAINT tree only with a part of its kind`() {
        // Plan §III (A-COVER, C1T): an RO or WO leaf drops only an equal leaf of its own kind. withoutPart compares the
        // TAINT header; the FLOW branch compares groupKey, which has the kind.
        val wo = anyTaint(x, t, WO, p(f))
        assertEquals(wo, withoutPart(m, wo, anyTaint(x, t, RO, p(f))), "an RO part keeps the WO tree")
        assertEquals(wo, withoutPart(m, wo, anyTaint(x, t, RW, p(f))), "an RW part keeps the WO tree (other header)")
        assertEquals(null, withoutPart(m, wo, anyTaint(x, t, WO, p(f))), "an equal WO part removes it")
        val woFlow = anyFlow(x, WO, p(f))
        assertEquals(woFlow, withoutPart(m, woFlow, anyFlow(x, RO, p(f))), "FLOW: an RO part keeps the WO tree")
    }
}
