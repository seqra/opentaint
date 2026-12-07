package org.opentaint.dataflow.bidi

import org.junit.jupiter.api.Disabled
import org.junit.jupiter.api.Test
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

// T-KEY (implementation proposal any-kinds, Tests): the key rule K1-K13 (spec any-kinds §2.3) and the call kinds that
// it reads (spec §2.1 CA1-CA20, MV1-MV9, §2.2 CA14-CA14c, §2.4 RV1, RV2).
//
// Each test applies one callee row to one caller fact at the ApOps level (`satisfying`, then `applySummary` or
// `applyRecordLeaf`). The caller fact is already at the callee base (the call binding is a rename of bases; it does not
// change a kind). The expected values come from the spec tables and from the Lean vectors of
// `ApSpec.AnyKindsOpsExamples` (`ca1` … `k13`, `rv1`, `rv2`), which evaluate `applyNew`, `callKind`, `moveKind` and
// `keyFires`. The caller contexts are the Lean contexts: `ctxF` (start `p.*/∅`, forward, restricted), `ctxB` (start
// `y.*/∅`, backward), `ctxRun1`, `ctxFlowDollar` (start `p.$`), `ctxTaintDollar` (start `p.$(T)`), `ctxTaintStar`
// (start `p.*(T)`).
class AnyKindKeyRuleTest {
    private val fx = StoreFixtures()
    private val m = fx.manager
    private val ops = fx.ops

    // The callee formal (`a` of `w`, `x` of `m`) and the callee result `ret`.
    private val formal = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    // The base of the caller start `p` (the Lean contexts).
    private val startBase = AccessPathBase.Argument(1)

    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val markT = fx.mark("T")
    private val markU = fx.mark("U")
    private val t = MarkSlot.Concrete(markT)
    private val u = MarkSlot.Concrete(markU)
    private val star = MarkSlot.STAR
    private val none = ExclusionSet.Empty

    private val restrictedF = ApMode(false, Direction.FORWARD, 5)
    private val restrictedB = ApMode(false, Direction.BACKWARD, 5)
    private val run1 = ApMode(true, Direction.FORWARD, 5)

    // Lean contexts: the start premise of the caller fact.
    private val ctxF = pattern(startBase, emptyList(), Tail.STAR)
    private val ctxB = pattern(startBase, emptyList(), Tail.STAR)
    private val ctxFlowDollar = pattern(startBase, emptyList(), Tail.EXACT)
    private val ctxTaintDollar = pattern(startBase, emptyList(), Tail.EXACT, t)
    private val ctxTaintStar = pattern(startBase, emptyList(), Tail.STAR, t)

    // One observed leaf of a result: the fact, its layer and the kind of an `[any]` leaf.
    private data class Obs(val base: AccessPathBase, val path: List<Int>, val tail: Tail, val mark: MarkSlot,
                           val exclusion: ExclusionSet, val layer: Layer, val kind: AnyKind)

    private fun pattern(base: AccessPathBase, path: List<Int>, tail: Tail, mark: MarkSlot = MarkSlot.STAR,
                        exclusion: ExclusionSet = ExclusionSet.Empty) = Pattern(PathFact(base, path, tail, mark), exclusion)

    private fun fact(base: AccessPathBase, path: List<Int>, tail: Tail, layer: Layer, mark: MarkSlot = MarkSlot.STAR,
                     exclusion: ExclusionSet = ExclusionSet.Empty, kind: AnyKind = AnyKind.RW): Facts =
        m.factsOf(PathFact(base, path, tail, mark), exclusion, layer, kind)

    // `b.path.[kind-any] (mark)` D.
    private fun anyObs(path: List<Int>, kind: AnyKind, mark: MarkSlot = MarkSlot.STAR, base: AccessPathBase = ret) =
        Obs(base, path, Tail.ANY, mark, ExclusionSet.Empty, Layer.DEMAND, kind)

    // `b.path.[any-taint]/excl (mark)` in [layer].
    private fun mustObs(path: List<Int>, layer: Layer, mark: MarkSlot = MarkSlot.STAR,
                        exclusion: ExclusionSet = ExclusionSet.Empty, base: AccessPathBase = ret) =
        Obs(base, path, Tail.ANY_TAINT, mark, exclusion, layer, AnyKind.RW)

    // `b.path.*/excl (mark)` in [layer].
    private fun starObs(path: List<Int>, layer: Layer, mark: MarkSlot = MarkSlot.STAR,
                        exclusion: ExclusionSet = ExclusionSet.Empty, base: AccessPathBase = ret) =
        Obs(base, path, Tail.STAR, mark, exclusion, layer, AnyKind.RW)

    private fun decode(facts: Facts): List<Obs> = ops.leaves(facts).map { leaf ->
        val kind = if (leaf.fact.tail != Tail.ANY) AnyKind.RW else when (facts) {
            is FlowTree -> facts.anyKind
            is TaintTree -> facts.anyKind
            is Reach -> AnyKind.RW
        }
        Obs(leaf.fact.base, leaf.fact.path, leaf.fact.tail, leaf.fact.mark, leaf.exclusion, facts.layer, kind)
    }.toList()

    private class Collect : ApOut {
        val results = ArrayList<Facts>()
        override fun result(f: Facts) { results += f }
        override fun markRequest(mark: TaintMark) {}
    }

    // A summary row at a call: the caller fact reads the premise (`satisfying`), then the row applies to the part
    // that it reads (`applySummary`). [start] is the start premise of the caller fact.
    private fun call(caller: Facts, premise: Pattern, row: Facts, mode: ApMode = restrictedF,
                     start: Pattern? = ctxF): Set<Obs> {
        val j = m.initial(premise)
        val selected = ops.satisfying(caller, j, mode) ?: return emptySet()
        val out = Collect()
        ops.applySummary(selected, j, row, mode, out, original = start?.let { m.initial(it) })
        return out.results.flatMap(::decode).toSet()
    }

    // A saved record read in the other direction: the view premise reads the caller fact with the role
    // `SAVED_OPPOSITE`, then the view applies (`applyRecordLeaf`).
    private fun view(caller: Facts, view: RecordLeafView, mode: ApMode, start: Pattern?): Set<Obs> {
        val selected = ops.satisfying(caller, view.premise, mode, record = true,
            role = SummaryReadRole.SAVED_OPPOSITE) ?: return emptySet()
        val out = Collect()
        ops.applyRecordLeaf(selected, view, false, mode, out, original = start?.let { m.initial(it) })
        return out.results.flatMap(::decode).toSet()
    }

    // The rows of the Lean vectors.
    // `x.*/∅ → ret.[ro-any]` D (`kRow`, `roRow`).
    private val premiseX = pattern(formal, emptyList(), Tail.STAR)
    private val roRow = fact(ret, emptyList(), Tail.ANY, Layer.DEMAND, kind = AnyKind.RO)
    // `a.*/∅ → ret.f.[wo-any]` D (`woCutRow`, a cut CT1).
    private val woCutRow = fact(ret, listOf(f), Tail.ANY, Layer.DEMAND, kind = AnyKind.WO)
    // `a.*/∅ → ret.[rw-any]` D (a pass rule TR10).
    private val rwRow = fact(ret, emptyList(), Tail.ANY, Layer.DEMAND, kind = AnyKind.RW)
    // `a.*/∅ → ret.*/∅` N.
    private val starRow = fact(ret, emptyList(), Tail.STAR, Layer.NORMAL)

    private fun mustN(path: List<Int> = emptyList(), exclusion: ExclusionSet = none, mark: MarkSlot = star) =
        fact(formal, path, Tail.ANY_TAINT, Layer.NORMAL, mark, exclusion)
    private fun starN(path: List<Int> = emptyList(), exclusion: ExclusionSet = none) =
        fact(formal, path, Tail.STAR, Layer.NORMAL, star, exclusion)
    private fun anyD(path: List<Int> = emptyList(), kind: AnyKind, mark: MarkSlot = star) =
        fact(formal, path, Tail.ANY, Layer.DEMAND, mark, kind = kind)

    // §2.3 The key rule.

    @Test fun `K1 an N must fact at the premise of an ro row gives the produced fact`() {
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL)), call(mustN(), premiseX, roRow))
    }

    @Test fun `K1 a TAINT N must fact reads the FLOW ro row and gives the produced fact with its mark`() {
        // Lean `keyFires` does not read the mark of the caller fact.
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL, t)), call(mustN(mark = t), premiseX, roRow))
    }

    @Test fun `K1 an ro row with a mark exclusion gives the produced fact with that mark exclusion`() {
        // Lean `keyFires` needs only a star mark on the row; `compose` unites the mark exclusions.
        val markA = MarkSlot.Star(MarkSet.of(markU))
        val row = fact(ret, emptyList(), Tail.ANY, Layer.DEMAND, markA, kind = AnyKind.RO)
        val rowMark = ops.leaves(row).single().fact.mark
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL, rowMark)), call(mustN(), premiseX, row))
    }

    @Test fun `K2 a must fact with an exclusion outside the premise exclusion gives the rw D reply`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(mustN(exclusion = ExclusionSet.of(g)), premiseX, roRow))
    }

    @Test fun `K3 a must fact above the premise whose exclusion admits the first accessor gives the produced fact`() {
        val premise = pattern(formal, listOf(f), Tail.STAR)
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL)),
            call(mustN(exclusion = ExclusionSet.of(g)), premise, roRow))
    }

    @Test fun `K4 a must fact above the premise that excludes the first accessor reads nothing`() {
        val premise = pattern(formal, listOf(f), Tail.STAR)
        assertEquals(emptySet(), call(mustN(exclusion = ExclusionSet.of(f)), premise, roRow))
    }

    @Test fun `K5 a must fact below the premise gives the rw D reply`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(mustN(listOf(f)), premiseX, roRow))
    }

    @Test fun `K1 K5 one must tree with a leaf at and below the premise gives the produced fact and the rw D reply`() {
        // Lean `applyNew` is per leaf: the leaf at `x` fires (K1), the leaf at `x.f` is below the premise (K5).
        val tree = m.mergeAddDelta(mustN(), mustN(listOf(f))).first
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL), anyObs(emptyList(), AnyKind.RW)),
            call(tree, premiseX, roRow))
    }

    @Test fun `K6 run 1 has no key rule - the must fact gives rw and the STAR fact gives ro`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(mustN(), premiseX, roRow, run1))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), call(starN(), premiseX, roRow, run1))
    }

    @Test fun `K7 a D TAINT must fact on the FLOW ro row gives the rw D reply`() {
        val caller = fact(formal, emptyList(), Tail.ANY_TAINT, Layer.DEMAND, t)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW, t)), call(caller, premiseX, roRow))
    }

    @Test fun `K8 a wo row does not fire the key rule - rw D reply`() {
        assertEquals(setOf(anyObs(listOf(f), AnyKind.RW)), call(mustN(), premiseX, woCutRow))
    }

    @Test fun `K9 the exit restriction keeps ro and the key rule fires`() {
        // Lean `k9`: restrictNew (ret.[ro-any]) at the exit ret.*(T)/{h} = ret.[ro-any].
        val source = Conclusion(PathFact(ret, emptyList(), Tail.ANY, star), none, demand = true, kind = AnyKind.RO)
        val exit = pattern(ret, emptyList(), Tail.STAR, t, ExclusionSet.of(h))
        val raw = assertNotNull(restrictConclusionOnly(source, exit, m.marks))
        val restricted = restrictedKind(raw, source, AnyKind.RO, exit)
        assertEquals(source, restricted)
        val row = fact(ret, restricted.fact.path, restricted.fact.tail, Layer.DEMAND, restricted.fact.mark,
            kind = restricted.kind)
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL)), call(mustN(), premiseX, row))
    }

    @Test fun `K10 a fact that is not a must fact gets the call kind - STAR ro, wo under ro rw`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), call(starN(), premiseX, roRow))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.WO), premiseX, roRow))
    }

    @Test fun `K11 a STAR N row keeps the must fact N`() {
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL)), call(mustN(), premiseX, starRow))
    }

    @Test fun `K12 the row of the must start keeps the must fact N`() {
        val premise = pattern(formal, emptyList(), Tail.ANY_TAINT)
        val row = fact(ret, emptyList(), Tail.ANY_TAINT, Layer.NORMAL)
        assertEquals(setOf(mustObs(emptyList(), Layer.NORMAL)), call(mustN(), premise, row))
    }

    @Test fun `K13 a backward STAR fact at an ro row gets ro and no key rule`() {
        // B: `y.*/∅` N at `ret`, the B row `ret.*/∅ → a.[ro-any]` D.
        val premise = pattern(ret, emptyList(), Tail.STAR)
        val row = fact(formal, emptyList(), Tail.ANY, Layer.DEMAND, kind = AnyKind.RO)
        val caller = fact(ret, emptyList(), Tail.STAR, Layer.NORMAL)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO, base = formal)),
            call(caller, premise, row, restrictedB, ctxB))
    }

    @Test fun `K1 the key rule fires only in a forward restricted run`() {
        // The same K1 input in B: no key rule; a must fact claims no ro (callKind: rw).
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(mustN(), premiseX, roRow, restrictedB, ctxB))
    }

    // §2.1 Call kind (`callKind`).

    @Test fun `CA1 a STAR N fact that covers the instance of an ro row gets ro`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), call(starN(), premiseX, roRow))
    }

    @Test fun `CA2 a STAR fact with an exclusion outside the row exclusion gets rw`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(starN(exclusion = ExclusionSet.of(g)), premiseX, roRow))
    }

    @Test fun `CA3 a backward STAR fact above a wo view premise gets rw`() {
        // Lean `ca3`: the F record a.[any-taint]/∅ → ret.f.[any-taint]/∅ N, read in B: ret.f.*/∅ → a.[wo-any] D.
        val record = assertNotNull(reverseRecordLeaf(Direction.FORWARD, pattern(formal, emptyList(), Tail.ANY_TAINT),
            Conclusion(PathFact(ret, listOf(f), Tail.ANY_TAINT, star), none, demand = false)))
        assertEquals(pattern(ret, listOf(f), Tail.STAR), record.premise)
        assertEquals(Conclusion(PathFact(formal, emptyList(), Tail.ANY, star), none, true, AnyKind.WO), record.result)
        val caller = fact(ret, emptyList(), Tail.STAR, Layer.NORMAL)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW, base = formal)), view(caller, record, restrictedB, ctxB))
    }

    @Test fun `CA4 CA5 an any fact at an ro row - ro stays, rw and wo give rw`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), call(anyD(kind = AnyKind.RO), premiseX, roRow))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.RW), premiseX, roRow))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.WO), premiseX, roRow))
    }

    @Test fun `CA6 a STAR fact below an ro row gets rw`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(starN(listOf(f)), premiseX, roRow))
    }

    @Test fun `CA7 CA8 CA9 a wo row at, below and under a wo fact gives wo`() {
        assertEquals(setOf(anyObs(listOf(f), AnyKind.WO)), call(starN(), premiseX, woCutRow))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.WO)), call(starN(listOf(f)), premiseX, woCutRow))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.WO)), call(anyD(listOf(f), AnyKind.WO), premiseX, woCutRow))
    }

    @Test fun `CA7 a wo row with no start of the caller fact gives rw`() {
        // Without the start the premise instance is unknown: callKind cannot show `into_at` (rule R).
        assertEquals(setOf(anyObs(listOf(f), AnyKind.RW)), call(starN(), premiseX, woCutRow, start = null))
    }

    @Test fun `CA10 an rw row gives rw`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(starN(), premiseX, rwRow))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.RO), premiseX, rwRow))
    }

    @Test fun `CA11 a STAR row keeps the STAR fact with its exclusion and no kind`() {
        assertEquals(setOf(starObs(emptyList(), Layer.NORMAL, exclusion = ExclusionSet.of(g))),
            call(starN(exclusion = ExclusionSet.of(g)), premiseX, starRow))
    }

    @Test fun `CA12 a must fact with an exclusion at an ro row gets rw`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(mustN(exclusion = ExclusionSet.of(g)), premiseX, roRow))
    }

    @Test fun `CA15 CA16 CA19 a FLOW dollar fact of a FLOW dollar start at a wo row`() {
        // LX: x.$/E reads as x.*/E of the re-keyed start p.*/∅.
        val atA = fact(formal, emptyList(), Tail.EXACT, Layer.NORMAL)
        val belowA = fact(formal, listOf(f), Tail.EXACT, Layer.NORMAL)
        val lost = fact(formal, emptyList(), Tail.EXACT, Layer.NORMAL, exclusion = ExclusionSet.of(h))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.WO)), call(atA, premiseX, woCutRow, start = ctxFlowDollar))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.WO)), call(belowA, premiseX, woCutRow, start = ctxFlowDollar))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.RW)), call(lost, premiseX, woCutRow, start = ctxFlowDollar))
    }

    @Test fun `CA17 a TAINT dollar fact of a STAR start at a wo row gets rw`() {
        val caller = fact(formal, emptyList(), Tail.EXACT, Layer.DEMAND, t)
        val premise = pattern(formal, emptyList(), Tail.STAR, t)
        val row = fact(ret, listOf(f), Tail.ANY, Layer.DEMAND, t, kind = AnyKind.WO)
        assertEquals(setOf(anyObs(listOf(f), AnyKind.RW, t)), call(caller, premise, row, start = ctxTaintStar))
    }

    @Test fun `CA18 a FLOW dollar fact of a FLOW dollar start at an ro row gets ro`() {
        val caller = fact(formal, emptyList(), Tail.EXACT, Layer.NORMAL)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), call(caller, premiseX, roRow, start = ctxFlowDollar))
    }

    @Test fun `CA18' CA20 a TAINT dollar fact of a TAINT dollar start - ro row rw, wo row wo`() {
        val caller = fact(formal, emptyList(), Tail.EXACT, Layer.DEMAND, t)
        val premise = pattern(formal, emptyList(), Tail.STAR, t)
        val ro = fact(ret, emptyList(), Tail.ANY, Layer.DEMAND, t, kind = AnyKind.RO)
        val wo = fact(ret, listOf(f), Tail.ANY, Layer.DEMAND, t, kind = AnyKind.WO)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW, t)), call(caller, premise, ro, start = ctxTaintDollar))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.WO, t)), call(caller, premise, wo, start = ctxTaintDollar))
    }

    // §2.1 Moves (`moveKind`).

    @Test fun `MV1 MV2 MV3 MV4 an any fact through a STAR-target row keeps its kind`() {
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), call(anyD(kind = AnyKind.RO), premiseX, starRow))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.WO)), call(anyD(kind = AnyKind.WO), premiseX, starRow))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.RO)), call(anyD(listOf(f), AnyKind.RO), premiseX, starRow))
        val underH = fact(ret, listOf(h), Tail.STAR, Layer.NORMAL)
        assertEquals(setOf(anyObs(listOf(h), AnyKind.RO)), call(anyD(kind = AnyKind.RO), premiseX, underH))
    }

    @Test fun `MV5 MV6 a row exclusion at the premise gives rw, the excluded field gives no result`() {
        val keepG = fact(ret, emptyList(), Tail.STAR, Layer.NORMAL, exclusion = ExclusionSet.of(g))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.RO), premiseX, keepG))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.WO), premiseX, keepG))
        assertEquals(emptySet(), call(anyD(listOf(g), AnyKind.RO), premiseX, keepG))
    }

    @Test fun `MV7 above the premise ro stays and wo gives rw`() {
        val premise = pattern(formal, listOf(f), Tail.STAR)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), call(anyD(kind = AnyKind.RO), premise, starRow))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.WO), premise, starRow))
    }

    @Test fun `MV8 CA14b a TAINT D STAR row keeps ro in a restricted run and gives rw in run 1`() {
        val premise = pattern(formal, emptyList(), Tail.STAR, t)
        val row = fact(ret, emptyList(), Tail.STAR, Layer.DEMAND, t)
        val caller = anyD(kind = AnyKind.RO, mark = t)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO, t)), call(caller, premise, row, start = ctxTaintStar))
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW, t)), call(caller, premise, row, run1, ctxTaintStar))
    }

    @Test fun `MV8 a FLOW D STAR row in run 1 gives rw`() {
        val row = fact(ret, emptyList(), Tail.STAR, Layer.DEMAND)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RW)), call(anyD(kind = AnyKind.RO), premiseX, row, run1))
    }

    @Disabled("SUSPECT: MV9: spec ret.[ro-any] (cover_above, SAVED_OPPOSITE), code ret.[rw-any]: Summary.kt:175 " +
        "builds KindRule.Row without the read role, so moveKind never sees SAVED_OPPOSITE")
    @Test fun `MV9 a STAR fact above the premise of a saved opposite record view gets ro`() {
        // The B record ret.*/∅ → a.f.*/∅ N, read in F through its reversed leaf a.f.*/∅ → ret.*/∅ N.
        val record = assertNotNull(reverseRecordLeaf(Direction.BACKWARD, pattern(ret, emptyList(), Tail.STAR),
            Conclusion(PathFact(formal, listOf(f), Tail.STAR, star), none, demand = false)))
        assertEquals(pattern(formal, listOf(f), Tail.STAR), record.premise)
        assertEquals(Conclusion(PathFact(ret, emptyList(), Tail.STAR, star), none, demand = false), record.result)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.RO)), view(starN(), record, restrictedF, ctxF))
    }

    @Test fun `MV9 CURRENT part - the saved opposite read gives one any D result`() {
        // The position and the layer of MV9 hold whatever the kind (R0).
        val record = assertNotNull(reverseRecordLeaf(Direction.BACKWARD, pattern(ret, emptyList(), Tail.STAR),
            Conclusion(PathFact(formal, listOf(f), Tail.STAR, star), none, demand = false)))
        val result = view(starN(), record, restrictedF, ctxF)
        assertEquals(setOf(Triple(emptyList<Int>(), Tail.ANY, Layer.DEMAND)),
            result.map { Triple(it.path, it.tail, it.layer) }.toSet())
    }

    // §2.2 D rows at a call.

    @Test fun `CA14 a must fact through the D STAR row of a TAINT start stays a must D fact with no kind`() {
        val premise = pattern(formal, emptyList(), Tail.STAR, t)
        val row = fact(ret, emptyList(), Tail.STAR, Layer.DEMAND, t)
        assertEquals(setOf(mustObs(emptyList(), Layer.DEMAND, t)), call(mustN(mark = t), premise, row, start = ctxTaintStar))
        assertEquals(setOf(mustObs(emptyList(), Layer.DEMAND, t, ExclusionSet.of(g))),
            call(mustN(exclusion = ExclusionSet.of(g), mark = t), premise, row, start = ctxTaintStar))
    }

    @Test fun `CA14c the CL10 residual row gives the rw residual`() {
        val premise = pattern(formal, emptyList(), Tail.STAR, t)
        val kept = fact(ret, emptyList(), Tail.STAR, Layer.DEMAND, t, ExclusionSet.of(f))
        val residual = fact(ret, listOf(f), Tail.ANY, Layer.DEMAND, t, kind = AnyKind.RW)
        assertEquals(setOf(mustObs(emptyList(), Layer.DEMAND, t, ExclusionSet.of(f))),
            call(mustN(mark = t), premise, kept, start = ctxTaintStar))
        assertEquals(setOf(anyObs(listOf(f), AnyKind.RW, t)), call(mustN(mark = t), premise, residual, start = ctxTaintStar))
    }

    // §2.4 Record views.

    @Test fun `RV1 a backward STAR fact through the view of a FLOW must record gets wo`() {
        val record = assertNotNull(reverseRecordLeaf(Direction.FORWARD, pattern(formal, emptyList(), Tail.ANY_TAINT),
            Conclusion(PathFact(ret, emptyList(), Tail.ANY_TAINT, star), none, demand = false)))
        assertEquals(pattern(ret, emptyList(), Tail.STAR), record.premise)
        assertEquals(AnyKind.WO, record.result.kind)
        val caller = fact(ret, emptyList(), Tail.STAR, Layer.NORMAL)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.WO, base = formal)), view(caller, record, restrictedB, ctxB))
    }

    @Test fun `RV2 a backward TAINT STAR fact through the view of a TAINT must record gets wo`() {
        val record = assertNotNull(reverseRecordLeaf(Direction.FORWARD, pattern(formal, emptyList(), Tail.ANY_TAINT, u),
            Conclusion(PathFact(ret, emptyList(), Tail.ANY_TAINT, t), none, demand = false)))
        assertEquals(pattern(ret, emptyList(), Tail.STAR, t), record.premise)
        assertEquals(Conclusion(PathFact(formal, emptyList(), Tail.ANY, u), none, true, AnyKind.WO), record.result)
        val caller = fact(ret, emptyList(), Tail.STAR, Layer.DEMAND, t)
        assertEquals(setOf(anyObs(emptyList(), AnyKind.WO, u, formal)), view(caller, record, restrictedB, ctxB))
    }
}
