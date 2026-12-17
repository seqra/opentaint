package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.fixtures.emit
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.store.DemandStore
import kotlin.test.*

/** Literal boundary expectations, with scalar and packed adapters checked together. */
class RestrictedDemandBoundaryTest {
    private val fixture = StoreFixtures()
    private val m = fixture.manager
    private val ops = fixture.ops
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val f = fixture.field("f")
    private val g = fixture.field("g")
    private val h = fixture.field("h")
    private val t = MarkSlot.Concrete(fixture.mark("T"))
    private val u = MarkSlot.Concrete(fixture.mark("U"))
    private fun p(path: List<Int> = emptyList(), tail: Tail = Tail.ANY, mark: MarkSlot = t,
                  e: ExclusionSet = ExclusionSet.Empty, base: AccessPathBase = x) =
        Pattern(PathFact(base, path, tail, mark), e)
    private fun emit(entry: Pattern, actual: Pattern): Set<Pattern> {
        val demand = DemandPattern(entry, null)
        val layer = if (actual.fact.tail == Tail.ANY || actual.fact.tail == Tail.STAR && actual.fact.mark is MarkSlot.Concrete)
            Layer.DEMAND else Layer.NORMAL
        val packed = m.factsOf(actual.fact, actual.exclusion, layer)
        val result = ops.emit(demand, packed).map { it.toPattern() }.toSet()
        // proto/ea1-pj (spec pj-pr §2.1, emitPJ): where PJ applies (the EA1 condition of r43), the C2 of the projection
        // `x.p.*(markA)/∅` at the entry; else the primary and, at a FLOW ANY entry with the added fact strictly below
        // it, the companion (CP1); no FLOW form (NF1).
        val p=entry.fact.path
        val q=actual.fact.path
        val pj=actual.fact.tail==Tail.STAR && entry.fact.tail!=Tail.ANY_TAINT && entry.fact.base==actual.fact.base &&
            markSub(entry.fact.mark,actual.fact.mark,m.marks) && q.size<p.size && p.startsWith(q) &&
            actual.tailAdmits(p.drop(q.size))
        val added=if(pj) Pattern(PathFact(actual.fact.base,p,Tail.STAR,actual.fact.mark),ExclusionSet.Empty) else actual
        val primary=org.opentaint.dataflow.bidi.ap.emit(entry,added,m.marks)
        val expected=buildSet {
            if(primary!=null) {
                add(primary)
                if(entry.fact.tail==Tail.ANY && entry.fact.mark is MarkSlot.Star &&
                    added.fact.path.size>entry.fact.path.size && added.fact.path.startsWith(entry.fact.path))
                    add(Pattern(entry.fact.copy(tail=Tail.EXACT,mark=MarkSlot.STAR),ExclusionSet.Empty))
            }
        }
        assertEquals(expected,result)
        return result
    }

    @Test
    fun `entry emission cannot obtain concrete T from FLOW but abstract entries share FLOW`() {
        val flowEntry = p(listOf(f), Tail.STAR, MarkSlot.STAR)
        val concreteEntry = p(listOf(f))
        val flowExcludingU = MarkSlot.Star(m.markSetOf(u.mark))
        for (actualMark in listOf(t, u, MarkSlot.STAR, flowExcludingU)) {
            val actual = p(listOf(f), Tail.ANY, actualMark)
            // NF1: the concrete STAR primary has no FLOW form.
            assertEquals(if (actualMark == t) setOf(p(listOf(f),Tail.STAR)) else emptySet(), emit(concreteEntry, actual))
            assertEquals(setOf(flowEntry.copy(fact = flowEntry.fact.copy(tail = Tail.EXACT))), emit(flowEntry, actual))
            assertEquals(setOf(p(listOf(f), Tail.STAR, MarkSlot.STAR)), emit(p(listOf(f), Tail.ANY, MarkSlot.STAR), actual))
        }
    }

    @Test
    fun `STAR entry is a real meet and must input stays must with both exclusions`() {
        val entry = p(listOf(f), Tail.STAR, e = ExclusionSet.of(h))
        val builder = DemandStore.Builder(m)
        assertTrue(builder.add(fixture.method, DemandPattern(entry, p(base = ret))))
        for (tail in listOf(Tail.STAR, Tail.ANY_TAINT)) {
            val actual = p(listOf(f), tail, e = ExclusionSet.of(g))
            assertEquals(setOf(p(listOf(f), Tail.EXACT)), emit(entry, actual))
        }
        assertEquals(setOf(p(listOf(f), Tail.EXACT)), emit(entry, p(listOf(f), Tail.EXACT)))
        assertEquals(setOf(p(listOf(f), Tail.EXACT)), emit(entry, p(listOf(f))))
    }

    @Test
    fun `broader uniform input admits ANY and STAR demand uses a point query`() {
        for (tail in listOf(Tail.STAR, Tail.ANY_TAINT)) {
            val actual = p(tail = tail, e = ExclusionSet.of(f))
            assertEquals(emptySet(), emit(p(listOf(f)), actual))   // PJe (EA1d): {f} excludes the first entry accessor
            // proto/ea1-pj (spec pj-pr §2.2, PJb): a STAR added fact above the entry gets the at-entry cell of its
            // projection: `x.g.*(T)/∅` at the `[rw-any]` entry, `x.g.$(T)` at the STAR entry (was the EA1 start `x.*(T)`).
            assertEquals(if (tail == Tail.ANY_TAINT) setOf(p(listOf(g), tail)) else setOf(p(listOf(g), Tail.STAR)),
                emit(p(listOf(g)), actual))
            assertEquals(setOf(p(listOf(g), Tail.EXACT)), emit(p(listOf(g), Tail.STAR, e = ExclusionSet.of(h)), actual))
            assertEquals(ExclusionSet.of(f), actual.exclusion)
        }
    }

    @Test
    fun `legal entry matrix preserves concrete coverage and has equal scalar and packed initials`() {
        val paths = listOf(emptyList(), listOf(f), listOf(g), listOf(f, f), listOf(f, g), listOf(g, f))
        val locations = paths + listOf(listOf(f, f, f), listOf(f, f, g), listOf(f, g, f), listOf(f, g, g),
            listOf(g, f, f), listOf(g, f, g))
        for (entryPath in paths) {
            val entries = listOf(p(entryPath, Tail.EXACT), p(entryPath), p(entryPath, Tail.STAR),
                p(entryPath, Tail.STAR, e = ExclusionSet.of(f)), p(entryPath, mark = u),
                p(entryPath, mark = MarkSlot.STAR), p(entryPath, Tail.STAR, MarkSlot.STAR),
                p(entryPath, Tail.STAR, MarkSlot.STAR, ExclusionSet.of(f)))
            for (actualPath in paths) {
                val actuals = listOf(p(actualPath, Tail.EXACT), p(actualPath),
                    p(actualPath, Tail.STAR), p(actualPath, Tail.STAR, e = ExclusionSet.of(f)),
                    p(actualPath, Tail.ANY_TAINT), p(actualPath, Tail.ANY_TAINT, e = ExclusionSet.of(f)),
                    p(actualPath, Tail.EXACT, u), p(actualPath, Tail.STAR, MarkSlot.STAR),
                    p(actualPath, Tail.STAR, MarkSlot.STAR, ExclusionSet.of(f)),
                    p(actualPath, mark = MarkSlot.Star(m.markSetOf(u.mark))))
                for (entry in entries) for (actual in actuals) {
                    val emitted = emit(entry, actual)
                    val policy = RestrictedInitialPolicy(direction = Direction.FORWARD, catalog = m.marks)
                    for (initial in emitted) {
                        assertNotEquals(Tail.ANY,initial.fact.tail)
                        val normalized=if(initial.fact.mark is MarkSlot.Star && initial.fact.tail==Tail.EXACT)
                            initial.copy(fact=initial.fact.copy(tail=Tail.STAR)) else initial
                        assertTrue(policy.canStoreInitial(entry,normalized),
                            "The complete emitted family must belong to its public C2 image: $entry -> $initial")
                    }
                    if(entry.fact.tail==Tail.ANY && actual.fact.tail==Tail.STAR && entry.fact.path==actual.fact.path &&
                        markSub(entry.fact.mark,actual.fact.mark))
                        assertTrue(emitted.any { it.fact.tail==Tail.STAR },"Same-head STAR is now an admitted identity")
                }
            }
        }
    }

    @Test
    fun `below-only RemoveAll cannot create an excluded STAR FLOW demand`() {
        assertFails { Cleaner(x, null, CleanReach.BELOW, null) }
    }

    @Test
    fun `concrete exit gate keeps correlated FLOW whole and honors excluded marks`() {
        val initial = m.initial(p(tail = Tail.STAR, mark = MarkSlot.STAR))
        val entry = p(mark = MarkSlot.STAR)
        val demand = DemandPattern(entry, p(tail = Tail.EXACT, mark = t, base = ret))
        for ((excluded, allowed) in listOf(MarkSet.EMPTY to true,
            m.markSetOf(t.mark) to false, m.markSetOf(u.mark) to true)) {
            val conclusion = m.factsOf(p(tail = Tail.STAR, mark = MarkSlot.Star(excluded), base = ret).fact,
                ExclusionSet.Empty, Layer.NORMAL)
            val restricted = ops.restrict(initial, conclusion, demand)
            assertEquals(if (allowed) listOf(conclusion) else emptyList(), restricted)
        }
        // NF1 (spec any-kinds §4): no FLOW-form clause; a concrete ANY entry does not store a FLOW start.
        val flow = m.factsOf(p(tail = Tail.STAR, mark = MarkSlot.STAR, base = ret).fact,
            ExclusionSet.Empty, Layer.NORMAL)
        assertTrue(ops.restrict(initial,flow,DemandPattern(p(),p(mark=t,base=ret))).isEmpty())
    }
}
