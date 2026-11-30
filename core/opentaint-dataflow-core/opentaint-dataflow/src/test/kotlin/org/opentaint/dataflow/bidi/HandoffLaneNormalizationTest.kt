package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.FieldAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.ap.ExclusionSet
import org.opentaint.dataflow.bidi.driver.HandoffLaneNormalization
import org.opentaint.dataflow.bidi.driver.HandoffServiceKeys
import org.opentaint.dataflow.bidi.fixtures.COMMON_FIXTURE_MARK_NAMES
import org.opentaint.dataflow.bidi.fixtures.StoreFixtures
import org.opentaint.dataflow.bidi.fixtures.fixtureMarkDeclarations
import org.opentaint.dataflow.bidi.store.RunSummaryStore
import kotlin.test.*

/**
 * Rule H1S (spec/must-cover-apply-implementation.md II.3, C5; the Stirling record
 * docs/design/owasp-cycle-stirling-split-20261126.md §4.2 and §5.6): the hand-off read groups the TAINT rows of a store
 * by lane (premise, base, layer, protection class), sorts a lane of two or more rows by a launch-independent key, and
 * removes from each row the coordinates that the other current rows cover by the in-layer law (rows R1-R5 of N.4).
 * Rows are not merged; the output keeps the store order. FLOW, REACH, mixed protection and one-row lanes do not change.
 */
class HandoffLaneNormalizationTest {
    private val fx = StoreFixtures(markDeclarations = fixtureMarkDeclarations(COMMON_FIXTURE_MARK_NAMES + "xss"))
    private val m = fx.manager
    private val lanes = HandoffLaneNormalization(m, HandoffServiceKeys(m))
    private val x = AccessPathBase.Argument(0)
    private val ret = AccessPathBase.Return
    private val f = fx.field("f")
    private val g = fx.field("g")
    private val h = fx.field("h")
    private val T = MarkSlot.Concrete(fx.mark("T"))
    private val U = MarkSlot.Concrete(fx.mark("U"))
    private val NONE = ExclusionSet.Empty
    private val P = m.initial(x, null, Tail.EXACT, NONE, T)
    private val P2 = m.initial(x, m.path(listOf(f)), Tail.EXACT, NONE, T)

    private fun ex(vararg ids: Int): ExclusionSet = ExclusionSet.of(ids)
    private fun taint(path: List<Int>, tail: Tail, layer: Layer, e: ExclusionSet = NONE, mark: MarkSlot = T,
                      base: AccessPathBase = x): TaintTree =
        m.factsOf(PathFact(base, path, tail, mark), e, layer) as TaintTree
    private fun demand(path: List<Int>, tail: Tail, e: ExclusionSet = NONE, mark: MarkSlot = T,
                       base: AccessPathBase = x) = taint(path, tail, Layer.DEMAND, e, mark, base)
    private fun normal(path: List<Int>, tail: Tail, e: ExclusionSet = NONE, mark: MarkSlot = T,
                       base: AccessPathBase = x) = taint(path, tail, Layer.NORMAL, e, mark, base)
    private fun merged(vararg trees: TaintTree): TaintTree {
        val first = trees.first()
        val span = trees.firstOrNull { it.root.hasAny }
        return m.taintTree(first.base, first.layer,
            trees.drop(1).fold(first.root) { root, t -> m.taintAlg.mergeAdd(root, t.root) },
            span?.exclusion ?: NONE, span?.anyTail ?: Tail.ANY_TAINT)
    }
    private fun TaintTree.protect(): TaintTree = withProtection(root)
    private fun leaves(facts: Facts?): Set<Pattern> = facts?.let { fx.ops.leaves(it).toSet() } ?: emptySet()
    private fun pat(path: List<Int>, tail: Tail, e: ExclusionSet = NONE, mark: MarkSlot = T,
                    base: AccessPathBase = x) = Pattern(PathFact(base, path, tail, mark), e)
    private fun normalize(vararg edges: Pair<PremiseKey, Facts>) = lanes.normalize(edges.asSequence())
    private fun lane(vararg trees: TaintTree): List<TaintTree?> = subsumeTaintLane(m, trees.toList())

    /** Asserts each output row is the input object, in the input order. */
    private fun assertUnchanged(edges: List<Pair<PremiseKey, Facts>>) {
        val out = lanes.normalize(edges.asSequence())
        assertEquals(edges.size, out.size, "No row is removed")
        for ((i, edge) in edges.withIndex()) {
            assertSame(edge.first, out[i].first)
            assertSame(edge.second, out[i].second, "Row $i keeps its object and its store position")
        }
    }

    // The Stirling-PDF lane (§4.1): owner decodeMimeHeader(String), premise ret.*/xss, backward run 6; the exact row
    // ret.* -> {arg(0).X.$/xss},D,P next to the MAY row ret.* -> {arg(0).MAY/xss},D,P.
    private val xss = MarkSlot.Concrete(fx.mark("xss"))
    private val bytes = m.accessors.index(FieldAccessor("java.lang.String", "bytes", "byte[]"))
    private val group = m.accessors.index(FieldAccessor("java.util.regex.Matcher", "group", "java.lang.String"))
    private val input = m.accessors.index(FieldAccessor("java.util.regex.Matcher", "input", "java.lang.CharSequence"))
    private val stirlingPremise = m.initial(ret, null, Tail.STAR, NONE, xss)
    private val stirlingMay = demand(emptyList(), Tail.ANY, mark = xss).protect()
    private val stirlingExact = demand(listOf(bytes), Tail.EXACT, mark = xss).protect()
    private val stirlingThree = merged(demand(emptyList(), Tail.EXACT, mark = xss),
        demand(listOf(group), Tail.EXACT, mark = xss), demand(listOf(input), Tail.EXACT, mark = xss)).protect()

    /** T19: the Stirling lane, in both arrival orders, through the flow-backed store and directly. */
    @Test fun stirlingLane() {
        for (exactRow in listOf(stirlingExact, stirlingThree)) {
            val handed = ArrayList<List<Pair<PremiseKey, Facts>>>()
            for (exactFirst in listOf(true, false)) {
                // The root summary store keeps the lane in two parts: the MAY row in the diagonal relations and the
                // exact row in the scalar groups. Neither arrival order removes the exact row (§4.2).
                val store = RunSummaryStore(m, flowBacked = true)
                val arrivals = if (exactFirst) listOf(exactRow, stirlingMay) else listOf(stirlingMay, exactRow)
                for (row in arrivals) assertTrue(store.addAdmittedAll(stirlingPremise, row).isNotEmpty())
                val stored = store.demandEdges(Direction.BACKWARD).toList()
                assertEquals(leaves(stirlingMay) + leaves(exactRow),
                    stored.flatMap { leaves(it.second) }.toSet(), "exactFirst=$exactFirst: the store keeps both rows")
                assertEquals(2, stored.size)
                val out = lanes.normalize(stored.asSequence())
                handed += out
                // The MAY row covers every leaf of the exact row: the exact row is removed, the MAY row stays as is.
                assertEquals(1, out.size, "exactFirst=$exactFirst")
                assertSame(stirlingPremise, out.single().first)
                val kept = out.single().second as TaintTree
                assertSame(stored.single { it.second.let { t -> t is TaintTree && t.anyTail == Tail.ANY } }.second, kept)
                assertEquals(setOf(pat(emptyList(), Tail.ANY, mark = xss)), leaves(kept))
                assertEquals(kept.root, kept.nonSubsumable, "The kept row stays protected")
            }
            assertEquals(handed[0], handed[1], "Both arrival orders hand off the same rows")
            // The same lane passed directly, in both list orders.
            for (order in listOf(listOf(exactRow, stirlingMay), listOf(stirlingMay, exactRow))) {
                val out = lanes.normalize(order.map { stirlingPremise to it as Facts }.asSequence())
                assertEquals(listOf<Pair<PremiseKey, Facts>>(stirlingPremise to stirlingMay), out)
                assertSame(stirlingMay, out.single().second)
            }
        }

        // A reduced row: a MAY row that covers one leaf of the exact row. The exact row keeps the other leaves and
        // its protection; the output keeps the input order, and both orders give the same trees.
        val groupMay = demand(listOf(group), Tail.ANY, mark = xss).protect()
        val forward = normalize(stirlingPremise to stirlingThree, stirlingPremise to groupMay)
        val backward = normalize(stirlingPremise to groupMay, stirlingPremise to stirlingThree)
        assertEquals(2, forward.size)
        assertEquals(2, backward.size)
        assertSame(groupMay, forward[1].second)
        assertSame(groupMay, backward[0].second)
        val reduced = forward[0].second as TaintTree
        assertEquals(reduced, backward[1].second)
        assertEquals(setOf(pat(emptyList(), Tail.EXACT, mark = xss), pat(listOf(input), Tail.EXACT, mark = xss)),
            leaves(reduced))
        assertEquals(Layer.DEMAND, reduced.layer)
        assertEquals(reduced.root, reduced.nonSubsumable, "A reduced protected row stays in its protection class")

        // Two rows that share a coordinate: the sort key, not the arrival order, decides which row keeps it.
        val a = merged(demand(listOf(f), Tail.EXACT), demand(listOf(g), Tail.EXACT))
        val b = merged(demand(listOf(f), Tail.EXACT), demand(listOf(h), Tail.EXACT))
        val ab = normalize(P to a, P to b)
        val ba = normalize(P to b, P to a)
        assertEquals(ab.map { it.second }.toSet(), ba.map { it.second }.toSet())
        assertEquals(1, ab.count { pat(listOf(f), Tail.EXACT) in leaves(it.second) }, "One row keeps the shared leaf")
        // The key orders `a` (leaves f, g) before `b` (leaves f, h): `a` gives the shared leaf to `b`.
        assertEquals(setOf(pat(listOf(g), Tail.EXACT)), leaves(ab[0].second))
        assertSame(b, ab[1].second)
        assertSame(b, ba[0].second)
        assertEquals(ab[0].second, ba[1].second)
    }

    /** T20: FLOW rows, REACH rows, mixed protection and one-row lanes are unchanged; an unchanged lane keeps the
     * store order. */
    @Test fun unchanged() {
        val may = demand(emptyList(), Tail.ANY)
        val exactF = demand(listOf(f), Tail.EXACT)
        // Control: in one lane the MAY row removes the exact row.
        assertEquals(listOf<Pair<PremiseKey, Facts>>(P to may), normalize(P to exactF, P to may))

        // FLOW rows (the FLOW in-layer law would cover the deeper row) and REACH rows.
        val flowPremise = m.initial(x, null, Tail.STAR, NONE, MarkSlot.STAR)
        val flowMay = m.factsOf(PathFact(ret, emptyList(), Tail.ANY, MarkSlot.STAR), NONE, Layer.DEMAND)
        val flowDeep = m.factsOf(PathFact(ret, listOf(f), Tail.ANY, MarkSlot.STAR), NONE, Layer.DEMAND)
        assertIs<FlowTree>(flowMay)
        assertUnchanged(listOf(flowPremise to flowDeep, flowPremise to flowMay))
        assertUnchanged(listOf(P to Reach.DEMAND, P to Reach.NORMAL))

        // A tree with mixed protection takes no part: it stays, and the MAY row is then alone in its lane.
        val mixed = merged(demand(listOf(f), Tail.EXACT), demand(listOf(g), Tail.EXACT)).withProtection(exactF.root)
        assertNotNull(mixed.nonSubsumable)
        assertNotEquals(mixed.root, mixed.nonSubsumable)
        assertUnchanged(listOf(P to mixed, P to may))
        assertUnchanged(listOf(P to mixed, P to may.protect()))

        // One-row lanes: a different protection class, premise, base or layer separates the rows.
        assertUnchanged(listOf(P to exactF.protect(), P to may))
        assertUnchanged(listOf(P to exactF, P to may.protect()))
        assertUnchanged(listOf(P2 to exactF, P to may))
        assertUnchanged(listOf(P to demand(listOf(f), Tail.EXACT, base = ret), P to may))
        assertUnchanged(listOf(P to normal(listOf(f), Tail.EXACT), P to may))
        assertUnchanged(listOf(P to exactF))
        assertUnchanged(emptyList())

        // A lane with no cross-row cover keeps its rows and the store order, also against the sort order.
        val sibling = demand(listOf(g), Tail.ANY)
        assertUnchanged(listOf(P to sibling, P to exactF))
        assertUnchanged(listOf(P to exactF, P to sibling))
        assertUnchanged(listOf(P to normal(emptyList(), Tail.ANY_TAINT), P to normal(emptyList(), Tail.EXACT)))

        // Several lanes and kinds in one read: the MAY row x.[any] removes x.g.[any] (R3) and x.f.$ (R2) of its lane;
        // every other row keeps its object and its store position.
        val edges = listOf<Pair<PremiseKey, Facts>>(P to sibling, flowPremise to flowDeep, P2 to exactF,
            P to exactF, P to Reach.DEMAND, P to may, P to mixed)
        val out = lanes.normalize(edges.asSequence())
        val expected = listOf(edges[1], edges[2], edges[4], edges[5], edges[6])
        assertEquals(expected.size, out.size)
        for ((i, edge) in expected.withIndex()) {
            assertSame(edge.first, out[i].first)
            assertSame(edge.second, out[i].second)
        }
    }

    /** The in-layer law of N.4 on one lane: rows R1-R5 and the cases that no row names. */
    @Test fun subsumeTaintLaneRows() {
        // R1: an exact leaf covers the same exact leaf only.
        assertEquals(listOf(null, merged(exactAt(f), exactAt(g))), lane(exactAt(f), merged(exactAt(f), exactAt(g))))
        assertKeptLane(exactAt(f), demand(emptyList(), Tail.EXACT))
        assertKeptLane(demand(emptyList(), Tail.EXACT), exactAt(f))
        assertKeptLane(exactAt(f), demand(listOf(f), Tail.EXACT, mark = U))

        // R2: a MAY leaf covers each exact leaf at or below it.
        val may = demand(emptyList(), Tail.ANY)
        assertEquals(listOf(null, may), lane(demand(emptyList(), Tail.EXACT), may))
        assertEquals(listOf(null, may), lane(exactAt(f), may))
        assertEquals(listOf(null, may), lane(demand(listOf(f, g), Tail.EXACT), may))
        assertKeptLane(demand(emptyList(), Tail.EXACT), demand(listOf(f), Tail.ANY))

        // R3: a MAY leaf covers each any leaf at or below it, of every tail.
        for (covered in listOf(demand(emptyList(), Tail.ANY_TAINT, ex(f)), demand(emptyList(), Tail.STAR, ex(f)),
            demand(listOf(f), Tail.ANY), demand(listOf(f), Tail.ANY_TAINT), demand(listOf(f), Tail.STAR)))
            assertEquals(listOf(null, may), lane(covered, may))
        assertEquals(listOf(may, null), lane(may, demand(listOf(f), Tail.ANY)), "The deeper MAY leaf goes, not the upper")
        assertKeptLane(demand(listOf(g), Tail.ANY), demand(listOf(f), Tail.ANY))

        // R4: a MUST or STAR leaf covers an any leaf of the same tail at the same path when E_y is a subset of E_x.
        val mustF = normal(emptyList(), Tail.ANY_TAINT, ex(f))
        val mustFG = normal(emptyList(), Tail.ANY_TAINT, ex(f, g))
        assertEquals(listOf(null, mustF), lane(mustFG, mustF))
        assertEquals(listOf(mustF, null), lane(mustF, mustFG))
        assertKeptLane(normal(emptyList(), Tail.ANY_TAINT, ex(g)), mustF)
        val starF = demand(emptyList(), Tail.STAR, ex(f))
        val starFG = demand(emptyList(), Tail.STAR, ex(f, g))
        assertEquals(listOf(null, starF), lane(starFG, starF))
        assertKeptLane(demand(emptyList(), Tail.STAR, ex(g)), starF)
        // ... and only the same tail.
        assertKeptLane(demand(emptyList(), Tail.STAR), demand(emptyList(), Tail.ANY_TAINT, ex(f)))
        assertKeptLane(demand(emptyList(), Tail.ANY_TAINT), demand(emptyList(), Tail.STAR, ex(f)))

        // R5: a MUST leaf covers a MUST leaf strictly below it when E_y admits the first step.
        assertEquals(listOf(null, mustF), lane(normal(listOf(g), Tail.ANY_TAINT), mustF))
        assertEquals(listOf(null, mustF), lane(normal(listOf(g, f), Tail.ANY_TAINT, ex(h)), mustF))
        assertKeptLane(normal(listOf(f), Tail.ANY_TAINT), mustF)
        // A STAR leaf covers nothing below it.
        assertKeptLane(demand(listOf(g), Tail.STAR), demand(emptyList(), Tail.STAR))

        // In one layer a MUST does not absorb a MAY leaf or an exact leaf at or below it (N.4).
        val demandMust = demand(emptyList(), Tail.ANY_TAINT)
        assertKeptLane(demand(listOf(f), Tail.ANY), demandMust)
        assertKeptLane(demand(listOf(f), Tail.EXACT), demandMust)
        assertKeptLane(demand(emptyList(), Tail.EXACT), demandMust)
        assertKeptLane(normal(emptyList(), Tail.EXACT), normal(emptyList(), Tail.ANY_TAINT))
        assertKeptLane(normal(listOf(f), Tail.EXACT), normal(emptyList(), Tail.ANY_TAINT))

        // A row loses only its covered coordinates; the reduced row keeps its header.
        val tree = merged(demand(emptyList(), Tail.EXACT), demand(listOf(f), Tail.ANY), demand(listOf(g), Tail.ANY))
        val result = lane(tree, demand(listOf(f), Tail.ANY), demand(listOf(g, h), Tail.EXACT))
        val reduced = assertNotNull(result[0])
        assertEquals(setOf(pat(emptyList(), Tail.EXACT), pat(listOf(g), Tail.ANY)), leaves(reduced))
        assertEquals(Tail.ANY, reduced.anyTail)
        assertNull(result[2], "x.g.h.$ is covered by x.g.[any] of the first row")
        assertNotNull(result[1])
    }

    /** subsumeTaintLane never merges rows: the result is aligned with the input, and each kept coordinate is one of
     * its own row. */
    @Test fun subsumeTaintLaneNeverMerges() {
        val f1 = exactAt(f)
        val g1 = exactAt(g)
        val h1 = demand(listOf(h), Tail.ANY)
        val out = lane(f1, g1, h1)
        assertEquals(3, out.size)
        assertSame(f1, out[0])
        assertSame(g1, out[1])
        assertSame(h1, out[2])

        val input = listOf(merged(exactAt(f), exactAt(g)), merged(exactAt(g), exactAt(h)), demand(listOf(g), Tail.ANY),
            merged(exactAt(f), demand(listOf(h, f), Tail.EXACT)))
        val result = subsumeTaintLane(m, input)
        assertEquals(input.size, result.size)
        for ((i, row) in result.withIndex()) if (row != null) {
            assertTrue(leaves(input[i]).containsAll(leaves(row)), "Row $i adds no coordinate")
            assertEquals(input[i].anyTail, row.anyTail)
            assertEquals(input[i].layer, row.layer)
            assertEquals(input[i].base, row.base)
        }
        // Each input coordinate is kept by some row, or covered by the MAY row x.g.[any] (R2).
        val keptLeaves = result.filterNotNull().flatMap { leaves(it) }.toSet()
        for (leaf in input.flatMap { leaves(it) }) assertTrue(leaf in keptLeaves ||
            leaf.fact.path.firstOrNull() == g, "$leaf is kept or covered")
        assertEquals(setOf(pat(listOf(f), Tail.EXACT), pat(listOf(h), Tail.EXACT), pat(listOf(g), Tail.ANY),
            pat(listOf(h, f), Tail.EXACT)), keptLeaves)
        assertEquals(1, result.filterNotNull().count { pat(listOf(f), Tail.EXACT) in leaves(it) })

        // Fewer than two rows: the input list itself.
        val single = listOf(f1)
        assertSame(single, subsumeTaintLane(m, single))
        assertTrue(subsumeTaintLane(m, emptyList()).isEmpty())
    }

    private fun exactAt(field: Int) = demand(listOf(field), Tail.EXACT)
    private fun assertKeptLane(vararg trees: TaintTree) {
        val out = lane(*trees)
        assertEquals(trees.size, out.size)
        for ((i, t) in trees.withIndex()) assertSame(t, out[i], "Row $i is not covered: ${leaves(t)}")
    }
}
