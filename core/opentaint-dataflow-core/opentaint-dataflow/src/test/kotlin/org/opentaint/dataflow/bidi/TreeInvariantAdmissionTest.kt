package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.EngineShellFixtures
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.store.*
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*

class TreeInvariantAdmissionTest {
    private fun members(ap: ApManager, facts: Facts): Set<Facts> = buildSet {
        for (packet in facts.membershipPackets(ap)) for (leaf in ApOps(ap).leaves(packet)) {
            val value = ap.factsOf(leaf.fact, leaf.exclusion, packet.layer, packet.leafKind(leaf))
            add(if (value is TaintTree && (packet as TaintTree).protectionClass()) value.withProtection(value.root)
                else value)
        }
    }

    /** The reference invokes C2 once per original membership, without the live selector. */
    private fun checkAdmission(config: RunConfig, ops: ApOps, callee: MethodKey, actual: Facts): Facts? {
        val ap = ops.manager
        val expected = members(ap, actual).associateWith { emitRestrictedInitials(config, ops, callee, it) }
        val evidence = C2Evidence()
        val starts = emitRestrictedInitials(config, ops, callee, actual, evidence)
        assertEquals(expected.values.flatten().toSet(), starts.toSet())
        if (starts.isEmpty()) return null
        val selected = evidence.selectOriginals(config, ap, callee, actual)
        assertEquals(expected.filterValues { it.isNotEmpty() }.keys, members(ap, selected))
        return selected
    }

    @Test
    fun `restore both original paths and protection when their cut images collide`() {
        MethodAnalysisFixtures().use { f ->
            val field = f.field("f")
            val other = f.field("g")
            val prefix = listOf(field, field)
            val demand = DemandStore.Builder(f.manager).apply {
                add(f.key, DemandPattern(f.pattern(path = prefix, tail = Tail.ANY), null))
            }.build()
            val config = f.config(3, demand = demand)
            val left = f.fact(path = prefix + field) as TaintTree
            val right = f.fact(path = prefix + other)
            val pair = f.manager.mergeAddDelta(left, right).first
            val packet = (f.manager.mergeAddDelta(pair, f.fact(path = listOf(other))).first as TaintTree)
                .withProtection(left.root)
            val live = assertIs<TaintTree>(checkAdmission(config, f.ops, f.key, packet))
            assertEquals((pair as TaintTree).withProtection(left.root), live)
            assertSame(packet.root.child(field), live.root.child(field))
            assertSame(pair, checkAdmission(config, f.ops, f.key, pair))
        }
    }

    @Test
    fun `one terminal can contain different marks and tails on either side of admission`() {
        MethodAnalysisFixtures().use { f ->
            val ap = f.manager
            val field = f.field("f")
            val other = f.field("g")
            val t = f.mark("T")
            val u = f.mark("U")
            val marks = MarkSet.of(t) + u
            val shared = ap.taintAlg.leafNode(ap.taintLeaves(marks, marks))
            val root = ap.taintAlg.node(shared.leaf, intArrayOf(field, other).sortedArray(), arrayOf(shared, shared))
            val mask = ap.taintAlg.leafNode(ap.taintLeaves(MarkSet.of(t), MarkSet.of(u)))
            for (run in 2..5) for (entryTail in listOf(Tail.EXACT, Tail.STAR, Tail.ANY))
                for (entryMark in listOf(MarkSlot.STAR, MarkSlot.Concrete(t), MarkSlot.Concrete(u))) {
                    if (entryTail == Tail.EXACT && entryMark is MarkSlot.Star) continue
                    val demand = DemandStore.Builder(ap).apply {
                        add(f.key, DemandPattern(f.pattern(path = listOf(field), tail = entryTail, mark = entryMark), null))
                    }.build()
                    val config = f.config(run, demand = demand)
                    for (kind in AnyKind.entries) {
                        val input = ap.taintTree(f.pattern().fact.base, Layer.DEMAND, root, anyTail = Tail.ANY,
                            nonSubsumable = mask, anyKind = kind)
                        checkAdmission(config, f.ops, f.key, input)
                    }
                    for (tail in listOf(Tail.STAR, Tail.ANY_TAINT)) for (layer in Layer.entries) {
                        val input = ap.taintTree(f.pattern().fact.base, layer, root, ExclusionSet.of(field), tail, mask)
                        checkAdmission(config, f.ops, f.key, input)
                    }
                }
        }
    }

    @Test
    fun `a common emitted key keeps both FLOW inputs and only the visited PJ link`() {
        MethodAnalysisFixtures().use { f ->
            val field = f.field("f")
            val other = f.field("g")
            val entry = f.pattern(path = listOf(field), tail = Tail.STAR, mark = MarkSlot.STAR)
            val config = f.config(3, demand = DemandStore.Builder(f.manager).apply {
                add(f.key, DemandPattern(entry, null))
            }.build())
            val base = f.fact(tail = Tail.STAR, mark = MarkSlot.STAR)
            val child = f.fact(path = listOf(field), tail = Tail.STAR, mark = MarkSlot.STAR)
            val good = f.manager.mergeAddDelta(base, child).first
            val bad = f.fact(path = listOf(other), tail = Tail.STAR, mark = MarkSlot.STAR)
            val actual = f.manager.mergeAddDelta(good, bad).first
            assertEquals(good, checkAdmission(config, f.ops, f.key, actual))
            val evidence = C2Evidence()
            val start = emitRestrictedInitials(config, f.ops, f.key, actual, evidence).single()
            assertEquals(Layer.NORMAL, start.layer)
            assertEquals(Tail.EXACT, start.initial.tail)
            assertEquals(mapOf(f.ops.leaves(base).single() to setOf(start.initial.toPattern(), entry)), evidence.pj)
            f.cancellation.cancel()
            assertFailsWith<Cancellation.Cancelled> { evidence.selectOriginals(config, f.manager, f.key, actual) }
        }
    }

    @Test
    fun `B2 coverage can hide a second PJ witness but its singleton probe adds no links`() {
        val f = EngineShellFixtures()
        val ap = f.manager
        val cls = ap.accessors.index(ClassStaticAccessor("C"))
        val source = f.pattern(STATIC, listOf(cls, f.field("from")), Tail.STAR, MarkSlot.STAR)
        val entry = f.pattern(STATIC, listOf(cls, f.field("to")), Tail.STAR, MarkSlot.STAR)
        val graph = DetachedStaticCallGraph.copyOf(mapOf(f.methodA to setOf(f.methodB)), f.cancellation)
        val completed = FrozenStaticCompletion.Builder(ap, graph).apply {
            addBridge(f.b, StaticGuidanceEdge.of(source, entry))
        }.build()
        val config = f.config(2, demand = DemandStore.Builder(ap).apply { withCompletion(completed) }.build())
        val root = f.fact(STATIC, tail = Tail.STAR, mark = MarkSlot.STAR)
        val child = f.fact(STATIC, listOf(cls), Tail.STAR, MarkSlot.STAR)
        val packet = ap.mergeAddDelta(root, child).first
        val evidence = C2Evidence()
        val start = emitRestrictedInitials(config, f.ops, f.a, packet, evidence).single()
        val expected = mapOf(f.ops.leaves(root).single() to setOf(start.initial.toPattern(), entry))
        assertEquals(expected, evidence.pj)
        assertEquals(listOf(start), emitRestrictedInitials(config, f.ops, f.a, child))
        assertSame(packet, evidence.selectOriginals(config, ap, f.a, packet))
        assertEquals(expected, evidence.pj)
        assertSame(packet, checkAdmission(config, f.ops, f.a, packet))
    }
}
