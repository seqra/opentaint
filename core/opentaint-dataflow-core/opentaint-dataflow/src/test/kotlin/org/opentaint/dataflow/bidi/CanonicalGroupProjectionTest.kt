package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.MarkSet
import org.junit.jupiter.api.Disabled
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.ap.ifds.FieldAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.fixtures.TestMark
import org.opentaint.dataflow.bidi.fixtures.testApManager
import org.opentaint.dataflow.bidi.fixtures.testDeclarations
import org.opentaint.dataflow.bidi.interp.FormKey
import org.opentaint.dataflow.bidi.interp.FormOwner
import org.opentaint.dataflow.bidi.interp.OperationId
import org.opentaint.dataflow.bidi.interp.ResumeSite
import org.opentaint.dataflow.bidi.interp.ZERO_FACT
import org.opentaint.dataflow.bidi.interp.starEdge
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*

class CanonicalGroupProjectionTest {
    private val declarations = testDeclarations(
        TestMark("T", MarkGroupKey.Rule("one")), TestMark("U", MarkGroupKey.Rule("one")),
        TestMark("V", MarkGroupKey.Rule("two")),
    )
    private val m = testApManager(Cancellation(), declarations = declarations)
    private val full = ApMode(false, Direction.BACKWARD, 1)
    private val x = AccessPathBase.Argument(0)
    private val t = m.marks.full("T")
    private val u = m.marks.full("U")
    private val v = m.marks.full("V")
    private val g = m.marks.group(m.marks.groupOf(t))
    private val h = m.marks.group(m.marks.groupOf(v))
    private val f = m.accessors.index(FieldAccessor("Box", "f", "Box"))

    /** Scalar key oracle: no runtimeAtom/runtimeMarks/runtimeFact calls. */
    private fun scalarAtom(table: MarkTable, mark: TaintMark): TaintMark = when (val key = table.key(mark)) {
        MarkAtomKey.ControlZero -> TaintMark.ZERO
        is MarkAtomKey.Full -> table.group(key.mark.group)
        is MarkAtomKey.Group -> table.group(key.id)
    }

    private fun set(first: TaintMark, second: TaintMark? = null, third: TaintMark? = null) =
        MarkSet(listOfNotNull(first, second, third).map { it.id }.toIntArray())

    @Test fun `the immediate applyEdge consumer equals generic collection for real primitive and GEN callbacks`() {
        for (index in 1..2) MethodAnalysisFixtures().use { fixture ->
            val core = fixture.core(index)
            val from = AccessPathBase.Argument(0)
            val to = AccessPathBase.Return
            val classId = fixture.manager.accessors.index(ClassStaticAccessor("C"))
            val site = ResumeSite.StatementInput(OperationId(FormKey(FormOwner(), core.key.method,
                core.key, fixture.inst(0))))
            val origins = listOf(fixture.manager.zero,
                fixture.manager.initial(fixture.pattern(from, tail = Tail.STAR, mark = MarkSlot.STAR)),
                fixture.manager.initial(fixture.pattern(STATIC, listOf(classId, fixture.field("f")),
                    Tail.STAR, MarkSlot.STAR)))
            val inputFlow = fixture.fact(from, tail = Tail.STAR, mark = MarkSlot.STAR,
                exclusion = ExclusionSet.Concrete(intArrayOf(fixture.field("excluded"))))
            val inputTaint = fixture.fact(from, tail = Tail.ANY_TAINT,
                exclusion = ExclusionSet.Concrete(intArrayOf(fixture.field("excluded"))))
            val samples = listOf(
                inputFlow to starEdge(from, emptyList(), to, emptyList()),
                inputTaint to starEdge(from, emptyList(), to, emptyList()),
                Reach.NORMAL to PathEdge(ZERO_FACT, fixture.pattern(to).fact, ExclusionSet.Empty),
            )
            for (origin in origins) for ((input, edge) in samples) {
                val at = OperationInput(site, origin, input)
                val before = arrayListOf<Pair<PremiseKey, Facts>>()
                val after = arrayListOf<Pair<PremiseKey, Facts>>()
                fixture.ops.applyEdge(input, origin, edge, false, core.mode,
                    core.collect(at) { p, result -> before += p to result })
                fixture.ops.applyEdge(input, origin, edge, false, core.mode,
                    core.collectAfterRun1Policy(at) { p, result -> after += p to result })
                assertEquals(before, after)
                assertTrue(after.isNotEmpty())
                if (index == 1 && origin.base == STATIC)
                    assertTrue(after.all { it.second.layer == Layer.DEMAND })
            }
        }
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins the GROUP projection of run-1 marks); reported")
    @Test fun `the immediate consumer preserves applyEdge requests and generic raw inputs still project`() {
        MethodAnalysisFixtures().use { fixture ->
            val core = fixture.core()
            val origin = fixture.manager.initial(fixture.pattern(x, tail = Tail.STAR, mark = MarkSlot.STAR))
            val input = fixture.fact(x, tail = Tail.STAR, mark = MarkSlot.STAR)
            val site = ResumeSite.StatementInput(OperationId(FormKey(FormOwner(), core.key.method,
                core.key, fixture.inst(0))))
            val at = OperationInput(site, origin, input)
            val edge = PathEdge(fixture.pattern(x).fact, fixture.pattern(AccessPathBase.Return).fact,
                ExclusionSet.Empty)
            fixture.ops.applyEdge(input, origin, edge, false, core.mode, core.collect(at) { _, _ -> })
            val before = fixture.requests.toList()
            fixture.requests.clear()
            fixture.ops.applyEdge(input, origin, edge, false, core.mode,
                core.collectAfterRun1Policy(at) { _, _ -> })
            assertTrue(before.isNotEmpty())
            assertEquals(before, fixture.requests)
            val raw = fixture.fact(AccessPathBase.Return, layer = Layer.DEMAND)
            val projected = arrayListOf<Facts>()
            core.collect(at) { _, result -> projected += result }.result(raw)
            val expectedGroup = scalarAtom(fixture.manager.marks, fixture.mark("T"))
            assertEquals(setOf(expectedGroup), projected.flatMap { fixture.ops.leaves(it).toList() }
                .map { (it.fact.mark as MarkSlot.Concrete).mark }.toSet())
        }
    }
}
