package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.MarkSet
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.TestMark
import org.opentaint.dataflow.bidi.fixtures.testApManager
import org.opentaint.dataflow.bidi.fixtures.testDeclarations
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*

class ImmutableGroupFastPathsTest {
    private val m = testApManager(Cancellation(), declarations = testDeclarations(
        TestMark("T", MarkGroupKey.Rule("one")), TestMark("U", MarkGroupKey.Rule("one")),
        TestMark("V", MarkGroupKey.Rule("two")),
    ))
    private val t = m.marks.full("T")
    private val g = m.marks.group(m.marks.groupOf(t))
    private val u = m.marks.full("U")
    private val v = m.marks.full("V")
    private val h = m.marks.group(m.marks.groupOf(v))

    @Test fun `attached normalized exclusions retain their object on repeated catalog attachment`() {
        // Both FULL and GROUP exclusions use the same private factory invariant.
        for (atoms in listOf(listOf(t, u), listOf(g), listOf(g, t, h, TaintMark.ZERO))) {
            val value = MarkExclusions.fromMarks(MarkSet(atoms.map { it.id }.toIntArray()), m.marks)
            assertSame(value, value.withCatalog(m.marks))
            assertSame(value, value.projected(m.marks, MarkMode.FULL))
        }
    }
}
