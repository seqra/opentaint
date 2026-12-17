package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.MarkSet
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.FieldAccessor
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.fixtures.TestMark
import org.opentaint.dataflow.bidi.fixtures.testApManager
import org.opentaint.dataflow.bidi.fixtures.testDeclarations
import org.opentaint.dataflow.util.Cancellation
import kotlin.test.*

/** The oracle uses immutable keys and scalar set denotation. It does not call
 * runtimeAtom, runtimeMarks, projected or withCatalog to compute expectations. */
class GroupNormalizationReferenceTest {
    private val declarations = testDeclarations(
        TestMark("T", MarkGroupKey.Rule("same")),
        TestMark("U", MarkGroupKey.Rule("same")),
        TestMark("late", MarkGroupKey.Rule("same")),
        TestMark("V", MarkGroupKey.Rule("other")),
    )
    private val m = testApManager(Cancellation(), declarations = declarations)
    private val table = m.marks
    private val t = table.full("T")
    private val u = table.full("U")
    private val v = table.full("V")
    private val g = table.group(table.groupOf(t))
    private val h = table.group(table.groupOf(v))
    private val atoms = listOf(TaintMark.ZERO, t, u, v, g, h)
    private val full = ApMode(false, Direction.BACKWARD, 1)

    private fun referenceAtom(table: MarkTable, mark: TaintMark): TaintMark = when (val key = table.key(mark)) {
        MarkAtomKey.ControlZero -> TaintMark.ZERO
        is MarkAtomKey.Full -> table.group(key.mark.group)
        is MarkAtomKey.Group -> table.group(key.id)
    }

    private fun referenceNormalized(table: MarkTable, input: Iterable<TaintMark>): Set<TaintMark> {
        val unique = input.toSet()
        val groups = unique.mapNotNull { (table.key(it) as? MarkAtomKey.Group)?.id }.toSet()
        return unique.filterTo(linkedSetOf()) {
            val key = table.key(it)
            key !is MarkAtomKey.Full || key.mark.group !in groups
        }
    }

    private fun referenceContains(table: MarkTable, selectors: Set<TaintMark>, mark: TaintMark): Boolean {
        if (mark in selectors) return true
        val fullKey = table.key(mark) as? MarkAtomKey.Full ?: return false
        return selectors.any { (table.key(it) as? MarkAtomKey.Group)?.id == fullKey.mark.group }
    }

    private fun subsets(): Sequence<List<TaintMark>> = (0 until (1 shl atoms.size)).asSequence().map { mask ->
        atoms.filterIndexed { index, _ -> mask and (1 shl index) != 0 }
    }

    @Test fun `all typed atoms keep their FULL runtime identity`() {
        for (atom in atoms) {
            if (table.key(atom) is MarkAtomKey.Group) {
                assertFailsWith<IllegalArgumentException> { table.runtimeAtom(atom, MarkMode.FULL) }
            } else {
                assertEquals(atom, table.runtimeAtom(atom, MarkMode.FULL))
            }
        }
    }

    @Test fun `private exclusion factories and projection match symbolic scalar denotation`() {
        for (members in subsets()) {
            val selectors = referenceNormalized(table, members)
            val attached = MarkExclusions.fromMarks(MarkSet(members.map { it.id }.toIntArray()), table)
            assertEquals(selectors, attached.ids.map(::TaintMark).toSet())
            atoms.forEach { assertEquals(referenceContains(table, selectors, it), it in attached) }
            assertEquals(attached, attached.withCatalog(table))
            assertEquals(attached, attached.projected(table, MarkMode.FULL))
            val detached = MarkExclusions.fromMarks(MarkSet(members.map { it.id }.toIntArray()))
            assertEquals(selectors, detached.withCatalog(table).ids.map(::TaintMark).toSet())
        }
    }

    @Test fun `FULL attachment rejects foreign catalog`() {
        val foreign = MarkTable(declarations)
        val foreignV = foreign.full("V") // atom 1, while atom 1 is T in the target table
        val foreignH = foreign.group(foreign.groupOf(foreignV)) // atom 2, target U
        val attached = MarkExclusions.fromMarks(MarkSet(listOf(foreignV, foreignH).map { it.id }.toIntArray()), foreign)
        assertFailsWith<IllegalArgumentException> { attached.withCatalog(table) }
        assertFailsWith<IllegalArgumentException> { attached.projected(table, MarkMode.FULL) }
        // Empty exclusions have no catalog even if a caller supplied one.
        assertSame(MarkExclusions.EMPTY, MarkExclusions.fromMarks(MarkSet.EMPTY, foreign).withCatalog(table))
    }

    @Test fun `group exclusion covers a later first use but finite FULL set never covers a group`() {
        val symbolic = MarkExclusions.fromMarks(MarkSet.of(g), table)
        val finite = MarkExclusions.fromMarks(MarkSet(listOf(t, u).map { it.id }.toIntArray()), table)
        val late = table.full("late")
        assertTrue(late in symbolic)
        assertFalse(late in finite)
        assertFalse(MarkExclusions.fromMarks(MarkSet.of(g), table).isSubsetOf(finite))
        assertTrue(finite.isSubsetOf(symbolic))
        assertEquals(setOf(t, u), finite.ids.map(::TaintMark).toSet())
    }

    @Test fun `runtime fact keeps a FULL taint fact`() {
        val f = m.accessors.index(FieldAccessor("Box", "f", "Box"))
        val exclusion = ExclusionSet.Concrete(intArrayOf(f))
        val root = m.taintAlg.leafNode(m.taintLeaves(MarkSet(intArrayOf(t.id, h.id)),
            MarkSet(intArrayOf(u.id, v.id))))
        val input = m.taintTree(AccessPathBase.Argument(0), Layer.NORMAL, root, exclusion, Tail.ANY_TAINT)
        assertSame(input, m.runtimeFact(input, full))
    }
}
