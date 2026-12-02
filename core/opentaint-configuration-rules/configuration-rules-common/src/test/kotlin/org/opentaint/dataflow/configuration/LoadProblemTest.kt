package org.opentaint.dataflow.configuration

import kotlin.test.Test
import kotlin.test.assertEquals

class LoadProblemTest {
    @Test
    fun `foreign cause is collapsed to one line and a blank one is dropped`() {
        assertEquals(listOf("expected a list, but got a scalar value"), foreignCauses("  expected a list,\n  but got\ta scalar value\n"))
        assertEquals(emptyList(), foreignCauses(null) + foreignCauses(" \n"))
    }

    @Test
    fun `foreign cause is shortened to 160 characters`() {
        val cause = foreignCauses("a".repeat(100) + " " + "b".repeat(100)).single()
        assertEquals(160, cause.length)
        assertEquals("a".repeat(100) + " " + "b".repeat(58) + "…", cause)
    }

    @Test
    fun `values are joined with a conjunction`() {
        assertEquals("`a`", listOf("a").joinWithOr { "`$it`" })
        assertEquals("`a` or `b`", listOf("a", "b").joinWithOr { "`$it`" })
        assertEquals("`a`, `b`, and `c`", listOf("a", "b", "c").joinWithAnd { "`$it`" })
    }
}
