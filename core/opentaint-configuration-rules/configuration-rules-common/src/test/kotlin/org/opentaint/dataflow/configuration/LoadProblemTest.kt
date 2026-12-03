package org.opentaint.dataflow.configuration

import kotlin.test.Test
import kotlin.test.assertEquals

class LoadProblemTest {
    @Test
    fun `foreign cause is kept as it is and a blank one is dropped`() {
        val text = "while parsing a flow sequence\n at line 3, column 14:\n" + "a".repeat(200)
        assertEquals(listOf(text), foreignCauses(text))
        assertEquals(emptyList(), foreignCauses(null) + foreignCauses(" \n"))
    }

    @Test
    fun `values are joined with a conjunction`() {
        assertEquals("`a`", listOf("a").joinWithOr { "`$it`" })
        assertEquals("`a` or `b`", listOf("a", "b").joinWithOr { "`$it`" })
        assertEquals("`a`, `b`, and `c`", listOf("a", "b", "c").joinWithAnd { "`$it`" })
    }
}
