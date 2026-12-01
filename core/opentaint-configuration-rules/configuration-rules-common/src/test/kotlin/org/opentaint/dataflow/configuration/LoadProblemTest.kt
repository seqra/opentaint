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

    @Test
    fun `unknown name gets the closest valid name, or the valid names when they are few`() {
        val manyNames = listOf("cleaner", "language", "passThrough", "sink", "source", "staticFieldSource")
        assertEquals(
            mapOf(
                ("sorce" to manyNames) to "did you mean `source`?",
                ("languages" to manyNames) to "did you mean `language`?",
                ("foo" to listOf("to", "from")) to "valid properties are `from` and `to`",
                ("foo" to manyNames) to null,
            ),
            listOf("sorce" to manyNames, "languages" to manyNames, "foo" to listOf("to", "from"), "foo" to manyNames)
                .associateWith { (name, validNames) -> validNamesCause(name, validNames, "properties") },
        )
    }
}
