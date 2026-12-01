package org.opentaint.dataflow.configuration

import kotlin.test.Test
import kotlin.test.assertEquals

class LoadProblemTest {
    @Test
    fun `foreign causes are collapsed to one line each`() {
        assertEquals(
            LoadProblem("Invalid value", listOf("expected a list, but got a scalar value")),
            LoadProblem.withForeignCauses("Invalid value", listOf("  expected a list,\n  but got\ta scalar value\n", null, " \n")),
        )
    }

    @Test
    fun `foreign causes are shortened to 160 characters`() {
        val cause = LoadProblem.withForeignCauses("Invalid value", listOf("a".repeat(100) + " " + "b".repeat(100))).causes.single()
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
