package org.opentaint.semgrep.pattern

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals

class SemgrepRuleUtilsTest {
    @Test
    fun `semgrep-style id joins the rule set directories and the rule id with dots`() {
        val nested = SemgrepRuleUtils.getRuleId(listOf("java", "security", "xss.yaml").joinToString(File.separator), "xss")
        assertEquals(
            mapOf(nested to "java.security.xss", "xss.yaml:xss" to "xss", "xss" to "xss"),
            listOf(nested, "xss.yaml:xss", "xss").associateWith(SemgrepRuleUtils::getSemgrepStyleRuleId),
        )
    }
}
