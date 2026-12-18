package org.opentaint.semgrep.pattern

import java.io.File

object SemgrepRuleUtils {
    fun getRuleId(ruleSetName: String, id: String): String {
        val rulePath = ruleSetName.replace(File.separatorChar, '/')
        return "$rulePath$SEPARATOR$id"
    }

    fun normalizeRuleId(ruleId: String): String {
        val (rulePath, id) = extractRuleSetNameAndId(ruleId) ?: return ruleId
        return getRuleId(rulePath, id)
    }

    fun extractRuleSetNameAndId(ruleId: String): Pair<String, String>? {
        val separatorPos = ruleId.indexOf(SEPARATOR)
        if (separatorPos == -1) return null

        val ruleSetName = ruleId.substring(0, separatorPos)
        val rawRuleId = ruleId.substring(separatorPos + 1)
        return ruleSetName to rawRuleId
    }

    fun getSemgrepStyleRuleId(ruleId: String): String {
        val (rulePath, rawRuleId) = extractRuleSetNameAndId(ruleId)
            ?: return ruleId

        val idParts = rulePath.split('/')
            .dropLast(1) + listOf(rawRuleId)

        return idParts.joinToString(separator = ".") { it.trim() }
    }

    private const val SEPARATOR = ':'
}
