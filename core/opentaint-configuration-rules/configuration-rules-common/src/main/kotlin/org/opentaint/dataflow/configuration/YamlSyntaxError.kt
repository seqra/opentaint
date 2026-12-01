package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.MalformedYamlException
import it.krzeminski.snakeyaml.engine.kmp.api.LoadSettings
import it.krzeminski.snakeyaml.engine.kmp.api.lowlevel.Parse
import it.krzeminski.snakeyaml.engine.kmp.exceptions.MarkedYamlEngineException

/**
 * The syntax error in [text] with the parser problem as the cause. kaml folds the context, the
 * problem, and the source excerpts into [message] and drops the parser exception, so [text] is
 * parsed again for the problem.
 */
fun MalformedYamlException.toSyntaxProblem(text: String): LoadProblem =
    LoadProblem.withForeignCauses("Invalid YAML at line $line, column $column", listOf(parserProblem(text)))

private fun parserProblem(text: String): String? = try {
    Parse(LoadSettings.builder().setCodePointLimit(Int.MAX_VALUE).build()).parse(text).forEach { }
    null
} catch (e: MarkedYamlEngineException) {
    e.problem
}
