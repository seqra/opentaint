package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.MalformedYamlException
import it.krzeminski.snakeyaml.engine.kmp.api.LoadSettings
import it.krzeminski.snakeyaml.engine.kmp.api.lowlevel.Parse
import it.krzeminski.snakeyaml.engine.kmp.exceptions.MarkedYamlEngineException

/**
 * The syntax error in [text] with the parser problem as the cause. kaml folds the context, the
 * problem, and the source excerpts into [message] and drops the parser exception, so [text] is
 * parsed again for the problem. An error that only kaml finds, such as a second document, has the
 * text of kaml as the cause and no location: kaml points at the line before the error.
 */
fun MalformedYamlException.toSyntaxProblem(text: String): LoadProblem {
    val problem = parserProblem(text) ?: return InvalidYaml(message).toProblem()
    return InvalidYaml(problem).toProblem(location)
}

private fun parserProblem(text: String): String? = try {
    Parse(LoadSettings.builder().setCodePointLimit(Int.MAX_VALUE).build()).parse(text).forEach { }
    null
} catch (e: MarkedYamlEngineException) {
    e.problem
}
