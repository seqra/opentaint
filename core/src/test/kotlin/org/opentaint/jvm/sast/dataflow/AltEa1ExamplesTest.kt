package org.opentaint.jvm.sast.dataflow

import org.junit.jupiter.api.Test
import org.opentaint.dataflow.configuration.jvm.serialized.*
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Argument
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Result

/**
 * The motivation examples of the EA1 alternative (AltEa1Sample; spec/pj-pr.md §5, the PJ start and the PR read). Prints
 * the report of each entry.
 */
class AltEa1ExamplesTest : AnalysisTest() {
    override val sourceFileExtension = "java"
    private val cls = "test.samples.bidi.AltEa1Sample"
    private val t = "T"
    private fun any(base: PositionBase) = PositionBaseWithModifiers.WithModifiers(base, listOf(PositionModifier.AnyField))
    private fun at(base: PositionBase) = PositionBaseWithModifiers.BaseOnly(base)

    private val config = SerializedTaintConfig(
        source = listOf(SerializedRule.Source(functionMatcher(cls, "src"),
            taint = listOf(SerializedTaintAssignAction(t, pos = at(Result)))),
            SerializedRule.Source(functionMatcher(cls, "srcU"),
                taint = listOf(SerializedTaintAssignAction("U", pos = at(Result))))),
        sink = listOf(SerializedRule.Sink(functionMatcher(cls, "sink"),
            condition = SerializedCondition.ContainsMark(t, any(Argument(0))), id = "alt-sink",
            meta = SinkMetaData(note = "alt-sink"))),
    )

    private val limits = listOf(1, 1, 2, 3, 4, 5, 6, 7)

    private fun check(entry: String) {
        println("ALTCASE begin $entry")
        val r = runBidiAcceptance(config, cls, entry, limits)
        val confirmed = r.report.entries.count { !it.provisional }
        println("ALTCASE $entry end=${r.report.end.reason} run=${r.report.end.run} status=${r.report.end.status} " +
            "confirmed=$confirmed provisional=${r.report.entries.count { it.provisional }} output=${r.output.size}")
        for (e in r.report.entries) println("ALTCASE   entry ${e.descriptor} provisional=${e.provisional}")
    }

    @Test fun m1() = check("entryM1")
    @Test fun m2() = check("entryM2")
    @Test fun m3() = check("entryM3")
    @Test fun m4() = check("entryM4")
    @Test fun m5() = check("entryM5")
    @Test fun m6() = check("entryM6")
    /** M7 (spec pj-pr §9, HC13): a target inside the entry region; the result as the head. */
    @Test fun m7() = check("entryM7")
    /** M7s (spec pj-pr §9): the sink variant in F; the result as the head. */
    @Test fun m7s() = check("entryM7s")
}
