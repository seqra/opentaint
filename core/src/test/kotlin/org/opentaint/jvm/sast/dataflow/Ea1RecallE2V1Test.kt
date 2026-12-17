package org.opentaint.jvm.sast.dataflow

import org.junit.jupiter.api.Test
import org.opentaint.dataflow.configuration.jvm.serialized.*
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Argument
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Result
import kotlin.test.assertEquals

/**
 * The EA1 recall examples EAE1-EAE3 of spec/any-kinds.md §4.4 (E2V1Sample, ported from proto/flow-twin-20261204).
 * Each entry has one true source/sink pair; PJ and PR keep it (spec/pj-pr.md §6).
 */
class Ea1RecallE2V1Test : AnalysisTest() {
    override val sourceFileExtension = "java"
    private val cls = "test.samples.bidi.E2V1Sample"
    private val t = "T"
    private val obj = "test.samples.bidi.E2V1Sample\$Obj"
    private fun any(base: PositionBase) = PositionBaseWithModifiers.WithModifiers(base, listOf(PositionModifier.AnyField))
    private fun at(base: PositionBase) = PositionBaseWithModifiers.BaseOnly(base)
    private fun field(base: PositionBase, name: String) = PositionBaseWithModifiers.WithModifiers(base,
        listOf(PositionModifier.Field(obj, name, "java.lang.Object")))

    private val config = SerializedTaintConfig(
        source = listOf(
            SerializedRule.Source(functionMatcher(cls, "src"), taint = listOf(SerializedTaintAssignAction(t, pos = at(Result)))),
            SerializedRule.Source(functionMatcher(cls, "cond"),
                condition = SerializedCondition.ContainsMark(t, field(Argument(0), "g")),
                taint = listOf(SerializedTaintAssignAction(t, pos = any(Result)))),
        ),
        sink = listOf(SerializedRule.Sink(functionMatcher(cls, "sink"),
            condition = SerializedCondition.ContainsMark(t, any(Argument(0))), id = "e2v1-sink",
            meta = SinkMetaData(note = "e2v1-sink"))),
    )

    private fun check(entry: String, limits: List<Int>, tag: String) {
        println("ALTCASE begin E2V1:$tag")
        val r = runBidiAcceptance(config, cls, entry, limits)
        val confirmed = r.report.entries.count { !it.provisional }
        println("E2V1_RECALL $tag limits=$limits end=${r.report.end.reason} run=${r.report.end.run} " +
            "status=${r.report.end.status} confirmed=$confirmed provisional=${r.report.entries.count { it.provisional }}")
        assertEquals(1, confirmed, "$tag: the true source/sink pair is confirmed")
    }

    @Test fun direct() = check("entry", listOf(1, 1, 2), "direct")
    @Test fun wrapped() = check("entry2", listOf(1, 1, 2, 3, 4), "wrapped")
    @Test fun plain() = check("entry3", listOf(1, 1, 2, 3, 4), "plain")
}
