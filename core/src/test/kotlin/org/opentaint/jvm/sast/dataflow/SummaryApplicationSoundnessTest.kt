package org.opentaint.jvm.sast.dataflow

import org.junit.jupiter.api.Test
import org.opentaint.dataflow.configuration.jvm.serialized.*
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Argument
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Result
import kotlin.test.assertTrue

/**
 * Summary application soundness tests (test first; docs/design/summary-application-strategy-20261208.md §5, proto
 * branch proto/sapp-ablation-20261208). Each test is a program whose confirmed finding needs one property of the
 * summary application at a call; the comment of each test names the property.
 */
class SummaryApplicationSoundnessTest : AnalysisTest() {
    override val sourceFileExtension = "java"
    private val cls = "test.samples.bidi.SummaryApplicationSample"
    private val node = "test.samples.bidi.SummaryApplicationSample\$Node"
    private val t = "T"
    private fun any(base: PositionBase) = PositionBaseWithModifiers.WithModifiers(base, listOf(PositionModifier.AnyField))
    private fun at(base: PositionBase) = PositionBaseWithModifiers.BaseOnly(base)
    private fun belowField(base: PositionBase, field: String) = PositionBaseWithModifiers.WithModifiers(base,
        listOf(PositionModifier.Field(node, field, node), PositionModifier.AnyField))

    private val config = SerializedTaintConfig(
        source = listOf(
            SerializedRule.Source(functionMatcher(cls, "srcAll"),
                taint = listOf(SerializedTaintAssignAction(t, pos = any(Result)))),
            SerializedRule.Source(functionMatcher(cls, "src"),
                taint = listOf(SerializedTaintAssignAction(t, pos = at(Result)))),
            SerializedRule.Source(functionMatcher(cls, "srcN"),
                taint = listOf(SerializedTaintAssignAction(t, pos = at(Result)))),
            SerializedRule.Source(functionMatcher(cls, "markBelowG"),
                taint = listOf(SerializedTaintAssignAction(t, pos = belowField(Argument(0), "g")))),
        ),
        sink = listOf(
            SerializedRule.Sink(functionMatcher(cls, "observeBelow"),
                condition = SerializedCondition.ContainsMark(t, any(Argument(0))), id = "sapp-below",
                meta = SinkMetaData(note = "sapp-below")),
            SerializedRule.Sink(functionMatcher(cls, "observeAt"),
                condition = SerializedCondition.ContainsMark(t, at(Argument(0))), id = "sapp-at",
                meta = SinkMetaData(note = "sapp-at")),
            SerializedRule.Sink(functionMatcher(cls, "observeBelow2"),
                condition = SerializedCondition.ContainsMark(t, any(Argument(0))), id = "sapp-below2",
                meta = SinkMetaData(note = "sapp-below2")),
            SerializedRule.Sink(functionMatcher(cls, "observeAt2"),
                condition = SerializedCondition.ContainsMark(t, at(Argument(0))), id = "sapp-at2",
                meta = SinkMetaData(note = "sapp-at2")),
        ),
    )

    /** The field limits per run of the 17 Nov report: run 1 FL1, run 2 FL1, run 3 FL2, run 4 FL3, run 5 FL4, ... */
    private val limits = listOf(1, 1, 2, 3, 4, 5, 6, 7)

    private fun run(entry: String): BidiAcceptanceResult {
        val r = runBidiAcceptance(config, cls, entry, limits)
        val confirmed = r.report.entries.count { !it.provisional }
        println("SAPPCASE $entry end=${r.report.end.reason} run=${r.report.end.run} " +
            "status=${r.report.end.status} confirmed=$confirmed provisional=${r.report.entries.count { it.provisional }} " +
            "output=${r.output.size}")
        for (e in r.report.entries) println("SAPPCASE   entry ${e.descriptor} provisional=${e.provisional}")
        for (run in r.runs) {
            println("SAPPCASE   run ${run.index} ${run.direction} FL${run.fieldLimit} ${run.status} " +
                "initials=${run.initials.filter { shown(it.method) }.map { "${it.method.method.name}:${it.value}" }}")
            for (rec in run.records.filter { shown(it.method) })
                println("SAPPCASE     record ${rec.method.method.name} ${rec.direction} ${rec.premise} -> ${rec.conclusion}")
            for (d in run.outgoingDemand.orEmpty().filter { shown(it.method) })
                println("SAPPCASE     demand ${d.method.method.name} ${d.entry} -> ${d.exit}")
        }
        return r
    }

    private fun confirmed(r: BidiAcceptanceResult, rule: String) =
        r.report.entries.any { !it.provisional && it.descriptor.key.ruleId == rule }

    /**
     * T1 (H6, R34 of 17 Nov; pj-pr.md D-E2 (b), K8). Property: a STAR caller leaf with no start in the callee reads a
     * same-direction record whose premise lies strictly below it (as its MAY form). In B run 4 wrap offers keepF the
     * STAR fact ret.*; keepF has no demand (its return was served by its B run-2 record ret.f.* -> x.f.*), and the
     * plain saved read of that record does not select a STAR leaf above its premise. Without the property the caller
     * loses its guide and the broad observation loses the confirmed finding that the named control keeps.
     */
    @Test fun t1PrefixReturnBroad() {
        val r = run("entryT1")
        assertTrue(confirmed(r, "sapp-below"), "T1: the broad observation of r must keep the confirmed finding r.g.g.f")
    }

    /** T1 control: the named observation r.g.g.f (the report keeps one NORMAL finding at run 5). */
    @Test fun t1PrefixReturnNamed() {
        val r = run("entryT1Named")
        assertTrue(confirmed(r, "sapp-at"), "T1 control: the named observation r.g.g.f is confirmed")
    }

    /** T1 with a source call in place of the rule on markBelowG (the same property as t1PrefixReturnBroad). */
    @Test fun t1PrefixReturnBroadSrc() {
        val r = run("entryT1Src")
        assertTrue(confirmed(r, "sapp-below"), "T1 (source call): the broad observation keeps the confirmed finding")
    }

    /** T1 source-call control. */
    @Test fun t1PrefixReturnNamedSrc() {
        val r = run("entryT1SrcNamed")
        assertTrue(confirmed(r, "sapp-at"), "T1 (source call) control: the named observation is confirmed")
    }

    private fun confirmedRules(r: BidiAcceptanceResult) =
        r.report.entries.filter { !it.provisional }.mapTo(sortedSetOf()) { it.descriptor.key.ruleId }

    /** An attempt: every listed rule is a true flow of the program and must be confirmed. */
    private fun attempt(entry: String, vararg rules: String) {
        val r = run(entry)
        val confirmed = confirmedRules(r)
        println("SAPPCASE ATTEMPT $entry confirmed=$confirmed expected=${rules.toSortedSet()}")
        assertTrue(confirmed.containsAll(rules.toList()), "$entry: confirmed $confirmed, expected ${rules.toList()}")
    }

    // H4/H5 (X2, X3). Property: a caller leaf whose callee start is D (DS1: a TAINT STAR start; MD8) still reads the
    // saved N record (A1) or the N view (A2) of the callee, which gives the N result of the confirmed finding.
    @Test fun h4Id() = attempt("entryH4Id", "sapp-below")
    @Test fun h4IdAt() = attempt("entryH4IdAt", "sapp-at")
    @Test fun h4Get() = attempt("entryH4Get", "sapp-below")
    @Test fun h4Wrap() = attempt("entryH4Wrap", "sapp-below")
    @Test fun h4Chain() = attempt("entryH4Chain", "sapp-below")
    @Test fun h4Set() = attempt("entryH4Set", "sapp-below")

    // H2 (X1a). Property: a caller leaf reads a NONOWN row at its own path (an exclusion or a FLOW/TAINT variant of
    // its start) when the own row left the index under that row's cover, or when the own start is D.
    @Test fun h2a() = attempt("entryH2a", "sapp-below", "sapp-below2")
    @Test fun h2b() = attempt("entryH2b", "sapp-below", "sapp-below2")

    // H3 (X1b). Property: a caller leaf reads the NONOWN provider row at a prefix path when LJ5 removed its own row.
    @Test fun h3x2() = attempt("entryH3X2", "sapp-below", "sapp-below2")
    @Test fun h3x3() = attempt("entryH3X3", "sapp-below", "sapp-below2")

    // pj-pr.md §3.4.1 X1 (C1): the rows of another caller's TAINT $ start below a STAR leaf.
    @Test fun c1x1() = attempt("entryC1X1", "sapp-below", "sapp-at2")

    // X5 (target rows). Property: a must caller fact binds the sink target row of the callee start as N.
    @Test fun x5() = attempt("entryX5", "sapp-at")
    @Test fun x5Two() = attempt("entryX5Two", "sapp-at")

    // AltEa1 M1, M4 (a STAR added fact above a callee entry, B).
    @Test fun m1() = attempt("entryM1", "sapp-below")
    @Test fun m4() = attempt("entryM4", "sapp-below")

    // Two callers of one getter at different depths.
    @Test fun getTwo() = attempt("entryGetTwo", "sapp-below", "sapp-below2")

    // X4 (H-view from above). Property: a STAR caller leaf reads an opposite record view whose premise lies strictly
    // below it (through its MAY form, spec/summary-application.md §3.1). Found by the generated family (SappGenTest g257-g270).
    @Test fun x4Twice() = attempt("entryX4Twice", "sapp-below")
    @Test fun x4TwiceAt() = attempt("entryX4TwiceAt", "sapp-at")
    @Test fun x4TwiceDirect() = attempt("entryX4TwiceDirect", "sapp-below")
    @Test fun x4Once() = attempt("entryX4Once", "sapp-below")

    // X3 attempt (the X4 program plus a deep direct use of wrapG). Aim: give wrapG a demand, so that the inner leaf
    // ret.* gets a C2 start (EA1) and X3 skips its view. Property tested: a started STAR leaf still needs the opposite
    // view when its current rows do not give the same result (H5). Outcome: wrapG never gets a demand (its run-1
    // records are complete), so X3 does not reach this view; X3 keeps both findings. X4 loses sapp-below (as x4Twice).
    @Test fun x3TwiceDemand() = attempt("entryX3TwiceDemand", "sapp-below", "sapp-at2")

    private fun shown(m: org.opentaint.dataflow.bidi.ap.MethodKey): Boolean {
        val name = m.method.name
        return !name.startsWith("observe") && !name.startsWith("src") && name != "markBelowG" && name != "<init>"
    }
}
