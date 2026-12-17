package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.Tail
import org.opentaint.dataflow.bidi.driver.EndReason
import org.opentaint.dataflow.bidi.fixtures.ProbeOutcome
import org.opentaint.dataflow.bidi.fixtures.TermProgramFixtures
import kotlin.test.Test
import kotlin.test.assertEquals

/**
 * Gap search of dtests/termination (proto/dtest-term-20261210): small variants of the programs of
 * `AcyclicTerminationBaselineTest.nestedSavedReplay` and `RepeatedDemandHiddenRenameTest`, pinned on PJ + PR (the
 * values are the same with K8). The programs are built by [TermProgramFixtures]. Each acyclic variant ends by empty
 * demand, and its confirmed entries are the confirmed entries of the head (74d6b63a0). The head value is in the
 * comment of each case.
 * Two head reports have one provisional entry more (`observe:P`): the head stops at the run limit, and a report has
 * provisional entries only at the run limit (`ReportBuilder.build`). These two programs have no route to the sink.
 */
class PjAcyclicEndVariantsTest {
    private val c = listOf("observe:C")
    private val f2 = listOf("f", "f")

    private fun nested(name: String, producer: List<String>, read: List<String>, write: List<String>, calls: Int,
                       run: Int, entries: List<String>, sinkPath: List<String> = emptyList(), sinkTail: Tail = Tail.ANY,
                       wrapper: Boolean = true, deepWrapper: Boolean = false, producerTail: Tail = Tail.ANY_TAINT) {
        val out = TermProgramFixtures.nested(TermProgramFixtures.Nested(name, producer, read, write, calls, wrapper,
            sinkPath, sinkTail, producerTail, deepWrapper))
        assertEquals(ProbeOutcome(EndReason.NO_DEMAND_EDGE, run, entries), out, name)
    }

    private val f6g = listOf("f", "f", "f", "f", "f", "f", "g")

    // head: RUN_LIMIT at run 101, [observe:C]
    @Test fun exactSink() = nested("nv1", listOf("f", "g"), f2, f2, 3, 19, c,
        sinkPath = listOf("f", "f", "f", "f", "f", "f", "f", "g"), sinkTail = Tail.EXACT)
    // head: RUN_LIMIT, [observe:P]. No route: the T paths of the result are f.f.f.g and f^7.g, none below f.f.g.
    @Test fun wrongSink() = nested("nv2", listOf("f", "g"), f2, f2, 3, 15, emptyList(),
        sinkPath = listOf("f", "f", "g"))
    // head: RUN_LIMIT, [observe:C]
    @Test fun readRoute() = nested("nv3", f6g, f2, f2, 3, 15, c, sinkPath = listOf("g"), sinkTail = Tail.EXACT)
    // head: RUN_LIMIT, [observe:C]
    @Test fun readRouteAny() = nested("nv4", f6g, f2, f2, 3, 29, c)
    // head: RUN_LIMIT, [observe:C]
    @Test fun mixedRoute() = nested("nv5", listOf("f", "f", "g"), f2, f2, 3, 19, c,
        sinkPath = listOf("f", "f", "f", "f", "g"), sinkTail = Tail.EXACT)
    // head: NO_DEMAND_EDGE at run 9, [observe:C]
    @Test fun otherFields() = nested("nv6", listOf("g", "h"), listOf("h", "g"), listOf("g", "h"), 3, 9, c)
    // head: RUN_LIMIT, [observe:C]
    @Test fun deepRead() = nested("nv7", listOf("f", "g"), listOf("f", "f", "f"), listOf("f"), 3, 15, c)
    // head: NO_DEMAND_EDGE at run 13, [observe:C]
    @Test fun deepReadRoute() = nested("nv8", listOf("f", "f", "f", "f", "f", "f", "f", "f", "f", "g"),
        listOf("f", "f", "f"), listOf("f"), 3, 19, c, sinkPath = listOf("g"), sinkTail = Tail.EXACT)
    // head: RUN_LIMIT, [observe:C]
    @Test fun exactSource() = nested("nv9", listOf("f", "g"), f2, f2, 3, 19, c, producerTail = Tail.EXACT)
    // head: RUN_LIMIT, [observe:C]. One more method layer: 2 more runs.
    @Test fun deepWrapper() = nested("nv11", listOf("f", "g"), f2, f2, 3, 21, c, deepWrapper = true)
    // head: RUN_LIMIT, [observe:C]. One more call (2 more fields): 4 more runs.
    @Test fun fourCalls() = nested("nv12", listOf("f", "g"), f2, f2, 4, 23, c)
    // head: RUN_LIMIT, [observe:C]
    @Test fun noWrapper() = nested("nv13", listOf("f", "g"), f2, f2, 3, 11, c, wrapper = false)
    // head: RUN_LIMIT, [observe:P]. No route: no T path of the result starts with h.
    @Test fun readRouteWrongSink() = nested("nv14", f6g, f2, f2, 3, 15, emptyList(), sinkPath = listOf("h"))
    // head: NO_DEMAND_EDGE at run 5, [observe:C]
    @Test fun oneCallMixed() = nested("nv15", listOf("f", "f", "g"), f2, f2, 1, 5, c, sinkPath = listOf("g"),
        sinkTail = Tail.EXACT)

    private val t = "common T sink:C"
    private val u = "delayed U sink:C"

    private fun rename(name: String, extra: Boolean, uSource: List<String>, uSink: List<String>, run: Int,
                       entries: List<String>, extraEdge: Pair<List<String>, List<String>> = listOf("bytes", "g") to listOf("f")) {
        for (cut in listOf(false, true)) {
            val out = TermProgramFixtures.rename(extra, cut, "$name-cut=$cut", uSource, uSink, extraEdge)
            assertEquals(ProbeOutcome(EndReason.NO_DEMAND_EDGE, run, entries), out, "$name cut=$cut")
        }
    }

    // A U flow outside arg.bytes that needs the head pair (ret.bytes.[any], arg.*) of run 4 (the IA1 row).
    // head: run 13 without the cut, 11 with the cut; the same entries.
    @Test fun renameOutsideBytes() = rename("rv1", false, listOf("g"), listOf("bytes", "g"), 11, listOf(t, u))
    // head: run 13, the same entries.
    @Test fun renameOutsideBytesElement() = rename("rv2", false, listOf("h"), listOf("bytes", "e", "h"), 13, listOf(t, u))
    // head: run 11, the same entries.
    @Test fun renameHiddenOutsideBytes() = rename("rv3", true, listOf("h", "k"), listOf("f", "k"), 11, listOf(t, u),
        listOf("h") to listOf("f"))
    // head: run 13 without the cut, 11 with the cut; the same entries.
    @Test fun renameHiddenIntoBytes() = rename("rv4", true, listOf("g"), listOf("bytes", "h"), 11, listOf(t, u),
        listOf("g") to listOf("bytes", "h"))
    // head: run 13, the same entries.
    @Test fun renameInsideBytes() = rename("rv5", false, listOf("bytes", "g"), listOf("bytes", "bytes", "g"), 13,
        listOf(t, u))
    // head: run 13 without the cut, 11 with the cut; no U entry (no route).
    @Test fun renameWrongSink() = rename("rv6", false, listOf("g"), listOf("bytes", "f"), 11, listOf(t))
}
