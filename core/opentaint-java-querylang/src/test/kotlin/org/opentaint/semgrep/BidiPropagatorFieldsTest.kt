package org.opentaint.semgrep

import org.junit.jupiter.api.AfterAll
import org.junit.jupiter.api.TestInstance
import org.opentaint.dataflow.bidi.driver.FixedLimits
import org.opentaint.semgrep.util.SampleBasedTest
import kotlin.test.Test

/** A propagator resets the mark of its result position only. The marks in the fields of that result stay. */
@TestInstance(TestInstance.Lifecycle.PER_CLASS)
class BidiPropagatorFieldsTest : SampleBasedTest(bidiPolicy = FixedLimits(listOf(1) + (1..10).toList())) {
    @Test
    fun `a mark in a field of a propagated object reaches the sink`(): Unit = runTest<taint.PropagatorKeepsFields>()

    @AfterAll
    fun close(): Unit = closeRunner()
}
