package org.opentaint.dataflow.bidi.driver

import org.opentaint.dataflow.bidi.engine.RunConfig
import org.opentaint.dataflow.bidi.engine.RunMethodAnalyzer
import org.opentaint.dataflow.bidi.engine.RunResult
import java.util.Collections

/** A test policy: run i uses the field limit limits[i - 1], and the driver stops after the last limit. */
class FixedLimits(limits: List<Int>) : IterationPolicy {
    private val limits: List<Int> = Collections.unmodifiableList(ArrayList(limits))

    override fun fieldLimit(runIndex: Int): Int = limits[runIndex - 1]

    override fun continueAfter(run: RunConfig, result: RunResult<RunMethodAnalyzer>, frontiers: List<Frontier>): Boolean =
        run.index + 2 <= limits.size
}
