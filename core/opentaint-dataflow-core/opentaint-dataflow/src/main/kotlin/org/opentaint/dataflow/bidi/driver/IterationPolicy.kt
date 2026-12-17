package org.opentaint.dataflow.bidi.driver

import org.opentaint.dataflow.bidi.engine.RunConfig
import org.opentaint.dataflow.bidi.engine.RunMethodAnalyzer
import org.opentaint.dataflow.bidi.engine.RunResult
import org.opentaint.dataflow.bidi.engine.RunStatus
import kotlin.time.Duration

interface IterationPolicy {
    fun fieldLimit(runIndex: Int): Int

    /** Called only after a complete forward run and the empty-demand stop check. */
    fun continueAfter(run: RunConfig, result: RunResult<RunMethodAnalyzer>, frontiers: List<Frontier>): Boolean

    /** Distinguish a policy cutoff from empty-demand convergence. */
    fun stopReason(run: RunConfig): EndReason = EndReason.POLICY

    fun timeout(run: RunConfig, remaining: Duration): Duration = remaining
}

/** The complete forward barrier at this index is the final allowed barrier. */
class HardRunLimitPolicy(
    private val delegate: IterationPolicy,
    val lastForwardRun: Int = 11,
) : IterationPolicy by delegate {
    init {
        require(lastForwardRun >= 1 && lastForwardRun % 2 == 1) {
            "The last allowed run must be a positive forward (odd) run"
        }
    }

    override fun continueAfter(run: RunConfig, result: RunResult<RunMethodAnalyzer>, frontiers: List<Frontier>): Boolean =
        run.index < lastForwardRun && delegate.continueAfter(run, result, frontiers)

    override fun stopReason(run: RunConfig): EndReason =
        if (run.index >= lastForwardRun) EndReason.RUN_LIMIT else delegate.stopReason(run)
}

/** Run 1 and the first exact backward run both use field limit 1. */
object IncreasingLimits : IterationPolicy {
    override fun fieldLimit(runIndex: Int): Int {
        require(runIndex >= 1) { "The run index must be positive" }
        return maxOf(1, runIndex - 1)
    }

    override fun continueAfter(run: RunConfig, result: RunResult<RunMethodAnalyzer>, frontiers: List<Frontier>): Boolean = true
}

/** The project entry point selects this policy. */
fun configuredIncreasingLimits(): IterationPolicy = HardRunLimitPolicy(IncreasingLimits)

sealed interface Next {
    class Run(val config: RunConfig) : Next
    class End(val status: RunStatus, val reason: EndReason = EndReason.ABNORMAL) : Next
}
