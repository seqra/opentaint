package org.opentaint.dataflow.bidi.driver

import org.opentaint.dataflow.bidi.ap.Direction
import org.opentaint.dataflow.bidi.ap.MethodKey
import org.opentaint.dataflow.bidi.engine.RunConfig
import org.opentaint.dataflow.bidi.engine.RunMethodAnalyzer
import org.opentaint.dataflow.bidi.engine.RunResult
import org.opentaint.dataflow.bidi.engine.RunStatus
import java.util.Collections

/** A completed run's owned keys and counts. No edge or run store is retained. */
class Frontier(
    val run: Int,
    val direction: Direction,
    analysed: Set<MethodKey>,
    demandEdges: Map<MethodKey, Int>,
    val targetDemand: Int,
    val reportedSinks: Int,
    val seeds: Int,
    zeroOnly: Set<MethodKey>,
) {
    val analysed: Set<MethodKey> = Collections.unmodifiableSet(LinkedHashSet(analysed))
    val demandEdges: Map<MethodKey, Int> = Collections.unmodifiableMap(LinkedHashMap(demandEdges))
    val zeroOnly: Set<MethodKey> = Collections.unmodifiableSet(LinkedHashSet(zeroOnly))
}

/** The barrier reads counters only after all method owners have joined and frozen. */
fun frontierOf(config: RunConfig, result: RunResult<RunMethodAnalyzer>, handOff: HandOff,
               reportedSinks: Int): Frontier {
    check(result.status == RunStatus.COMPLETE) { "A frontier needs a complete run" }
    val analysed = LinkedHashSet<MethodKey>()
    val zeroOnly = LinkedHashSet<MethodKey>()
    for (actor in result.analyzers) {
        actor.ap.cancellation.checkpoint()
        if (actor.nonZeroInitial) analysed += actor.key
        else zeroOnly += actor.key
    }
    val cancellation = result.analyzers.firstOrNull()?.ap?.cancellation
    val counts = LinkedHashMap<MethodKey, Int>()
    for ((key, count) in handOff.demandEdges) {
        cancellation?.checkpoint()
        counts[key] = count
    }
    cancellation?.checkpoint()
    val forward = config.direction == Direction.FORWARD
    return Frontier(config.index, config.direction, analysed, counts,
        result.analyzers.sumOf { it.outgoingTargets.size } +
            result.analyzers.asSequence().flatMap { it.blockOutgoingTargets() }.sumOf { it.rows.size },
        reportedSinks, handOff.seeds.size, zeroOnly)
}
