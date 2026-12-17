package org.opentaint.dataflow.bidi.engine

/** The counts of one [OwnedJoinedStaticWriterBinding] completion. */
internal object JoinedStaticWriterBinding {
    data class Statistics(val writerOffers: Long, val admittedWriters: Long, val processedWriters: Long,
                          val candidateInputs: Long, val duplicateInputs: Long,
                          val matchedInputs: Long, val boundOutputs: Long)
}
