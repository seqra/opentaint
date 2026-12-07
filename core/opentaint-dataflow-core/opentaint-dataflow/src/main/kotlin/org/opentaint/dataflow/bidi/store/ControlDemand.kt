package org.opentaint.dataflow.bidi.store

import org.opentaint.dataflow.bidi.ap.EntryInfo
import org.opentaint.dataflow.bidi.ap.Pattern

/** Control endpoints do not have an access path and must not enter an AP trie. */
sealed interface DemandEntry {
    data class Data(val pattern: Pattern) : DemandEntry
    data object Zero : DemandEntry
    data object Target : DemandEntry
}

sealed interface DemandExit {
    data class Data(val pattern: Pattern) : DemandExit
    data object Zero : DemandExit
}

data class PairedDemand(val entry: DemandEntry, val exit: DemandExit) {
    /** The pair payload (spec any-kinds §7.3): not part of the pair key, so equality and hashing ignore it.
     * The demand store joins the payloads of equal pairs and of the pairs of one entry pattern (PD1, PD5). */
    var info: EntryInfo = EntryInfo.RW
        private set

    constructor(entry: DemandEntry, exit: DemandExit, info: EntryInfo) : this(entry, exit) { this.info = info }
}
