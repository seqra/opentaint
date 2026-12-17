package org.opentaint.dataflow.bidi.fixtures

import org.opentaint.dataflow.bidi.ap.ApMode
import org.opentaint.dataflow.bidi.ap.ApOps
import org.opentaint.dataflow.bidi.ap.Facts
import org.opentaint.dataflow.bidi.ap.InitialAp
import org.opentaint.dataflow.bidi.ap.PremiseKey
import org.opentaint.dataflow.bidi.engine.LocalRelationApplication
import org.opentaint.dataflow.bidi.engine.LocalRelationOut

/** A test driver of the live delivery path: match [actual] to [initial] once, then apply the matched packet. */
internal fun ApOps.applyCurrent(mode: ApMode, actual: Facts, original: PremiseKey, initial: InitialAp,
                                conclusion: Facts, out: LocalRelationOut): Boolean {
    val matched = satisfying(actual, initial, mode) ?: return false
    return LocalRelationApplication(this, mode).applyMatched(matched, original, initial, conclusion, out)
}
