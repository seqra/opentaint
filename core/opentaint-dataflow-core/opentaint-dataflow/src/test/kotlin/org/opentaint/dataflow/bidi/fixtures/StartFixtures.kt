package org.opentaint.dataflow.bidi.fixtures

import org.opentaint.dataflow.bidi.ap.ApManager
import org.opentaint.dataflow.bidi.ap.ApOps
import org.opentaint.dataflow.bidi.ap.DemandPattern
import org.opentaint.dataflow.bidi.ap.Direction
import org.opentaint.dataflow.bidi.ap.ExclusionSet
import org.opentaint.dataflow.bidi.ap.Facts
import org.opentaint.dataflow.bidi.ap.InitialAp
import org.opentaint.dataflow.bidi.ap.MarkSlot
import org.opentaint.dataflow.bidi.ap.Reach
import org.opentaint.dataflow.bidi.ap.RestrictedInitialPolicy
import org.opentaint.dataflow.bidi.ap.Tail
import org.opentaint.dataflow.bidi.engine.BlockRunState
import org.opentaint.dataflow.bidi.engine.Run1Slot
import org.opentaint.dataflow.bidi.engine.emitRestrictedInitials

/** A test driver of the live start policy: the initials that one demand entry starts for [added].
 * An abstract entry shares one FLOW initial across matching concrete marks and exit patterns. */
internal fun ApOps.emit(d: DemandPattern, added: Facts,
                        policy: RestrictedInitialPolicy = RestrictedInitialPolicy(direction = Direction.FORWARD, catalog = manager.marks)): List<InitialAp> {
    val m = manager
    m.cancellation.checkpoint()
    check(d.entry.fact.tail != Tail.ANY_TAINT) { "W8 (d): a demand entry cannot have a must tail" }
    val result = LinkedHashSet<InitialAp>()
    for (a in leaves(added)) {
        m.cancellation.checkpoint()
        for (emitted in policy.emitAdmissions(d.entry, a, added.layer)) result += m.initial(emitted.pattern)
    }
    return result.toList()
}

/** A seed helper: the root zero input of a run (run 1), or the restricted starts of the root zero input. */
internal fun BlockRunState.addRootZero() {
    if (config.run1) addInitial(ap.zero)
    else for (initial in emitRestrictedInitials(config, ops, key, Reach.NORMAL)) addInitial(initial)
}

/** The abstract STAR origin of one run-1 request slot. */
internal fun Run1Slot.initial(ap: ApManager): InitialAp =
    ap.initial(base, ap.path(pathData.toList()), Tail.STAR, ExclusionSet.Empty, MarkSlot.STAR)
