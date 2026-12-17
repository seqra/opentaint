package org.opentaint.dataflow.bidi.fixtures

import org.opentaint.dataflow.bidi.interp.ActionId
import org.opentaint.dataflow.bidi.interp.ActionRole
import org.opentaint.dataflow.bidi.interp.FormKey
import org.opentaint.dataflow.bidi.interp.FormOwner
import org.opentaint.dataflow.bidi.interp.RuleKind
import org.opentaint.dataflow.bidi.interp.RuleOccurrenceId
import org.opentaint.dataflow.bidi.interp.TemporaryKey

private val keyFixture = StoreFixtures()

/** A field action key that no other call gives: a hand-made cleaner step gets its own temporary. */
fun freshTemporaryKey(): TemporaryKey = TemporaryKey(ActionId(
    RuleOccurrenceId(FormKey(FormOwner(), keyFixture.commonMethod, null, keyFixture.inst(0)), RuleKind.CLEANER, 0),
    ActionRole.BOUND_CLEANER, 0))
