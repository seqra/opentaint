# Implementation proposal: rules SA, HZ and H1S (MUST cover at summary application and at the hand-off)

Status: proposal, 30 Nov 2026, revision 3 (user decisions: SA for the ZERO premise only; the identity test counts
every applicable summary, rule SA7; SA per input leaf). Base: `saloed/bidirectional` (engine code = `eb36f401d`). Design record:
[docs/design/must-cover-apply-20261130.md](../docs/design/must-cover-apply-20261130.md). Prototype:
`proto/must-cover-apply-20261130` (`af275706c`). Formal model: `spec/lean/ApSpec/MustCoverApply.lean` (new) and
`spec/lean/ApSpec/HandoffLaneSubsume.lean` (H1S, existing).

The proposal follows [impl-proposal-guide.md](impl-proposal-guide.md) and [proof-guide.md](proof-guide.md).
Labels: CURRENT (no change), CHANGED, NEW. Evidence: VERIFIED (code or test), PROVED (Lean), OBSERVED (measured),
ASSUMED (not proved, reason given).

## Overview

> Three rules split by premise: SA acts in the run on the ZERO premise, HZ acts at the hand-off on every other
> premise, H1S normalizes the hand-off. SA, HZ and H1S only remove DEMAND data. SA7 (a part of SA) resumes again a
> NORMAL fact that is already at the call, with the identity flag off. No rule adds a coordinate, a row or a demand.

| Rule | Where | What it removes | Runs |
|---|---|---|---|
| SA | each point where a summary is applied to an input under the ZERO premise: method calls and blocks | the part of a current DEMAND result that a saved result at the same point covers | forward, restricted |
| HZ | the hand-off read of each summary store: method and block stores | the part of a DEMAND row that the NORMAL rows of the same premise cover; not for the ZERO premise | forward, restricted |
| H1S | the hand-off read, after HZ | the part of a DEMAND row that other DEMAND rows of the same lane cover (in-layer law), in a launch-independent order | both directions, runs ≥ 2 |

Why all three (OBSERVED, design record §5, prototype SA on EVERY premise): SA ends OWASP at run 7; HZ removes the
DEMAND rows that SA uncovers (Conductor run 7: 28 s, native 1m08); H1S removes the order-dependent Stirling-PDF
split. Reports equal in all measured projects.

Why SA for ZERO only (user decision, 30 Nov): HZ already covers a non-ZERO DEMAND row at the hand-off by the NORMAL
rows of the same premise; HZ skips ZERO (pairs). So SA is needed only where HZ does not act. The Conductor
regression of SA (design record §3) came from a non-ZERO premise (`var(3).MUST`), now outside SA. The ZERO-only form
is NOT measured (Gate).

Contents: Notation · Part I forward run (SA) · Part II hand-off (HZ, H1S) · Part III backward run · Point
inventory · Code · Proofs · Tests · Gate · Gaps for the user.

## Notation

> CURRENT terms, from [must-cover-rules.md](must-cover-rules.md) N.1 to N.6. Only "cover point" and "saved
> result" are NEW words.

```text
layer          NORMAL | DEMAND.  NORMAL ⊔ NORMAL = NORMAL, otherwise DEMAND
tail           $ EXACT | [any-taint]/E MUST | * STAR | [any] MAY (DEMAND only)
protected      nonSubsumable ≠ null; never covered, never a cover
in-layer law   TaintGroup.subtractSubsumed (ap/Groups.kt): inside one layer, MAY covers each leaf at or
               below it; MUST covers only MUST at or below it; EXACT covers the same EXACT
covers(n, d)   N.6: a NORMAL leaf n covers a DEMAND leaf d (same base, same concrete mark):
                 n = p.[any-taint]/E:  d strictly below p with admits(E, first step);
                                       d = p.$;  d = p.tail/E' with E ⊆ E' (E' = ∅ for [any])
                 n = p.$:              d = p.$
               FLOW form: crossLayerRemainingFlow (prototype store/CrossLayerCover.kt)
remaining(d, C) the part of the tree d that no leaf of the trees C covers; null = fully covered
input leaf     one leaf (branch) of an input tree. The tree is a compact form of a set of facts, one fact per
               leaf (user, 30 Nov). Split: annotatedLoopScalars (one single-leaf tree per leaf, protection kept)
premise        InitialAp | PremiseSet (ND) | ZERO
row            (owner, scope, exit, premise) → conclusion, layer. scope = ROOT or BlockScope(block, entry)
store          RunSummaryStore: the root store of a method, or PortSummaryStores.at(exit) of a block scope
store law T3   a store never compares a row of one layer with a row of the other layer       (CURRENT)
offer          one input applied at an application point:
                 method: (callee, CallerRef, actual)                         Subscription
                 block:  (LocalLink, input)   the input that BlockSummaryLinks delivers (fresh part or union)
saved result   NEW word: a result that a record of an earlier run gives at an offer
               (method: replayPersistedSummaries; block: MethodBlockRuntime.replaySaved)
current result a result that a publication of this run gives at an offer
               (method: RunMethodCallServices.applySummary; block: BlockSummaryLinks.deliver)
cover point    NEW word: the point where a current result and the saved results of the same offer meet
               (method: the resume point of the call, before the return stages;
                block: parent.addCompletion(child, completion exit, link.original), after the loop restriction)
```

## Part I. Forward run

> The forward restricted run changes at the cover points only (SA). Run 1 and backward runs do not change.

### I.1 CURRENT behaviour

| # | Behaviour | Code |
|---|---|---|
| F1 | At each original method offer, saved replay applies the records of earlier runs before demand admission. Saved results resume in the caller. | `RunMethodCallServices.enterCallees` :347, `PersistedSummaryReplay.kt` |
| F2 | A current publication applies to each subscribed input. NORMAL and DEMAND results resume side by side. | `RunMethodCallServices.applySummary` :393 |
| F3 | At each block offer, the block saved replay applies the scoped records before admission. Results go to `onData` / `onApplied` and then to the parent completion. | `MethodBlockRuntime.offerChild` :358, `replaySaved` :430 |
| F4 | A current block row applies to each stored input of its link. | `BlockSummaryLinks.deliver` :202, `MethodBlockRuntime.onData` :484 |
| F5 | Stores keep NORMAL and DEMAND rows side by side (T3). In-run facts use the in-layer law only. | `ap/Groups.kt`, `store/MethodEdges.kt` |

### I.2 Rule SA

| # | Status | Rule |
|---|---|---|
| SA1 | CHANGED (F2) | Method. In a forward restricted run, at an offer that is not ZERO-only and whose caller premise `part.ref.premise` is ZERO, a current `InitialAp` publication with a DEMAND conclusion applies to each leaf `a` of the input `part.added` separately: the tree is a compact form of a set of facts, one fact per leaf (user, 30 Nov). Each result `d` of `a` that is a DEMAND TAINT tree, not protected, becomes `remaining(d, C_a)`, where `C_a` is the saved cover set of the leaf (SA3). A null remainder removes `d`. A MUST leaf cannot cover the reply of another leaf. If no leaf has a cover, the CURRENT application on the whole input stays. |
| SA2 | CHANGED (F4) | Block. In a forward restricted run, a current `InitialAp` block row with a DEMAND conclusion, delivered to the stored input of a link `L` with `L.original` ZERO at the exit `e`, applies to each leaf `a` of the matched input separately. Each value passes the field bound and the loop restriction (CURRENT) and gives `kept`. If `kept` is a DEMAND TAINT tree, not protected, it becomes `remaining(kept, C_a)` before `parent.addCompletion`, where `C_a` is the block saved cover set of `(L, a, e)` (SA4). A null remainder adds no completion. If no leaf has a cover, the CURRENT application on the whole input stays. |
| SA3 | NEW | Method saved cover set of a leaf `a`: the TAINT results, not protected, that the saved replay of the callee gives for `(callee, ref, a)`, without the pending-demotion lanes. A DEMAND result is used with the layer NORMAL (it is at the same resume point; design record §7 finding 3). A scratch replay into a list, once per `(callee, ref, a)` per run (memo). |
| SA4 | NEW | Block saved cover set of a leaf `a`: a scratch replay of the saved block records of `L.child` on the leaf `a`, with the calls of `replaySaved` (same direction: `matchRecord` + `applyMatchedRecord` per annotated scalar; opposite direction: `applyRecordView`) into a collector. Keep the values of exit `e` that are TAINT trees, not protected, and whose own loop gate is off (`needsGate == false`, or the child is not a loop, or `exit.ordinal < 0`); apply the field bound; use them with the layer NORMAL. Memo per `(L, a, e)` per run. The scratch makes no target, no mark request and no prepared exit. |
| SA5 | CURRENT | Not changed: results under a non-ZERO caller or link premise (HZ acts on their rows at the hand-off); NORMAL results; FLOW and REACH results; `PremiseSet` (ND) results; saved results; targets (saved and current); static summaries (run 1); predefined call-stage edges; run 1; backward runs. |
| SA6 | ASSUMED (INV-R) | Each cover of `C` is in the fact set at the cover point, and at every later point where `d` would go. Method: saved replay resumes before the subscription (F1), through the same `resumeCallees` (VERIFIED order); at the ALIASES stage guard SA7 makes it hold. Block: every offer site calls `replaySaved` before `links.offer` (`offerChild` :358, `offerStaticAnswer` :387, the root-exit entry :665; VERIFIED), so the real saved replay ran on each offer whose input holds the leaf `a`; application is per leaf (A-LEAF), so each cover is a result of that real replay; a cover with the gate off bypasses the loop restriction (`LoopOutputRestriction.restrictWithCertificate`: `!grows` returns the value, VERIFIED) and reaches the same `parent.addCompletion(child, completionExit, link.original)` as `d`. |
| SA7 | NEW | Method. The identity test of an arriving summary also holds for the facts that SA puts in place of its reply. Order (user, 30 Nov): (1) a summary arrives (`applySummary`); (2) its identity test (`summaryParts`; a DEMAND conclusion is never identity); (3) apply it to the caller fact (`applyParts`); (4) MUST subsumption with the saved summaries of the same offer (SA1); the effective facts are the remaining part of the reply and each cover that removed a part of it; (5) the effective facts go to the next call stages (`resumeCallees` → `flow`), the ALIASES guard included, with the identity flag of step 2 (false). A cover was already resumed once by the saved replay, with its own identity flag (true for an identity record, so the guard stopped it); in step 5 the same fact goes through the stages with the flag of the reply. Once per offer and cover per run (an optimization: a repeat gives only facts that the stores hold). Blocks have no memory-effect guard (VERIFIED: no guard in `LocalRelationApplication`, `BlockSummaryLinks`, `MethodBlockRuntime`), so SA7 is for methods only. |

Why the two cover points differ. Method: the cover point is before the return stages, so the current results
and the scratch results are in the same form (`applyParts`). Block: the loop restriction can drop or cut a value
before the completion (`restrictScalar`: an empty observation drops it). A cover with the gate on can be dropped
there while `d` passes; so SA4 takes only gate-off covers and SA2 compares at the completion, after the restriction.

Why a scratch replay and not the values already at the completion (my call): the scratch cover set is a function of
the delivered input, the same as the method form. A cover set read from the completion would depend on the order of
offers and deliveries (more covers for a later delivery), which can give a launch-dependent form (the Stirling-PDF
split came from such an order, design record §4).

### I.3 What the forward run gets

```text
native:  D facts at a point = in-layer normal form of {current D results} ∪ {saved D results}
SA:      D facts at a point = in-layer normal form of {remaining(d, C) | d current D result} ∪ {saved D results}
         N facts unchanged; C ⊆ facts at the point (INV-R)
```

SA can make more DEMAND rows at an exit than native: a removed coarse result no longer absorbs finer DEMAND
results of other offers (PROVED as a vector: `Vec.sa_alone`). Under a non-ZERO premise this was the Conductor
regression; SA no longer acts there. Under the ZERO premise HZ does not remove such rows (risk R2, Gate).

## Part II. The hand-off

> The hand-off read of each store changes: HZ, then H1S. The store itself keeps every row (T3), so the current run
> does not change.

### II.1 CURRENT behaviour

| # | Behaviour | Code |
|---|---|---|
| H0a | `demandEdges(direction)` gives the rows that `selectedForHandoff` selects: DEMAND rows, every `PremiseSet` row, backward ZERO rows. | `store/RunSummaries.kt` :29, `ap/Demand.kt` :136 |
| H0b | `toCompacted` reads the root store and every block store of each method, then the compactor. Run 1 uses `toBackward`. | `driver/HandOff.kt` :44, :116 |
| H0c | Records persist NORMAL `InitialAp` rows only. | `store/RecordStore.kt` `persistOne` :250 |

### II.2 Rule HZ

| # | Status | Rule |
|---|---|---|
| HZ1 | CHANGED (H0a) | In a forward restricted run, for each DEMAND row `(premise, d)` of a store with `premise` not ZERO and `d` not REACH and not protected: give `remaining(d, N)` with `N` = the NORMAL rows of the same store and premise. A null remainder leaves the row out. Root store and every block store (each `PortSummaryStores.at(exit)`). TAINT and FLOW rows. |
| HZ2 | CURRENT | The store keeps the row. ZERO rows, `PremiseSet` rows, NORMAL rows, targets, seeds and capture trees do not change. Run 1 and backward runs do not change. |

HZ and the per-leaf view: the input of a summary row is one fact, its premise. So the conclusion leaves of all
rows of one premise come from the same input fact, and HZ can compare them without a split (P.5). Under ZERO the
input is not one fact (many sources), which is why HZ skips ZERO and SA works per leaf there.

### II.3 Rule H1S

| # | Status | Rule |
|---|---|---|
| H1S1 | CHANGED (H0b) | For each store and premise, group the TAINT rows that `demandEdges` gives (after HZ) by lane `(base, layer, protection class)`. For a lane with two or more rows, sort the rows by the launch-independent key (header, then the sorted decoded leaves), then remove from each row the coordinates that the other current rows cover (the removal half of the in-layer law), until no row changes. Rows are not merged. Both directions, `toCompacted` only (runs ≥ 2). Root and block stores. |
| H1S2 | CURRENT | FLOW and REACH rows, mixed-protection trees, lanes with one row: unchanged. |

Order: HZ inside `demandEdges`, H1S on its output. The combined claim is PROVED (`hz_h1s_covers`, `hz_h1s_sub`).

## Part III. Backward run

> CURRENT. No rule changes the backward run. It gets a smaller hand-off: HZ removes covered DEMAND rows, H1S
> removes lane-covered coordinates, SA removes the DEMAND rows and targets that the dropped results would make.
> H1S also normalizes the backward hand-off (runs ≥ 2), which the next forward run reads.

## Inventory: every summary application and storage point

> Each point of the engine where a summary is applied, stored, saved or handed off, with the rule that acts there.
> Paths are below `core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`.

| Id | Point | Code | Scope | Rule | Reason |
|---|---|---|---|---|---|
| A1 | current method publication → offer, `InitialAp` | `RunMethodCallServices.applySummary` :393 → `applyParts` :631 | method | **SA1 + SA7** (ZERO caller premise) | measured form on every premise; ZERO-only and SA7 not measured |
| A1g | ALIASES stage guard | `RunMethodCallServices.applyStage` :135, guard set at `JIRCallPlanBuilder` :139 | method | input of SA7 (guard CURRENT) | SA7 changes the flag of the re-emitted cover only |
| A1n | current method publication, `PremiseSet` | `ndMatch` :661 → `applyCombination` :686 | method | none | ND replies join several offers; no single saved cover set (SA5) |
| A2 | target rows (current, ND) | `applyTarget` :494 | method | none | targets are not facts; a target cover is HTP part T, outside the pair criterion |
| A3 | saved method records (same / opposite direction) | `replayPersistedSummaries` → `applyRecord` :566, `applyRecordView` :586 | method | cover source (SA3) | saved results are the covers |
| A4 | saved `NormalTarget`s | `enterCallees` :348 | method | none | targets |
| A5 | static summaries (run 1) | `applyStaticSummary` :415 and others | both | none | run 1 is not restricted |
| A6 | predefined call-stage edges, rule library | `applyStage` :113 | none | none | not a summary; no saved records |
| B1 | current block row → stored input, `InitialAp`, ZERO link premise (offers from `offerChild` :358, `offerStaticAnswer` :387, root-exit entry :665) | `BlockSummaryLinks.offer` :83 / `publish` :119 → `deliver` :202 → `LocalRelationApplication.applyMatched` :48 → `MethodBlockRuntime.onData` :484 → `onApplied` :494 | block | **SA2** | NEW point, not measured (Gate) |
| B1n | current block row, `PremiseSet` | `NdSummaryJoin` → `applyCombination` :102 | block | none | as A1n |
| B2 | block targets | `publishTargets` :136, `deliverTarget` :234 | block | none | targets |
| B3 | saved block records | `MethodBlockRuntime.replaySaved` :430 → `applySaved` :456, `applySavedView` :465 | block | cover source (SA4) | saved results are the covers |
| B4 | loop consumer observation | `LoopConsumerObservation.observe` :64 | block | none | publishes nothing |
| S1 | path-edge store | `ScopedEdgeStore.addPacket` store/MethodEdges.kt :103 | both | none | in-run store law T3 stays |
| S2 | summary publication | `BlockRunState.retainSummary` :913 → `RunSummaryStore.addAdmittedAll` | both | none | a cover at publication gave no gain (29 Nov, rule MS point P); T3 stays |
| S3 | records | `IterationDriver.barrier` :215/:216 → `persistOne` | both | none | records hold NORMAL rows only |
| H1 | hand-off read, root store | `HandOff.toCompacted` :51 → `RunSummaryStore.demandEdges` | method | **HZ1 + H1S1** | measured form |
| H2 | hand-off read, block stores | `HandOff.toCompacted` :59 → `PortSummaryStores` rows `.demandEdges` | block | **HZ1 + H1S1** | measured form |
| H3 | run-1 hand-off | `HandOff.toBackward` :116 | both | none | measured form; run 1 is not restricted |

## Code

> Snippets show the landed form: no flag, no counter, no trace (feedback: rules are plain semantics).

### C1. The cover relation (NEW file `store/CrossLayerCover.kt`)

Port of the prototype functions `crossLayerRemaining`, `crossLayerRemainingFlow`, `crossLayerRemainingAny`
(`af275706c`, lines 140-188), without counters:

```kotlin
/** N.6: the part of the DEMAND tree [d] that no NORMAL tree of [covers] covers; null when all of it is covered. */
internal fun crossLayerRemaining(m: ApManager, d: TaintTree, covers: Sequence<Facts>): TaintTree? {
    check(d.layer == Layer.DEMAND)
    var remaining = d.root
    for (n in covers) {
        m.cancellation.checkpoint()
        if (n !is TaintTree || n.layer != Layer.NORMAL || n.base != d.base) continue
        if (n.nonSubsumable != null || d.nonSubsumable != null) continue
        val must = n.anyTail == Tail.ANY_TAINT
        val atAny = must && n.exclusion.isSubsetOf(d.exclusion)
        remaining = m.taintAlg.subtract(remaining, n.root, TaintLeaves.EMPTY,
            at = { m.taintAlg.leaves(if (must) it.exact + it.any else it.exact, if (atAny) it.any else MarkSet.EMPTY) },
            below = { m.taintAlg.leaves(if (must) it.any else MarkSet.EMPTY, if (must) it.any else MarkSet.EMPTY) },
            admits = n.exclusion::admits, cancellation = m.cancellation) ?: return null
    }
    return if (remaining === d.root) d else d.withRoot(remaining)
}
// crossLayerRemainingFlow, crossLayerRemainingAny: as the prototype.
```

### C2. SA at method offers (`engine/RunMethodCallServices.kt`)

```kotlin
// Per run; the services object lives for one run. Key: (callee, caller reference, ONE input leaf).
private val savedCovers = HashMap<Triple<MethodKey, CallerRef, Facts>, List<SavedCover>>()
/** A cover of one input leaf: the planned fact as saved replay resumed it, and its NORMAL view.
 * `reEmitted`: SA7 sent it as an effective fact in this run. */
private class SavedCover(val origin: PlanFact, val facts: TaintTree) {
    var reEmitted = false
    val identityNormal get() = origin.identityCandidate == true && origin.facts.layer == Layer.NORMAL
}

// applySummary, InitialAp branch (CHANGED, SA1)
is InitialAp -> {
    val results = ArrayList<PlanFact>()
    if (part.zeroOnly) { /* CURRENT */ }
    else if (saOffer(part) && pub.conclusion.layer == Layer.DEMAND) applyPerLeaf(part, premise, pub.conclusion, results)
    else applyParts(part, premise, pub.conclusion, results)                                  // CURRENT
    resumeCallees(part.ref, results)
}

private fun saOffer(part: Subscription): Boolean {
    val core = active()
    return core.forward && core.config.restricted && !part.zeroOnly && part.ref.premise.isZero
}

/** SA1: the input tree is a set of facts. Each leaf gets its own application and its own covers. */
private fun applyPerLeaf(part: Subscription, premise: InitialAp, conclusion: Facts, results: MutableList<PlanFact>) {
    val core = active()
    val leaves = annotatedLoopScalars(core.ops, part.added).toList()       // one single-leaf tree per leaf
    val covers = leaves.map { savedCoverSet(part.copy(added = it)) }
    if (covers.all { it.isEmpty() }) { applyParts(part, premise, conclusion, results); return }   // CURRENT form
    for ((leaf, leafCovers) in leaves.zip(covers)) {
        val replies = ArrayList<PlanFact>()
        applyParts(part.copy(added = leaf), premise, conclusion, replies)
        if (leafCovers.isNotEmpty()) coverReplies(replies, leafCovers)
        results += replies
    }
}

private fun coverReplies(results: MutableList<PlanFact>, covers: List<SavedCover>) {
    val core = active()
    val effective = ArrayList<PlanFact>()
    val it = results.listIterator()
    while (it.hasNext()) {
        val fact = it.next()
        val d = fact.facts as? TaintTree ?: continue
        if (d.layer != Layer.DEMAND || d.nonSubsumable != null) continue
        val kept = crossLayerRemaining(core.ap, d, covers.asSequence().map { it.facts })
        if (kept === d) continue
        if (kept == null) it.remove() else it.set(fact.copy(facts = kept))
        // SA7 steps 4-5: a cover that removed a part of d is an effective fact of d, with the identity flag of d.
        for (c in covers) if (c.identityNormal && !c.reEmitted &&
            crossLayerRemaining(core.ap, d, sequenceOf(c.facts)) !== d) {
            c.reEmitted = true
            effective += c.origin.copy(identityCandidate = false)
        }
    }
    results += effective
}

/** SA3: a scratch replay of the saved records on one input leaf; definite lanes only. */
private fun savedCoverSet(leafPart: Subscription): List<SavedCover> =
    savedCovers.getOrPut(Triple(leafPart.callee, leafPart.ref, leafPart.added)) {
        val core = active()
        val out = ArrayList<SavedCover>()
        fun take(results: List<PlanFact>) {
            for (f in results) {
                val t = f.facts as? TaintTree ?: continue
                if (t.nonSubsumable == null) out += SavedCover(f, if (t.layer == Layer.NORMAL) t else t.withLayer(Layer.NORMAL))
            }
        }
        replayPersistedSummaries(core.config, core.ops, leafPart, object : SummaryApplier {
            override fun applySummary(part: Subscription, pub: Publication, member: Int) = error("saved replay only")
            override fun applyRecord(part: Subscription, record: Record) {
                for (lane in nativeRecordLanes(core.ops, core.mode, part.added, record.premise)) {
                    if (lane.pendingDemotion) continue
                    val native = ArrayList<PlanFact>()
                    applyParts(part.copy(added = lane.actual), record.premise, record.conclusion, native, run1Summary = false)
                    take(native)
                }
            }
            override fun applyRecordView(part: Subscription, view: RecordLeafView, nonSubsumable: Boolean) {
                val results = ArrayList<PlanFact>()
                core.ops.applyRecordLeaf(part.added, view, nonSubsumable, core.mode,
                    core.collect(part.ref.premise, part.added) { premise, result ->
                        if (result !is Reach) results += planFact(premise, result, recordLeafIdentity(view)) },
                    original = part.ref.premise)
                take(results)
            }
        }, null)
        out
    }
```

The leaf split is the one of `annotatedLoopScalars` (engine/LoopOutputRestriction.kt :60: one single-leaf tree
per leaf, protection kept). Per leaf, a cover can only come from the same fact as the reply, so the origin
condition of the prototype (gap G2) is not needed and is removed. The identity results stay in the cover set
(measured); SA7 sends a used one as an effective fact (gap G1). `crossLayerRemaining(d, {c}) !== d` is the test "c
covers a coordinate of d"; it runs only for a reply that SA changed. The effective fact equals a fact that saved
replay already resumed, so every stage before ALIASES gives facts that the stores already hold; only the ALIASES
stage gives new work. Cost: when no leaf has a cover, nothing changes; otherwise one application per leaf. The
cover memo is per leaf, so a leaf that comes again in a larger input (a delta) does not replay again.

### C3. SA at block offers (`engine/BlockSummaryLinks.kt`, `engine/MethodBlockRuntime.kt`)

```kotlin
// BlockSummaryLinks gets the callback `coverSet: ((LocalLink, Facts, PortId) -> List<TaintTree>)?` from the runtime
// (null when the run is not forward restricted).

// BlockSummaryLinks.deliver, InitialAp branch (CHANGED, SA2):
is InitialAp -> {
    val covers = coverSet.takeIf { scalar.layer == Layer.DEMAND && input.link.original.isZero }
    val leaves = covers?.let { annotatedLoopScalars(ops, matchedInput).toList() }
    if (leaves == null || leaves.all { covers(input.link, it, exit).isEmpty() })
        application.applyMatched(matchedInput, input.link.original, premise, scalar,
            output(input, exit, premise, geometry, coverLeaf = null))                    // CURRENT
    else for (leaf in leaves)
        application.applyMatched(leaf, input.link.original, premise, scalar,
            output(input, exit, premise, geometry, coverLeaf = leaf))
}
// output(...).data(original, value) = data(input.link, exit, row, geometry, original, value, coverLeaf)
// PremiseSet rows: coverLeaf = null (SA5).

// MethodBlockRuntime (CHANGED): onData and onApplied take `coverLeaf: Facts?` (null for saved values, ND rows and
// the CURRENT form).
private val savedCovers = HashMap<Triple<LocalLink, Facts, PortId>, List<TaintTree>>()   // per run, per leaf

// onApplied, inside `for (kept in values)`, before parent.addCompletion (SA2):
val value = if (coverLeaf != null && kept is TaintTree && kept.layer == Layer.DEMAND && kept.nonSubsumable == null)
    crossLayerRemaining(ap, kept, savedCoverSet(link, coverLeaf, exit).asSequence()) ?: continue
else kept
val fresh = parent.addCompletion(child.id, completionExit, original, value)      // CURRENT from here

/** SA4: the saved block records of `link.child` on one input leaf, gate-off values of `exit`, bounded. */
private fun savedCoverSet(link: LocalLink, leaf: Facts, exit: PortId): List<TaintTree> =
    savedCovers.getOrPut(Triple(link, leaf, exit)) {
        val out = ArrayList<TaintTree>()
        val loop = layout[link.child.block].isLoop && exit.ordinal >= 0
        fun take(value: Facts, gate: Boolean) {
            if (value !is TaintTree || value.nonSubsumable != null || (loop && gate)) return
            ops.limit(value, config.fieldLimit, object : ApOut {
                override fun result(bounded: Facts) { if (bounded is TaintTree) out += bounded.withLayer(Layer.NORMAL) }
                override fun markRequest(mark: TaintMark) = error("A global local-boundary field limit cannot request a mark")
            })
        }
        for (selected in savedRows(link.child, leaf)) {
            val record = selected.record
            if (record.exitIn(config.direction) != exit) continue
            if (record.direction == config.direction) {
                val lanes = application.matchRecord(leaf, link.original, record) ?: continue
                for (scalar in annotatedLoopScalars(ops, record.conclusion)) {
                    val geometry = ops.leaves(scalar).single()
                    val gate = !record.premise.isZero && loopSummaryGrows(record.premise, geometry)
                    application.applyMatchedRecord(lanes, link.original, Record(key, record.direction, record.premise, scalar),
                        collector { take(it, gate) })
                }
            } else selected.forEachReversedAt(leaf, ops) { view, protected ->
                val gate = view.premise.fact.base != AccessPathBase.Zero &&
                    loopFieldLength(Pattern(view.result.fact, view.result.exclusion)) > loopFieldLength(view.premise)
                application.applyRecordView(leaf, link.original, view, protected, collector { take(it, gate) })
            }
        }
        out
    }
// collector { }: a LocalRelationOut whose data() calls the block, target() and markRequest() do nothing.
```

The gate expressions are the CURRENT ones of `onData` (:492) and `applySavedView` (:475); the landed code shares
them in one function with `replaySaved` to keep them equal. `Facts` keys use value equality (as the method memo).
SA2 acts only on rows with a DEMAND conclusion, as SA1 acts only on publications with a DEMAND conclusion.

### C4. HZ (`store/RunSummaries.kt`)

```kotlin
class RunSummaryStore(private val m: ApManager, flowBacked: Boolean = false,
                      private val handoffCover: Boolean = false) {          // NEW: forward && restricted
    fun demandEdges(direction: Direction): Sequence<Pair<PremiseKey, Facts>> {
        val selected = all().filter { (p, f) -> selectedForHandoff(p, f.layer, direction) }
        if (!handoffCover) return selected
        return selected.mapNotNull { (premise, facts) ->
            if (facts.layer != Layer.DEMAND || facts is Reach || premise.isZero) return@mapNotNull premise to facts
            val normals = borrow(premise).filter { it.layer == Layer.NORMAL }.toList()
            crossLayerRemainingAny(m, facts, normals.asSequence())?.let { premise to it }
        }
    }
}
// BlockRunState :52/:57: handoffCover = forward && config.restricted for `summaries` and every `portSummaries.at(exit)`.
```

### C5. H1S (`ap/Groups.kt`, NEW file `driver/HandoffLaneNormalization.kt`, `driver/HandOff.kt`)

Port of the prototype `subsumeTaintLane` (ap/Groups.kt) and `ProtoHandoffSubsume.applyTimed` without the flag, the
counters and the trace. In `toCompacted` (CHANGED):

```kotlin
val lanes = HandoffLaneNormalization(shared.ap, HandoffServiceKeys(shared.ap))
for ((premise, facts) in lanes.normalize(actor.summaries.demandEdges(config.direction))) { /* CURRENT body */ }
for ((producer, store) in actor.blockSummaries())
    for ((premise, facts) in lanes.normalize(store.demandEdges(config.direction))) { /* CURRENT body */ }
```

### C6. Data-class equality check (proof-guide "semantic scope")

No changed equality: `PlanFact`, `Publication`, `Record`, `LocalLink` are not changed. The new keys
(`Triple(callee, ref, leaf)`, `Triple(link, leaf, exit)`) are memo keys only, with the value equality of their
parts; equal keys give equal cover sets, because the cover set is a function of the key and the records of the run.
`SavedCover.reEmitted` is state of one memo entry: an equal offer that comes again does not re-emit the same cover
again (the guard already admitted it). No report count depends on them.

## Semantic scope

| Change | CURRENT | NEW | Affected invariants |
|---|---|---|---|
| SA (in run) | every current DEMAND result reaches the caller / parent | under a ZERO caller or link premise, per input leaf, a DEMAND result that the saved results of the same leaf cover is removed or reduced | T3 holds (stores unchanged); INV-R (SA6) is new; the forward run is no longer the native fixpoint on DEMAND facts |
| SA7 (in run) | an identity NORMAL result never passes the ALIASES guard | an identity cover that SA used passes it once | the guard is CURRENT; the flag of a resumed fact changes; the alias facts of the cover are new NORMAL facts (blind spot B2) |
| HZ (hand-off) | every DEMAND row is handed off | a row that same-premise NORMAL rows cover is left out (non-ZERO) | demand-edge census; end test `NO_DEMAND_EDGE` |
| H1S (hand-off) | rows of one lane in two store parts are not compared | the lane is normalized, launch-independent order | as HZ |
| Unchanged | NORMAL facts and rows, records, targets, seeds, capture trees, reports, run 1, backward in-run facts, ND joins, field transfer, premise matching | | |

Hidden-change check: SA uses only `crossLayerRemaining` (N.6) and the in-layer law already in the code. No field
transfer, premise matching or layer rule changes. SA7 changes one input of a CURRENT guard (the identity flag of a
re-emitted cover), not the guard and not the identity rule of `summaryParts`. A covered DEMAND result can stop a DEMAND sink witness; its cover
reaches the same sink (P.3), so the sink stays reached.

## Proofs

> Lean, constructive. `lake build ApSpec.MustCoverApply` passes; axioms: `propext`, `Quot.sound` only.

| # | Claim | Status | Lean |
|---|---|---|---|
| P.1 | The cover relation N.6 (TAINT) is sound on locations: `covers(n, d)` and `l ∈ den(d)` give `l ∈ den(n)`. | PROVED | `Leaves.xcov_sound` |
| P.2 | SA adds no fact; each removed coordinate is covered by a cover coordinate. | PROVED | `sa_sub`, `sa_covers` |
| P.3 | With INV-R, SA keeps the union of the locations at the cover point, so every sink that a native result reaches is reached. | PROVED relative to INV-R | `sa_same_locations`, `sa_reaches` |
| P.4 | HZ adds no demand; a removed coordinate is covered by a NORMAL row of the same store and premise; ZERO rows pass. | PROVED | `hz_sub`, `hz_covers`, `hz_zero_kept` |
| P.5 | HZ keeps the source/sink pairs: the cover row has the same premise, so the same origins, when the origin set is a function of the premise. | PROVED relative to ASSUMED origin rule | `hz_same_origin`; the ZERO case is not such a function: `Vec.zero_mixes` |
| P.6 | HZ then H1S adds no demand and covers each input DEMAND coordinate by a handed-off coordinate of its lane or by a same-premise NORMAL coordinate. | PROVED | `hz_h1s_sub`, `hz_h1s_covers` (uses `HandoffLaneSubsume.normalize_covers`) |
| P.7 | The Conductor case: native hands off 1 DEMAND row; SA on every premise alone 2; SA + HZ 0. In-layer MUST does not absorb a MAY below it. The premise is not ZERO, so with the ZERO-only SA, HZ alone gives 0. | PROVED (vectors) | `Vec` |
| P.8 | H1S: no new demand, no lost coverage. | PROVED (existing) | `HandoffLaneSubsume.normalize_sub`, `normalize_covers` |
| P.10 | SA per input leaf keeps every (source, location) pair: a reply of a leaf is covered only by results of the same leaf. The merged form can lose a pair (the G2 case). | PROVED relative to A-LEAF and INV-R | `saLeaves_pairs`; `Vec.leafA_removed`, `Vec.leafB_kept`, `Vec.merged_loses_pair` |
| P.9 | SA7: each location that passes the ALIASES guard natively passes it under SA + SA7; a re-emitted fact has the coordinate of a cover. The converse is false: the cover passes where native passes only the reply. | PROVED | `guard_keeps_locations`, `reEmit_covers`, `reEmit_sub`; converse: `Vec.sa7_native`, `Vec.sa7_more` |

Model versus production:

* INV-R (SA6) is ASSUMED. Method: saved replay resumes before the subscription (VERIFIED order, `enterCallees`
  :347). The ALIASES stage blocks NORMAL identity facts and passes DEMAND facts (`Guard.MemoryEffect.admits`,
  interp/CallPlan.kt :36, used at RunMethodCallServices.kt :135; VERIFIED); SA7 closes this case (P.9). Block: the gate-off cover reaches the same completion (SA6). The later admission of a NORMAL
  cover at a next block or call depends on demand, as for any NORMAL fact (blind spot B3).
* A-LEAF is ASSUMED: applying a summary or a record to a tree gives the union of its results on the leaves (the
  tree is a set of facts). SA uses it twice: the per-leaf path gives the CURRENT results on the uncovered leaves,
  and the real saved replay on an offer holds the scratch covers of each of its leaves. VERIFIED by the reviewer
  for the record lanes (`nativeRecordLanes` is per leaf; blocks use it through `matchRecord`). Test T13.
* A-MONO is ASSUMED: the stages after the cover point (return stages, the bound, the next transfers) give for a
  covered DEMAND fact only facts whose locations the images of its cover hold. P.3 proves the claim at the cover
  point only. OBSERVED: all reports equal in the gate (design record §5).
* The origin rule of P.5 is ASSUMED: a source rule generates under the ZERO premise only, so a fact under a non-ZERO
  premise comes from the start fact of that premise. Not checked for each source kind.
* P.1 covers the TAINT form. The FLOW form (`crossLayerRemainingFlow`) is not modelled.
* The model treats one lane per premise; production splits a premise into lanes by base and protection. The
  coverage argument is per lane and does not change.
* NOT CLAIMED: SA + HZ hands off a subset of the native demand for every program; SA keeps the pairs of a reply
  under a ZERO caller premise beyond A-LEAF (P.10); that HZ at the hand-off gives the in-run effect of SA on a non-ZERO premise
  (it does not: SA stopped the downstream DEMAND work and DEMAND targets in the run; HZ removes exit rows only);
  termination of any project.

## Tests (write first, TDD)

| # | Test | Expected |
|---|---|---|
| T1 | `MustCoverApplyTest.methodReplyCovered`: ZERO caller premise; callee with a saved MUST record and a current DEMAND `[any]` publication on the same actual | the reply is removed; NORMAL results unchanged |
| T1b | `methodReplyNonZeroUnchanged`: T1 under a non-ZERO caller premise | the reply resumes (CURRENT); HZ leaves its exit row out at the hand-off when a same-premise NORMAL row covers it |
| T1c | `identityCoverPassesAliases` (G1 example): ZERO caller premise, `y = x`, callee writes `x.g`, saved identity record `arg0 → arg0.MUST` | native: `y.g.MAY` (DEMAND) after the call; SA + SA7: the reply goes, `x.MUST` passes ALIASES once, the alias facts of `y` hold `y.g` |
| T1d | `mustLeafDoesNotCoverOtherLeaf` (the G2 example): ZERO caller premise, input `{m.MUST, m.f.$}`, copy record and a DEMAND reply from both leaves | the reply of `m.MUST` goes; the reply of `m.f.$` stays; both sources reach `sink(r.g)` |
| T2 | `methodReplyReduced`: reply with a covered and an uncovered leaf | only the uncovered leaf resumes |
| T3 | `protectedAndNdUnchanged`: protected reply; `PremiseSet` reply; run 1; backward run | unchanged |
| T4 | `blockRowCovered`: ZERO link premise; loop block with a saved MUST record and a current DEMAND row at the same exit | no completion for the covered value; under a non-ZERO link premise the value stays |
| T5 | `blockCoverIsPerExit`: saved cover at exit e1, current DEMAND value at exit e2 | the value stays |
| T6 | `handoffSamePremiseCover`: store with N `a.MUST` and D `a.f.MAY`, `a.$` under premise P | `demandEdges(FORWARD)` gives nothing; the store keeps the rows |
| T7 | `handoffZeroUnchanged`: the same rows under ZERO | both D rows handed off |
| T8 | `handoffBlockStore`: T6 on a block store | as T6 |
| T9 | `laneNormalizationOrder`: the Stirling lane in both orders (port of the prototype test) | the same rows |
| T10 | `conductorVector` (driver fixture, the program of P.7) | native 1 demand row; SA + HZ 0; report equal |
| T11 | `MustCoverApplyPairTest` (prototype, 2 cases) | all arms equal |
| T13 | `perLeafEqualsMerged` (A-LEAF): for each fixture call with a ZERO caller premise and no cover | the union of the per-leaf results equals the CURRENT results |
| T12 | Full suites (dataflow, jvm, rule suite) | report entries equal; changed pins listed for the user before re-baselining |

## Gate

> Each project, single launch unless stated; compare with the prototype numbers (design record §5). The prototype
> applied SA on every premise and had no SA7. The ZERO-only SA with SA7 is NOT measured: the column is the
> reference, not a prediction.

| Measure | Prototype SADH (SA on every premise, no SA7) |
|---|---|
| OWASP | `NO_DEMAND_EDGE` at run 7; 2,633 confirmed; SARIF pairs equal |
| Conductor to run 7 | run 7 ≈ 28 s; 7 confirmed; pairs equal |
| Stirling-PDF, 3 launches | fast form 3 of 3; 32 + 2 provisional |
| Acyclic baselines | 2 of 6 end (global cut, root MAY) |
| `InsideCaseCycleDiagTest` | `arrayLoopDoSome2` run 11; others equal to native |

Pass rule for step 1: every report equal to native (SARIF pairs, confirmed and provisional); Conductor run 7 not
slower than HZ alone (27.8 s); OWASP and Stirling not slower than HZ + H1S. Risks to check: (R1) the OWASP run-7 end
can need SA on a non-ZERO premise (in-run removal of DEMAND work and DEMAND targets); (R2) the Conductor mechanism
under ZERO: SA removes a coarse ZERO DEMAND reply that absorbed finer ZERO DEMAND facts, and HZ does not cover ZERO
rows; (R3) SA7 alias facts change a result (blind spot B2); (R4) per leaf, SA removes less than the prototype
(it replayed the covers on the whole narrowed input), so the OWASP effect can be smaller.

SA2 (blocks) is NEW and was not measured. Land in two steps: (1) SA1 + SA7 + HZ + H1S, gate as above; (2) SA2, gate
alone against step 1. SA2 stays only if every report is equal and no wall time or peak memory is worse
(design-guide rule 6). Otherwise withdraw SA2 only (rule 7).

## Blind spots

* B1. Pairs under a ZERO caller premise for SA (G2). SA now acts only there.
* B2. SA7 alias facts: the re-emitted cover `x.MUST` gives NORMAL alias facts (`y.MUST`) where native gives the
  DEMAND alias facts of the reply (`y.g.MAY`). Sound (P.1), but a NORMAL fact can confirm a sink earlier than the
  demand cycle; any report change fails the gate.
* B3. A NORMAL cover can stop at a later admission where the DEMAND result would go on. Not observed in the gate.
* B4. Conductor still runs out of memory in run 8; 4 of 6 acyclic baselines do not end. These rules do not address
  them (design record §10, D3).
* B5. SA2 can uncover finer ZERO DEMAND values at a block completion, as SA did at Conductor call sites (design
  record §3); HZ does not remove ZERO rows. Gate step 2 checks it (risk R2).

## Gaps for the user

> The guide asks to stop and ask where the correct behaviour is not known. Each gap has an example and a default.

**G1. Identity covers at the ALIASES stage.** DECIDED (30 Nov): the identity test counts every applicable summary
before the subsumption (rule SA7). Example:

```java
void caller() {
    Box x = source();        // ZERO premise; x.MUST is NORMAL
    Box y = x;               // y aliases x
    write(x);                // callee writes x.g; current reply x.g.MAY (DEMAND); saved record: arg0 → arg0.MUST (identity)
    sink(y.g);               // native: the DEMAND reply x.g.MAY passes ALIASES to y.g.MAY
}                            // SA + SA7: x.MUST covers x.g.MAY; the reply is an applicable summary with an effect
                             // below x.MUST, so x.MUST is not identity: it is resumed again and passes ALIASES
```

**G2. The origin condition of the prototype.** DECIDED (30 Nov): SA works per input leaf (SA1, SA2); the origin
condition is removed. The tree is a compact form of a set of facts, so a MUST leaf cannot affect the application
result of a `$` leaf. Example (P.10, T1d):

```java
Box m = c1 ? source1() : wrapF(source2());     // leaf A = m.[any-taint] (source 1), leaf B = m.f.$ (source 2)
Box r = pass(m);                               // one input tree {A, B}
sink(r.g);
Box pass(Box x) {
    if (c2) return x;                                // saved R1: arg0.* -> ret.*  (a copy)
    Box t = new Box(); t.g = wrapH(x.f); return t;   // current R2: arg0.f.* -> ret.g.[any] (DEMAND)
}
// leaf A: covers {r.MUST}, reply r.g.MAY -> removed (source 1 reaches r.g through r.MUST)
// leaf B: covers {r.f.$},  reply r.g.MAY -> stays   (source 2 reaches r.g through the reply)
// the prototype (whole input): r.MUST removed the reply of B too
```

**G3. ZERO for SA.** DECIDED (30 Nov): SA acts on the ZERO caller or link premise only; HZ acts on every other
premise at the hand-off.

**G4. SA7 order.** DECIDED (30 Nov): the 5-step order of SA7 (user). Only identity covers need step 5: a non-identity
cover already passed the guard when saved replay resumed it.

## Code map

| Rule | Prototype (`af275706c`) | Landed file |
|---|---|---|
| cover relation | `store/CrossLayerCover.kt` :140-188 | `store/CrossLayerCover.kt` (new, functions only) |
| SA1, SA3, SA7 | `engine/RunMethodCallServices.kt` `applyMustCover`, `savedCoverTrees` (SA7 not prototyped) | same file: `coverReplies`, `savedCoverSet`, `SavedCover` |
| SA2, SA4 | not prototyped | `engine/MethodBlockRuntime.kt` `onData`, `onApplied`, `savedCoverSet`; `engine/BlockSummaryLinks.kt` `deliver`, `output` |
| HZ | `store/RunSummaries.kt` `demandEdges`, `engine/BlockRunState.kt` :52-67 | same files, `handoffCover` parameter |
| H1S | `ap/Groups.kt` `subsumeTaintLane`, `driver/ProtoHandoffSubsume.kt`, `driver/HandOff.kt` :93-114 | `ap/Groups.kt`, `driver/HandoffLaneNormalization.kt` (new), `driver/HandOff.kt` |
| Lean | — | `spec/lean/ApSpec/MustCoverApply.lean` (new), `HandoffLaneSubsume.lean` (existing) |
