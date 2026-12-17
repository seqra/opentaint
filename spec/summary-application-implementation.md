# Implementation proposal: PJ, PR and K8 (start emission and summary application at a call)

Status: **PROPOSAL, rev 2, 17 Dec 2026.** Not landed. The engine work starts on the user's go. No item is open: the
user decided D-1 (keep the code of the arm), D-2 and D-3 (rename the tests) on 17 Dec (§Decisions). Rev 1: a review
against the code found 3 defects (the default arguments of `replayPersistedSummaries`, the D-1 example, the test
order) and 6 nits; rev 1 fixed them.

| Item | Value |
| --- | --- |
| Spec | [summary-application.md](summary-application.md) rev 2 (`f723e17e9`). This proposal uses its notation (§1.1) and its labels (§1.2) |
| Code base | `saloed/bidirectional`; the engine code is the head `74d6b63a0` (no engine change after it) |
| Source of the code | the landing arm `proto/pj-y1r-20261210` (`b9b525623`) without D1-D8 (§Code, C9). Every measurement of spec §7 ran this arm |
| Formal model | `lean/ApSpec/PjPr.lean`, `PjPrOps.lean`, `SappExamples.lean` (spec §10), and NEW `lean/ApSpec/SappImpl.lean` (IP1-IP5, §Proofs) |
| Guides | [impl-proposal-guide.md](impl-proposal-guide.md), [proof-guide.md](proof-guide.md) |
| Paths | below `core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/` unless stated |

## Overview

> The landing commit is the head plus L1-L7, the tests of spec §9.3, and no diagnostic code. Each rule is plain
> semantics: no switch, no counter, no census. The code of L1-L7 is the code of the landing arm, except one form:
> K8 is a constant role, not the switch function `recordReadRole()` (IP1 proves that this is the rule of spec §3.1 A1).

| # | Rule | Where | What changes | Part |
| --- | --- | --- | --- | --- |
| L1 | PJ in C2 | `ap/RestrictedInitialPolicy.kt` | the EA1 case becomes PJ: a STAR added fact strictly above an entry gets the at-entry start of its projection | I |
| L2 | C5 image | `ap/RestrictedInitialPolicy.kt` | the above image (IA1) goes | I |
| L3 | pair lookup | `store/DemandStore.kt` | `byEntry.around` becomes `byEntry.lookupPrefixes` (2 sites) | I |
| L4 | PJ links | `store/DemandResultCoverage.kt`, `store/DemandStore.kt`, `engine/RestrictedInitialEmission.kt`, `engine/RunMethodCallServices.kt` | C2 at a call tells a link sink each start and the flag `pj`; the call fills a per-run link map before `subscribe` | II |
| L5 | PR on rows | `engine/SubscriptionManager.kt`, `engine/ProtocolContracts.kt`, `engine/BlockRunState.kt`, `engine/RunMethodAnalyzer.kt`, `engine/RunMethodCallServices.kt` | after the CURRENT read (also when it selects nothing) the linked STAR leaves read the row in MAY form, D | III |
| L6 | PR on target rows | `engine/RunMethodCallServices.kt` | a target row of this run also binds the MAY form of each linked leaf (D, or no binding) | III |
| L7 | K8 | `ap/ApOps.kt`, `ap/Summary.kt`, `engine/PersistedSummaryReplay.kt`, `engine/RunMethodCallServices.kt`, `engine/LocalRelationApplication.kt`, `engine/MethodBlockRuntime.kt` | the role `SAVED_OPPOSITE` at the three same-direction record read sites; the pending lane keeps `CURRENT`; SA3 and SA4 keep the head roles | IV |

**Parts.** Notation · Part I C2 (L1-L3) · Part II links (L4) · Part III PR (L5, L6) · Part IV K8 (L7) · Inventory ·
Semantic scope · Code · Proofs · Tests · Steps · Gate · Blind spots · Decisions · Code map.

**Labels.** CURRENT: the head does this. CHANGED: the rule replaces a CURRENT behavior. NEW: the rule adds it.
DROPPED: the rule removes a head rule. Evidence: VERIFIED (code read of `b9b525623` and the head), PROVED (Lean),
MEASURED (spec §7), ASSUMED (not proved; the reason and the check are given), OPEN (the user decides).

## Notation

> All terms are the terms of spec §1.1. This section adds the code names. NEW marks a name that this proposal adds.

### N.1 Facts

```text
fact          x.f.*(T)/{h}      base x, path f, tail STAR, mark T, exclusion {h}         Pattern(PathFact, ExclusionSet)
tail          $ EXACT · * STAR · [ro-any] [wo-any] [rw-any] MAY · [any-taint] MUST      Tail.EXACT/STAR/ANY/ANY_TAINT
layer         N (normal) · D (demand)                                                    Layer.NORMAL / Layer.DEMAND
mayForm(c)    x.f.[ro-any](T)/∅ D        for the STAR leaf c = x.f.*(T)/E                 factsOf(..., Tail.ANY, ..., DEMAND, RO)
Facts         a tree of leaves (TaintTree, FlowTree) or Reach (ZERO control)              ap/Facts
leaf          one Pattern of a tree: ops.leaves(f) (pre-order), ops.leavesNear(f, p)      ap/LeafViews.kt
```

### N.2 Runs, entries and starts

```text
run 1                  forward, unrestricted: no C2, no PR, no record
restricted run         runs 2, 3, ...: B, F, B, ...;  config.restricted
entry                  a demand entry of a callee (a pair (entry, exit) of the previous hand-off)
C2                     DemandStore.initials(callee, bounded, policy, links): the starts of an added fact
start                  AdmittedInitial: a start pattern and its layer
PJ start               a start that the PJ case of C2 gave (pjApplies(entry, added) = true)
nz1Key(s)              s with tail STAR if s is a FLOW `$` start; else s         (NZ1 storage key)
static completion      run 2 only: the inherited static entries (StaticEntryLookup, FrozenCompletion)
```

### N.3 Calls, subscriptions and links

```text
offer                  one caller fact at one call: Subscription(callee, ref, layer, added)
ref                    CallerRef: the call, the stage, the scope, the caller premise
group                  CallerInputValues group of one ref (kind, layer, base, exclusion, tail, protection, anyKind)
fresh delta            the new leaves of an offer after the trie union (mergeAddDelta); the replay reads it
replay / notice        SubscriptionManager.replay (index candidates of the fresh delta) / onDelivery (new rows)
link (NEW)             pjLinks[(callee, ref, leaf)] = { s, nz1Key(s) | s a PJ start of leaf at this call }
PR input (NEW)         Subscription(callee, ref, DEMAND, mayForm(leaf) with the protection of the offer): transient
```

### N.4 Read roles

```text
CURRENT          a row of this run                                      SummaryReadRole.CURRENT
SAVED_DIRECT     a same-direction record (head)                         SummaryReadRole.SAVED_DIRECT
SAVED_OPPOSITE   a view (a record of the other direction, reversed)     SummaryReadRole.SAVED_OPPOSITE
role in the code (a) the selection: satisfying(a, j, mode, record, role) -> insidePart(allowStarInside)
                 (b) the kind:      KindRule.Row(rowKind, start, role) -> callKind / moveKind ABOVE clauses
```

`SAVED_OPPOSITE` and `SAVED_DIRECT` differ only for a STAR leaf strictly above the premise (spec §1.3; PROVED IP1).
`CURRENT` and `SAVED_DIRECT` give the same kind: the kind clauses test only `role == SAVED_OPPOSITE` (VERIFIED
`ap/EdgeApplication.kt:323, 360`).

## Part I. Start emission (L1, L2, L3)

> One C2 cell changes: the cell of a STAR added fact strictly above an entry. The start lies inside its entry, so the
> head rules for a start above its entry (IA1, IA3) go.

### I.1 CURRENT behavior

```text
emitAdmissions(entry, added):
  ea1(entry, added)?.let { return [start x.q.*(boundMark)/∅ at the path q of added] }        -- EA1 (DROPPED)
  EE1; the primary; the companion (CP1)                                                      -- CURRENT
canStoreInitial(entry, s):  fits(raw) = canEmitInitial ∧ insideDemand  ∨  aboveImage(entry, raw)   -- IA1 (DROPPED)
the pairs of a start:       byEntry.around(base, path)        -- at, above and below the start (IA3, DROPPED)
```

### I.2 NEW behavior

```text
emitAdmissions(entry, added) = emitBase(entry, pjApplies(entry, added) ? project(entry, added) : added)
  pjApplies  := the guards of ea1 (valid entry, same base, mark, ZERO test, both budgets)
                ∧ added.tail = STAR ∧ added.path strictly above entry.path ∧ added admits the first field below
                ∧ entry.tail ≠ [any-taint]
  project    := x.p.*(added.mark)/∅ at the path p of the entry
  emitBase   := the head emitAdmissions without the EA1 case (EE1, primary, companion); legalInitial applies to the
                PJ start inside emitAdmission
canStoreInitial: fits(raw) = canEmitInitial(entry, raw) ∧ insideDemand(raw, entry)
the pairs of a start: byEntry.lookupPrefixes(base, path)       -- at and above the start
```

Examples (spec §2.2): PJ1 `x.f.g.[ro-any]` FLOW, added `x.f.*/E` → start `x.f.g.$` N. PJ8 two entries `x.f.g`,
`x.f.h` → one PJ start each. PJ10 `static.C.f.[rw-any](T)`, added `static.C.*(T)` D → `static.C.f.*(T)/∅` D. PJ11:
no start (CURRENT). Lean: `pja_flow`, `pjb_taint`, `pjc_taint_added_flow_entry`, `m3_c2`, `pj_h`, `pj_static`,
`pjdef_none`, `pj_other_cells_unchanged`; the image `pj_in_image`, `canStoreInitialPj_cur`; the lookup `pj_lookup`.

## Part II. PJ links (L4)

> The links tell PR which caller leaf may read the rows of which start. A link is a cache of a function of the leaf
> and the frozen entries of the run. It is not a field of a fact.

```text
enterCallees, for each offer part (callee, ref, added):
  A1-A3  replayPersistedSummaries; the saved targets                                           -- CURRENT
  A4     c2 := C2Links()                                                                        -- NEW
         initials := emitRestrictedInitials(config, ops, callee, part.added, statistics, c2)   -- CHANGED: + links
         if initials = ∅: next offer                                                            -- CURRENT
         for (leaf, keys) in c2.pj:  pjLinks[(callee, ref, leaf)] += keys                       -- NEW
         subscribe(part)                                                                        -- CURRENT
C2 (InitialEmissionResults.offer), for each (entry, leaf) visited the first time:
         emissions := emitAdmissions(entry, leaf)
         if links ≠ null ∧ emissions ≠ ∅:  pj := pjApplies(entry, leaf); for e in emissions: links.start(leaf, e, pj)
C2Links.start(leaf, s, pj):  if pj: pj[leaf] += { s, nz1Key(s) }
freeze (end of the run):     pjLinks.clear()
```

Facts that the proofs use (VERIFIED):

| # | Fact | Code |
| --- | --- | --- |
| K-1 | the links of an offer are in the map before `subscribe`, so before the replay and before any notice to the offer | `enterCallees`: the link loop precedes `core.runnerPort.subscribe(part)` |
| K-2 | a start pattern of C2 does not read the layer of the added fact (only the layer of the start does) | `emit`, `emitBase`: the pattern comes from `emit(demand, actual)`; `admissionLayer` gives only the layer |
| K-3 | the PR selection looks up the leaves of the subscription (the fresh delta or the merged group). Each such leaf is a leaf of some earlier offer of the same `ref`: the trie union adds no leaf | `TrieOps.mergeAddDelta`, `CalleeSubscriptions.admit` |
| K-4 | C2 reads the bounded fact (the field cut of the run). A kept leaf is equal to the offered leaf. A cut leaf is `[any]` D, so it gets no PJ start and no link | `ap/Limit.kt`, `emitRestrictedInitials` |
| K-5 | each caller block scope has its own `RunMethodCallServices`; `applyProjected` is routed by `part.ref.scope` as `applySummary` is | `BlockRunState`, `RunMethodAnalyzer` |
| K-6 | a loop boundary calls C2 without a link sink, so its PJ starts get no PR read (spec §2.3) | `MethodBlockRuntime.offerChild`: `childEntry.demand.admission(...)` |
| K-7 | C2 visits every (entry, leaf) pair of the local entries. In run 2 the static completion search stops when the required family is complete (`covered()`): a leaf after the stop gets no link for a start that an earlier leaf made. The skip of a colored entry whose starts exist (`has()`) loses nothing (IP5) | `DemandStore.initials`, `StaticEntryLookup.search` (gap D-1) |

## Part III. PR (L5, L6)

> For each row of this run that reaches a subscription, the CURRENT read comes first. Then each linked STAR leaf of
> the subscription reads the row with its MAY form. The PR read also runs when the CURRENT read selects nothing.

```text
applyMatch(part, pub, member):                                   -- the replay and every notice
  added := matches(part, pub, member)
  if added ≠ null: applier.applySummary(part with added, pub, member)                           -- CURRENT
  if restricted ∧ ¬part.zeroOnly: applier.applyProjected(part, pub, member)                     -- NEW
applyProjected(part, pub, member):
  if pjLinks = ∅ ∨ ¬packet(pub): return
  for may in projectedParts(part, premise member j):
    added := matches(may, pub, member) ?: next;  applySummary(may with added, pub, member)      -- CURRENT applier
projectedParts(part, j):
  if pjLinks = ∅ ∨ part.zeroOnly ∨ ¬restricted ∨ part.added is Reach: []
  [ PR input of leaf | leaf ∈ leavesNear(part.added, j.path), leaf.tail = STAR, leaf.base = j.base,
                       leaf.path strictly above j.path, j ∈ pjLinks[(callee, ref, leaf)] ]
applyTarget(part, row, member, saved):                           -- every target row
  bindTarget(part, row, member, saved)                                                           -- CURRENT
  if ¬saved ∧ premise(row): for may in projectedParts(part, j): bindTarget(may, row, member, false)   -- NEW
```

The result of a PR read is D: the PR input is D (`pr_eq_may_form`, `target_pr_demand_only`). A sink does not bind a D
input; a `DemandTarget` binds D. In B no `NormalTarget` binds (CURRENT). The CURRENT read of a STAR leaf never selects
a row whose premise is strictly below the leaf (`pr_current_none`), so PR is the only read of such a row.

## Part IV. K8 (L7)

> A same-direction record is read with the role `SAVED_OPPOSITE` at the three record read sites. For a STAR leaf
> strictly above the premise this gives the D MAY-form result, as a view gives it. For every other leaf it gives the
> head result.

| Site | Selection role | Kind role, definite lane | Kind role, pending lane | Form |
| --- | --- | --- | --- | --- |
| A1 call replay: `replayPersistedSummaries` → `RunMethodCallServices.applyRecord` | `SAVED_OPPOSITE` (head: `SAVED_DIRECT`) | `SAVED_OPPOSITE` (head: `CURRENT`) | `CURRENT` | CHANGED |
| loop boundary replay: `MethodBlockRuntime.replaySaved` | `SAVED_OPPOSITE` | `SAVED_OPPOSITE` | `CURRENT` | CHANGED |
| loop observation: `LoopConsumerObservation` → `LocalRelationApplication.applyRecord` | `SAVED_OPPOSITE` | `SAVED_OPPOSITE` | `CURRENT` | CHANGED |
| SA3 cover: `savedCoverSet` → `replayPersistedSummaries(recordRole = SAVED_DIRECT)` | `SAVED_DIRECT` | `CURRENT` | (left out) | CURRENT |
| SA4 cover: `MethodBlockRuntime` (head line 523, arm line 548) | `SAVED_DIRECT` (default) | `CURRENT` (default) | `CURRENT` | CURRENT |
| views (A2), loop views | `SAVED_OPPOSITE` | `SAVED_OPPOSITE` | — | CURRENT |

The pending lane (`nativeRecordLanes`): a must premise splits the matched leaf into the part that the CURRENT read
selects (definite) and the rest (pending demotion, its results resume as D). The pending lane keeps the kind role
`CURRENT`. IP1 proves that the constant role with these lanes is the role rule of spec §3.1 A1 on every leaf and row.

## Inventory

> Each site where C2 runs, where a record is read, and where a row reaches a subscription. Each row says what this
> proposal does there.

| Site | Code | Run | Change |
| --- | --- | --- | --- |
| C2 at a call | `RunMethodCallServices.enterCallees` → `emitRestrictedInitials` → `DemandStore.initials` | restricted | L1 (PJ), L4 (links) |
| C2 at a loop boundary | `MethodBlockRuntime.offerChild` → `demand.admission` | restricted | L1 (PJ); no links (K-6) |
| C2, local entries | `DemandStore.initials`: `entries.visitCountedNativeOrder` + `staticCarryEntry` | restricted | L1, L4; every pair visited |
| C2 of a `Reach` input: the ZERO offer at a call (`RunMethodCallServices.zeroAtCall`), the run start (`RunMethodHandlers`), the method start (`BlockRunState`) | `emitRestrictedInitials(..., Reach)` | restricted | none: a `Reach` input has no leaf, so no PJ start and no link |
| C2 at block boundaries (scratch and views) | `BlockBoundaryDemandView`, `LoopQueryScratch`, `MethodBlockRuntime` queries | restricted | L1 (PJ); no links (K-6) |
| C2, run-2 static completion | `StaticEntryLookup.directLocal`, `search(visible = false/true)` | 2 | L1, L4; links only for the visited pairs (K-7, D-1) |
| C5 image | `RestrictedInitialPolicy.canStoreInitial` | restricted | L2 |
| pair lookup | `DemandStore` (prepared plan, the exit-filtered lookup) | restricted | L3 |
| record read A1 | `replayPersistedSummaries` (by entry) | restricted | L7 |
| view read A2 | `replayPersistedSummaries` (by exit) | restricted | none |
| saved target A3 | `enterCallees`, `normalTargets.candidates` → `applyTarget(saved = true)` | F, restricted | none (no PR on a saved target) |
| record read, loop replay | `MethodBlockRuntime.replaySaved` | restricted | L7 |
| record read, loop observation | `LoopConsumerObservation` → `LocalRelationApplication.applyRecord` | restricted | L7 |
| SA3 cover replay | `RunMethodCallServices.savedCoverSet` | F, restricted | none (passes `SAVED_DIRECT`) |
| SA4 cover replay | `MethodBlockRuntime` cover collector | F, restricted | none (defaults) |
| row → subscription, replay | `SubscriptionManager.replay` → `applyMatch` | all | L5 |
| row → subscription, notice | `SubscriptionManager.onDelivery` → `applyMatch` | all | L5 |
| target row, replay and notice | `SubscriptionManager.replay` / `onTargetDelivery` → `applyTarget` | all | L6 |
| static control (run 1) | `applyStaticControl`, `applyStaticTarget` | 1 | none |
| PR read of a multi-premise row | `applySummary` → `ndMatch` | F, restricted | joins with link layer D (H-2) |
| PR read under a ZERO premise | `applySummary` → `saOffer` → `applyPerLeaf` | F, restricted | SA acts on the MAY leaf (H-1) |

## Semantic scope

> The selected changes are S1-S4 of spec §1.3. This proposal adds no semantic change. The table below checks the code
> forms for hidden changes (proof guide, "Semantic scope").

| # | Item | Verdict |
| --- | --- | --- |
| S1-S4 | PJ cell, C5 image and lookup, PR, K8 | as spec §1.3 |
| H-1 | SA on a PR read: a ZERO-premise forward offer reads a D row through `applyPerLeaf`; the SA3 cover of the MAY leaf is the saved replay of that leaf (`SAVED_DIRECT`), keyed by (callee, ref, MAY leaf) | VERIFIED. This is SA on a new input leaf, with the CURRENT rule: no cover beyond SA. The landing arm measured it |
| H-2 | a PR read of a member of a `PremiseSet` row joins the CURRENT bindings of the other members (`ndMatch`, the key has no link layer); the link layer of the PR binding is D, and `applyMatchedCombinationPart` makes the combination D | VERIFIED (`ap/Summary.kt:261`). At most a D result |
| H-3 | `applyMatch` makes a cancellation checkpoint also when the CURRENT match is null | no semantic effect |
| H-4 | `pjApplies` runs twice per C2 visit at a call (once in `emitAdmissions`, once for the link flag) | cost only: the guards of one test; no new visit |
| H-5 | `PjLinkKey(callee, ref, leaf)` is a data class; `Pattern` equality holds the mark, the tail and the exclusion | a map key only; no fact, store or report reads it |
| H-6 | the PR input `Subscription` is not registered as a subscription | VERIFIED: it is only an argument of `matches`, `applySummary`, `bindTarget`. Its MAY leaf can be a key of the SA3 cover cache (H-1), and a PR binding enters the target join and the ND join (H-2, spec §3.1) |
| H-7 | default arguments stay: `satisfying` (record → `SAVED_DIRECT`), `applySummary`, `applySummaryPart`, `KindRule.Row`, `applyParts`, `applyMatchedRecord` (`CURRENT`), `matchRecord` (`SAVED_DIRECT`) | every site that L7 does not name keeps the head role (Inventory) |
| H-8 | the run-2 static completion gives links only for the visited (entry, leaf) pairs | a difference from the model `pjLinks` (complete per leaf). DECIDED D-1 (a): kept; spec §3.1 and §10 state it |
| H-9 | `InitialLinkSink` has a default `null` in `initials`, `InitialEmissionResults`, `InitialDemandResults`, `emitRestrictedInitials` | the other callers (loop boundary, probes, tests) do not change |
| H-10 | the order of the CURRENT and the PR read in one `applyMatch` | adds events after the CURRENT results; order-dependent behavior exists (KI1, spec §8.1) |

## Code

> The clean code of L1-L7. Each snippet is the landing-arm code without D1-D8. The comments cite
> `spec/summary-application.md`, not `spec/pj-pr.md`. Unchanged context lines are left out (`...`).

### C1. PJ in C2 (L1, L2): `ap/RestrictedInitialPolicy.kt`

```kotlin
/** PJ (spec/summary-application.md §2.1, Lean `PjPrOps.pjApplies`): the guards of [emit] before the position test,
 * and a STAR added fact strictly above the entry whose exclusion admits the first field below it, at an entry that is
 * not must. [legalInitial] applies to the PJ start in [emit]. */
fun pjApplies(demand: Pattern, actual: Pattern): Boolean {
    if (!validDemand(demand)) return false
    val d = normalizeDemandFieldExclusion(demand)
    if (d.fact.base != actual.fact.base || !markSub(d.fact.mark, actual.fact.mark, catalog)) return false
    if (d.fact.base == AccessPathBase.Zero && !canonicalZero(actual)) return false
    if (!fitsBudget(d) || !fitsBudget(actual)) return false
    val p = d.fact.path
    val q = actual.fact.path
    return actual.fact.tail == Tail.STAR && q.size < p.size && p.startsWith(q) &&
        actual.tailAdmits(p.drop(q.size)) && d.fact.tail != Tail.ANY_TAINT
}

/** The projection `x.p.*(addedMark)/∅` (§2.1, Lean `PjPrOps.projectPat`): the part of the added fact inside the entry. */
fun project(demand: Pattern, actual: Pattern): Pattern =
    Pattern(PathFact(actual.fact.base, normalizeDemandFieldExclusion(demand).fact.path, Tail.STAR, actual.fact.mark),
        ExclusionSet.Empty)

/** The C2 starts of one entry and one added fact (§2.1, Lean `PjPrOps.emitPj`). */
fun emitAdmissions(demand: Pattern, actual: Pattern, actualLayer: Layer,
                   info: EntryInfo = EntryInfo.RW): List<InitialEmission> =
    emitBase(demand, if (pjApplies(demand, actual)) project(demand, actual) else actual, actualLayer, info)

/** The head `emitAdmissions` without the EA1 case (Lean `PjPrOps.emitBase`): EE1, the primary, the companion (CP1). */
internal fun emitBase(demand: Pattern, actual: Pattern, actualLayer: Layer,
                      info: EntryInfo = EntryInfo.RW): List<InitialEmission> { /* the head body after the EA1 line */ }

// DROPPED: fun ea1(...), fun aboveImage(...)

fun canStoreInitial(entry: Pattern, stored: Pattern): Boolean {
    fun fits(raw: Pattern): Boolean = canEmitInitial(entry, raw) && insideDemand(raw, entry, catalog)   // L2
    ...                                                                                                  // CURRENT
}
```

### C2. Pair lookup and links in C2 (L3, L4): `store/DemandStore.kt`

```kotlin
// two sites (the prepared plan, ~line 80; the exit-filtered lookup, ~line 251):
//   head: local.byEntry.around(base, path)        NEW: local.byEntry.lookupPrefixes(base, path)
// The pairs of a start are among the entries at and above its path (spec §2.3).

fun initials(method: MethodKey, boundedActual: Facts,
             policy: RestrictedInitialPolicy = RestrictedInitialPolicy(direction = Direction.FORWARD, catalog = ap.marks),
             links: InitialLinkSink? = null): Set<AdmittedInitial> =
    initials(Query(method), boundedActual, policy, links)

private fun initials(query: Query, boundedActual: Facts, policy: RestrictedInitialPolicy,
                     links: InitialLinkSink? = null): Set<AdmittedInitial> {
    ...                                                                     // CURRENT
    val result = InitialDemandResults(ap, policy, boundedActual.layer, statistics, links)   // CHANGED: + links
    ...                                                                     // CURRENT (local, static carry, run-2 completion)
}
```

### C3. The link sink (L4): `store/DemandResultCoverage.kt`

```kotlin
/** The starts of one C2 query by added leaf (spec §3.1, the PJ link): [pj] says that the PJ case of
 * [RestrictedInitialPolicy.emitAdmissions] made [start] for [leaf]. A function of the leaf and the entries of the run. */
fun interface InitialLinkSink {
    fun start(leaf: Pattern, start: Pattern, pj: Boolean)
}

internal class InitialEmissionResults(private val policy: RestrictedInitialPolicy, private val actualLayer: Layer,
                                      private val statistics: DemandQueryStatistics? = null,
                                      private val links: InitialLinkSink? = null) {
    ...
    fun offer(entry: Pattern, actual: Pattern, visit: (InitialEmission) -> DemandVisit,
              info: EntryInfo = EntryInfo.RW): DemandVisit {
        if (!offered.add(Triple(entry, actual, info))) return DemandVisit.CONTINUE
        val emissions = policy.emitAdmissions(entry, actual, actualLayer, info)
        statistics?.admission(entry, actual, emissions.firstOrNull()?.pattern)
        if (links != null && emissions.isNotEmpty()) {                     // NEW (L4)
            val pj = policy.pjApplies(entry, actual)
            for (emitted in emissions) links.start(actual, emitted.pattern, pj)
        }
        for (emitted in emissions) if (keys.add(emitted) && visit(emitted) == DemandVisit.STOP)
            return DemandVisit.STOP
        return DemandVisit.CONTINUE
    }
}

internal class InitialDemandResults(private val ap: ApManager, private val policy: RestrictedInitialPolicy,
                                    private val actualLayer: Layer, statistics: DemandQueryStatistics? = null,
                                    links: InitialLinkSink? = null) {
    private val emissions = InitialEmissionResults(policy, actualLayer, statistics, links)   // CHANGED: + links
    ...
}
```

The arm evaluates `pjApplies` also without a sink (for `PjDiag`). The clean form evaluates it only with a sink.

### C4. C2 at a call (L4): `engine/RestrictedInitialEmission.kt`, `engine/RunMethodCallServices.kt`

```kotlin
// RestrictedInitialEmission.kt
internal fun emitRestrictedInitials(config: RunConfig, ops: ApOps, callee: MethodKey, actual: Facts,
                                    statistics: N2Statistics? = null,
                                    links: InitialLinkSink? = null): List<AdmittedInitial> {
    ...
    result.addAll(checkNotNull(config.demand).initials(callee, bounded, config.admissionPolicy, links))
    ...
}

// RunMethodCallServices.kt
/** The PJ links of this run (spec §3.1): for a callee, a caller reference and a STAR caller leaf (at the callee
 * base), the keys of the PJ starts that C2 made for the leaf: the start and its NZ1 key. A cache of a function of the
 * leaf and the entries of the run (frozen in a run), filled before the subscription. Not a field of a fact. */
private data class PjLinkKey(val callee: MethodKey, val ref: CallerRef, val leaf: Pattern)
private val pjLinks = HashMap<PjLinkKey, MutableSet<Pattern>>()

// enterCallees, per offer part (the head form of A1-A3, without the census lines):
    replayPersistedSummaries(core.config, core.ops, part, core, statistics)   // L7: the default role (C7)
    if (core.forward) for ((row, member) in core.config.normalTargets.candidates(callee, part, core.mode)) {
        core.ap.cancellation.checkpoint()
        if (!row.premise.isZero) applyTarget(part, row, member, saved = true)                            // head form
    }
    val c2 = C2Links()
    val initials = emitRestrictedInitials(core.config, core.ops, callee, part.added, statistics, c2)
    if (initials.isEmpty()) continue
    // PR (spec §3.1 A4): the links of the leaves, before a replay of the subscription can read them.
    for ((leaf, keys) in c2.pj) pjLinks.getOrPut(PjLinkKey(callee, ref, leaf)) { HashSet() } += keys
    core.runnerPort.subscribe(part)
    ...

/** The PJ starts of one C2 query by leaf, with their NZ1 keys. */
private class C2Links : InitialLinkSink {
    val pj = HashMap<Pattern, MutableSet<Pattern>>()
    override fun start(leaf: Pattern, start: Pattern, pj: Boolean) {
        if (!pj) return
        val keys = this.pj.getOrPut(leaf) { HashSet() }
        keys += start
        keys += nz1Key(start)
    }
}

override fun freeze() {
    targetJoins.clear()
    savedCovers.clear()
    pjLinks.clear()                                                         // NEW
    observed = null
    owner = null
}

/** The storage key of the rows of a start (NZ1, `normalizeFlowSummary`): a FLOW `$` start is stored under its STAR
 * premise. Lean `SappImpl.nz1Key`. */
internal fun nz1Key(start: Pattern): Pattern =
    if (start.fact.mark is MarkSlot.Star && start.fact.tail == Tail.EXACT) start.copy(fact = start.fact.copy(tail = Tail.STAR))
    else start
```

### C5. PR on rows (L5): `engine/SubscriptionManager.kt`, protocol routing, `engine/RunMethodCallServices.kt`

```kotlin
// SubscriptionManager.kt
private fun applyMatch(part: Subscription, pub: Publication, member: Int) {
    val port = active()
    val added = matches(part, pub, member, port.ops, port.config.mode)
    port.ops.manager.cancellation.checkpoint()
    if (added != null) {
        port.applier(part.caller).applySummary(part.copy(added = added), pub, member)
        port.ops.manager.cancellation.checkpoint()
    }
    // PR (spec §3.1 A6): on a PJ link the caller leaf also reads the row with its MAY form.
    if (port.config.restricted && !part.zeroOnly) {
        port.applier(part.caller).applyProjected(part, pub, member)
        port.ops.manager.cancellation.checkpoint()
    }
}

// ProtocolContracts.kt, interface SummaryApplier
/** PR (spec §3.1 A6): the row [pub] of a PJ start, read on the PJ links of the leaves of [part] with the MAY form of
 * each leaf (the CURRENT read). No effect where [part] has no PJ link to the premise. */
fun applyProjected(part: Subscription, pub: Publication, member: Int) {}

// BlockRunState.kt
override open fun applyProjected(part: Subscription, pub: Publication, member: Int): Unit =
    callServices.applyProjected(part, pub, member)

// RunMethodAnalyzer.kt
override fun applyProjected(part: Subscription, pub: Publication, member: Int) {
    if (part.ref.scope == BlockScope.ROOT) super.applyProjected(part, pub, member)
    else waiting(part.ref.scope).applyProjected(part, pub, member)
}

// RunMethodCallServices.kt
/** PR (spec §3.1 A6): a row of a PJ start, on its PJ link, read with the MAY form `x.q.[ro-any]` D of the caller leaf by
 * the CURRENT read (equal to the read of a saved opposite record: Lean `pr_eq_may_form`). */
override fun applyProjected(part: Subscription, pub: Publication, member: Int) {
    val core = active()
    if (pjLinks.isEmpty() || !RuntimeDataDomain.packet(pub.premise, pub.conclusion)) return
    for (may in projectedParts(part, pub.premise.member(member))) {
        core.ap.cancellation.checkpoint()
        val added = matches(may, pub, member, core.ops, core.mode) ?: continue
        applySummary(may.copy(added = added), pub, member)
    }
}

/** The MAY forms of the leaves of [part] that have a PJ link to the premise member [j] (spec §3.1): a STAR leaf
 * `x.q.*(mark)/E` strictly above [j] whose PJ starts at this call hold the key [j] gives the input
 * `x.q.[ro-any](mark)/∅` D, with the protection of the offer and the link layer D. */
private fun projectedParts(part: Subscription, j: InitialAp): List<Subscription> {
    val core = active()
    if (pjLinks.isEmpty() || part.zeroOnly || !core.config.restricted || part.added is Reach) return emptyList()
    val premise = j.toPattern()
    val p = premise.fact.path
    var out: ArrayList<Subscription>? = null
    for (leaf in core.ops.leavesNear(part.added, j.pathData)) {
        core.ap.cancellation.checkpoint()
        if (leaf.fact.tail != Tail.STAR || leaf.fact.base != premise.fact.base) continue
        val q = leaf.fact.path
        if (q.size >= p.size || !p.startsWith(q)) continue
        val keys = pjLinks[PjLinkKey(part.callee, part.ref, leaf)] ?: continue
        if (premise !in keys) continue
        val may = retainProtection(part.added, core.ap.factsOf(PathFact(leaf.fact.base, q, Tail.ANY, leaf.fact.mark),
            ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO), core.ap.cancellation)
        (out ?: ArrayList<Subscription>().also { out = it }) += Subscription(part.callee, part.ref, Layer.DEMAND, may)
    }
    return out ?: emptyList()
}
```

### C6. PR on target rows (L6): `engine/RunMethodCallServices.kt`

```kotlin
private fun applyTarget(part: Subscription, row: TargetSummary, member: Int, saved: Boolean) {
    bindTarget(part, row, member, saved)
    // PR on a target row (spec §3.1 A6t): the MAY form of a linked leaf binds by the CURRENT read, so the binding is
    // D: a DemandTarget binds D, a sink does not bind.
    if (!saved && RuntimeDataDomain.premise(row.premise))
        for (may in projectedParts(part, row.premise.member(member))) bindTarget(may, row, member, saved = false)
}

/** The head `applyTarget`. */
private fun bindTarget(part: Subscription, row: TargetSummary, member: Int, saved: Boolean) { /* head body */ }
```

### C7. K8 (L7): the role parameter and the three sites

```kotlin
// ap/ApOps.kt
fun applySummary(a: Facts, j: InitialAp, g: Facts, mode: ApMode, out: ApOut,
                 original: PremiseKey? = null, role: SummaryReadRole = SummaryReadRole.CURRENT) {
    // both applySummaryPart calls (the protected part and the plain part) pass `role`
}
// ap/Summary.kt
internal fun applySummaryPart(ops: ApOps, a: Facts, j: InitialAp, g: Facts, mode: ApMode, out: ApOut,
                              start: InitialAp? = null, role: SummaryReadRole = SummaryReadRole.CURRENT) {
    ...
    val rule = KindRule.Row(g.rowKind(), start, role)                       // CHANGED: + role
    ...
}

// engine/PersistedSummaryReplay.kt
/** K8 (spec/summary-application.md §3.1 A1, L7): the read role of a same-direction record at a call and at a loop
 * boundary. SAVED_OPPOSITE and SAVED_DIRECT differ only for a STAR leaf strictly above the premise, where
 * SAVED_OPPOSITE gives the D MAY-form result; so this constant is the role rule of §3.1 A1 (Lean
 * `SappImpl.readRecordL7_eq`). The pending-demotion lane keeps CURRENT; the SA cover replays keep SAVED_DIRECT. */
internal val SAME_DIRECTION_RECORD_ROLE: SummaryReadRole = SummaryReadRole.SAVED_OPPOSITE

internal fun replayPersistedSummaries(config: RunConfig, ops: ApOps, part: Subscription, applier: SummaryApplier,
                                      statistics: N2Statistics? = null,
                                      recordRole: SummaryReadRole = SAME_DIRECTION_RECORD_ROLE) {
    ...
    val added = ops.satisfying(part.added, record.premise, mode, record = true, role = recordRole) ?: continue
    ...                                                                     // the head body; no K8 block (D5)
}

// engine/RunMethodCallServices.kt
override fun applyRecord(part: Subscription, record: Record) {
    ...
    for (lane in nativeRecordLanes(core.ops, core.mode, part.added, premise)) {
        val results = if (lane.pendingDemotion) pending else native
        applied = applyParts(part.copy(added = lane.actual), premise, record.conclusion, results, run1Summary = false,
            role = if (lane.pendingDemotion) SummaryReadRole.CURRENT else SAME_DIRECTION_RECORD_ROLE) || applied
    }
    ...
}
private fun applyParts(part: Subscription, premise: InitialAp, conclusion: Facts, results: MutableList<PlanFact>,
                       run1Summary: Boolean = true, role: SummaryReadRole = SummaryReadRole.CURRENT): Boolean {
    ... core.ops.applySummary(..., original = part.ref.premise, role = role) ...
}
// savedCoverSet (SA3): replayPersistedSummaries(core.config, core.ops, leafPart, object : SummaryApplier { ... },
//                      null, recordRole = SummaryReadRole.SAVED_DIRECT)      -- no cover beyond SA

// engine/LocalRelationApplication.kt
fun applyRecord(actual: Facts, original: PremiseKey, record: Record, out: LocalRelationOut): Boolean {
    val lanes = matchRecord(actual, original, record, SAME_DIRECTION_RECORD_ROLE) ?: return false
    return applyMatchedRecord(lanes, original, record, out, SAME_DIRECTION_RECORD_ROLE)
}
fun matchRecord(actual: Facts, original: PremiseKey, record: Record,
                role: SummaryReadRole = SummaryReadRole.SAVED_DIRECT): List<NativeRecordLane>? {
    ...
    val offered = ops.satisfying(actual, initial, mode, record = true, role = role) ?: return null
    ...
}
/** [role]: the kind role of the definite lane; the pending-demotion lane keeps CURRENT (K8). */
fun applyMatchedRecord(lanes: List<NativeRecordLane>, original: PremiseKey, record: Record, out: LocalRelationOut,
                       role: SummaryReadRole = SummaryReadRole.CURRENT): Boolean {
    ... ops.applySummary(..., original = original,
            role = if (lane.pendingDemotion) SummaryReadRole.CURRENT else role) ...
}
// applyRecordView: the head form (no `onMatched`)

// engine/MethodBlockRuntime.kt, replaySaved (the head form, no census wrapper):
    val lanes = application.matchRecord(actual, link.original, record, SAME_DIRECTION_RECORD_ROLE) ?: continue
    ...
    out -> application.applyMatchedRecord(lanes, link.original, row, out, SAME_DIRECTION_RECORD_ROLE)
// the SA4 cover collector (head line 523): unchanged, default roles
```

The defaults of `statistics` and `recordRole` stay as in the arm (the arm default `recordReadRole()` is
`SAVED_OPPOSITE`): the call replay in `enterCallees` and 8 test callers use them (`BackwardSourceSummaryTargetTest`
x3, `CallSourceHitTest` x2, `DemandRelativeWorkloadControlsTest`, `SelectedCallPolicyHelpersTest`,
`fixtures/PipelineFixtures`). Only `savedCoverSet` passes `SAVED_DIRECT`. The arm's parameter `k8` and its block
(`seenBelow`) go (D5).

### C8. One comment: `store/FrozenDemandTrie.kt`

```kotlin
// A strict descendant cannot produce a C2 primary from EXACT. A STAR added fact gets a PJ start at each entry below
// it (spec/summary-application.md §2). MAY/MUST, STAR and C5 keep DFS.
```

### C9. Not landed (D1-D8 of spec §9.2)

| # | Remove | Restore |
| --- | --- | --- |
| D1 | `store/PjDiag.kt`; every `PjDiag.*` call and import (`RunMethodCallServices`, `InitialEmissionResults`, `PersistedSummaryReplay`, `IterationDriver`) | — |
| D2 | `engine/RepeatCensus.kt`; `ScopeTraceSink` and the `traced` sink in `DemandStore.initials`; the census lines | the head form of `MethodBlockRuntime.replaySaved`, `offerChild`, `offerStaticAnswer`, the view read, `routeCompleted`, `onApplied`; `LocalRelationApplication.applyRecordView`; `RunManager.logProgress`; `RunMethodAnalyzer.work`; `enterCallees` A1-A3 (C4) |
| D3 | `driver/Ea1AltDiag.kt` and its call in `IterationDriver.barrier` | the head `barrier` |
| D4 | the `PJ_ARMS` line in `IterationDriver.runOnce` | the head `runOnce` |
| D5 | `PJ_K8`, the parameter `k8`, the `seenBelow` block of `replayPersistedSummaries` | C7 |
| D6 | `PJ_Y1R`, `recordReadRole()` | `SAME_DIRECTION_RECORD_ROLE` (C7) |
| D7 | `C2Links.started`, `C2Links.census` | C4 |
| D8 | `OPENTAINT_R1_LATE_NO_PJ` and every R1 arm switch | not in the arm; do not port |

Size (estimate from the arm diff, without D1-D8 and tests): about 250 changed main lines in the 15 files of the code
map.

## Proofs

> The spec theorems (spec §10) prove the rules. The NEW file `lean/ApSpec/SappImpl.lean` proves that the code forms
> of this proposal are the rules: the concept and the optimization are equal (proof guide). `lake build` passes
> (17 Dec 2026, 228 jobs); every `#print axioms` of `SappImpl.lean` shows `propext` and `Quot.sound` only, or fewer;
> no `sorry`.

### Theorems of the spec (PROVED, spec §10)

| Rule | Theorems |
| --- | --- |
| PJ cell (L1) | `c2_contract_pj`, `pj_locs_inside`, `pja_flow`, `pjb_taint`, `pjc_taint_added_flow_entry`, `pj_static`, `pjdef_none`, `pj_other_cells_unchanged` |
| C5, lookup, hand-off (L2, L3) | `pj_in_image`, `canStoreInitialPj_cur`, `pj_lookup`, `pj_exit_inside`, `budget_mono`, `pj_budget_gt` |
| PR (L5, L6) | `pr_eq_may_form`, `pr_current_none`, `target_pr_demand_only`; VECTOR `pr_needed` |
| K8 (L7) | `readRecordR_below`, `readRecordR_excluded`, `applyAtCallR_mem`, `applyAtCallR_not_star` |
| examples | `SappExamples.lean`: 33 rows by `decide` |

### Theorems of this proposal (PROVED, `SappImpl.lean`)

| # | Obligation | Theorem | Statement |
| --- | --- | --- | --- |
| IP1 | K8 as a constant role (L7) | `readRecordL7_eq` | `applyRec ctx .savedOpposite c row = readRecordR ctx c row` for every context, leaf and row. `applyRec` is the code form: the selection with the role, the lanes of `nativeRecordLanes` (role-free), the pending lane with D and the kind role `CURRENT` |
| | lemmas | `insideLeaf_role`, `selects_role` | the selection reads the role only for a STAR leaf strictly above the premise |
| | | `callKind_role`, `callKind_must` | the kind reads the role only for a STAR leaf strictly above the premise; a must premise gives `rw` in every role |
| | | `concat_above_demand`, `concatProd_above_demand` | a STAR leaf strictly above the edge source gives only D results (so the pending demotion of such a leaf changes nothing) |
| IP2 | links before the subscription (L4, L5) | `offer_links_invariant`, `empty_complete` | the order "links, then `subscribe`" keeps `LinksComplete`: each accepted leaf has its C2 links in the map |
| | | `pr_effects_offered` | with `LinksComplete`, the PR effects of the leaves of a subscription key are the PR effects of the offered leaves with their C2 links (by `CumulativeSubscriptions.effects_refine`) |
| IP3 | the NZ1 key (L4) | `linkKeys_startKey`, `linkKeys_plain` | the link keys of a start hold `SappExamples.startKey` (the NZ1 key); a start that is not a FLOW `$` start adds only itself |
| IP4 | row C11 (spec §4) | `sapp_c11_cur`, `sapp_c11_new` | CURRENT: none. NEW: start `ret.f.$` N, link `ret.f.*/∅`, result `a.[ro-any]` D (PR on a D row; the CEX1 shape) |
| IP5 | gap D-1 (examples) | `d1_same_mark`, `d1_other_mark` | two linked leaves above the premise with the same mark give the same PR result (so the `has()` skip loses nothing); with different marks the results differ (so the read of one leaf does not replace the read of another). Examples by `decide`, not a general theorem |

IP1 proof outline. Case 1: the leaf is STAR and strictly above the premise. The spec reads `SAVED_OPPOSITE`, as the
code does. The only other difference is the pending lane: it needs a must premise, so `callKind` gives `rw` in every
role (`callKind_must`), and the result is already D (`concatProd_above_demand`), so the demotion is the identity.
Case 2: any other leaf. The spec reads `SAVED_DIRECT`. The selection and the kind do not read the role off case 1
(`selects_role`, `callKind_role`), so `SAVED_OPPOSITE`, `SAVED_DIRECT` and `CURRENT` give the same result on each lane.

### Assumptions (model versus production)

| # | Assumption | Status and check |
| --- | --- | --- |
| A-1 | the lane split of `nativeRecordLanes` (a tree split by the CURRENT read) is modeled per leaf, as in the spec model `applyRaw` | ASSUMED, the abstraction of the spec model (spec §10). Check: `SappY1rMustRecordTest` (R10), the K8 re-pins of spec §9.3 |
| A-2 | IP2: the links of a leaf are a function of (callee, ref, leaf) in a run (`c2` in the model) | VERIFIED for the local entries and the static carry (K-2: the pattern does not read the layer; the entries are frozen in a run). NOT TRUE for the run-2 static completion, where the visited pairs depend on the other leaves of the query (K-7): gap D-1 |
| A-3 | IP2: a leaf of a subscription is a leaf of an earlier offer of the same `ref` (`Encodes rows history`) | VERIFIED (K-3, K-4) |
| A-4 | the model is one call in one run; the need of PR in late runs is MEASURED (spec §5), not PROVED | as spec §10 |
| A-5 | the loop sites of K8 (replay, observation) use the same `applyRec` form as the call site | VERIFIED: the three sites call `satisfying(role)`, `nativeRecordLanes`, and `applySummary(role)` with the pending lane `CURRENT` (C7) |

## Tests (write them first)

> The tests come from spec §9.3. Port each test before the code that it tests. One ported file uses the new API:
> `PjCellTest` (`pjApplies`, `emitBase`); it comes in step 2, with the code. The other files name the new API only in
> comments (`EmissionTest`, `fixtures/SelectedDemandReference`, `PrLawTest`), so they compile on the head and come in
> step 1. NEW EDIT: an edit that no branch has.

| # | Test | Suite | Source | Edit at landing | Step | On the head | After |
| --- | --- | --- | --- | --- | --- | --- | --- |
| T1 | `PjCellTest` | dataflow | `b9b525623` | none | 2 | (new API) | pass (L1) |
| T2 | EA1 emission re-pins: `AnyKindEmissionTest`, `EmissionTest`, `RedesignedInitialEmissionTest`, `RestrictedDemandBoundaryTest`, `AbstractDemandExclusionTest`, `RestrictionTest`, fixture `SelectedDemandReference`, `AnyKindOracleData` (from Lean `emitPj`) | dataflow | `b9b525623` | none | 1 | the EA1 start (fail) | pass (L1, L2) |
| T3 | `PrLawTest` (the PR law at the `ApOps` level: the MAY-form CURRENT read equals the `SAVED_OPPOSITE` read) | dataflow | `b9b525623` | none | 1 | expected to pass: it reads only head operations | pass. It pins the law; it does not test L4-L6 |
| T4 | `AltEa1ExamplesTest` + `AltEa1Sample`, `Ea1RecallE2V1Test` + `E2V1Sample` (M1-M7s, E2V1 plain and wrapped) | root | `b9b525623` | remove the arm labels and `opentaint.diagRows` | 1 | M1-M4, E2V1 lose the finding | pass (L1-L6) |
| T5 | `PrDemandRowRecallTest` (NEW name) | dataflow | `S1NprnCexTest` (`ea19dddd2`) | CEX1-CEX3 and their builder only; no batch families, no `S1_PICK`, no `DTEST_ARM` | 1 | no report | confirmed (L5 on D rows) |
| T6 | `SappY1rMustRecordTest` (R10) | dataflow | `b9b525623` | keep the K8 branch only; no `PJ_Y1R` | 1 | fail | pass (L7) |
| T7 | `SummaryApplicationSoundnessTest` (T1 battery), `SappGenTest` + `SappGenSample`, `SummaryApplicationSample` | root | `b9b525623` | remove `OPENTAINT_PJ_Y1R`, `OPENTAINT_PJ_K8`, `OPENTAINT_SAPP_ARM` | 1 | T1: 0 confirmed | T1: 1 confirmed (L7) |
| T8 | K8 re-pins: `OrdinaryAlignmentSoundnessTest` "one straight-line call ..." (`Result(5, 0, 0)` → `Result(5, 1, 0)`), "old 165 broad observation ..." (`normal` 0 → 1); `NestedSavedReplayCycleComponentsTest` "opposite saved reader ..." (the last assert `assertFalse` → `assertTrue`, its result D). D-3: rename the 2 `OrdinaryAlignmentSoundnessTest` tests and a third test of the same class (§Decisions D-3); replace the comment "Diagnostic for the confirmed broad-observation loss" by a K8 comment | dataflow | NEW EDIT; rename (D-3) (values of `r1/reset/battery/suite-dataflow-OFF.json`) | as listed | 4 | the old values | the new values |
| T9 | `PjAcyclicEndVariantsTest`; the builders of `TermProbeTest` (`Nested`, `nested`, `rename`, `ProbeOutcome`) move to a test fixture without the `TermProbe` dump calls | dataflow | `ddc6f55f0` | as listed; remove the mention of `OPENTAINT_PJ_K8` in the class comment (C1) | 1 | — | pass |
| T10 | `AcyclicTerminationBaselineTest.nestedSavedReplay` (RUN_LIMIT run 101 → NO_DEMAND_EDGE run 19), `RepeatedDemandHiddenRenameTest` (the values of spec §9.3; D-2: the new name `HiddenRenameDemandGuideTest`, §Decisions) | dataflow | `ddc6f55f0` | as spec §9.3 | 4 | the old values | the new values |
| T11 | `AnyKindKeyRuleProgramTest` K1 (the new program `w(a) { b.f = a; r = m(b); }`, `m(x) { ret = x.f.g; }`) | dataflow | `3ba2bf2d8` | none | 1 | — | pass |
| T12 | `WordChunkGapSearchTest` g1-g11 | dataflow | `0cb1c5d12` | no `RecursionDemandProbe`, no `RDP_DETAIL_RUNS`; print the end and the confirmed count; keep the assert | 1 | g4, g10 fail | pass |
| T13 | `DtestEss5Test`, `DtestK1FixedTest` | dataflow | `c7ea20af3` | remove `DTEST_ARM`, the reflection on `pjApplies`, `OPENTAINT_PJ_K8` | 1 | — | pass |
| T14 | `PjRecursionFieldEnumerationTest` (R1) | dataflow | `28b2661b0` | assert recall and completion; print the bound 30 + 6r, do not assert it; the comment cites spec §8.2; remove the mention of `RecursionDemandProbe` in the comment (C1) | 1 | — | pass |
| T15 | WordChunk "long shared-word baseline diagnostic is unaffected by the certificate" and "... has the same pre-existing diagnostic" (`nativeExpected` false → true); "two sided recursive writer" and 2 `RecursiveWrapperTerminationTest` tests (comments only: growth, not a repeating store) | dataflow | NEW EDIT | spec §9.3 | 4 | the old values | the new values |

"—": the test pins the landed behavior; it is not a recall test of one rule, so its result on the head is not a
criterion. Not landed: `DtestK1Test`, `TermProbe`, `TermProbeTest`, `RecursionDemandProbe` and its calls in
`WordChunkWriteReadTerminationTest` and `RecursiveWrapperTerminationTest`, the `S1NprnCexTest` batch families,
`SappGateBreakTest`, `SappX1cBreakTest`.

## Steps

> One commit per step on a landing branch. Each step builds and runs its tests. Run the full suites and the project
> launches alone, under `flock /drive-testcomp/opentaint-go-rules/termination-next-20261119/.projects.lock`.

| Step | Content | Check |
| --- | --- | --- |
| 1 | the tests of step 1 and their samples; the head engine | T2, T4-T7, T12 fail as the table says; T3 passes; the other suites unchanged |
| 2 | L1, L2, L3 (C1, C2 lookup, C8) with T1 | T1, T2 pass (C2 unit tests) |
| 3 | L4, L5, L6 (C2 links, C3-C6) | T4 (M1-M4, E2V1) and T5 (CEX1-CEX3) are expected to pass: they need PJ and PR (spec W2, W3). No unit test covers L4-L6; these end-to-end tests do |
| 4 | L7 (C7) with the re-pins T8, T10, T15 | every test T1-T15 passes. The end-to-end values of spec §9.3 were measured with all three rules, so they are checked only here |
| 5 | the gate C1-C6 (§Gate) on the complete commit | all pass, or withdraw |
| 6 | the landing report (`docs/reports/`), the progress file, memory | — |

The rules land together (spec §9.5). The gate runs only on the complete commit.

## Gate

> The checks C1-C6 of spec §9.4 on the clean landing commit. The clean commit differs from the measured arm only by
> D1-D8, the constant role (IP1), and the test edits.

| # | Check | Pass condition |
| --- | --- | --- |
| C1 | build; search the main and the test code | no `PjDiag`, `RepeatCensus`, `Ea1AltDiag`, `TermProbe`, `RecursionDemandProbe`, `OPENTAINT_PJ_`, `OPENTAINT_R1_`, `OPENTAINT_SAPP_ARM`, `DTEST_ARM`, `RDP_`, `S1_PICK`, `PJ_ARMS`, `diagRows`, `repeatCensus`, `threadOwnerName`, `pjStartTrace`, `pjScopeTrace`, `callTrace`, `recordReadRole`, `RepeatedDemandHiddenRenameTest`, `still loses the broad witness`, `exposes the current missed witness` |
| C2 | dataflow suite | 0 failures. The 5 WordChunk tests of spec §9.4 C2 end `TIMEOUT` or complete; if one fails, trace it before landing |
| C3 | jvm, root, rule suites | jvm 474 / 0; root: the 20 failures of the clean head, no other; rule suite OK 786, FP 0, FN 0 |
| C4 | T4, T5 | every case equal to the landing arm |
| C5 | OWASP, Conductor, Stirling-PDF, one launch each | OWASP F7, 2,633 confirmed. Conductor 7 confirmed, B6 starts earlier than at the head. Stirling-PDF at least 33 confirmed (KI1); 36 if F11 completes |
| C6 | `lake build` in `spec/lean` | passes; `propext` and `Quot.sound` only |

Withdrawal (spec §9.5): withdraw the landing commit and report if a check fails: a confirmed finding of OWASP or
Conductor differs from the head; Stirling-PDF has fewer than 33 confirmed findings; a suite has a failure outside the
lists of spec §9.3; the time or the heap after GC is worse than the head beyond the launch noise (except the KI1
stall).

## Blind spots

* The clean commit is not built or measured. The constant role is PROVED equal to the switch form with the switch on
  (IP1); the arm ran with the switch on (its default).
* D-1 (run-2 static completion links): found by a code read and checked by a review against the code. Not run
  natively; no instance on a reference project is known. The example is a reduction, not a trace. "The `has()` skip
  loses nothing" rests on the examples of IP5, not on a general theorem. Group-mark leaves of run 2 are not checked.
* IP2 models the link map and the subscription as functions of (key, leaf). The production subscription is a trie
  group with a fresh delta; `effects_refine` covers the union and the delivery to the group (A-3), not the order of
  events.
* The model of K8 is per leaf (A-1). A tree split of `nativeRecordLanes` that cuts one leaf into two parts is not
  modeled.
* The spec blind spots (spec §11) stay: one launch per project and arm; the S1 corpus is generated; the cause of the
  5 WordChunk wall failures is not traced; KI1 and R1 stay open.

## Decisions

| # | Question | State |
| --- | --- | --- |
| D-1 | the PJ links of the run-2 static completion (below) | **DECIDED** (user, 17 Dec): (a) keep the code of the arm; spec §3.1 and §10 state the exception |
| D-2 | `RepeatedDemandHiddenRenameTest`: the name says that the guide repeats; with PJ it does not (spec §9.3) | **DECIDED** (user, 17 Dec): rename. Class `HiddenRenameDemandGuideTest`; test `the same repeated guide is necessary only with the latent rename` → `the reports do not need the run-6 guide with or without the latent rename` |
| D-3 | `OrdinaryAlignmentSoundnessTest`: two names say "loses" and "missed"; with K8 the witness is found (spec §9.3) | **DECIDED** (user, 17 Dec): rename. `one straight-line call without overwrites still loses the broad witness` → `one straight-line call without overwrites keeps the broad witness`; `old 165 broad observation exposes the current missed witness` → `old 165 broad observation reaches its witness through the record below`. Added in the same class (the same reason): `same-direction STAR replay cannot use the deeper saved premise` → `a STAR leaf reads a deeper saved premise only in the role SAVED_OPPOSITE` (the asserts do not change: `SAVED_DIRECT` selects nothing, `SAVED_OPPOSITE` selects; K8 uses `SAVED_OPPOSITE`) |
| — | land PJ, PR and K8 together, in every run | DECIDED (user, 10 and 17 Dec) |
| — | K8 as the constant role `SAVED_OPPOSITE` (spec §9.1) | DECIDED (spec); PROVED (IP1) |

### D-1. The run-2 static completion gives incomplete PJ links

The spec (§3.1 A4) gives a leaf the link of each PJ start that C2 gives for the leaf. In run 2, C2 also reads the
inherited static entries (`StaticEntryLookup`). This search stops as soon as every required start exists
(`covered()`). A leaf that comes after the stop is not offered the remaining entries, so it gets no link for the PJ
start of such an entry when an earlier leaf made that start. Its PR read of the rows of that start is then missing.

The other skip of the search, `has()`, loses nothing: it skips a colored entry, which has the mark of the leaf, so the
earlier leaf that made the start has the same mark, and two linked leaves with the same mark give the same PR result
(`d1_same_mark`).

Example (a reduction, not a trace; B2, one offer at the call of `m`). Run 2 accepts a static leaf with a concrete
mark only at a named field (`validateRun2StaticFullAnchor`).

```text
offer leaves (pre-order):     L1 = static.C.f.*(T)/∅        L2 = static.C.f.*(U)/∅
local entries of m:           static.C.f.g.[wo-any](T)      static.C.f.g.[wo-any](U)
inherited entry of m:         e = static.C.f.g.[wo-any]      FLOW, a bridge entry, in the visible view only
local loop (every pair):      L1 → S_T = static.C.f.g.*(T)/∅ D (PJ5), link L1 → S_T
                              L2 → S_U = static.C.f.g.*(U)/∅ D (PJ5), link L2 → S_U
required family:              e is a possible target of L1 and of L2 with flow = true:
                              C2(e, L1) = C2(e, L2) = { S = static.C.f.g.*/∅ N } (PJ7 → PJ2)
                              C2(e(T), L1) = { S_T },  C2(e(U), L2) = { S_U }
after the local search:       missing = { S }
visible search:               offer(e, L1) → S is emitted, link L1 → S; covered() = true → return
                              L2 is not offered e: no link L2 → S
PR, spec:                     L1 reads the rows of S_T and S;  L2 reads the rows of S_U and S
PR, code:                     L1 reads the rows of S_T and S;  L2 reads the rows of S_U only
```

The read of L1 does not replace the read of L2: a PR result has the mark of its leaf (`d1_other_mark`). So L2 loses
the D facts that the rows of the FLOW start S give and the rows of the TAINT start S_U do not give. In most programs
the two sets are equal, but this proposal has no proof and no measurement of it.

| Option | Code | Effect |
| --- | --- | --- |
| (a) keep the code of the arm (recommended; **selected by the user, 17 Dec**) | none. Spec §3.1 and §10 state the exception | equal to every measurement of spec §7. In the case above, L2 has no PR read of the rows of S |
| (b) complete links | `StaticEntryLookup.search`: after `covered()`, continue over the remaining leaves in a links-only mode (an offer that makes no new start). The case "the local search covers, so the visible search does not run" needs the same mode; this proposal has no example of a loss there | equal to the model. New run-2 work that is not measured: it needs a native prototype and the project gate (design guide rule 3) |

Recommendation: (a). The case needs run 2, an inherited FLOW bridge entry, local TAINT entries for two marks, and a
row of S that no row of S_U gives. No reference-project instance is known (design guide rule 1). If the user selects
(b), the prototype goes on a proto branch first.

## Code map

| File | Change | Rule |
| --- | --- | --- |
| `ap/RestrictedInitialPolicy.kt` | `pjApplies`, `project`, `emitAdmissions`, `emitBase`; DROPPED `ea1`, `aboveImage`; `canStoreInitial.fits` | L1, L2 |
| `store/DemandStore.kt` | `lookupPrefixes` (2 sites); `initials(..., links)` | L3, L4 |
| `store/DemandResultCoverage.kt` | `InitialLinkSink`; `InitialEmissionResults(links)`, `InitialDemandResults(links)` | L4 |
| `store/FrozenDemandTrie.kt` | one comment | L1 |
| `engine/RestrictedInitialEmission.kt` | `emitRestrictedInitials(..., links)` | L4 |
| `engine/RunMethodCallServices.kt` | `PjLinkKey`, `pjLinks`, `C2Links`, `enterCallees`, `applyProjected`, `projectedParts`, `applyTarget`/`bindTarget`, `applyRecord`, `applyParts(role)`, `savedCoverSet`, `freeze`, `nz1Key` | L4-L7 |
| `engine/SubscriptionManager.kt` | `applyMatch` | L5 |
| `engine/ProtocolContracts.kt` | `SummaryApplier.applyProjected` (default: nothing) | L5 |
| `engine/BlockRunState.kt`, `engine/RunMethodAnalyzer.kt` | `applyProjected` routing | L5 |
| `ap/ApOps.kt`, `ap/Summary.kt` | the `role` parameter into `KindRule.Row` | L7 |
| `engine/PersistedSummaryReplay.kt` | `recordRole`; `SAME_DIRECTION_RECORD_ROLE` | L7 |
| `engine/LocalRelationApplication.kt` | `applyRecord`, `matchRecord(role)`, `applyMatchedRecord(role)` | L7 |
| `engine/MethodBlockRuntime.kt` | `replaySaved` roles | L7 |
| `spec/lean/ApSpec/SappImpl.lean` (NEW), `spec/lean/ApSpec.lean` | IP1-IP5 | proofs |
