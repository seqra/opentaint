# Implementation proposal: PJ, PR and K8 (start emission and summary application at a call)

Status: **PROPOSAL, rev 3, 17 Dec 2026.** Not landed. The engine work starts on the user's go. Rev 3 (user, 17 Dec:
"include this refactoring", "check our implementation for the code which is never used and plan the removal") adds
two parts: RR1, one form of the read from above without read roles (L7 in the MAY form, NEW L8; Part IV, IP6), and
Part V, the code that the analysis never runs and its removal plan (R1-R7, a separate commit series after the
landing). No item is open: the user decided D-4, D-5 and D-6 (Part V) as recommended, 17 Dec. Earlier: the user decided D-1 (keep the code of the arm), D-2
and D-3 (rename the tests) on 17 Dec. Rev 1: a review against the code found 3 defects (the default arguments of
`replayPersistedSummaries`, the D-1 example, the test order) and 6 nits; rev 1 fixed them.

| Item | Value |
| --- | --- |
| Spec | [summary-application.md](summary-application.md) rev 3 (RR1). This proposal uses its notation (§1.1) and its labels (§1.2) |
| Code base | `saloed/bidirectional`; the engine code is the head `74d6b63a0` (no engine change after it) |
| Source of the code | L1-L6: the landing arm `proto/pj-y1r-20261210` (`b9b525623`) without D1-D8 (§Code, C9). Every measurement of spec §7 ran this arm. L7, L8: the K8 and the view reads of the arm, written in the RR1 form (C7) |
| Formal model | `lean/ApSpec/PjPr.lean`, `PjPrOps.lean`, `SappExamples.lean` (spec §10), and NEW `lean/ApSpec/SappImpl.lean` (IP1-IP6, §Proofs) |
| Dead-code audit | Part V: six package audits of 17 Dec on the head `777ac68b7` (engine code of `74d6b63a0`); raw tables in `sapp-20261208/dead-code-20261217/` |
| Guides | [impl-proposal-guide.md](impl-proposal-guide.md), [proof-guide.md](proof-guide.md) |
| Paths | below `core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/` unless stated |

## Overview

> The landing commit is the head plus L1-L8, the tests of spec §9.3, and no diagnostic code. Each rule is plain
> semantics: no switch, no counter, no census. The code of L1-L6 is the code of the landing arm. L7 (K8) and L8 (RR1)
> write the arm's K8 and the head's view reads in one form: the read of the MAY form of the leaf, without read roles
> (IP1 and IP6 prove that this form is the rule of spec §3.1). Part V plans the removal of the code that the analysis
> never runs, as a separate commit series after the landing.

| # | Rule | Where | What changes | Part |
| --- | --- | --- | --- | --- |
| L1 | PJ in C2 | `ap/RestrictedInitialPolicy.kt` | the EA1 case becomes PJ: a STAR added fact strictly above an entry gets the at-entry start of its projection | I |
| L2 | C5 image | `ap/RestrictedInitialPolicy.kt` | the above image (IA1) goes | I |
| L3 | pair lookup | `store/DemandStore.kt` | `byEntry.around` becomes `byEntry.lookupPrefixes` (2 sites) | I |
| L4 | PJ links | `store/DemandResultCoverage.kt`, `store/DemandStore.kt`, `engine/RestrictedInitialEmission.kt`, `engine/RunMethodCallServices.kt` | C2 at a call tells a link sink each start and the flag `pj`; the call fills a per-run link map before `subscribe` | II |
| L5 | PR on rows | `engine/SubscriptionManager.kt`, `engine/ProtocolContracts.kt`, `engine/BlockRunState.kt`, `engine/RunMethodAnalyzer.kt`, `engine/RunMethodCallServices.kt` | after the CURRENT read (also when it selects nothing) the linked STAR leaves read the row in MAY form, D | III |
| L6 | PR on target rows | `engine/RunMethodCallServices.kt` | a target row of this run also binds the MAY form of each linked leaf (D, or no binding) | III |
| L7 | K8 | `ap/ApOps.kt`, `engine/PersistedSummaryReplay.kt`, `engine/LocalRelationApplication.kt`, `engine/MethodBlockRuntime.kt` | the three same-direction record read sites also read the MAY inputs of the offer (`mayInputs`); the SA3 and SA4 cover replays do not | IV |
| L8 | RR1 | `ap/Summary.kt`, `ap/EdgeApplication.kt`, `ap/ApOps.kt`, `ap/Reference.kt`, `engine/PersistedSummaryReplay.kt`, `engine/LocalRelationApplication.kt`, `engine/RunMethodCallServices.kt` | `SummaryReadRole` goes: no role parameter, no `allowStarInside`, no ABOVE clause for a STAR leaf; the view reads read the MAY inputs; `projectedParts` (L5, L6) uses `mayInputs` | IV |
| R1-R7 | dead code (not part of the landing) | Part V | remove the code that the analysis never runs; diagnostics and switch-only modes on the user's decision | V |

**Parts.** Notation · Part I C2 (L1-L3) · Part II links (L4) · Part III PR (L5, L6) · Part IV K8 and RR1 (L7, L8) ·
Part V dead code (R1-R7) · Inventory · Semantic scope · Code · Proofs · Tests · Steps · Gate · Blind spots ·
Decisions · Code map.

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
MAY input (NEW)        ApOps.mayInputs(offer, j): (leaf, mayForm(leaf) with the protection of the offer) for each STAR
                       leaf of the offer strictly above j whose exclusion admits the first field below it
PR input (NEW)         Subscription(callee, ref, DEMAND, MAY input) on a PJ link: transient
```

### N.4 Read roles (head) and the read from above (RR1)

```text
head:  SummaryReadRole { CURRENT, SAVED_DIRECT, SAVED_OPPOSITE }        ap/Summary.kt:5
       (a) the selection: satisfying(a, j, mode, record, role) -> insidePart(allowStarInside = role == SAVED_OPPOSITE)
       (b) the kind:      KindRule.Row(rowKind, start, role) -> the ABOVE clauses of callKind / moveKind
       the record flag `record` (applicable part for a concrete mark) is a separate parameter
RR1:   no role. satisfying(a, j, mode, record) selects no STAR leaf strictly above j (allowStarInside = false).
       A site that reads from above reads the offer and then each MAY input of mayInputs(offer, j).
```

At the head, `CURRENT` and `SAVED_DIRECT` give the same selection and kind: the code tests only
`role == SAVED_OPPOSITE` (VERIFIED `ap/Summary.kt:56, 58`, `ap/EdgeApplication.kt:323, 360`, `ap/Reference.kt:196`).
`SAVED_OPPOSITE` differs from them only for a STAR leaf strictly above the premise; there it gives the MAY-form
result (PROVED IP1, IP6).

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
  if pjLinks = ∅ ∨ part.zeroOnly ∨ ¬restricted: []
  [ Subscription(callee, ref, D, may) | (leaf, may) ∈ mayInputs(part.added, j), j ∈ pjLinks[(callee, ref, leaf)] ]
mayInputs(a, j):                                                 -- L8 (RR1), shared with K8 and the views
  [] if a is Reach or a.base ≠ j.base
  [ (leaf, mayForm(leaf) with the protection of a) | leaf ∈ leavesNear(a, j.path), leaf.tail = STAR,
                       leaf.path strictly above j.path, leaf.tailAdmits(j.path − leaf.path) ]
applyTarget(part, row, member, saved):                           -- every target row
  bindTarget(part, row, member, saved)                                                           -- CURRENT
  if ¬saved ∧ premise(row): for may in projectedParts(part, j): bindTarget(may, row, member, false)   -- NEW
```

The arm's `projectedParts` does not test the exclusion; `mayInputs` does. On a PJ link the test holds: a link needs
`pjApplies(entry, leaf)`, which tests `leaf.tailAdmits(path(entry) − path(leaf))`, and every PJ start lies at the
entry path (the projection is at the entry path, so `emitBase` makes no companion and no start below). So the PR
selection does not change (VERIFIED at `b9b525623`: `RestrictedInitialPolicy.pjApplies` tests
`actual.tailAdmits(p.drop(q.size))`; `project` puts the start at the entry path `p`; `emitBase` of an at-entry
projection makes no start below `p`; C1).

The result of a PR read is D: the PR input is D (`pr_eq_may_form`, `target_pr_demand_only`). A sink does not bind a D
input; a `DemandTarget` binds D. In B no `NormalTarget` binds (CURRENT). The CURRENT read of a STAR leaf never selects
a row whose premise is strictly below the leaf (`pr_current_none`), so PR is the only read of such a row.

## Part IV. K8 and the read from above (L7, L8)

> RR1: a STAR leaf never selects a premise strictly below it. Where the leaf may read such a premise, its MAY form
> (`mayInputs`) is a second input of the same read: at the views (every site, as at the head), at the same-direction
> records (K8, three sites, NEW), and at the rows and target rows on PJ links (PR, L5, L6). The read roles go.

### IV.1 The sites

| Site | Code (RR1) | The offer | MAY inputs | Head |
| --- | --- | --- | --- | --- |
| A1 call replay, records | `replayPersistedSummaries` (by entry) → `RunMethodCallServices.applyRecord` | yes | **yes (K8, NEW)** | `SAVED_DIRECT`: no read from above |
| A2 call replay, views | `replayPersistedSummaries` (by exit) → `applyRecordView` | yes | yes | `SAVED_OPPOSITE` (CURRENT, RR1 form) |
| SA3 cover, records | `savedCoverSet` → `replayPersistedSummaries(recordsFromAbove = false)` | yes | no | `SAVED_DIRECT` (CURRENT) |
| SA3 cover, views | the same replay, by exit | yes | yes | `SAVED_OPPOSITE` (CURRENT, RR1 form) |
| loop replay, records | `MethodBlockRuntime.replaySaved` → `LocalRelationApplication.matchRecordFromAbove` | yes | **yes (K8, NEW)** | `SAVED_DIRECT` |
| loop replay, views | `MethodBlockRuntime.applySavedView` → `LocalRelationApplication.applyRecordView` | yes | yes | `SAVED_OPPOSITE` (CURRENT, RR1 form) |
| loop observation, records | `LoopConsumerObservation` → `LocalRelationApplication.applyRecord` | yes | **yes (K8, NEW)** | `SAVED_DIRECT` |
| loop observation, views | `LoopConsumerObservation` → `applyRecordView` | yes | yes | `SAVED_OPPOSITE` (CURRENT, RR1 form) |
| SA4 cover, records | the cover collector of `MethodBlockRuntime` → `matchRecord` | yes | no | `SAVED_DIRECT` (CURRENT) |
| SA4 cover, views | the same collector → `applyRecordView` | yes | yes | `SAVED_OPPOSITE` (CURRENT, RR1 form) |
| A5 rows and target rows of this run | `SubscriptionManager.applyMatch`, `applyTarget` | yes | only on PJ links (PR, L5, L6) | `CURRENT` |
| A3 saved targets; loop saved targets | `applyTarget(saved = true)`; `replaySavedTarget` | yes | no | `SAVED_DIRECT` (record flag) |

The landing arm read K8 with the role `SAVED_OPPOSITE` at the three record sites (the definite lane) and `CURRENT`
in the pending lane. IP1 proves that this role form is the spec rule `readRecordR`; IP6 proves that the RR1 form
(the offer, then its MAY inputs, no role) is the same rule, per leaf and row. The order of the reads changes: the
role form read the STAR leaf and the other leaves in one tree read; RR1 reads the MAY inputs after the offer, in
separate reads (spec §1.3, hidden-change check).

### IV.2 The must-premise lanes

`nativeRecordLanes` splits a matched input of a must-premise record into the part that the CURRENT read selects (the
definite lane) and the rest (the pending lane: its results resume with a demotion to D at the call exit). In the role
form, a STAR leaf strictly above a must premise is in the pending lane (the CURRENT read does not select it). In RR1
its MAY form is in the definite lane (the CURRENT read selects an `[any]` leaf strictly above). The results are equal:

* the kind: a must premise gives `rw` in every role (`callKind_must`; the Kotlin `callKind` returns `RW` when
  `ce.fromTail != STAR`);
* the layer: the result of a leaf strictly above the premise is D (`concatProd_above_demand`), so the demotion
  changes nothing;
* the resume: `toDemand` keeps a D fact; `Guard.MemoryEffect.admits` admits every D fact; the identity cover reads
  only N facts (`identityNormal`, `RunMethodCallServices.kt:31`). The pending lane sets the identity flag to false
  (`planFact(..., false)`, :595); the definite lane takes it from `summaryParts`. This has no effect: the result is
  D, and the identity cover needs N. VERIFIED (`RunMethodCallServices.flow`, `interp/CallPlan.kt:37`).

### IV.3 What goes (L8)

| Code (head; "arm": only in the landing arm) | RR1 |
| --- | --- |
| `enum class SummaryReadRole` (`ap/Summary.kt:5`) | removed |
| `satisfyingPart(..., role)`, `summaryPart(..., allowStarInside)`, `insidePart(..., allowStarInside)` | no role; the spine of `insidePart` never selects a STAR leaf |
| `ApOps.satisfying(..., role)` (2 overloads); arm: `ApOps.applySummary(..., role)`, `applySummaryPart(..., role)` (the head builds `KindRule.Row(g.rowKind(), start)`, `Summary.kt:149`) | no role |
| `KindRule.Row(rowKind, start, role)`; `callKind` ABOVE: `starId && role == SAVED_OPPOSITE && exclusion.admits(...)`; `moveKind` ABOVE: the same clause | `KindRule.Row(rowKind, start)`; both clauses go (no input reaches them: spec §1.3) |
| `applyRecordLeafPart`: `KindRule.Row(view.result.kind, start, SAVED_OPPOSITE)` | `KindRule.Row(view.result.kind, start)` |
| the arm: `recordReadRole()`, `PJ_Y1R`, `replayPersistedSummaries(recordRole)`, `applyParts(role)`, `matchRecord(role)`, `applyMatchedRecord(role)`, the role of the views in `LocalRelationApplication.applyRecordView` and `replayPersistedSummaries` | `mayInputs` at the sites of IV.1; `replayPersistedSummaries(recordsFromAbove)` for SA3 |
| `Reference.satisfies(j, a, restricted, role)` (the test oracle; Part V R5) | no role: a STAR leaf strictly above `j` is never selected; the tests add the MAY-form oracle (T16) |

## Part V. Code that the analysis never runs (R1-R7)

> The user asked (17 Dec) for a check of the implementation for code that is never used, and for a removal plan. Six
> audits (ap, store, engine in two parts, driver with interp and jvm, diagnostics) found about 5,000 main lines of
> about 29,600 in the bidi packages that no production analysis runs. The removal is a separate commit series after
> the landing (§V.10). R1-R5 change no result. The user decided (17 Dec) D-4 (a): R6 removes the diagnostics except
> three log lines; D-5 (a): R7 removes the three switch-only modes; D-6 (a): R5 moves the test oracles and fixtures to
> a shared test source set.

### V.1 Method and categories

Evidence: `git grep -n -w <symbol>` over `':(glob)core/**/src/main/**/*.kt'` and `':(glob)core/**/src/test/**'` (all
modules, `spec/` excluded), with a check of overrides, `by` delegation and reflection (the one reflection site,
`J03ObservedDriverBridge.kt:321`, reads none of these symbols). The line numbers are of the head `777ac68b7`. After the
landing the removal finds each item by its symbol, not by its line. Samples checked again on 17 Dec: 10 UNUSED items
have 1 main hit (the declaration) and 0 test hits; 10 TEST-ONLY items have 1 main hit; the stubs read as the table
says (`certifiedFirstBudget` = `null`, `hasPending` = `false`, `unchangedStaticInitial` = `null`,
`JIRRuleForms.endFacts` builds no edge, every main `RunSummaryStore` and `SummaryStorage` passes `flowBacked = true`,
`readRun1MarkMode` maps an unset property to `FULL`).

| Category | The code | Removal |
| --- | --- | --- |
| UNUSED | no reference in main or test | delete |
| TRANSITIVE | only other removed code uses it | delete with that code |
| CONST | production gives one value: a stub, a default that no main caller changes, a branch that no production object reaches | keep the production value, delete the other branch. A test that uses the other value changes to the production value (§V.10, check) |
| UNUSED-PARAM | the body does not read the parameter | delete the parameter and its arguments |
| WRITE-ONLY | main writes the value, main does not read it | delete |
| TEST-ONLY | only tests call it: wrappers, convenience overloads, oracles, fixtures, test observables | wrappers: tests call the live function. Oracles and fixtures: move to the test sources (D-6) |
| DIAG | statistics, census, traces, counters that only logs read | D-4 |
| SWITCH | code that only a non-default system property reaches | D-5 |

| Part | Content | Main lines (estimate) | Decision |
| --- | --- | --- | --- |
| R1 | UNUSED and WRITE-ONLY without test users | ~110 | none |
| R2 | FT1: the `[any]` witnesses of `FrozenDemandTrie` and the loop certificate | ~105 | none |
| R3 | CONST code paths | ~400 | none |
| R4 | unused parameters | ~25 | none |
| R5 | test-only code in the main sources | ~1,100 leave main (~780 move, the rest go) | D-6 |
| R6 | diagnostics | ~3,000 | D-4 |
| R7 | switch-only modes | ~370 | D-5 |

Not in Part V: the read roles (L8 removes them), the diagnostics of the landing arm (D1-D8 are not landed), and the
interface members that a production class overrides (an interface contract is not dead code).

### V.2 R1. Unused code (delete; no test changes)

| Id | Code (head) | Evidence |
| --- | --- | --- |
| R1.1 | `ap/Reference.kt`: `flowForm` (162-166), `commonPart` (168-191) with its only callee `meet` (140-151), `recordDemand` (208-209) | 1 main hit each (the declaration), 0 test hits; `meet` is called only in `commonPart` |
| R1.2 | `ap/RuleMarkCatalog.kt`: `RunMarkView` (148-151) | 0 references |
| R1.3 | `engine/Run1StaticService.kt`: `data class StaticRegion` (9-13) | 0 references |
| R1.4 | `engine/JoinedLocalInputs.kt`: `groups` (83) | 0 references (the test hits `.groups` are other types) |
| R1.5 | `engine/Run1Requests.kt`: `RequestMarkSelection.toRequestMarkSet` (71-78), `unionRequestMarks` (80-92) | 0 main hits; the test hits bind to the copies in the test package `historical` |
| R1.6 | `MethodServices.flushRequests` (default, `MethodServices.kt:40`), its override (`RunMethodLocalServices.kt:101-105`), `Run1Abstraction.flush` (63) | no caller in main or test; `flush` returns `true`. `MethodAnalysisFixtures.flushRequests` is another function |
| R1.7 | `store/StaticGuidance.kt`: private `BoundaryDirectory.around` (313) | no call; the `.around` hits are on `PathTrie` |
| R1.8 | `store/MethodEdges.kt`: `ScalarPremiseRows.isProtected`, `setProtected` (58, 60) | private class, no call |
| R1.9 | `store/RequestMarkSet.kt`: `markAt` (25), `IdSet.capacity` (81), the builder members `primitiveCapacity`, `contains`, `remove`, `addAll` (88-93) | no main or test reference. Not in R1: `forEachId` (38; tests call it) and `idAt` (24; `UnionRequestMarks` and tests use it) go in R5 |
| R1.10 | `store/AddedFacts.kt`: `AddedFactAccumulator.handleOf` (65) | 0 references |
| R1.11 | `driver/HandoffServiceKeys.kt`: `order(row: PairedDemand)` (83-92) | every `keys.order` call passes a `Pattern` |
| R1.12 | `interp/RuleIdentity.kt`: `ActionRole.END_FACT` (26) | 0 references |
| R1.13 | `interp/OwnedCollections.kt`: the local `val mask` in `keyLookup` (136) | not read |
| R1.14 | `jvm/bidi/JIRBidiAnalysis.kt`: `PrescanResult.ruleIds` (77, set at 106) | WRITE-ONLY: `prepareRun` reads the other fields only |
| R1.15 | `engine/RequestBatchStatistics.kt`: `ifEnabled()` (115-118); `store/N1Statistics.kt`: `ifEnabled()`, `PROPERTY` (160-163) | 0 references (`SharedObjects` reads the property itself) |

### V.3 R2. FT1: the `[any]` witnesses and the loop certificate

`LoopRestrictionSession.certifiedFirstBudget` always returns `null` ("Keep the complete observer until a whole-family
certificate is proved"). So `restrictWithCertificate` always starts at budget 1, and the `precision` cursors that
were the input of the certificate are never read. The chain:

| Id | Code (head) | Category |
| --- | --- | --- |
| T1 | `engine/LoopRestrictionSession.kt:38-41` `certifiedFirstBudget` (`= null`) | CONST |
| T2 | `engine/LoopOutputRestriction.kt:129-175`: the parameter `firstBudget`, the value `certified` and its branch; the fields `certificates`, `budgetsSkipped`, `certificateFallbacks` (99-101) and their text in `MethodBlockRuntime.diagnosticStatistics()` | CONST |
| T3, T4 | `LoopRestrictionSession`: the parameters `precision`, `ops`, `policy` (12-17); then the class `LoopPrecisionCursor` (7-8; its users are T5, T6 and `LoopRestrictionSessionTest:38, 76, 106`) and the import of `AnyDemandCursor` | UNUSED-PARAM, TRANSITIVE |
| T5 | `engine/MethodBlockRuntime.kt:581` the argument `precision = {...}`; 889-901 the lambda `precisionCursors` | TRANSITIVE |
| T6 | `engine/LoopConsumerObservation.kt:47, 59` `precisionCursors` | TRANSITIVE |
| T7 | `engine/BlockBoundaryDemandView.kt:28, 51-52` the supertype `EntryPrecisionView` and its override | TRANSITIVE |
| T8 | `store/DemandStore.kt:35, 41-42` the same in the scope view | TRANSITIVE |
| T9 | `store/FrozenDemandTrie.kt:146-161` `precisionCursors` and the inner class `Cursor` | TRANSITIVE |
| T10 | `store/FrozenDemandTrie.kt:35, 69-81` `Node.witnesses` and the witness build at freeze (line 82 `node.values = null` stays) | TRANSITIVE |
| T11 | `store/FrozenDemandTrie.kt:13-21` `AnyDemandCursor`, `EntryPrecisionView` | TRANSITIVE |
| T12 | `LoopOutputRestriction.kt:114-127` the two `restrict` overloads with an `observe` lambda | TEST-ONLY (main calls only the session overload, `MethodBlockRuntime.kt:573`) |

```kotlin
// engine/LoopRestrictionSession.kt after R2
internal class LoopRestrictionSession<R>(
    val observe: (Facts) -> LoopObservation<R>,
    private val probe: ((Facts, Set<LoopAdmissionDescriptor>) -> LoopAdmissionProbe)? = null,
    private val observeCompleted: ((Facts, LoopAdmissionBundle) -> LoopObservation<R>)? = null,
) {
    fun trial(candidate: Facts, baseline: LoopObservation<R>): LoopObservation<R>? { /* head body */ }
}

// engine/LoopOutputRestriction.kt after R2
fun <R> restrict(run1: Boolean, grows: Boolean, appliedValue: Facts, session: LoopRestrictionSession<R>): List<Facts> {
    ...                                                  // the head body of restrictWithCertificate
    for (scalar in annotatedLoopScalars(ops, appliedValue)) restrictScalar(scalar, session)?.let(result::add)
    return result.all()
}
private fun <R> restrictScalar(raw: Facts, session: LoopRestrictionSession<R>): Facts? {
    ...                                                  // baseline, depth: the head body
    for (budget in 1 until depth) { ... }                // was: (certified ?: 1) until depth
}

// store/FrozenDemandTrie.kt after R2: Node has no `witnesses`; the freeze keeps `profiles` and `values = null`
node.nativeChildren = node.children?.values?.toList().orEmpty()
node.profiles = checkNotNull(node.values).values.groupBy { it.pattern.fact.mark }
node.values = null
```

Tests: `LoopRestrictionSessionTest` (the constructor at 36, 75, 105; the certificate asserts at 44-48, 78, 85, 108
go), `LoopAdmissionProbeTest` (the constructor at 92, 106, 110, 120), `FrozenDemandTrieTest` (34-48, 81-101 go),
`LoopOutputRestrictionTest` and `LocalRelationApplicationTest:249` (T12: they build a session). The landing changes
`LoopConsumerObservation` (L7): R2 comes after it.

### V.4 R3. Production-constant code

| Id | Code (head) | Production value | Removal | Tests |
| --- | --- | --- | --- | --- |
| R3.1 | the unchanged static initial: `BlockRunState.unchangedStaticInitial` (114, `= null`), its 5 calls in `RunMethodLocalServices` (121, 185, 205, 317, 344); the parameter `unchangedStaticInitial` of `ApOps.applyEdge`, `applyCompiledEdge`, `applyCompiledEdgeRaw`, `EdgeApplication`, `ApOps.checkMark`, `markCheckFacts`; `unchangedStaticFlowPath`, `sameFlowLeaf`, `changedFlowSubtree`; `MethodExitMetadata:17` | `null` | with `null`: `!sameFlowLeaf(...)` is `true`; `changedFlowSubtree(m, root, prefix, null)` is `!root.isEmpty`. Write these values in `EdgeApplication` (104, 119, 126, 147-148) and `flowRequests`; delete the helpers, the parameters and the `check` at `ApOps.kt:19-22`, `MarkCheck.kt:13` | `OrdinaryStaticRequestGateTest` (2 cases pass a non-null initial: delete them) |
| R3.2 | end facts: `JIRRuleForms.endFacts` (549-551, no edge: "The new core does not execute end-fact actions in any run"); `StageKind.END_FACTS`, `Guard.SinkTriggered`, `CallStage.Edges.trigger`, `SinkRule.endFacts`, `RuleStatement.endFacts`, `genSummary` (interp `CallPlan.kt`, `RuleStatement.kt`, jvm `JIRCallPlanBuilder.kt:121-124`, `JIRBoundaryForms.kt:72, 106, 115-117`); engine: `RunMethodCallServices.kt:131-145, 159-164`, `fireTriggerSeeds` (`MethodServices:60`, `RunMethodLocalServices:457`), the counter `triggerSeeds` | no end-fact edge, so no `END_FACTS` stage, no trigger | delete the chain | about 20 files build `END_FACTS` or `SinkTriggered` or read trigger seeds (`CallPlanTest`, `CallPlanReversalTest`, `FormsSinkTriggerTest`, `EndFactTriggerTest`, `CallSourceHitTest`, `JIRCallPlanTest`, fixtures `FiniteProgramFixtures`, `NaiveClosure`, ...): delete the end-fact cases, keep the other asserts |
| R3.3 | conjunctive edges: `ConjunctiveEdge` (`ap/Primitives.kt:87`) is never built in main; `MicroEdgeBuilder.conjunction()`, `StatementSummary.conjunctions`, `Place.completedConjunction`, `FormApplier` 56, 76, 86-94; the `ConjunctiveEdge` path of `EngineAlgebra.conjunction`/`conjunctionAt`, `RunMethodLocalServices.conjunction`/`conjunctionAt`, `NormalRuleContributorStore.legacyConjunction`, `NeutralRelationBatch:242` | `conjunctions` is empty | delete the `ConjunctiveEdge` path. The rule-predicate conjunction store stays: it is live (`RunMethodCallServices:771`). The removal commit reads each engine branch again, because the audit did not trace the engine end of this chain | 24 test files build `ConjunctiveEdge`, 7 call the builder: delete those cases |
| R3.4 | run-1 request queue stubs: `Run1Abstraction.hasPending` (`= false`), `pendingAnswerShapeCount`, `pendingAnswerMarkCount` (`= 0`); `MethodServices.kt:38`; `RunMethodLocalServices.hasPendingRequests` (32) and `if (hasPendingRequests) core.requestWork()` (91, 98) | `false`, `0` | delete | `MethodLocalServicesTest:90, 173, 310`, `Run1AbstractionTest:114-116`, `RequestJoinTest:43, 348`, `MethodAnalysisFixtures:450` assert `false`: delete the asserts |
| R3.5 | `BlockRunState.initialize()` and `initialized` (184-191; calls 203, 230, 259) | sets only its own flag | delete | none |
| R3.6 | fake actors in `RunManager`: `realMethods` (196) is `true` (`RunMethodHandlers` makes only `RunMethodAnalyzer`); the `else` branch (245) → the first `completeJoinedStaticGuidance` overload (`JoinedStaticGuidance.kt:26-44`) → `SummaryStorage.visitJoinedInputs` (118-125), `SubscriptionManager.visitJoinedInputs`, `RunMethodAnalyzer.forEachJoinedLocalInput` (71-73) | `true` | delete the `false` branch and its chain | the engine-shell tests with fake actors (`RunShellTest`, `RunCleanupTest`, `RunSchedulingTest`, `EventQueueTest`, the start-audit fixtures) need a stub that skips the joined preparation; `JoinedStaticWriterBindingTest:42`, `JoinedInputDetachmentTest:52`, `LoopBlockStaticReplyWorkTest:57` call the chain: move them to the live overload |
| R3.7 | non-flow-backed summaries: `RunSummaryStore(flowBacked = false)` (`RunSummaries.kt:14-15, 28, 31, 54-60, 67, 78-87`); the summary branches of `PublicationIndex` for `flowBacked = false` (13, 14, 36, 45, 164); the defaults `flowBacked = false` of `RunSummaryStore`, `PortSummaryStores` (`RunSummaries.kt:92`) and `SummaryStorage` (`SummaryStorage.kt:16`) | every main summary store is flow-backed: `RunSummaryStore` at `BlockRunState:55` and through `PortSummaryStores` (`BlockRunState:60`, `RunSummaries.kt:98`); `SummaryStorage` at `RunManager:76-77`, which passes it to its `PublicationIndex`; `BlockSummaryLinks:125`. The other `PublicationIndex` objects (`BlockSummaryLinks:66, 310`, `NormalTargetStore:43-44`) use only the target part | flow-backed only; the target part stays | 45 test constructions of `RunSummaryStore` and the tests that build `SummaryStorage` or `PortSummaryStores` with the default: change them to the production value |
| R3.8 | non-C5 static demand views: the `else` branches and the defaults of `StaticDemandView.selected*`, the `filtered*` extensions (`C5StaticDemandView.kt:16-65`); `c5Targets`, `c5Incoming`, `c5HasComposedEndpoints` (`C5StaticDemandView.kt:13-15`, `StaticGuidance.kt:526-527, 582-583, 623-625`, `UnionStaticDemandView.kt:26-31`) | every production view is C5 (`FrozenStaticCompletion.View`, `UnionStaticDemandView`) | delete | `BidirectionalEntryLookupTest:31-36, 52-58` (non-C5 fakes), `StaticOwnerEligibilityTest`, `C5StaticPruningTest`, `ReferenceFrozenStaticCompletion`, `PackedStaticGuidanceTest`, `StaticSelectorIndexTest` |
| R3.9 | the saved-record fallback: the defaults of `RecordStore` (scoped `byEntry`/`byExit`, `byExitPositions = null`, `persistScoped` throws; `RecordStore.kt:107-114`); `SavedRecordSelection` (57-70, 80, `fallbackQueries`); `PersistentRecordStore.byExit(method, scope, fact)` (206-210) | `PersistentRecordStore` (the only main store) overrides all; `byExitPositions` is never `null` | remove the scoped `byExit(method, scope, fact)` from the interface and from `PersistentRecordStore` (its only caller is the fallback); make the scoped `byEntry`, `byExitPositions` (non-null) and `persistScoped` abstract; delete the fallback | `SavedRecordSelectionTest` (the unknown-capability test), `RecordOutputPositionTest:37-58`, `ScopedBlockStorageTest:124-125` |
| R3.10 | the loop observation without an admission bundle: `LoopConsumerObservation.kt:68-69, 120-121`, `LoopObservedRecord.selection` `null` (11, 13); `MethodBlockRuntime.kt:850-855` `labelled()`, lambdas 865-866 | the only main `LoopConsumerViews` (`MethodBlockRuntime.kt:864-901`) sets `admissionBundle` | make `admissionBundle` required | `LoopConsumerObservationTest` (views without a bundle) |
| R3.11 | `BlockRuntimeBinding.prepareExit` default `null` (39), `keepLocalConclusion` (36); `BlockRunState.kt:919-921` | the only main binding returns a non-null `PreparedExit` | abstract and non-null; delete the branch | `PreparedSummaryFallbackTest` (2 "unknown prepared adapter" tests) |
| R3.12 | the result of `SubscriptionManager.notifyRequests`, `notifyTargets` (210-216, 255-260) and the checks of the callers (`SummaryStorage.kt:52-55, 79`) | `true` (`check(accepted)` comes first) | `Unit` result; delete the re-checks | none |
| R3.13 | `Frontier.demandByCause` and `enum DemandCause` (`Frontier.kt:12, 26, 31-33, 77`); `EndReason.STOP_RULE` (`Report.kt:8`) | `null`; never produced | delete | `FrontierPropertyTest:66, 97, 176`, `AnyTaintIterationTest:221` (`assertNull`), `HardRunLimitPolicyTest:55` |
| R3.14 | defaults that no main caller changes: `BlockCfgDeliveryCache(boundaryTarget = { false })` (34, 52); `ConjunctionStore`/`RulePredicateStore(premises = ExactPremises(..))` (the only `PremiseCombination`); `ImmutableRequestMarks.forEachMark(checkpoint)` (51); `AddedFacts.add(beforeChange)` (36, 54); `FactAlgebra.filtered` (no override; `FormApplier.kt:26, 108`); `JIRCallPlanBuilder(potentialUnknownAliases)` (92, 107) | the default | delete the parameter or hook | `BlockCfgDeliveryCacheTest:118`; the test copies `historical/SubscriptionManager:127`, `HistoricalAddedFactStore:44` |
| R3.15 | equality-only fields: `SinkRule.alternative` (`RuleStatement.kt:15`, always 0), `ActionId.generatedStep`, `TemporaryKey.substep` (`RuleIdentity.kt:33, 39`) | one value | delete | `RuleIdentityTest:29, 31` |
| R3.16 | `DeltaWorklist`: the `MarkedBatch` arm of `removeNext` (34-39) and `if (admission == null) other += MarkedBatch(...)` (61) | marked batches exist only in run-1 FULL, which drains with `removeNextBatch`; there `retain` gives an admission | delete | `NeutralBatchWorklistTest:104, 121, 150` |
| R3.17 | `jvm/bidi/JIRBidiAnalysis.kt`: `RootStart.Predefined` (72, 97, 132-137) | every predefined root maps to `null`; `root.model.zeroCanReturn` is a discarded expression | `gather` drops these roots | none |

### V.5 R4. Unused parameters

| Id | Parameter (head) | Callers to change |
| --- | --- | --- |
| R4.1 | `cleanFacts(premise)` (`ap/Clean.kt:63-64`, `@Suppress("UNUSED_PARAMETER")`) and `ApOps.clean(premise)` (130) | `RunMethodCallServices.kt:287, 309`, `ApOps.kt:137`, the tests that call `ops.clean` |
| R4.2 | `ApOps.cleanSelectedFullMask(premise)` (142) | `RunMethodCallServices.kt:251`; `FlowBackedProtectionTest:162`, `ReturnFullCleanupTest:108, 137, 150`, `SelectedStarCleanerRepairTest:94` |
| R4.3 | `applyCombinationPart(mode)` and the `InitialAp` half of each pair of `parts` (`ap/Summary.kt:246-247`) | `ApOps.kt:119` |
| R4.4 | `Run1Abstraction(policyStatistics, owner)` (14-15) | `BlockRunState.kt:101-102` |
| R4.5 | `RunMethodLocalServices.witness(proof)` (396) | 334 |
| R4.6 | `MethodBlockRuntime.keepLocalConclusion(block)` (779), `applySaved(child)` (457), `observe(link)` (830) | 243, 845, 860, 884 (895 goes in R2); 442; 574, 579 |
| R4.7 | `projectBlockHandOff(run1)` (`driver/BlockHandOff.kt:24`) | `HandOff.kt:196`; `BlockHandOffTest` (5), `CorrelatedFlowDemandHandOffTest:120` |
| R4.8 | `RulePredicate.Builder(catalog)` (`interp/RulePredicate.kt:97-98`, `@Suppress`) | `JIRRulePredicates.kt:18`, `GroupRuleConditions.kt:78`, `JIRRuleForms.kt:497`; about 21 test files |
| R4.9 | `JIRMethodEntry.exitNodes(key)` (80-81, `@Suppress`) | `JIRInterpreter.kt:58` |

### V.6 R5. Test-only code in the main sources (D-6)

Three groups. (a) Wrappers and convenience overloads: the tests call the live function, and the wrapper goes. (b)
Oracles and fixtures: they are test code; D-6 decides if they move to the test sources. (c) Test observables and
seams: a dead flag or a write-only counter goes; a seam that the engine-shell tests need stays.

(a) Wrappers and overloads (about 330 lines):

| Package | Items (head) |
| --- | --- |
| ap | `ApManager.flowAlg`; `ApOps.reverse` (tests call `revEdge`), `zero(layer)` (`Reach.of`), `restrictReference`, `demandPart` with `selectDemand` (tests call `selectedForHandoff`), `emit` with `emitInitials` (a test driver of the live policy: move to the fixtures); `flowCoversAny` with `eligibleAnyHeader`, `removeFlowCoveredAny`; `hasNoMemoryEffect` (its asserts test only its own truth table: delete them); `TaintAlgebra.belowIn` with `belowNormal`; `PremiseKey.nonZeroCount` (3 members); `MarkExclusions.of` (2); the `MarkSet` overloads `Results.flow`, `MarkGate.flowMarks`, `flowRequest`, `FlowTree(..)`, `GroupKey(..)`; the default `mode` of `MarkGate`; the overloads without cancellation of `TrieOps` (6) and `cleanSpine`; `MarkTable.owner` with `MarkKeyInterner.existingId` |
| store | `RunSummaryStore.addAdmitted`; `ScopedEdgeStore.add`; `DiagonalRelations.isEmpty`, `rowCount`, `markMembershipCount`, `census()`, `add`; `FlowBackedSummaries.add`; `NdSummaryJoin.memberCount`, `combinationCount`; `KilledStaticWriteStore.observedIds`, `lostIds`, `observedRows`, `candidateCount`; `Run1OriginConjunctionStore.addOrigins`; `ReadyCube.emitOrigins`, `emitLayeredOrigins`, `proof`, `layer`; `PreparedLocalDataPlan.rowChecks`, `outputProgramCount`; `RequestMarkSet.snapshotCursor` with `RequestMarkSnapshotCursor`, `IdSet.cells`, `hasZero`, `ownedSorted`, `primitiveCapacity`, `forEachId`; `ImmutableRequestMarks.distinctUnionView` with `UnionRequestMarks`, then `RequestMarkSet.idAt`; `StandingJoin` (the whole file, with `StandingJoinTest`); `AddedFactAccumulator.size`, `snapshot`, `clear`; `InitialFactStore.add(InitialAp)`; `SourceHitStore.entries`; `PathTrie.isEmpty`, `all()`; `FrozenOwnerVisibility.componentId`; `CallerInputValues.packedFamilyCount` |
| engine | `BlockRunState.addRootZero` (a seed helper: move to the fixtures); `LoopQueryScratch.retainedAdmissionCount`, `retainedPlanCount`; `JoinedStaticWriterBinding` (the old adapter; its nested `Statistics` moves with R6); `RequestRowView.countMarks`, the 2-argument `RequestMarkSelection.minus`, `Run1Slot.initial(ap)`; `NeutralRelationBatch.markCount`, `DeltaWorklist.size`; `LocalRelationApplication.applyCurrent`; `CalleeSubscriptions.add` (tests call `admit`) |
| driver, interp, jvm | `ReportBuilder.normalTargets`, `reportCount`; `SeedIndex.sinkMethods`; the 2-argument `BidiEntry.gather` (the hooks override the 3-argument form); `DirectedForms.startRules`, `endRules`, `statement`, `call`; the second `FormsCache` constructor, the 4-argument `withForm`, both `get`; the 3-argument `DirectedForms` constructor; `Interpreter.entryRules`, `exitRules`, `statementSummary`, `callPlan`; `RulePredicate.childCount`; `OwnedListBuilder`; the `null` paths of `JIRRuleForms` (`CleanerTemporary()` without a key, `pass(operation = null)`, `cleanSteps(id = null)`, `unconditional(actionId = null)`, `lowerCleaner(temporaryKey = null)`); `CallStage.Predefined.target`, `model`, `CompleteMethodSummary.exceptional`, `touched` (read only by the form statistics); the symbolic rewrite of `JIRRuleForms` (`rewriteSourceOrSink(potentialMarkLiteral)`, `rewriteStatic(symbolicResult)`, `visitPotentialMarkLiterals`) and `JIRBoundaryForms.entryRules`, `exitRules(aliasAnalysis, potentialUnknownAliases)`: only the historical metadata oracle uses them |

(b) Oracles and fixtures (about 780 lines):

| Code (head) | Users |
| --- | --- |
| `ap/Reference.kt`: `satisfies` with `applicable`, `inside`; `emit`; `startFact(Pattern)`, `limit(Conclusion, Int)`; `answer`, `policy(Pattern)`; `concat` with its private helpers, `EdgeOutcome`, `rootOrClass`, `compose`; `cleanRes` with `cleanResRaw`, `concPart`, `cleanPos`, `CleanOut`; `CheckResult`, `markCheck`, `conjDemand`; `subsumes`, `markSubsumes`; `r1Eligible`, `demandSelected`. The live part stays: `covers`, `markSub`, `overlap`, `tailAdmits`, `insideLoc`, `marksMeet`, `meetConclusion`, `restrict`, `normalize`, `wholeFlowClean`, `Pos`, `revEdge`, `summaryEdge`, `reverseRecordLeaf`, `recordLeafIdentity` | about 60 test files in 2 modules |
| `ap/ReferenceRequests.kt` (the whole file) | 7 test files |
| `interp/FormsReference.kt`, `interp/ReferenceSourcePredicates.kt` (whole files); `FormApplier.gen` and the hooks `FactAlgebra.applyEdge`, `conjunction`, `sourcePredicate`, `sourcePredicateAt` that only `gen` reaches; the overrides `EngineAlgebra.sourcePredicate`, `sourcePredicateAt` (73-79, never dispatched) | about 20 test files in 3 modules |
| `driver/IterationPolicy.kt`: `FixedLimits` | 58 test files in 4 modules |
| `store/DemandStore.explicitRows`; `store/MethodEdges.edgesAt` ("Test view"); `Record.reversedAt`, `Record.scopeIn`; `NeutralRelationBatch.apply` (the scalar reference) with `emitDecoded`, the public `decode()`; `RuleMarkCatalog.GroupSet` with `MarkTable.atomsFor` | the oracle and view tests |

The oracles in more than one module (`Reference`, `FormsReference`, `FixedLimits`) can move only to a shared test
source set. `opentaint-dataflow` has none; the `java-test-fixtures` plugin (used in `core/opentaint-ir`) adds one. This
is a build change. `edgesAt` reads private state: it can stay as an `internal` test accessor.

(c) Test observables and seams:

| Code (head) | Removal |
| --- | --- |
| `SharedObjects.diagnostics` (36): no main reader | delete (a dead flag; `RunConfigTest`, `BarrierFailureTest`, `EngineShellFixtures`) |
| `NormalRuleContributors.capturedRows`, `capturedUpdates`, `restoredRows`; `originMembershipVisits` (`Run1OriginConjunctionStore`, `Run1OriginPredicateStore`) | WRITE-ONLY in main: delete with the asserts |
| `RunResult.runIndex`, `direction`, `markMode`, `recordCrossings` | test observables: they stay (the driver tests read the run shape); `recordCrossings` goes with R6 |
| `RunManager.joinedPreparationObserver`, `terminalStatus`; the parameters `result` and `frontiers` of `IterationPolicy.continueAfter` and `IterationDriver.frontiers`; `IterationPolicy.timeout()`; `EndReason.POLICY`; the defaults of `MethodContextSource.blockLiveLocals`, `blockLayout`; the `Boolean` results of `LocalRelationApplication.applyMatched`, `applyRecord`, `applyMatchedRecord`, `applyRecordView` | seams of the engine-shell and driver tests: they stay |

### V.7 R6. Diagnostics (D-4)

The diagnostics are about 3,000 main lines in 23 units. The Go CLI passes `--verbosity=info`
(`cli/cmd/command_builder.go:21-26`), so the INFO logs run in every production analysis.

| Unit | Code (head) | Gate | Runs in production | Lines |
| --- | --- | --- | --- | --- |
| 1 | `Run1AbstractionStatistics` and its sites (incl. `RequestAdmissionCounts`, `RequestMatchCounts`, the `counts` parameters, `dynamicRows`, `dynamicMembers`; `intersection()` has no caller) | `optimizationStatistics` | no (null checks) | ~200 |
| 2 | `N1Statistics` | `optimizationStatistics` | no; main has no producer, so the log prints zeros | ~167 |
| 3 | `N2Statistics` and its sites (the `statistics` parameters of `PersistedSummaryReplay`, `RestrictedInitialEmission`, `ConjunctionStore`, `StaticSupplies`, `StaticBatch.committed()`) | `optimizationStatistics` (n2) | no | ~330 |
| 4 | `RequestBatchStatistics` (`pending()` has no caller) | `optimizationStatistics` | no | ~150 |
| 5 | `DemandQueryStatistics`, `PreparedPlanFallback`, `DemandScalarWork`, the query counts of `FrozenDemandTrie`, `DemandStore`, `StaticPairLookup`, `StaticEntryLookup` | `optimizationStatistics`, read per `DemandStore` | no (one property read per store) | ~250 |
| 6 | the static closure statistics strings (`StaticGuidance.statistics()`, `ownerStatistics`, `BuildStatistics`, `DemandStore.staticCompletionStatistics()`) | INFO | **yes**: built at each freeze and run | ~60 |
| 7 | `FormCacheStatistics`, `FormStorageStatistics` and the `storage()` walkers | `formStatistics` | no | ~315 |
| 8 | `LoopPipelineTrace` | `loopTraceMethod` + `loopTraceRun` | no (a lazy recorder, `finishRun` per run) | ~320 |
| 9 | `BodyWorkStatistics` | n2 | no | ~230 |
| 10 | scalar identity statistics (`ScalarCounters`, `ScalarIdentityStatistics`, `literalImageFallbackReason`) | n2 | nearly no (one walk per freeze) | ~130 |
| 11 | CFG delivery counters | log: n2 | **yes** (5 counters per lookup) | ~30 |
| 12 | loop-block diagnostics (`diagnosticStatistics`, `LoopQueryCounts`, `LoopRestrictionStatistics`, `LocalSummaryMatchStatistics`, the counters of `SavedRecordSelection`, `PreparedBlockExits`, `BlockLiveLocals`) | mixed | partly (~40 lines of counters) | ~170 |
| 13 | `RelationCensus`, `CallerInputValues.Census` | n2 | no (a few counters) | ~150 |
| 14 | the n2 log blocks of `IterationDriver` | n2 | no | ~92 |
| 15 | step counters `edgeDeltas`, `demandLayerEdges`, `recordCrossings`, `triggerSeeds`, `neutral*` | none | **yes** | ~35 |
| 16 | `Frontier` (built and logged per run; `demandByCause` is `null`) | INFO | **yes** | ~86 |
| 17 | `IterationDriver` INFO logs and timers (`BIDI_RUN_START`, `BIDI_RUN_END`, `BIDI_FLOW_BACKED_STATISTICS`, `BIDI_TARGET_STATISTICS`, ...) | INFO | **yes** | ~30 |
| 18 | `RunManager` logs: the 10 s progress ticker, `BIDI_STATIC_WRITER_BIND`, `BIDI_STATIC_STATISTICS`; `InFlight.handled` | INFO | **yes** | ~80 |
| 19 | `Run1StaticService` statistics (`statistics()` builds two mark sets at each run end) | INFO | **yes** | ~45 |
| 20 | joined static guidance and writer binding statistics (3 timers per run-1 join) | INFO | **yes** | ~60 |
| 21 | `HandOff` timing logs | INFO | **yes** | ~15 |
| 22 | `JIRBidiAnalysis` logs | INFO | **yes** | ~20 |
| 23 | `RuleErrors` warning deduplication (`JIRRuleForms.kt:643-664`) | WARN | yes | ~22 |

Totals (±15 %): gated, about 2,450 lines; always on, about 520 lines. Not a diagnostic: `UnresolvedCallObserver`
(it feeds `ExternalMethodTracker`), the `HandOff` `counts` map (it is `demandEdges`), `steps` (the event queue
orders work by it), and unit 23 (user-facing rule warnings). The scripts that set the properties:
`scripts/benchmark_bidi_projects.py` (`--optimization-statistics`, the form statistics flag),
`scripts/demand_experiments/run101/owasp.py`. No CI file sets them.

### V.8 R7. Switch-only modes (D-5)

| Mode | Property (default) | Code only the other value reaches | Tests |
| --- | --- | --- | --- |
| GROUP run-1 mark mode | `opentaint.bidi.run1MarkMode` (FULL; restricted runs are always FULL, `RunConfig.kt:46`) | about 300 main lines: `RuleView.RUN1_GROUP`, `groupSlots`, `ReturnGroupSchedule`, `run1GroupReturnRewriter`, `groupTransfers`, `unaryTransfers`, `multiPredicate`, `GroupRuleConditions.kt` (153), `AnalysisEnd.run1MarkMode`; the GROUP branches in `ap/` (`AdmittedInitial`, `ApManager`, `Clean`, `MarkCheck`, `MarkGate`, `Summary`), `BlockRunState:312`, `LocalRelationApplication:164`, `RunMethodLocalServices` (18-23, 39-63, 256-268, 528-530), `RunMethodCallServices:200-203`; the `RuleView` parameter of the form caches | 62 files use `MarkMode.GROUP` (59 dataflow, 2 jvm, 1 core); 7 use `RUN1_GROUP`; `ReturnGroupScheduleTest`, `ReturnGroupScheduleEngineTest`, `JIRReturnGroupScheduleTest`, `EffectiveBidiRulesProviderTest`, `Run1MarkModeTest` |
| RUN_INDEX field-limit schedule | `opentaint.bidi.fieldLimitSchedule` (REPEAT_RUN1) | `RunIndexLimits`, the RUN_INDEX branch, the schedule threading and its log (about 25 lines; the enum keeps one value, so it goes) | `FieldLimitScheduleTest`, `FieldLimitScheduleAdmissionTest`, `HardRunLimitPolicyTest` |
| run-1 statics ablation | `opentaint.bidi.disableRun1Statics` (false; `core/build.gradle.kts:143-144` forwards it) | about 45 lines in `BlockRunState`, `EngineAlgebra`, `Run1PointResume`, `RunMethodCallServices`, the `DIAGNOSTIC` log of `RunManager` | `Run1StaticFieldAblationTest`, `Run1StaticGroupProtocolRemovalTest`, `RepeatedDemandRelayTest`, and `HiddenRenameDemandGuideTest` (the landing name of `RepeatedDemandHiddenRenameTest`, D-2) |

A GROUP test that has no FULL twin can be the only test of code that FULL also runs. So the GROUP removal needs a
triage of the 62 files: a test with a FULL twin goes; a test without one changes to FULL, and a FULL failure is
reported to the user (it is a FULL behavior that no test pinned).

### V.9 Tests of the removal

No new test. Every R commit deletes the tests of the deleted code and changes the tests that §V.2-§V.8 list. A test
that fails after a change to the production value (R3, R7) tested a path that production does not run: the removal
reports the list to the user and does not re-pin it.

### V.10 Order, checks, size

| Step | Content | Check |
| --- | --- | --- |
| R0 | the landing (Steps 1-7) | the landing gate C1-C7 |
| R1, R2, R4 | one commit each | build; the dataflow, jvm and root suites pass the same tests, except the deleted tests |
| R3 | one commit per row group (R3.1-R3.5, R3.6-R3.11, R3.12-R3.17) | as R1; and the R3 test failures of §V.9, reported |
| R5 | (a) and (c) one commit; (b) one commit: `java-test-fixtures` in `opentaint-dataflow`, the oracles and fixtures of §V.6 (b) move to `testFixtures` (D-6 (a)) | as R1; the jvm and root suites compile against the test fixtures |
| R6 | units 1-22; keep `BIDI_RUN_START`, `BIDI_RUN_END`, the 10 s progress line and unit 23 (D-4 (a)) | as R1; the scripts and `core/build.gradle.kts` stop passing the removed properties |
| R7 | RUN_INDEX and the run-1 statics ablation in one commit; GROUP in its own commit after the triage of §V.8 (D-5 (a)) | as R3 |
| R8 | one launch of OWASP, Conductor and Stirling-PDF on the last commit (under the project lock) | the same findings as the landing commit (Stirling-PDF: KI1 accepted) |

The series comes after the landing because: the landing gate compares the landing with the measured arm, so the
landing diff must stay small; R1-R7 touch 9 of the 17 files of the landing; and each R commit is a separate review
and revert unit. R1-R5 change no production value, so the suites are their check; R6 and R7 change logs and remove
modes; R8 confirms the series on the projects once.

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
| record read A1 | `replayPersistedSummaries` (by entry) | restricted | L7 (MAY inputs), L8 (no role) |
| view read A2 | `replayPersistedSummaries` (by exit) | restricted | L8: the RR1 form of the head read |
| saved target A3 | `enterCallees`, `normalTargets.candidates` → `applyTarget(saved = true)` | F, restricted | none (no PR on a saved target) |
| record read, loop replay | `MethodBlockRuntime.replaySaved` | restricted | L7, L8 |
| view read, loop replay | `MethodBlockRuntime.applySavedView` → `LocalRelationApplication.applyRecordView` | restricted | L8 |
| record read, loop observation | `LoopConsumerObservation` → `LocalRelationApplication.applyRecord` | restricted | L7, L8 |
| view read, loop observation | `LoopConsumerObservation` → `LocalRelationApplication.applyRecordView` | restricted | L8 |
| SA3 cover replay | `RunMethodCallServices.savedCoverSet` | F, restricted | records: none (`recordsFromAbove = false`); views: L8 |
| SA4 cover replay | `MethodBlockRuntime` cover collector | F, restricted | records: none (`matchRecord`); views: L8 |
| row → subscription, replay | `SubscriptionManager.replay` → `applyMatch` | all | L5 |
| row → subscription, notice | `SubscriptionManager.onDelivery` → `applyMatch` | all | L5 |
| target row, replay and notice | `SubscriptionManager.replay` / `onTargetDelivery` → `applyTarget` | all | L6 |
| static control (run 1) | `applyStaticControl`, `applyStaticTarget` | 1 | none |
| PR read of a multi-premise row | `applySummary` → `ndMatch` | F, restricted | joins with link layer D (H-2) |
| PR read under a ZERO premise | `applySummary` → `saOffer` → `applyPerLeaf` | F, restricted | SA acts on the MAY leaf (H-1) |

## Semantic scope

> The selected changes are S1-S4 of spec §1.3; RR1 is the code-form change of spec §1.3 (no semantic change, IP6).
> This proposal adds no other semantic change. The table below checks the code
> forms for hidden changes (proof guide, "Semantic scope").

| # | Item | Verdict |
| --- | --- | --- |
| S1-S4 | PJ cell, C5 image and lookup, PR, K8 | as spec §1.3 |
| H-1 | SA on a PR read: a ZERO-premise forward offer reads a D row through `applyPerLeaf`; the SA3 cover of the MAY leaf is the saved replay of that leaf (records without MAY inputs, `recordsFromAbove = false`; a MAY leaf has no STAR leaf, so it has no MAY input), keyed by (callee, ref, MAY leaf) | VERIFIED. This is SA on a new input leaf, with the CURRENT rule: no cover beyond SA. The landing arm measured it |
| H-2 | a PR read of a member of a `PremiseSet` row joins the CURRENT bindings of the other members (`ndMatch`, the key has no link layer); the link layer of the PR binding is D, and `applyMatchedCombinationPart` makes the combination D | VERIFIED (`ap/Summary.kt:261`). At most a D result |
| H-3 | `applyMatch` makes a cancellation checkpoint also when the CURRENT match is null | no semantic effect |
| H-4 | `pjApplies` runs twice per C2 visit at a call (once in `emitAdmissions`, once for the link flag) | cost only: the guards of one test; no new visit |
| H-5 | `PjLinkKey(callee, ref, leaf)` is a data class; `Pattern` equality holds the mark, the tail and the exclusion | a map key only; no fact, store or report reads it |
| H-6 | the PR input `Subscription` is not registered as a subscription | VERIFIED: it is only an argument of `matches`, `applySummary`, `bindTarget`. Its MAY leaf can be a key of the SA3 cover cache (H-1), and a PR binding enters the target join and the ND join (H-2, spec §3.1) |
| H-7 | the role defaults of the head go with the role (L8). The remaining defaults: `satisfying(record = false)`, `replayPersistedSummaries(statistics = null, recordsFromAbove = true)` | every site that IV.1 does not name reads as at the head: no site other than the views passed `SAVED_OPPOSITE`, and `CURRENT` and `SAVED_DIRECT` read the same (N.4) |
| H-8 | the run-2 static completion gives links only for the visited (entry, leaf) pairs | a difference from the model `pjLinks` (complete per leaf). DECIDED D-1 (a): kept; spec §3.1 and §10 state it |
| H-9 | `InitialLinkSink` has a default `null` in `initials`, `InitialEmissionResults`, `InitialDemandResults`, `emitRestrictedInitials` | the other callers (loop boundary, probes, tests) do not change |
| H-10 | the order of the CURRENT and the PR read in one `applyMatch` | adds events after the CURRENT results; order-dependent behavior exists (KI1, spec §8.1) |
| H-11 | RR1 reads a view or a record from above in separate reads after the offer (one `applier.applyRecord` or `applyRecordView` call per input); the role form made one call with one tree | the same results per leaf (IP6); the union on a tree is ASSUMED (A-6) and checked (§Gate C7); the order of the results changes (as H-10). The step counter `recordCrossings` counts one per applied call: an offer and its MAY input that both apply count 2 (the role form: 1). It is a log value and a test observable (R6 removes it); the tests that assert exact counts (`CallSourceHitTest:134, 138`, `BackwardSourceSummaryTargetTest:67, 135`) have premises with an empty path, so they get no MAY input |
| H-12 | the MAY input of a record or a view has the link layer D (`Subscription(callee, ref, DEMAND, may)`), as a PR input | `applyRecord`, `applyRecordView` and `applyParts` do not read the link layer. The readers of `linkLayer` are the registration and the link (`CalleeSubscriptions.kt:37, 43`, `RunMethodCallServices.kt:347, 351`; a MAY input is not registered), the input copy of `RunMethodCallServices.kt:480`, `applyTarget` (:516), `ndMatch` (:770), `applyCombination` (:795), `Run1PointResume.kt:80` (run 1 only) and `Subscription.equals`/`hashCode` (`ProtocolContracts.kt:41-45`): a restricted saved record or view read reaches none of them. The layer invariant `linkLayer == added.layer` holds (the MAY form is D). VERIFIED (head `RunMethodCallServices.kt`) |
| H-13 | `replayPersistedSummaries(recordsFromAbove = false)` in `savedCoverSet` | the head SA3 cover read records with `SAVED_DIRECT` and views with `SAVED_OPPOSITE`; the parameter keeps both. It is a parameter of one caller, not a switch |

## Code

> The clean code of L1-L8. The snippets of L1-L6 are the landing-arm code without D1-D8; C7 is the RR1 form. The comments cite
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
    replayPersistedSummaries(core.config, core.ops, part, core, statistics)   // L7, L8: reads from above (C7)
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

/** The MAY inputs of the leaves of [part] that have a PJ link to the premise member [j] (spec §3.1 A6): a STAR leaf
 * `x.q.*(mark)/E` strictly above [j] whose PJ starts at this call hold the key [j] gives the input
 * `x.q.[ro-any](mark)/∅` D ([ApOps.mayInputs]), with the link layer D. */
private fun projectedParts(part: Subscription, j: InitialAp): List<Subscription> {
    val core = active()
    if (pjLinks.isEmpty() || part.zeroOnly || !core.config.restricted) return emptyList()
    val premise = j.toPattern()
    var out: ArrayList<Subscription>? = null
    for ((leaf, may) in core.ops.mayInputs(part.added, premise)) {
        val keys = pjLinks[PjLinkKey(part.callee, part.ref, leaf)] ?: continue
        if (premise !in keys) continue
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

### C7. K8 and RR1 (L7, L8): `mayInputs` and the read sites

```kotlin
// ap/ApOps.kt
/** RR1, the read from above (spec/summary-application.md §3.1 `above`): for each STAR leaf `x.q.*(T)/E` of [a] at the
 * base of [j], strictly above [j], whose exclusion E admits the first field below it, the leaf and its MAY form
 * `x.q.[ro-any](T)/∅` D with the protection of [a]. A STAR leaf selects no premise strictly below it ([satisfying]);
 * its MAY form is the second input of the same read (Lean `SappImpl.readRecord_rr1`, `readView_rr1_code`,
 * `PjPrOps.pr_eq_may_form`). */
fun mayInputs(a: Facts, j: Pattern): List<Pair<Pattern, Facts>> {
    if (a is Reach || a.base != j.fact.base) return emptyList()
    val p = j.fact.path
    var out: ArrayList<Pair<Pattern, Facts>>? = null
    for (leaf in leavesNear(a, p.toIntArray())) {
        manager.cancellation.checkpoint()
        val q = leaf.fact.path
        if (leaf.fact.tail != Tail.STAR || q.size >= p.size || !p.startsWith(q) || !leaf.tailAdmits(p.drop(q.size)))
            continue
        val may = retainProtection(a, manager.factsOf(PathFact(leaf.fact.base, q, Tail.ANY, leaf.fact.mark),
            ExclusionSet.Empty, Layer.DEMAND, AnyKind.RO), manager.cancellation)
        (out ?: ArrayList<Pair<Pattern, Facts>>().also { out = it }) += leaf to may
    }
    return out ?: emptyList()
}

fun satisfying(a: Facts, j: InitialAp, mode: ApMode, record: Boolean = false): Facts? =
    satisfying(a, j.toPattern(), mode, record)
fun satisfying(a: Facts, j: Pattern, mode: ApMode, record: Boolean = false): Facts? =
    satisfyingPart(manager, a, j, mode, record)?.let { retainProtection(a, it, manager.cancellation) }
fun applySummary(a: Facts, j: InitialAp, g: Facts, mode: ApMode, out: ApOut, original: PremiseKey? = null) { /* head body, no role */ }

// ap/Summary.kt                                          -- DROPPED: enum class SummaryReadRole
internal fun satisfyingPart(m: ApManager, a: Facts, j: Pattern, mode: ApMode, record: Boolean): Facts? { /* head body;
    summaryPart(..., below, inside) without allowStarInside */ }
private fun <P : TrieLeaf> insidePart(m: ApManager, root: TrieNode<P>, alg: LeafAlgebra<P>, t: SummaryTails<P>,
                                      j: Pattern): TrieNode<P>? {
    ...
    // RR1: a STAR leaf strictly above the premise is not selected; its MAY form reads the premise (ApOps.mayInputs).
    val u = root.walk(path) { d, n ->
        m.cancellation.checkpoint()
        spine += t.select(n.leaf, false, t.anyExclusion.admits(path[d]), false)
    }
    ...                                                   // the head body after the walk
}
internal fun applySummaryPart(ops: ApOps, a: Facts, j: InitialAp, g: Facts, mode: ApMode, out: ApOut,
                              start: InitialAp? = null) {
    ...
    val rule = KindRule.Row(g.rowKind(), start)
    ...
}
// applyRecordLeafPart: kindRule = KindRule.Row(view.result.kind, start)

// ap/EdgeApplication.kt
class Row(val rowKind: AnyKind, val start: InitialAp?) : KindRule
// callKind, rowKind RO:   KindAt.ABOVE -> tail == Tail.ANY && kind == AnyKind.RO
// moveKind, KindAt.ABOVE: tail == Tail.ANY && kind == AnyKind.RO -> if (rowExclusion == ExclusionSet.Empty) RO else RW;
//                         else -> RW        (the STAR clause goes: no STAR leaf reaches ABOVE in a row read)
// Then `moveKind` reads no `rule`, `depth`, `exclusion` or `layer`, and `callKind` reads no `depth`: remove these
// parameters with the clauses.

// engine/PersistedSummaryReplay.kt
/** Read the previous-run store on every original offer, without live input history.
 *
 * K8 and RR1 (spec/summary-application.md §3.1 A1, A2): a record or a view is read with the offer, then with each MAY
 * input of the offer ([savedInputs]). [recordsFromAbove] = false: the SA3 cover replay reads records without the MAY
 * inputs (no cover beyond SA); its view reads keep them, as at the head. */
internal fun replayPersistedSummaries(config: RunConfig, ops: ApOps, part: Subscription, applier: SummaryApplier,
                                      statistics: N2Statistics? = null, recordsFromAbove: Boolean = true) {
    check(config.restricted && !part.zeroOnly)
    ...                                                   // head locals
    for (leaf in ops.leaves(part.added)) {
        cancellation.checkpoint()
        for (record in records.byEntry(part.callee, leaf)) {
            cancellation.checkpoint()
            statistics?.persistedReplayCandidate()
            if (record.direction != direction || !seen.add(record)) continue
            for (input in savedInputs(ops, part, record.premise.toPattern(), recordsFromAbove)) {
                val added = ops.satisfying(input.added, record.premise, mode, record = true) ?: continue
                statistics?.persistedReplayMatched()
                applier.applyRecord(input.copy(added = added), record)
            }
        }
        for (record in records.byExit(part.callee, leaf)) {
            cancellation.checkpoint()
            statistics?.persistedReplayCandidate()
            if (record.direction == direction) continue
            record.forEachReversedAt(leaf) { view, nonSubsumable ->
                cancellation.checkpoint()
                if (!seenViews.add(view to nonSubsumable)) return@forEachReversedAt
                for (input in savedInputs(ops, part, view.premise, fromAbove = true)) {
                    val added = ops.satisfying(input.added, view.premise, mode, record = true) ?: continue
                    statistics?.persistedReplayMatched()
                    applier.applyRecordView(input.copy(added = added), view, nonSubsumable)
                }
            }
        }
    }
}

/** The inputs of one saved read (RR1): the offer, and with [fromAbove] the MAY input of each STAR leaf of the offer
 * strictly above [j], with the link layer D (as a PR input). */
internal fun savedInputs(ops: ApOps, part: Subscription, j: Pattern, fromAbove: Boolean): List<Subscription> {
    val above = if (fromAbove) ops.mayInputs(part.added, j) else emptyList()
    if (above.isEmpty()) return listOf(part)
    return buildList(above.size + 1) {
        add(part)
        for ((_, may) in above) add(Subscription(part.callee, part.ref, Layer.DEMAND, may))
    }
}
// DROPPED (arm): PJ_K8, PJ_Y1R, recordReadRole(), the parameters k8 and recordRole, the seenBelow block

// engine/RunMethodCallServices.kt
override fun applyRecord(part: Subscription, record: Record) {
    ...                                                   // the head body: the lanes, no role
    for (lane in nativeRecordLanes(core.ops, core.mode, part.added, premise)) {
        val results = if (lane.pendingDemotion) pending else native
        applied = applyParts(part.copy(added = lane.actual), premise, record.conclusion, results,
            run1Summary = false) || applied
    }
    ...
}
// applyParts: the head signature (no role)
// savedCoverSet (SA3): replayPersistedSummaries(core.config, core.ops, leafPart, object : SummaryApplier { ... },
//                      null, recordsFromAbove = false)       -- no cover beyond SA

// engine/LocalRelationApplication.kt
/** K8 at the loop observation (spec §3.1): the record read with the read from above. */
fun applyRecord(actual: Facts, original: PremiseKey, record: Record, out: LocalRelationOut): Boolean {
    val lanes = matchRecordFromAbove(actual, original, record) ?: return false
    return applyMatchedRecord(lanes, original, record, out)
}

/** K8 (spec §3.1, RR1): the lanes of [actual] and of each MAY input of [actual] strictly above the premise. The SA4
 * cover reads records with [matchRecord] only (no cover beyond SA). Lean `SappImpl.readRecord_rr1`. */
fun matchRecordFromAbove(actual: Facts, original: PremiseKey, record: Record): List<NativeRecordLane>? {
    val lanes = ArrayList<NativeRecordLane>()
    matchRecord(actual, original, record)?.let { lanes += it }
    for ((_, may) in ops.mayInputs(actual, record.premise.toPattern()))
        matchRecord(may, original, record)?.let { lanes += it }
    return lanes.ifEmpty { null }
}

fun matchRecord(actual: Facts, original: PremiseKey, record: Record): List<NativeRecordLane>? { /* head body */ }
fun applyMatchedRecord(lanes: List<NativeRecordLane>, original: PremiseKey, record: Record,
                       out: LocalRelationOut): Boolean { /* head body */ }

/** A view of an opposite-direction record (spec §3.1 A2, RR1): the offer, then each of its MAY inputs. */
fun applyRecordView(actual: Facts, original: PremiseKey, view: RecordLeafView,
                    nonSubsumable: Boolean, out: LocalRelationOut): Boolean {
    ap.cancellation.checkpoint()
    if (!RuntimeDataDomain.packet(original, actual) || !RuntimeDataDomain.base(view.premise.fact.base) ||
        !RuntimeDataDomain.base(view.result.fact.base)) return false
    var applied = false
    val inputs = ops.mayInputs(actual, view.premise)
    for (input in if (inputs.isEmpty()) listOf(actual) else listOf(actual) + inputs.map { it.second }) {
        val matched = ops.satisfying(input, view.premise, mode, record = true) ?: continue
        ops.applyRecordLeaf(matched, view, nonSubsumable, mode,
            sink(original, matched, view.premise.fact.base == AccessPathBase.Zero,
                pendingDemotion = false, out) { applied = true }, original = original)
    }
    return applied
}

// engine/MethodBlockRuntime.kt, replaySaved (the head form, no census wrapper):
    val lanes = application.matchRecordFromAbove(actual, link.original, record) ?: continue      // K8
    ...
    out -> application.applyMatchedRecord(lanes, link.original, row, out)
// applySavedView and the SA4 cover collector: the head calls (applyRecordView reads from above inside;
// the collector keeps matchRecord for records)

// ap/Reference.kt (the test oracle, Part V R5)
fun satisfies(j: Pattern, a: Pattern, restricted: Boolean): Boolean {
    if (a.fact.tail == Tail.STAR && j.fact.path.size > a.fact.path.size && j.fact.path.startsWith(a.fact.path))
        return false                                       // RR1: the MAY form reads from above
    ...                                                    // the head body
}
```

The defaults of `statistics` and `recordsFromAbove` keep the 8 test callers of `replayPersistedSummaries`
(`BackwardSourceSummaryTargetTest` x3, `CallSourceHitTest` x2, `DemandRelativeWorkloadControlsTest`,
`SelectedCallPolicyHelpersTest`, `fixtures/PipelineFixtures`) unchanged: they get the read from above, as the arm
default (`recordReadRole()` = `SAVED_OPPOSITE`) gave it. Only `savedCoverSet` passes `recordsFromAbove = false`.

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
| D6 | `PJ_Y1R`, `recordReadRole()`, the parameter `recordRole` | `mayInputs`, `savedInputs`, `recordsFromAbove` (C7) |
| D7 | `C2Links.started`, `C2Links.census` | C4 |
| D8 | `OPENTAINT_R1_LATE_NO_PJ` and every R1 arm switch | not in the arm; do not port |

Size (estimate from the arm diff, without D1-D8 and tests): about 250 changed main lines for L1-L7, and about 60
more for L8 (RR1 removes about 25 lines of role code and adds `mayInputs`, `savedInputs` and
`matchRecordFromAbove`), in the 17 files of the code map.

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
| IP6 | RR1: the read from above in one form (L7, L8) | `readRecord_rr1` | for a leaf not at the ZERO base, in a restricted run: `readRecordR ctx c row = applyRec ctx .savedDirect c row ++ (if aboveAdmits c row then applyRec ctx .savedDirect (mayForm c) row else [])`. Both inputs are off-above, so the role in `applyRec` is not read (`applyRec_role`): the right side is the RR1 record read (the offer, then its MAY input) |
| | | `readView_rr1_code` | the head view read `applyNew ctx .savedOpposite c row` is the RR1 view read: the offer when it is off-above, then its MAY input when `aboveAdmits`; on these inputs `.savedOpposite` reads no role (`selects_role`, `callKind_role`), so it stands for "the record flag, no role" |
| | lemmas | `applyRec_above` | for a STAR leaf strictly above the premise: the `SAVED_OPPOSITE` record read is the record read of the MAY form when the exclusion admits the first field below, else nothing (the lanes included: `pendingLane` of the STAR leaf and of its MAY form give the same result, `callKind_must`, `concatProd_above_demand`) |
| | | `selects_star_above`, `selects_record`, `applyNew_may_role`, `readView_rr1`, `applyRec_role`, `offAbove_may`, `below_rest` | no role but `SAVED_OPPOSITE` selects a STAR leaf strictly above; the record flag does not change the selection of a MAY leaf strictly above; the MAY form reads no role; an off-above leaf reads no role in `applyRec` |
| IP5 | gap D-1 (examples) | `d1_same_mark`, `d1_other_mark` | two linked leaves above the premise with the same mark give the same PR result (so the `has()` skip loses nothing); with different marks the results differ (so the read of one leaf does not replace the read of another). Examples by `decide`, not a general theorem |

IP6 proof outline. Case 1: the leaf `c` is STAR and strictly above the premise (`aboveAdmits` or not). The plain
record read selects nothing (`selects_star_above`); the `SAVED_OPPOSITE` read is the read of the MAY form when the
exclusion admits the first field below (`applyRec_above`, from `selects_pr`, `concatProd_pr`, `callKind_pr`), else
nothing. Case 2: any other leaf. No role reads it differently (`applyRec_role`), and `aboveAdmits` is false. Views:
the same cases with `pr_eq_may_form` and `applyNew_may_role`. Hypotheses: a restricted run (`ctx.run1 = false`) and
a non-ZERO base (a ZERO leaf is selected by every role; it has no STAR tail in the engine).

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
| A-5 | the loop sites of K8 (replay, observation) use the same `applyRec` form as the call site | VERIFIED: the three sites call `satisfying(record = true)` on the offer and on each MAY input, then `nativeRecordLanes` and `applySummary` (C7) |
| A-6 | RR1 on a tree: the read of a tree with several selected leaves is the union of the reads of its leaves (the role form read the STAR spine leaves in the same tree read as the other leaves; RR1 reads each MAY form alone) | ASSUMED: the spec model and IP6 are per leaf. Checks: T17 (the role read against the RR1 read on generated trees, before L8 removes the role) and §Gate C7 (the S1 corpus and the suites, before and after L8) |

## Tests (write them first)

> The tests come from spec §9.3. Port each test before the code that it tests. One ported file uses the new API:
> `PjCellTest` (`pjApplies`, `emitBase`); it comes in step 2, with the code. The other files name the new API only in
> comments (`EmissionTest`, `fixtures/SelectedDemandReference`, `PrLawTest`), so they compile on the head and come in
> step 1. NEW EDIT: an edit that no branch has.

| # | Test | Suite | Source | Edit at landing | Step | On the head | After |
| --- | --- | --- | --- | --- | --- | --- | --- |
| T1 | `PjCellTest` | dataflow | `b9b525623` | none | 2 | (new API) | pass (L1) |
| T2 | EA1 emission re-pins: `AnyKindEmissionTest`, `EmissionTest`, `RedesignedInitialEmissionTest`, `RestrictedDemandBoundaryTest`, `AbstractDemandExclusionTest`, `RestrictionTest`, fixture `SelectedDemandReference`, `AnyKindOracleData` (from Lean `emitPj`) | dataflow | `b9b525623` | none | 1 | the EA1 start (fail) | pass (L1, L2) |
| T3 | `PrLawTest` (the PR law at the `ApOps` level: the MAY-form CURRENT read equals the `SAVED_OPPOSITE` read) | dataflow | `b9b525623` | none in step 1; in step 5 (L8) `opposite()` becomes the RR1 view read (the leaf, then `mayInputs`, then `applyRecordLeaf`); the expected sets are literal and do not change; the comments say "the view read from above" | 1, 5 | expected to pass: it reads only head operations | pass. It pins the law; it does not test L4-L6 |
| T4 | `AltEa1ExamplesTest` + `AltEa1Sample`, `Ea1RecallE2V1Test` + `E2V1Sample` (M1-M7s, E2V1 plain and wrapped) | root | `b9b525623` | remove the arm labels and `opentaint.diagRows` | 1 | M1-M4, E2V1 lose the finding | pass (L1-L6) |
| T5 | `PrDemandRowRecallTest` (NEW name) | dataflow | `S1NprnCexTest` (`ea19dddd2`) | CEX1-CEX3 and their builder only; no batch families, no `S1_PICK`, no `DTEST_ARM` | 1 | no report | confirmed (L5 on D rows) |
| T6 | `SappY1rMustRecordTest` (R10) | dataflow | `b9b525623` | keep the K8 branch only; no `PJ_Y1R`. Step 5 (L8): `direct` and `opposite` become the read of the leaf (null) and the read of its MAY input (selected); the lanes of the MAY input are `[definite]` (the role form: `[pending]`, IV.2); the result `r1.[rw-any](T)` D does not change | 1, 5 | fail | pass (L7) |
| T7 | `SummaryApplicationSoundnessTest` (T1 battery), `SappGenTest` + `SappGenSample`, `SummaryApplicationSample` | root | `b9b525623` | remove `OPENTAINT_PJ_Y1R`, `OPENTAINT_PJ_K8`, `OPENTAINT_SAPP_ARM` | 1 | T1: 0 confirmed | T1: 1 confirmed (L7) |
| T8 | K8 re-pins: `OrdinaryAlignmentSoundnessTest` "one straight-line call ..." (`Result(5, 0, 0)` → `Result(5, 1, 0)`), "old 165 broad observation ..." (`normal` 0 → 1); `NestedSavedReplayCycleComponentsTest` "opposite saved reader ..." (the last assert `assertFalse` → `assertTrue`, its result D). D-3: rename the 2 `OrdinaryAlignmentSoundnessTest` tests and a third test of the same class (§Decisions D-3); replace the comment "Diagnostic for the confirmed broad-observation loss" by a K8 comment | dataflow | NEW EDIT; rename (D-3) (values of `r1/reset/battery/suite-dataflow-OFF.json`) | as listed | 4 | the old values | the new values |
| T9 | `PjAcyclicEndVariantsTest`; the builders of `TermProbeTest` (`Nested`, `nested`, `rename`, `ProbeOutcome`) move to a test fixture without the `TermProbe` dump calls | dataflow | `ddc6f55f0` | as listed; remove the mention of `OPENTAINT_PJ_K8` in the class comment (C1) | 1 | — | pass |
| T10 | `AcyclicTerminationBaselineTest.nestedSavedReplay` (RUN_LIMIT run 101 → NO_DEMAND_EDGE run 19), `RepeatedDemandHiddenRenameTest` (the values of spec §9.3; D-2: the new name `HiddenRenameDemandGuideTest`, §Decisions) | dataflow | `ddc6f55f0` | as spec §9.3 | 4 | the old values | the new values |
| T11 | `AnyKindKeyRuleProgramTest` K1 (the new program `w(a) { b.f = a; r = m(b); }`, `m(x) { ret = x.f.g; }`) | dataflow | `3ba2bf2d8` | none | 1 | — | pass |
| T12 | `WordChunkGapSearchTest` g1-g11 | dataflow | `0cb1c5d12` | no `RecursionDemandProbe`, no `RDP_DETAIL_RUNS`; print the end and the confirmed count; keep the assert | 1 | g4, g10 fail | pass |
| T13 | `DtestEss5Test`, `DtestK1FixedTest` | dataflow | `c7ea20af3` | remove `DTEST_ARM`, the reflection on `pjApplies`, `OPENTAINT_PJ_K8` | 1 | — | pass |
| T14 | `PjRecursionFieldEnumerationTest` (R1) | dataflow | `28b2661b0` | assert recall and completion; print the bound 30 + 6r, do not assert it; the comment cites spec §8.2; remove the mention of `RecursionDemandProbe` in the comment (C1) | 1 | — | pass |
| T15 | WordChunk "long shared-word baseline diagnostic is unaffected by the certificate" and "... has the same pre-existing diagnostic" (`nativeExpected` false → true); "two sided recursive writer" and 2 `RecursiveWrapperTerminationTest` tests (comments only: growth, not a repeating store) | dataflow | NEW EDIT | spec §9.3 | 4 | the old values | the new values |

| T16 | RR1 edits of the tests that name `SummaryReadRole` (25 references, 8 files; table below) | dataflow | NEW EDIT | below | 5 | — | pass with the values of step 4 |
| T17 | `ReadFromAboveDifferentialTest` (NEW, proto branch only: it needs the role API, which L8 removes) | dataflow | NEW | — | 4 | — | 0 differences (§Gate C7) |

"—": the test pins the landed behavior; it is not a recall test of one rule, so its result on the head is not a
criterion. Not landed: `DtestK1Test`, `TermProbe`, `TermProbeTest`, `RecursionDemandProbe` and its calls in
`WordChunkWriteReadTerminationTest` and `RecursiveWrapperTerminationTest`, the `S1NprnCexTest` batch families,
`SappGateBreakTest`, `SappX1cBreakTest`.

T16, the RR1 edits (step 5). The 25 references of the head and the arm; the values do not change unless stated.
`mayInput(a, j)` below is a test helper: `ops.mayInputs(a, j).single().second`.

| File | References | Edit |
| --- | --- | --- |
| `RecordReadViewsTest` | 13 | 10 (lines 47, 51, 53, 67, 70, 83, 86, 135, 162, 209): drop the argument `role = SAVED_OPPOSITE` (the inputs are not STAR leaves strictly above the view premise); 1 (line 138): the oracle `satisfies` drops the role. The generator test (lines 110, 111) "native view selection and application agree with applicable or inside and raw concat": the oracle `satisfies(view.premise, a, false)` (no role) gives the selection of the input; for a STAR input strictly above the premise whose exclusion admits the first field below, the MAY input is selected and `apply(view, mayInput)` equals `directResults(view, [input])` (the per-leaf law against the reference `concat`) |
| `OrdinaryAlignmentSoundnessTest` | 3 | the test of D-3 (its name now: "a STAR leaf reads a deeper saved premise only through its MAY form"): `assertNull(satisfying(star, pattern, mode, record = true))`; `assertNotNull(satisfying(mayInput(star, pattern), pattern, mode, record = true))`; the third assert drops the role |
| `SummarySelectorTest` | 2 | line 126: drop the role of the oracle. "current STAR ancestor rejects while same-head exclusion overlap is retained" (line 144): the saved read of the STAR ancestor `[]./{g}` at the premise `f.*` selects nothing; `mayInputs` gives `[].[ro-any]` D, and its saved read selects it |
| `SappY1rMustRecordTest` | 2 | T6 |
| `PrLawTest` | 1 | T3 |
| `AnyKindKeyRuleTest` | 1 | the helper `view()`: read the caller and each of its MAY inputs with `satisfying(..., record = true)`, then `applyRecordLeaf`; the expected sets do not change. The comment at line 105 names `SAVED_OPPOSITE`: write "the view read from above" (gate C1) |
| `AlignedRelationCoverageTest` | 1 | "ordinary STAR ancestor only matches an opposite saved record": the third assert becomes `assertNotNull(satisfying(mayInput(actual, initial), initial, mode, record = true))`; new name "ordinary STAR ancestor reads a saved premise below only through its MAY form" |
| `fixtures/NaiveClosure` | 2 | records: drop the role (`SAVED_DIRECT` is the oracle without a role). Views: `satisfies(j, a, false) || (a is a STAR leaf strictly above j, its exclusion admits the first field below, and satisfies(j, mayForm(a), false))`. This oracle must give the truth value of the role oracle on every test input; a difference is a defect of the edit, not a re-pin |

T17 (`ReadFromAboveDifferentialTest`, step 4, proto branch): generated offers (TAINT and FLOW trees of 1-4 leaves on
one base; paths from `[]`, `f`, `f.g`, `g`, `f.h`; tails STAR, `$`, `[ro-any]`, `[wo-any]`, `[rw-any]`,
`[any-taint]`; marks `*`, `T`, `U`; exclusions `∅`, `{g}`, `{h}`; layers N and D; with and without protection),
premises of the same shapes, rows, records and views, F and B, restricted run 3. For each case: the role read
(records: `satisfying(role = SAVED_OPPOSITE)`, `nativeRecordLanes`, `applySummary` with the lane roles of the arm;
views: `satisfying(role = SAVED_OPPOSITE)`, `applyRecordLeaf`) and the RR1 read (the same calls without the role on
the offer and on each input of `mayInputs`) give the same set of result facts (leaves, layer, kind) and the same mark
requests. It does not land: L8 removes the role API that it reads.

## Steps

> One commit per step on a landing branch. Each step builds and runs its tests. Run the full suites and the project
> launches alone, under `flock /drive-testcomp/opentaint-go-rules/termination-next-20261119/.projects.lock`.

| Step | Content | Check |
| --- | --- | --- |
| 1 | the tests of step 1 and their samples; the head engine | T2, T4-T7, T12 fail as the table says; T3 passes; the other suites unchanged |
| 2 | L1, L2, L3 (C1, C2 lookup, C8) with T1 | T1, T2 pass (C2 unit tests) |
| 3 | L4, L5, L6 (C2 links, C3-C6) with `ApOps.mayInputs` (C7), which `projectedParts` uses | T4 (M1-M4, E2V1) and T5 (CEX1-CEX3) are expected to pass: they need PJ and PR (spec W2, W3). No unit test covers L4-L6; these end-to-end tests do |
| 4 | L7 in the role form of the arm (rev 2: the role `SAVED_OPPOSITE` at the three record sites, `CURRENT` in the pending lane) with the re-pins T8, T10, T15. This commit is the RR1 baseline | every test T1-T15 passes. The end-to-end values of spec §9.3 were measured with all three rules, so they are checked only here. On a proto branch from this commit: T17 and the S1 corpus (§Gate C7 a, b) |
| 5 | L7 in the RR1 form and L8 (C7) with the edits T3, T6, T16 | every test T1-T16 passes; the dataflow and root suites give the results of step 4; the S1 corpus on a proto branch from this commit equals step 4 (§Gate C7) |
| 6 | the gate C1-C7 (§Gate) on the complete commit | all pass, or withdraw |
| 7 | the landing report (`docs/reports/`), the progress file, memory | — |
| R | Part V, the removal series R1-R7, after the landing | §V.10 |

The rules land together (spec §9.5). The gate runs only on the complete commit. If C7 finds a difference that is not
explained, L8 does not land: the user decides between the role form of step 4 (measured) and a fix.

## Gate

> The checks C1-C7 of spec §9.4 on the clean landing commit. The clean commit differs from the measured arm by
> D1-D8, the RR1 form of K8 and of the view reads (IP1, IP6), and the test edits.

| # | Check | Pass condition |
| --- | --- | --- |
| C1 | build; search the main and the test code | no `PjDiag`, `RepeatCensus`, `Ea1AltDiag`, `TermProbe`, `RecursionDemandProbe`, `OPENTAINT_PJ_`, `OPENTAINT_R1_`, `OPENTAINT_SAPP_ARM`, `DTEST_ARM`, `RDP_`, `S1_PICK`, `PJ_ARMS`, `diagRows`, `repeatCensus`, `threadOwnerName`, `pjStartTrace`, `pjScopeTrace`, `callTrace`, `recordReadRole`, `RepeatedDemandHiddenRenameTest`, `still loses the broad witness`, `exposes the current missed witness`, `SummaryReadRole`, `SAVED_OPPOSITE`, `SAVED_DIRECT`, `allowStarInside`, `recordRole`, `SAME_DIRECTION_RECORD_ROLE` |
| C2 | dataflow suite | 0 failures. The 5 WordChunk tests of spec §9.4 C2 end `TIMEOUT` or complete; if one fails, trace it before landing |
| C3 | jvm, root, rule suites | jvm 474 / 0; root: the 20 failures of the clean head, no other; rule suite OK 786, FP 0, FN 0 |
| C4 | T4, T5 | every case equal to the landing arm |
| C5 | OWASP, Conductor, Stirling-PDF, one launch each | OWASP F7, 2,633 confirmed. Conductor 7 confirmed, B6 starts earlier than at the head. Stirling-PDF at least 33 confirmed (KI1); 36 if F11 completes |
| C6 | `lake build` in `spec/lean` | passes; `propext` and `Quot.sound` only |
| C7 | RR1 differential (proto branches; not landed): (a) T17 on the step-4 commit; (b) the S1 corpus (`S1NprnCexTest` batch families, 3,916 programs, `sapp-20261208/r1/reset/s1/scripts/cmp.py`) on the step-4 and the step-5 commits; (c) the dataflow and root suites of step 4 and step 5 | (a) 0 differences; (b) the same confirmed reports and the same end per program; (c) the same results except the T16 edits |

Withdrawal (spec §9.5): withdraw the landing commit and report if a check fails: a confirmed finding of OWASP or
Conductor differs from the head; Stirling-PDF has fewer than 33 confirmed findings; a suite has a failure outside the
lists of spec §9.3; the time or the heap after GC is worse than the head beyond the launch noise (except the KI1
stall).

## Blind spots

* The clean commit is not built or measured. The constant role is PROVED equal to the switch form with the switch on
  (IP1); the arm ran with the switch on (its default). The RR1 form is PROVED equal to the role form per leaf and row
  (IP6), not on a tree (A-6); C7 checks it on generated trees, on 3,916 programs and on the suites, not on the
  projects except through the gate C5.
* RR1 changes the order of the reads of a saved summary (H-11). The engine has order-dependent behavior (KI1). C5
  measures the complete commit once; a project difference after RR1 cannot be told from the launch noise of KI1
  without a second launch.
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
| D-3 | `OrdinaryAlignmentSoundnessTest`: two names say "loses" and "missed"; with K8 the witness is found (spec §9.3) | **DECIDED** (user, 17 Dec): rename. `one straight-line call without overwrites still loses the broad witness` → `one straight-line call without overwrites keeps the broad witness`; `old 165 broad observation exposes the current missed witness` → `old 165 broad observation reaches its witness through the record below`. Added in the same class (the same reason): `same-direction STAR replay cannot use the deeper saved premise` → rev 2: `a STAR leaf reads a deeper saved premise only in the role SAVED_OPPOSITE`; rev 3 (RR1 removes the role): `a STAR leaf reads a deeper saved premise only through its MAY form` (the asserts of T16: the leaf selects nothing, its MAY input selects) |
| — | land PJ, PR and K8 together, in every run | DECIDED (user, 10 and 17 Dec) |
| — | K8 as the constant role `SAVED_OPPOSITE` (spec rev 2) | superseded by RR1: K8 in the MAY form, no role (PROVED IP1, IP6) |
| — | RR1: one form of the read from above, no read role (L7, L8) | DECIDED (user, 17 Dec: "include this refactoring") |
| — | the removal of the code that the analysis never runs, as a separate series after the landing (Part V) | planned (user request, 17 Dec); the engine work starts after the landing, on the user's go |
| D-4 | the diagnostics (Part V, R6; below) | **DECIDED** (user, 17 Dec): (a) remove all units except three log lines |
| D-5 | the switch-only modes (Part V, R7; below) | **DECIDED** (user, 17 Dec): (a) remove all three; GROUP in its own commit after the test triage |
| D-6 | the test oracles and fixtures in the main sources (Part V, R5 (b); below) | **DECIDED** (user, 17 Dec): (a) move to a shared test source set (`java-test-fixtures`) |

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

### D-4. The diagnostics (R6)

The rule "landed code has no switch, no counter, no census; diagnostics stay on proto branches" applies to new code.
The head has about 3,000 lines of older diagnostics (§V.7). About 520 of them run in every production analysis,
because the Go CLI logs at INFO. Example (unit 19): at the end of each run-1, `Run1StaticService.statistics()` builds
two hash sets of every mark of every static field only to print one INFO line.

| Option | Removal | Effect |
| --- | --- | --- |
| (a) remove all units, except three log lines (recommended; **selected by the user, 17 Dec**) | units 1-22; keep `BIDI_RUN_START`, `BIDI_RUN_END` and the 10 s progress line (the user sees the progress of a long analysis), and unit 23 (rule warnings, not a diagnostic) | about 2,950 lines go; the campaign tools (`--optimization-statistics`, loop trace, census) are gone from main: a new investigation adds its counters on a proto branch |
| (b) remove the gated units only | units 1-5, 7-10, 13, 14 and the gated part of 12 | about 2,450 lines go; the always-on INFO work stays |
| (c) keep all | none | no change |

### D-5. The switch-only modes (R7)

| Option | Removal | Effect |
| --- | --- | --- |
| (a) remove all three (recommended; **selected by the user, 17 Dec**) | RUN_INDEX and the run-1 statics ablation in one commit; GROUP in its own commit after the test triage of §V.8 | about 370 lines; the benchmark script loses `--run1-mark-mode`, `--field-limit-schedule`; the triage can find FULL behavior that only a GROUP test pinned |
| (b) remove RUN_INDEX and the ablation | GROUP stays | about 70 lines |
| (c) keep all | none | no change |

Example of the triage (GROUP): a test that runs one program in GROUP and in FULL and asserts the same reports keeps
its FULL half; a test that runs only GROUP changes to FULL; if the FULL reports differ from its expected values, the
case goes to the user.

### D-6. The test oracles and fixtures (R5 (b))

The oracles (`Reference.concat`, `cleanRes`, `satisfies`, `FormsReference`, ...) are about 780 main lines that only
tests run. Three of them have users in more than one module, so a move needs a shared test source set.

| Option | Removal | Effect |
| --- | --- | --- |
| (a) move to test sources (recommended; **selected by the user, 17 Dec**) | add `java-test-fixtures` to `opentaint-dataflow`; move the oracles of §V.6 (b) to `testFixtures`; the tests of `opentaint-jvm-dataflow` and `core` depend on them | the main sources hold only production code; one build change |
| (b) keep in main, mark them | a file comment "test oracle" | no build change; the production jar keeps about 780 lines that it never runs |

## Code map

| File | Change | Rule |
| --- | --- | --- |
| `ap/RestrictedInitialPolicy.kt` | `pjApplies`, `project`, `emitAdmissions`, `emitBase`; DROPPED `ea1`, `aboveImage`; `canStoreInitial.fits` | L1, L2 |
| `store/DemandStore.kt` | `lookupPrefixes` (2 sites); `initials(..., links)` | L3, L4 |
| `store/DemandResultCoverage.kt` | `InitialLinkSink`; `InitialEmissionResults(links)`, `InitialDemandResults(links)` | L4 |
| `store/FrozenDemandTrie.kt` | one comment | L1 |
| `engine/RestrictedInitialEmission.kt` | `emitRestrictedInitials(..., links)` | L4 |
| `engine/RunMethodCallServices.kt` | `PjLinkKey`, `pjLinks`, `C2Links`, `enterCallees`, `applyProjected`, `projectedParts`, `applyTarget`/`bindTarget`, `applyRecord`, `applyParts`, `savedCoverSet` (`recordsFromAbove = false`), `freeze`, `nz1Key` | L4-L7 |
| `engine/SubscriptionManager.kt` | `applyMatch` | L5 |
| `engine/ProtocolContracts.kt` | `SummaryApplier.applyProjected` (default: nothing) | L5 |
| `engine/BlockRunState.kt`, `engine/RunMethodAnalyzer.kt` | `applyProjected` routing | L5 |
| `ap/ApOps.kt` | `mayInputs` (NEW); `satisfying`, `applySummary` without the role | L5, L7, L8 |
| `ap/Summary.kt` | DROPPED `SummaryReadRole`; `satisfyingPart`, `summaryPart`, `insidePart`, `applySummaryPart`, `applyRecordLeafPart` without the role | L8 |
| `ap/EdgeApplication.kt` | `KindRule.Row(rowKind, start)`; the STAR ABOVE clauses of `callKind`, `moveKind` go | L8 |
| `ap/Reference.kt` | `satisfies` without the role (test oracle) | L8 |
| `engine/PersistedSummaryReplay.kt` | `savedInputs` (NEW), `recordsFromAbove` | L7, L8 |
| `engine/LocalRelationApplication.kt` | `applyRecord`, `matchRecordFromAbove` (NEW), `applyRecordView` with the MAY inputs | L7, L8 |
| `engine/MethodBlockRuntime.kt` | `replaySaved` reads `matchRecordFromAbove` | L7 |
| `spec/lean/ApSpec/SappImpl.lean` (NEW), `spec/lean/ApSpec.lean` | IP1-IP6 | proofs |
