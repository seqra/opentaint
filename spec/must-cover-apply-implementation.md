# Implementation proposal: rules SA, SA7, HZ and H1S

Status: **LANDED as planned**, 1 Dec 2026. FINAL proposal, 30 Nov 2026 (revision 4).
Landed: SA1, SA2, SA3, SA4, SA7, HZ, H1S (`0c9a75f00`, `4e3f0c60c`). SA2 and SA4 (the block form) were withdrawn by the
gate in `bec5416eb` (no gain over step 1; Stirling-PDF slow form in 6 of 8 launches with SA2 against 2 of 10 without
it) and returned in `e3f1d7d59` by the user decision of 1 Dec 2026: the implementation stays consistent with the plan. The Stirling-PDF
launch forms go to the next iteration (item F1). Measured in
[the landing report](../docs/reports/bidirectional-mustcover-landing-20261130.md) §6. Base: `saloed/bidirectional`, engine code = `eb36f401d`.
Formal model: [lean/ApSpec/MustCoverApply.lean](lean/ApSpec/MustCoverApply.lean) (new) and
[lean/ApSpec/HandoffLaneSubsume.lean](lean/ApSpec/HandoffLaneSubsume.lean) (existing). Shared notation:
[must-cover-rules.md](must-cover-rules.md) N.1 to N.6. Design record with the prototype measurements:
[must-cover-apply-20261130.md](../docs/design/must-cover-apply-20261130.md). Prototype: `proto/must-cover-apply-20261130`
(`af275706c`).

This proposal follows [impl-proposal-guide.md](impl-proposal-guide.md) and [proof-guide.md](proof-guide.md). The
user decisions are in §Decisions. No gap is open.

## Overview

> Four rules remove DEMAND data that a NORMAL fact already holds. SA acts in the forward run under the ZERO premise,
> one input leaf at a time. SA7 gives the identity flag of a reply to the cover that replaces it. HZ acts at the
> forward hand-off under each other premise. H1S normalizes each hand-off lane. No rule adds a coordinate, a row or
> a demand.

| Rule | Where | What it does | Runs |
|---|---|---|---|
| **SA** | each current summary application under the ZERO premise: method calls and blocks | removes the part of a current DEMAND result that the saved results of the same input leaf cover | forward, restricted |
| **SA7** | method calls, with SA | sends each cover that SA used to the next call stages, with the identity flag of the reply | forward, restricted |
| **HZ** | the hand-off read of each summary store (method root store, block port stores) | removes the part of a DEMAND row that the NORMAL rows of the same store and premise cover; not under ZERO | forward, restricted |
| **H1S** | the hand-off read, after HZ | removes the part of a row that the other rows of its lane cover by the in-layer law, in a launch-independent order | both directions, runs ≥ 2 |

Why these rules (design record §5; the prototype applied SA on each premise): SA ended OWASP at run 7 (native: run
limit, run 11). HZ removed the DEMAND rows that SA uncovered on Conductor (run 7: 27.8 s; native 1m 8s). H1S removed
the order-dependent Stirling-PDF split (fast form, 3 of 3). The reports were equal in each measured project. The
final form (SA under ZERO only, per input leaf, with SA7) is NOT measured (§Gate).

How the premises are split (user, 30 Nov): HZ covers a non-ZERO DEMAND row by the NORMAL rows of the same premise,
at the hand-off. HZ skips ZERO, because a ZERO premise does not identify the source. SA acts only where HZ does not
act, and per input leaf, so a cover always comes from the same fact as the reply.

**Parts.** Notation · Part I forward run (SA, SA7) · Part II hand-off (HZ, H1S) · Part III backward run · Inventory
of each application and storage point · Semantic scope · Code · Proofs · Tests · Gate · Blind spots · Decisions ·
Code map.

**Labels.** CURRENT: the code does this today. CHANGED: the rule replaces a CURRENT behaviour. NEW: the rule adds
this. Evidence: VERIFIED (read in the code, or measured), PROVED (Lean), ASSUMED (not proved; the reason and the
check are given). Paths are below
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/` unless stated.

## Notation

> All terms are CURRENT, except the words marked NEW. The terms agree with must-cover-rules.md N.1 to N.6.

### N.1 Facts, layers and trees

```text
pattern      base.path.tail(mark)
  tail         $              EXACT  the location base.path                                  Tail.EXACT
               [any-taint]/E  MUST   each location base.path·s that E admits                  Tail.ANY_TAINT
               *              STAR   base.path·s, s = the suffix of the premise               Tail.STAR
               [any]          MAY    some location at or below base.path (DEMAND only)        Tail.ANY
E            exclusion: a set of fields;  admits(E, s) ⇔ s = [] ∨ first(s) ∉ E
kind         TAINT (concrete mark) | FLOW (abstract mark, with a mark exclusion) | REACH
layer        NORMAL | DEMAND;  NORMAL ⊔ NORMAL = NORMAL, otherwise DEMAND
protected    nonSubsumable ≠ null. HZ: a cover needs equal protection (23 Dec 2026). SA: never covered, never a cover
tree         a TaintTree or a FlowTree: a compact form of a SET of facts, one fact per leaf
input leaf   NEW word: one leaf of an input tree, as a single-leaf tree.
             Split: annotatedLoopScalars (engine/LoopOutputRestriction.kt :60); the protection stays
```

### N.2 Runs, stores and the hand-off

```text
run k         odd k: forward; even k: backward; k > 1: restricted (the starts follow the demand of run k−1)
premise       InitialAp (one pattern) | PremiseSet (ND) | ZERO
row           (owner, scope, exit, premise) → conclusion, layer
store         RunSummaryStore of one (owner, scope, exit):
                method root store   BlockRunState.summaries (engine/BlockRunState.kt :52)
                block port store    BlockRunState.portSummaries.at(exit) (:57)
store law T3  a store never compares a row of one layer with a row of the other layer
record        a NORMAL InitialAp row of an earlier run (store/RecordStore.kt persistOne :250)
hand-off(k)   the DEMAND rows, target rows, seeds and capture trees that run k gives to run k+1
                runs ≥ 2: toCompacted (driver/HandOff.kt :44); the mark mode is always FULL there
                          (engine/RunConfig.kt :46), so toCompacted is the only hand-off of runs ≥ 2 (VERIFIED)
                run 1:    toBackward (:116)
lane          (store, premise, base, layer, protection class): the TAINT rows that H1S compares
```

### N.3 Offers, results and cover points

```text
offer           one input at an application point
                  method: (callee, callerRef, actual)    Subscription; callerRef = (caller, premise, layer, call, stage)
                  block:  (link, input)                   the input that BlockSummaryLinks delivers
saved result    a result of a record at the offer
                  method: replayPersistedSummaries (engine/PersistedSummaryReplay.kt), called from enterCallees :347
                  block:  MethodBlockRuntime.replaySaved :430
current result  a result of a publication of this run at the offer
                  method: RunMethodCallServices.applySummary :393 → applyParts :631
                  block:  BlockSummaryLinks.deliver :202 → LocalRelationApplication.applyMatched :48
cover point     NEW word: the point where a current result meets the saved results of the same input leaf
                  method: the resume point of the call, before the return stages
                  block:  parent.addCompletion(child, completion exit, link.original), after the loop restriction
identity flag   PlanFact.identityCandidate: true for the identity part of a NORMAL summary
                  (summaryParts, RunMethodCallServices :649; recordLeafIdentity for record views);
                  a DEMAND conclusion has no identity part
ALIASES guard   Guard.MemoryEffect (interp/CallPlan.kt :36): admits(identity, layer) = layer == DEMAND || !identity;
                  set on the ALIASES stage (opentaint-jvm-dataflow …/JIRCallPlanBuilder.kt :139),
                  tested in RunMethodCallServices.applyStage :135
```

### N.4 The two cover relations

In-layer law (CURRENT store law, `TaintGroup.subtractSubsumed`, ap/Groups.kt :372-388). A coordinate is (the header
(t, E) of its tree, path p, kind exact or any, mark). `y ⪰ x` for the same mark when:

| Row | y | x | Path |
|---|---|---|---|
| R1 | exact | exact | the same path |
| R2, R3 | any, t = MAY | each kind | x at or below y |
| R4 | any, t ∈ {MUST, STAR} | any, the same t | the same path, E_y ⊆ E_x |
| R5 | any, t = MUST | any, t = MUST | x strictly below y, admits(E_y, first step) |

Cross-layer cover N.6 (`covers(n, d)`: a NORMAL leaf n covers a DEMAND leaf d of the same base, with equal protection
flags in HZ; in SA neither is protected):

```text
TAINT, the same concrete mark:
  n = p.[any-taint]/E :  d strictly below p with admits(E, first step), each tail
                         d = p.$
                         d = p.tail/E' with tail ∈ {[any-taint], [any], *} and E ⊆ E'   (E' = ∅ for [any])
  n = p.$             :  d = p.$
FLOW, markExclusion(n) ⊆ markExclusion(d):
  n = p.[any-taint]/E :  d at p, each tail, if E ⊆ exclusion(d);   d strictly below p if admits(E, first step)
  n = p.$ or p.*/E    :  d at p with the same tail, if E ⊆ exclusion(d)
remaining(d, C)          the part of tree d that no leaf of the trees C covers; null = all is covered;
                         REACH and trees with mixed protection are never covered
```

The difference that matters: in one layer, a MUST does not absorb a MAY leaf or an EXACT leaf below it (R5 needs
MUST on both sides). Across layers, a NORMAL MUST covers each DEMAND leaf below it. So `x.MUST` (NORMAL) and
`x.f.[any]` (DEMAND) stay side by side in the run (T3). The four rules apply the cross-layer cover at selected points
only.

## Part I. Forward run

> The forward restricted run changes at the cover points under the ZERO premise (SA), and at the ALIASES stage for
> the covers that SA used (SA7). Run 1 and the backward runs do not change.

### I.1 CURRENT behaviour

| # | Behaviour | Code |
|---|---|---|
| F1 | At each method offer, saved replay applies the records before the offer subscribes. Saved results resume in the caller first. | `enterCallees` :347 |
| F2 | A current publication applies to each subscribed input (the union of the offers of one subscription). NORMAL and DEMAND results resume side by side. Calls inside block scopes use the same code. | `applySummary` :393; `BlockRunState.applySummary` :1007 delegates to it |
| F3 | At each block offer, the block saved replay applies the scoped records before the input is stored. All three offer sites do this. | `offerChild` :358 → :376; `offerStaticAnswer` :387 → :388; root-exit entry :665 → :668 |
| F4 | A current block row applies to each stored input of its link (the fresh part at the offer, the union at a later publication). | `BlockSummaryLinks.offer` :83, `publish` :119, `deliver` :202 |
| F5 | A block value passes the field bound and the loop restriction, then goes to the parent completion. The restriction checks each single-leaf scalar; a value whose row does not grow bypasses it. | `MethodBlockRuntime.onApplied` :494; `LoopOutputRestriction.restrictWithCertificate` :135 |
| F6 | The ALIASES guard stops a NORMAL identity result and passes each DEMAND result. | `applyStage` :135 |

### I.2 Rule SA

| # | Status | Rule |
|---|---|---|
| SA1 | CHANGED (F2) | Method. Condition: a forward restricted run; the offer is not ZERO-only; the caller premise `part.ref.premise` is ZERO; the publication premise is `InitialAp`; its conclusion is DEMAND. Then the publication applies to each input leaf `a` of `part.added` separately. Each result `d` of `a` that is a DEMAND TAINT tree and is not protected becomes `remaining(d, C_a)`, with `C_a` from SA3. A null remainder removes `d`. If `C_a` is empty for each leaf, the CURRENT application on the whole input stays. |
| SA2 | CHANGED (F4) | Block. Condition: a forward restricted run; `link.original` is ZERO; the row premise is `InitialAp`; the row conclusion is DEMAND. Then the row applies to each input leaf `a` of the matched input separately. Each value passes the bound and the restriction (CURRENT) and gives `kept`. If `kept` is a DEMAND TAINT tree and is not protected, it becomes `remaining(kept, C_a)` before `parent.addCompletion`, with `C_a` from SA4. A null remainder adds no completion. If `C_a` is empty for each leaf, the CURRENT application on the whole input stays. |
| SA3 | NEW | Method cover set of a leaf `a`: the TAINT results that are not protected and that saved replay gives for `(callee, callerRef, a)`, without the pending-demotion lanes, each with the layer NORMAL. A scratch replay into a list (the same calls as F1, no resume), once per `(callee, callerRef, a)` per run. |
| SA4 | NEW | Block cover set of `(link, a, exit)`: the values of a scratch replay of the saved block records of `link.child` on `a` (the same calls as `replaySaved`) at that exit, TAINT and not protected, with the row gate off (`needsGate == false`, or the child is not a loop, or `exit.ordinal < 0`), after the field bound, each with the layer NORMAL. Once per `(link, a, exit)` per run. The scratch replay makes no target, no mark request and no prepared exit. |
| SA5 | CURRENT | No change for: a non-ZERO caller premise or link premise (HZ acts on its rows at the hand-off); NORMAL results; FLOW and REACH results; `PremiseSet` results; saved results; targets; static summaries; predefined call-stage edges; run 1; the backward runs. |
| SA6 | ASSUMED (INV-R), see §Proofs | Each cover in `C_a` is in the fact set at the cover point. Method: F1 resumes the saved results before each current result (order VERIFIED). Block: F3 replays before the input is stored (VERIFIED, all three sites), and a gate-off cover bypasses the restriction (VERIFIED, F5), so it gets to the same completion as `kept`. |

A DEMAND saved result is used with the layer NORMAL: it is a result of a NORMAL record at the same cover point, and
its DEMAND layer comes only from the DEMAND input (design record §7, finding 3). A cover with the gate on is not
used: the restriction can drop it (an empty observation) while `kept` passes.

Why the two cover points are different: at a method, the cover point is before the return stages, so the current
results and the scratch results have the same form (`applyParts`). At a block, the loop restriction can drop or cut
a value before the completion. So SA4 takes only gate-off covers, and SA2 compares at the completion, after the
restriction.

Why a scratch replay, and not the values that are at the completion: the scratch cover set is a function of the leaf.
A cover set that is read from the completion depends on the order of the offers and the deliveries (a later delivery
sees more covers). Such an order gave the launch-dependent Stirling-PDF split (design record §4).

### I.3 Rule SA7

> The identity test of an arriving summary also applies to the facts that SA puts in place of its reply.

| # | Status | Rule |
|---|---|---|
| SA7 | NEW | Method. Order (user, 30 Nov): (1) a summary arrives; (2) its identity test is computed (`summaryParts`; for a DEMAND conclusion: false); (3) it applies to the caller fact, per input leaf (SA1); (4) MUST subsumption with `C_a`: the effective facts are the remaining part of each reply and each cover that removed a part of it; (5) the effective facts go to the next call stages, the ALIASES stage included, with the identity flag of step 2. Only one case changes: a cover with `identityCandidate == true` and the layer NORMAL. Saved replay resumed it once with the flag true, so the guard stopped it. In step 5 it goes with the flag false. Once per `(callee, callerRef, a, cover)` per run. Blocks have no memory-effect guard (VERIFIED: no guard in `LocalRelationApplication`, `BlockSummaryLinks`, `MethodBlockRuntime`), so SA7 is for methods only. |

A non-identity cover does not need step 5: saved replay resumed it with the flag false, so it passed the guard.

### I.4 Examples

Per input leaf (user decision D4). Tests T7 and T8; Lean `Vec.leafA_removed`, `Vec.leafB_kept`,
`Vec.merged_loses_pair`.

```java
Box m = c1 ? source1() : wrapF(source2());     // leaf A = m.[any-taint] (source 1), leaf B = m.f.$ (source 2)
Box r = pass(m);                               // one input tree {A, B}; caller premise ZERO
sink(r.g);
Box pass(Box x) {
    if (c2) return x;                                // record R1: arg0.* -> ret.*  (a copy)
    Box t = new Box(); t.g = wrapH(x.f); return t;   // current R2: arg0.f.* -> ret.g.[any] (DEMAND)
}
```

| Leaf | `C_a` (R1 on the leaf) | Reply (R2 on the leaf) | SA | Route to `sink(r.g)` |
|---|---|---|---|---|
| A `m.MUST` | `r.MUST` | `r.g.MAY` | removed | source 1, through `r.MUST` |
| B `m.f.$` | `r.f.$` | `r.g.MAY` | kept | source 2, through the reply |

The prototype replayed the covers on the whole input, so `r.MUST` also removed the reply of B. Per leaf, this
cannot occur.

SA7 (user decision D3). Test T10; Lean `Vec.sa7_native`, `Vec.sa7_more`.

```java
Box x = source();   // ZERO premise; x.MUST is NORMAL
Box y = x;          // y aliases x
write(x);           // the callee writes x.g: current reply x.g.MAY (DEMAND); saved record arg0 -> arg0.MUST (identity)
sink(y.g);
```

| | After the call | After ALIASES |
|---|---|---|
| native | `x.MUST` (identity, stopped), `x.g.MAY` (DEMAND) | `y.g.MAY` (DEMAND) |
| SA + SA7 | `x.MUST` (the effective fact of the reply, flag false) | `y.MUST` (NORMAL) |

### I.5 What the forward run gets

```text
native   D facts at a cover point = in-layer normal form of {current D results} ∪ {saved D results}
SA       D facts at a cover point = in-layer normal form of {remaining(d, C_a) | d current D result of leaf a}
                                    ∪ {saved D results};   C_a ⊆ the facts at the point (INV-R)
SA7      the ALIASES stage also gets each cover that SA used, as a non-identity fact
```

SA can uncover finer DEMAND facts: a removed coarse result no longer absorbs, in its layer, the finer DEMAND results
of other offers (Lean `Vec.sa_alone`). On Conductor this occurred under a non-ZERO premise (`var(3).MUST`, design
record §3). SA does not act there now, and HZ removes such rows. Under ZERO, HZ does not remove them (risk R2,
§Gate).

## Part II. The hand-off

> The hand-off read of each store changes: HZ first, then H1S. The stores keep each row (T3), so the run does not
> change.

### II.1 CURRENT behaviour

| # | Behaviour | Code |
|---|---|---|
| H0a | `demandEdges(direction)` gives the rows that `selectedForHandoff` selects: DEMAND rows, each `PremiseSet` row, backward ZERO rows. | `store/RunSummaries.kt` :29; `ap/Demand.kt` :136 |
| H0b | `toCompacted` reads the root store and each block port store of each method. | `driver/HandOff.kt` :51, :61 |
| H0c | A root-scope row goes to `summaries`; a block-scope row goes to `portSummaries.at(exit)`. | `engine/BlockRunState.kt` :959 |

### II.2 Rule HZ

| # | Status | Rule |
|---|---|---|
| HZ1 | CHANGED (H0a) | A forward restricted run. For each DEMAND row `(premise, d)` of a store, with `premise` an `InitialAp` that is not ZERO, and `d` not REACH: give `remaining(d, N)`, with `N` = the NORMAL rows of the same store and premise (`borrow(premise)`). A protected `d` takes only the protected leaves of `N`; an unprotected `d` takes only unprotected trees; a `d` with mixed protection stays (changed 23 Dec 2026, see below). A null remainder leaves the row out. TAINT rows and FLOW rows. The root store and each block port store. |
| HZ2 | CURRENT | The store keeps each row. ZERO rows, `PremiseSet` rows, NORMAL rows, targets, seeds and capture trees do not change. Run 1 and the backward runs do not change. |

HZ and the per-leaf view: the input of a summary row is one fact, its premise. All conclusion leaves of one premise
come from that fact, so HZ compares them without a split. Under ZERO, the input is not one fact (many sources). HZ
skips ZERO, and SA works per leaf there. HZ is rule H1 of HTP (must-cover-rules.md §I.4.1) without the ZERO premise.

**Protected rows (23 Dec 2026).** The landed HZ of 1 Dec did not compare protected rows. Protection keeps a TAINT row
beside a FLOW row that excludes its mark, so it says nothing against a NORMAL row of the same mark with the same flag
([ap.md](ap.md): subsumption uses equal protection flags). Without this comparison an acyclic program does not converge
after RT1 (any-kinds §4.7):

```java
// rule: AssignMark(markT, result) if ContainsMark(markT, this.[*])  on toString(): the reset protects ret.c.*(markT)
static String wrap(String x) { return new StringBuilder(x).toString(); }
static String mid(String x) { return wrap(x); }
```

| Row of `mid` after F3 | Hand-off before | Hand-off now |
|---|---|---|
| `x.[any-taint](markT) → ret.c.[any-taint](markT)` N, protected (the must start of `wrap`) | — | — |
| `x.[any-taint](markT) → ret.c.[any-taint](markT)` D, protected (the RT1 start `x.c.*` of `wrap`) | demanded again in each round, up to the run limit | covered; the analysis ends |

Test: `ResetHandoffConvergenceTest`. Real case: `Thing2#doSomething` of OWASP Benchmark, 48 methods.

### II.3 Rule H1S

| # | Status | Rule |
|---|---|---|
| H1S1 | CHANGED (H0b) | Runs ≥ 2, both directions, in `toCompacted`, after HZ. For each store, group the TAINT rows of `demandEdges` by lane (premise, base, layer, protection class). For a lane with two or more rows: sort the rows by the order key (tail, the sorted exclusion, the sorted `HandoffServiceKeys.order` of the leaves). Then remove from each row the coordinates that the other current rows cover by the in-layer law (§N.4). Repeat until no row changes. Rows are not merged. The output keeps the store order. |
| H1S2 | CURRENT | No change for FLOW rows, REACH rows, trees with mixed protection, and lanes with one row. |

H1S uses only the CURRENT in-layer law. It adds no relation. The store applies the same law at insertion, but it
does not compare the rows that it keeps in its two parts (diagonal relations and scalar groups). H1S compares them
once, in an order that does not depend on the launch (Stirling record of 26 Nov, §5.6).

## Part III. Backward run

> CURRENT. No rule changes the backward run. It reads a smaller hand-off: HZ removes covered DEMAND rows, H1S removes
> lane-covered coordinates, and SA removes the DEMAND rows, targets and seeds that the removed results would make.
> H1S also normalizes the backward hand-off, which the next forward run reads.

## Inventory: each summary application and storage point

> Each point where the engine applies, stores, saves or hands off a summary, and the rule that acts there.

| Id | Point | Code | Scope | Rule | Reason |
|---|---|---|---|---|---|
| A1 | current method publication, `InitialAp` | `applySummary` :393 → `applyParts` :631 | method calls, also inside block scopes (`BlockRunState.applySummary` :1007) | **SA1, SA7** (ZERO caller premise) | the reply meets the saved results of the same leaf |
| A1g | ALIASES stage guard | `applyStage` :135 | method | input of SA7; the guard is CURRENT | SA7 changes only the flag of a used cover |
| A1n | current method publication, `PremiseSet` | `ndMatch` :661 → `applyCombination` :686 | method | none | an ND reply joins several offers; there is no one leaf |
| A2 | target rows (current, ND) | `applyTarget` :494 | method | none | a target is not a fact |
| A3 | saved method records | `replayPersistedSummaries` → `applyRecord` :566, `applyRecordView` :586 | method | cover source (SA3) | the saved results are the covers |
| A4 | saved `NormalTarget`s | `enterCallees` :348 | method | none | targets |
| A5 | static summaries | `applyStaticSummary` :415 | method | none | run 1 is not restricted |
| A6 | predefined call-stage edges | `applyStage` :113 | method | none | no record, no saved result |
| B1 | current block row, `InitialAp` | `deliver` :202 → `applyMatched` :48 → `onData` :484 → `onApplied` :494 | block | **SA2** (ZERO link premise) | the value meets the saved values of the same leaf at the completion |
| B1n | current block row, `PremiseSet` | `NdSummaryJoin` → `applyCombination` :102 | block | none | as A1n |
| B2 | block targets | `publishTargets` :136, `deliverTarget` :234 | block | none | targets |
| B3 | saved block records | `replaySaved` :430 → `applySaved` :456, `applySavedView` :465 | block | cover source (SA4) | the saved results are the covers |
| B4 | loop consumer observation | `LoopConsumerObservation.observe` :64 | block | none | it publishes nothing |
| S1 | path-edge store | `ScopedEdgeStore.addPacket` (store/MethodEdges.kt :103) | both | none | T3 stays in the run |
| S2 | summary publication | `retainSummary` :913 → `RunSummaryStore.addAdmittedAll` | both | none | a cover at publication gave no gain (29 Nov, rule MS point P); T3 stays |
| S3 | records | `IterationDriver` barrier :215-216 → `persistOne` :250 | both | none | records hold NORMAL rows only |
| H1 | hand-off read, root store | `toCompacted` :51 → `demandEdges` | method | **HZ1, H1S1** | the final rows of one store and premise |
| H2 | hand-off read, block port stores | `toCompacted` :61 → `demandEdges` | block | **HZ1, H1S1** | as H1 |
| H3 | run-1 hand-off | `toBackward` :116 (root :97, blocks :180 → `BlockHandOff` :34) | both | none | run 1 is not restricted; HZ is off there (`handoffCover` = forward and restricted) |

## Semantic scope

> The selected major changes, the behaviour that stays, and the hidden-change check of proof-guide.md.

| Change | CURRENT | NEW | Affected invariants and proofs |
|---|---|---|---|
| SA | each current DEMAND result gets to the caller or the parent | under the ZERO premise, per input leaf, a DEMAND result that the saved results of the same leaf cover is removed or reduced | T3 stays (the stores do not change); INV-R is new; the run is not the native fixpoint on DEMAND facts; P.2, P.3, P.10 |
| SA7 | a NORMAL identity result never passes ALIASES | a NORMAL identity cover that SA used passes it once | the input of the ALIASES guard; new NORMAL alias facts (B2); P.9 |
| HZ | each DEMAND row is handed off | a row that the same-premise NORMAL rows of its store cover is left out (not ZERO) | the demand census; the end test `NO_DEMAND_EDGE`; P.4, P.5 |
| H1S | the rows of one lane in the two store parts are not compared | the lane is normalized in a fixed order | as HZ; P.6, P.8, P.11 |

Unchanged: NORMAL facts and rows; records; targets and their propagation; seeds; capture trees; reports; run 1; the
backward run; ND joins; field transfer; premise matching (`satisfying`); the layer join; the identity rule of
`summaryParts`; the field limit and the loop restriction.

Hidden-change check:

| Item | Result |
|---|---|
| Representation | no new fact shape: SA keeps a part of a CURRENT result; SA7 resumes a CURRENT result again; HZ and H1S keep parts of CURRENT rows |
| Condition rewrite | SA uses `remaining` (N.6) and the CURRENT leaf split; SA7 changes one input of the CURRENT guard, not the guard |
| Field transfer, premise matching | no change: SA and SA7 call `applyParts`, `applyMatched` and saved replay as they are |
| Layers | no change: a cover has the layer NORMAL only inside `remaining`; it resumes with its own layer |
| Source/sink | a sink that a removed result reaches, its cover reaches (P.3); each (source, location) pair stays, per leaf (P.10). SA7 can make a NORMAL alias fact where native makes a DEMAND one (B2) |
| Data-class equality and hashing | no data class changes (`PlanFact`, `Publication`, `Record`, `LocalLink`, `CallerRef`). New memo keys only: `Triple(callee, callerRef, leaf)` and `Triple(link, leaf, exit)`, with value equality; the cover set is a function of the key in a run (the records do not change in a run). `SavedCover.reEmitted` is the state of one memo entry. No report count depends on them |

## Code

> The landed form: no flag, no counter, no trace. The prototype functions are ported without their counters.

### C1. The cover relation (NEW file `store/CrossLayerCover.kt`)

Port of `crossLayerRemaining`, `crossLayerRemainingFlow` and `crossLayerRemainingAny` (`af275706c`
store/CrossLayerCover.kt :144-188), without the counters above them:

```kotlin
/** N.6, TAINT: the part of the DEMAND tree [d] that no NORMAL tree of [covers] covers; null when all is covered. */
internal fun crossLayerRemaining(m: ApManager, d: TaintTree, covers: Sequence<Facts>): TaintTree? {
    check(d.layer == Layer.DEMAND)
    val alg = m.taintAlg
    var remaining = d.root
    for (n in covers) {
        m.cancellation.checkpoint()
        if (n !is TaintTree || n.layer != Layer.NORMAL || n.base != d.base) continue
        if (n.nonSubsumable != null || d.nonSubsumable != null) continue
        val must = n.anyTail == Tail.ANY_TAINT
        val atAny = must && n.exclusion.isSubsetOf(d.exclusion)
        remaining = alg.subtract(remaining, n.root, TaintLeaves.EMPTY,
            at = { alg.leaves(if (must) it.exact + it.any else it.exact, if (atAny) it.any else MarkSet.EMPTY) },
            below = { alg.leaves(if (must) it.any else MarkSet.EMPTY, if (must) it.any else MarkSet.EMPTY) },
            admits = n.exclusion::admits, cancellation = m.cancellation) ?: return null
    }
    return if (remaining === d.root) d else d.withRoot(remaining)
}

/** N.6, FLOW. */
internal fun crossLayerRemainingFlow(m: ApManager, d: FlowTree, covers: Sequence<Facts>): FlowTree? {
    check(d.layer == Layer.DEMAND)
    var root = d.root
    for (n in covers) {
        m.cancellation.checkpoint()
        if (n !is FlowTree || n.layer != Layer.NORMAL || n.base != d.base) continue
        if (!n.markExclusion.isSubsetOf(d.markExclusion)) continue
        val atOk = when (n.tail) {
            Tail.ANY_TAINT -> n.exclusion.isSubsetOf(d.exclusion)
            Tail.EXACT -> d.tail == Tail.EXACT && n.exclusion.isSubsetOf(d.exclusion)
            Tail.STAR -> d.tail == Tail.STAR && n.exclusion.isSubsetOf(d.exclusion)
            Tail.ANY -> false
        }
        val belowOk = n.tail == Tail.ANY_TAINT
        root = FlowAlgebra.subtract(root, n.root, FlowLeaf.NONE,
            at = { if (atOk) it else FlowLeaf.NONE },
            below = { if (belowOk) it else FlowLeaf.NONE },
            admits = n.exclusion::admits, cancellation = m.cancellation) ?: return null
    }
    return if (root === d.root) d else d.withRoot(root)
}

/** One entry for both kinds; protected TAINT trees and REACH stay. */
internal fun crossLayerRemainingAny(m: ApManager, d: Facts, covers: Sequence<Facts>): Facts? = when (d) {
    is TaintTree -> if (d.nonSubsumable != null) d else crossLayerRemaining(m, d, covers)
    is FlowTree -> crossLayerRemainingFlow(m, d, covers)
    is Reach -> d
}
```

`remaining === d.root` means "nothing removed". The CURRENT in-layer law uses the same identity test
(`TaintGroup.subtractSubsumed`, ap/Groups.kt :388).

### C2. SA and SA7 at method offers (`engine/RunMethodCallServices.kt`)

```kotlin
// Per run (the services object lives for one run). Key: (callee, callerRef, ONE input leaf).
private val savedCovers = HashMap<Triple<MethodKey, CallerRef, Facts>, List<SavedCover>>()

/** A cover of one leaf: the planned fact as saved replay resumed it, and its NORMAL view. */
private class SavedCover(val origin: PlanFact, val facts: TaintTree) {
    var reEmitted = false                       // SA7 sent it as an effective fact in this run
    val identityNormal get() = origin.identityCandidate == true && origin.facts.layer == Layer.NORMAL
}

// applySummary, InitialAp branch (CHANGED: SA1)
is InitialAp -> {
    val results = ArrayList<PlanFact>()
    if (part.zeroOnly) { /* CURRENT */ }
    else if (saOffer(part) && pub.conclusion.layer == Layer.DEMAND) applyPerLeaf(part, premise, pub.conclusion, results)
    else applyParts(part, premise, pub.conclusion, results)                                  // CURRENT
    resumeCallees(part.ref, results)                                                         // CURRENT
}

private fun saOffer(part: Subscription): Boolean {
    val core = active()
    return core.forward && core.config.restricted && !part.zeroOnly && part.ref.premise.isZero
}

/** SA1: one application per input leaf; the covers of the same leaf only. */
private fun applyPerLeaf(part: Subscription, premise: InitialAp, conclusion: Facts, results: MutableList<PlanFact>) {
    val core = active()
    val leaves = annotatedLoopScalars(core.ops, part.added).toList()
    val covers = leaves.map { savedCoverSet(part.copy(added = it)) }
    if (covers.all { it.isEmpty() }) { applyParts(part, premise, conclusion, results); return }   // O1: CURRENT
    for ((leaf, leafCovers) in leaves.zip(covers)) {
        val replies = ArrayList<PlanFact>()
        applyParts(part.copy(added = leaf), premise, conclusion, replies)
        if (leafCovers.isNotEmpty()) coverReplies(replies, leafCovers)
        results += replies
    }
}

/** SA1 step 4 and SA7 step 5. */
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
        for (c in covers) if (c.identityNormal && !c.reEmitted &&
            crossLayerRemaining(core.ap, d, sequenceOf(c.facts)) !== d) {     // c removed a part of d
            c.reEmitted = true                                                // O3
            effective += c.origin.copy(identityCandidate = false)             // the flag of d (DEMAND: false)
        }
    }
    results += effective
}

/** SA3: a scratch replay of the saved records on one input leaf; definite lanes only; no resume. */
private fun savedCoverSet(leafPart: Subscription): List<SavedCover> =
    savedCovers.getOrPut(Triple(leafPart.callee, leafPart.ref, leafPart.added)) {          // O2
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

`savedCoverSet` calls the same functions as `applyRecord` :566 and `applyRecordView` :586, into a list. The pending
lanes are left out: their results resume later with a demotion (`resumeCallees(…, pendingDemotion = true)`), so they
are not facts at the cover point. The effective fact of SA7 is a fact that saved replay already resumed, so each
stage before ALIASES gives facts that the stores already hold; only the ALIASES stage does new work.

### C3. SA at block offers (`engine/BlockSummaryLinks.kt`, `engine/MethodBlockRuntime.kt`)

```kotlin
// BlockSummaryLinks gets `coverSet: ((LocalLink, Facts, PortId) -> List<TaintTree>)?` from the runtime;
// null when the run is not forward restricted.

// BlockSummaryLinks.deliver, InitialAp branch (CHANGED: SA2)
is InitialAp -> {
    val covers = coverSet.takeIf { scalar.layer == Layer.DEMAND && input.link.original.isZero }
    val leaves = covers?.let { annotatedLoopScalars(ops, matchedInput).toList() }
    if (leaves == null || leaves.all { covers(input.link, it, exit).isEmpty() })
        application.applyMatched(matchedInput, input.link.original, premise, scalar,
            output(input, exit, premise, geometry, coverLeaf = null))                         // CURRENT, O1
    else for (leaf in leaves)
        application.applyMatched(leaf, input.link.original, premise, scalar,
            output(input, exit, premise, geometry, coverLeaf = leaf))
}
// output(…).data(original, value) = data(input.link, exit, row, geometry, original, value, coverLeaf)
// PremiseSet rows and saved values: coverLeaf = null.

// MethodBlockRuntime: onData and onApplied take `coverLeaf: Facts?`.
private val savedCovers = HashMap<Triple<LocalLink, Facts, PortId>, List<TaintTree>>()     // per run, O2

// onApplied, in `for (kept in values)`, before parent.addCompletion (CHANGED: SA2)
val value = if (coverLeaf != null && kept is TaintTree && kept.layer == Layer.DEMAND && kept.nonSubsumable == null)
    crossLayerRemaining(ap, kept, savedCoverSet(link, coverLeaf, exit).asSequence()) ?: continue
else kept
val fresh = parent.addCompletion(child.id, completionExit, original, value)                // CURRENT from here

/** SA4: the saved block records of link.child on one input leaf; the gate-off values of `exit`, bounded. */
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
                    val gate = rowGate(record.premise, ops.leaves(scalar).single())          // as onData :492
                    application.applyMatchedRecord(lanes, link.original,
                        Record(key, record.direction, record.premise, scalar), collector { take(it, gate) })
                }
            } else selected.forEachReversedAt(leaf, ops) { view, protected ->
                application.applyRecordView(leaf, link.original, view, protected,
                    collector { take(it, viewGate(view)) })                                   // as applySavedView :475
            }
        }
        out
    }
// collector { }: a LocalRelationOut whose data() calls the block; target() and markRequest() do nothing.
// rowGate(premise, geometry) = !premise.isZero && loopSummaryGrows(premise, geometry)                 (CURRENT :492)
// viewGate(view) = view.premise.fact.base != AccessPathBase.Zero &&
//                  loopFieldLength(Pattern(view.result.fact, view.result.exclusion)) > loopFieldLength(view.premise)
//                                                                                                     (CURRENT :475)
// onData, applySavedView and savedCoverSet call the same two functions, so the gates stay equal.
```

SA2 acts only on rows with a DEMAND conclusion, as SA1 acts only on publications with a DEMAND conclusion. The
`Facts` keys use value equality, as the method memo.

### C4. HZ (`store/RunSummaries.kt`, `engine/BlockRunState.kt`)

```kotlin
class RunSummaryStore(private val m: ApManager, flowBacked: Boolean = false,
                      private val handoffCover: Boolean = false) {                       // NEW parameter
    fun demandEdges(direction: Direction): Sequence<Pair<PremiseKey, Facts>> {
        val selected = all().filter { (p, f) -> selectedForHandoff(p, f.layer, direction) }   // CURRENT
        if (!handoffCover) return selected
        return selected.mapNotNull { (premise, facts) ->
            // HZ2: ZERO rows, PremiseSet rows, NORMAL rows and REACH rows do not change.
            if (facts.layer != Layer.DEMAND || facts is Reach || premise !is InitialAp || premise.isZero)
                return@mapNotNull premise to facts
            val normals = borrow(premise).filter { it.layer == Layer.NORMAL }.toList()
            crossLayerRemainingAny(m, facts, normals.asSequence())?.let { premise to it }
        }
    }
}

class PortSummaryStores(private val m: ApManager, private val flowBacked: Boolean = false,
                        private val handoffCover: Boolean = false) {                     // NEW parameter
    fun at(exit: PortId): RunSummaryStore =
        byExit.getOrPut(exit) { RunSummaryStore(m, flowBacked, handoffCover) }           // CHANGED
}

// BlockRunState :52 and :57 (CHANGED):
private val handoffCover = forward && port.config.restricted
val summaries = RunSummaryStore(ap, flowBacked = true, handoffCover = handoffCover)
internal val portSummaries = PortSummaryStores(ap, flowBacked = true, handoffCover = handoffCover)
```

`borrow(premise)` is the CURRENT view of the rows of one premise (`RunSummaries.kt` :51). `toList()` takes the NORMAL
rows before the sequence goes on, as the `borrow` contract asks.

### C5. H1S (`ap/Groups.kt`, NEW file `driver/HandoffLaneNormalization.kt`, `driver/HandOff.kt`)

Port of the prototype `subsumeTaintLane` (`af275706c` ap/Groups.kt :399) and `ProtoHandoffSubsume.applyTimed`,
without the flag, the counters and the trace.

```kotlin
/** ap/Groups.kt (NEW): the removal half of the TaintGroup law on one lane, rows R1-R5 of §N.4.
 *  [ordered] is in the launch-independent order; the result is aligned with it; null = a removed row. */
internal fun subsumeTaintLane(m: ApManager, ordered: List<TaintTree>): List<TaintTree?> {
    if (ordered.size < 2) return ordered
    val alg = m.taintAlg
    val interner = TrieInterner<TaintLeaves>(m.softRefs, m.cancellation)
    fun covered(t: TaintTree, others: List<TaintTree>): TaintTree? {
        var remaining = t.root
        for (stored in others) {
            m.cancellation.checkpoint()
            val may = stored.anyTail == Tail.ANY
            val star = stored.anyTail == Tail.STAR
            val coversAny = may || stored.anyTail == t.anyTail
            val atAny = coversAny && (may || stored.exclusion.isSubsetOf(t.exclusion))
            remaining = alg.subtract(remaining, stored.root, TaintLeaves.EMPTY,
                at = { alg.leaves(if (may) it.exact + it.any else it.exact, if (atAny) it.any else MarkSet.EMPTY) },
                below = { alg.leaves(if (may) it.any else MarkSet.EMPTY, if (coversAny && !star) it.any else MarkSet.EMPTY) },
                admits = stored.exclusion::admits, cancellation = m.cancellation) ?: return null
        }
        if (remaining === t.root) return t
        val owned = interner.internIfRequired(remaining)
        return admittedTree(m, t, owned, if (t.protectionClass()) owned else null)
    }
    val list = ArrayList<TaintTree?>(ordered)
    while (true) {
        var changed = false
        for (i in list.indices) {
            val old = list[i] ?: continue
            val kept = covered(old, list.filterIndexed { index, it -> index != i && it != null }.map { it!! })
            if (kept == null) { list[i] = null; changed = true }
            else if (kept.root != old.root) { list[i] = kept; changed = true }
        }
        if (!changed) return list
    }
}

/** driver/HandoffLaneNormalization.kt (NEW). */
internal class HandoffLaneNormalization(private val ap: ApManager, private val keys: HandoffServiceKeys) {
    private data class Lane(val base: AccessPathBase, val layer: Layer, val protected: Boolean)
    private val ops = ApOps(ap)

    fun normalize(edges: Sequence<Pair<PremiseKey, Facts>>): List<Pair<PremiseKey, Facts>> {
        val list = edges.toMutableList<Pair<PremiseKey, Facts>?>()
        val lanes = IdentityHashMap<PremiseKey, LinkedHashMap<Lane, ArrayList<Int>>>()
        for ((index, edge) in list.withIndex()) {
            ap.cancellation.checkpoint()
            val (premise, facts) = edge!!
            val t = facts as? TaintTree ?: continue
            if (t.nonSubsumable != null && t.nonSubsumable != t.root) continue               // mixed protection
            lanes.getOrPut(premise, ::LinkedHashMap)
                .getOrPut(Lane(t.base, t.layer, t.nonSubsumable != null), ::ArrayList) += index
        }
        for (byLane in lanes.values) for (members in byLane.values) {
            if (members.size < 2) continue                                                    // O4
            val ordered = members.sortedBy { orderKey(list[it]!!.second as TaintTree) }
            val kept = subsumeTaintLane(ap, ordered.map { list[it]!!.second as TaintTree })
            for ((position, index) in ordered.withIndex()) {
                val value = kept[position]
                val old = list[index]!!
                if (value == null) list[index] = null
                else if (value !== old.second) list[index] = old.first to value
            }
        }
        return list.filterNotNull()                                                           // the store order
    }

    /** Launch-independent order: the header, then the sorted decoded leaves. */
    private fun orderKey(t: TaintTree): String = t.anyTail.name + "|" + when (val e = t.exclusion) {
        ExclusionSet.Empty -> ""
        is ExclusionSet.Concrete -> e.ids.map { ap.accessors.accessor(it).toString() }.sorted().joinToString(",")
    } + "|" + ops.leaves(t).map { p: Pattern -> keys.order(p) }.sorted().joinToString("")
}

// driver/HandOff.kt toCompacted (CHANGED: H1S1); HZ is inside demandEdges.
val lanes = HandoffLaneNormalization(shared.ap, HandoffServiceKeys(shared.ap))
for ((premise, facts) in lanes.normalize(actor.summaries.demandEdges(config.direction))) { /* CURRENT body :51 */ }
for ((producer, store) in actor.blockSummaries())
    for ((premise, facts) in lanes.normalize(store.demandEdges(config.direction))) { /* CURRENT body :61 */ }
```

The lanes of one store are disjoint, so the iteration order of the `IdentityHashMap` does not change the result.
The store gives one premise object for each premise group, so the identity key groups the rows of one premise.

## Proofs

> Lean 4 (v4.33.1, no Mathlib), constructive. `lake build ApSpec.MustCoverApply` passes. `#print axioms` shows only
> `propext` and `Quot.sound` (no `Classical.choice`, no `sorryAx`).

### Theorems

| # | Claim | Status | Lean (`ApSpec.MustCoverApply`, unless stated) |
|---|---|---|---|
| P.1 | The cross-layer cover N.6 is sound on locations: `covers(n, d)` and `l ∈ den(d)` give `l ∈ den(n)`. TAINT, and FLOW with the mark exclusion. | PROVED | `Leaves.xcov_sound`; `Leaves.pcovF_sound`, `Leaves.fxcov_sound` |
| P.2 | SA adds no coordinate; each removed coordinate is covered by a cover coordinate. | PROVED | `sa_sub`, `sa_covers` |
| P.3 | With INV-R, SA keeps the union of the locations at the cover point, so each sink that a native result reaches stays reached. | PROVED relative to INV-R | `sa_same_locations`, `sa_reaches` |
| P.4 | HZ adds no demand; a removed coordinate is covered by a NORMAL row of the same store and premise; ZERO rows pass. | PROVED | `hz_sub`, `hz_covers`, `hz_zero_kept` |
| P.5 | HZ keeps the source of a removed coordinate: the covering row has the same premise. | PROVED relative to A-ORIGIN | `hz_same_origin`; ZERO is not such a case: `Vec.zero_mixes` |
| P.6 | HZ, then H1S, adds no demand, and covers each input DEMAND coordinate by a kept coordinate of its lane or by a same-premise NORMAL coordinate. | PROVED | `hz_h1s_sub`, `hz_h1s_covers` |
| P.7 | Conductor: native hands off 1 DEMAND row; SA on each premise alone hands off 2; with HZ, 0. In one layer, a MUST does not absorb a MAY below it. | PROVED (vectors) | `Vec.sa_alone` and the `Vec` store rows |
| P.8 | H1S adds no demand and loses no coverage, for each reflexive and transitive cover relation. | PROVED | `HandoffLaneSubsume.normalize_sub`, `HandoffLaneSubsume.normalize_covers` |
| P.9 | SA7: each location that passes the ALIASES guard natively also passes it under SA + SA7; an effective fact has the coordinate of a cover. The converse is false (the cover passes where native passes only the reply). | PROVED | `guard_keeps_locations`, `reEmit_covers`, `reEmit_sub`; `Vec.sa7_native`, `Vec.sa7_more` |
| P.10 | SA per input leaf keeps each (source, location) pair; the whole-input form can lose one. | PROVED relative to A-LEAF and INV-R | `saLeaves_pairs`; `Vec.leafA_removed`, `Vec.leafB_kept`, `Vec.merged_loses_pair` |
| P.11 | The in-layer law (rows R1-R5) is a preorder, so P.8 holds for the real relation of H1S. Before, this was proved only by hand (Lemma 1 of the Stirling record). | PROVED | `InLayer.icov_refl`, `InLayer.icov_trans`, `InLayer.h1s_covers` |

### Concept and optimization

| # | Optimization | Concept | Equivalence | Complexity |
|---|---|---|---|---|
| O1 | no leaf has a cover: one CURRENT application on the whole input | one application per leaf, then SA per leaf | with no cover, SA changes nothing (`sa_nil`, `sa_nil_coords`); the union of the per-leaf applications is the whole-input application (A-LEAF) | no per-leaf work where SA cannot act |
| O2 | the cover set memo per (callee, callerRef, leaf) and per (link, leaf, exit) | a scratch replay at each use | the cover set is a function of the key and the records; the records do not change in a run (VERIFIED: they are written at the barrier, `IterationDriver` :215-216) | one replay per leaf and run, also when the leaf comes again in a larger input |
| O3 | the SA7 once flag | send the cover at each removal | a fact that the stage input already holds adds no location (`holds_dup`) | the ALIASES stage runs once per cover |
| O4 | H1S on lanes with two or more rows only | normalize each lane | by definition: with one row, no other row can cover a coordinate | no work for one-row lanes |

### Assumptions (model versus production)

| # | Assumption | Status | Check |
|---|---|---|---|
| INV-R | Each cover in `C_a` is a fact at the cover point. | ASSUMED; the order is VERIFIED (F1, F3), and the gate bypass is VERIFIED (F5) | T4, T11 |
| A-MONO | The stages after the cover point (return stages, the bound, the next transfers) give, for a covered DEMAND fact, only locations that the image of its cover holds. P.3 proves the claim at the cover point only; SA7 closes the ALIASES case (P.9). | ASSUMED | gate: reports equal |
| A-LEAF | When a summary or a record applies to a tree, the result is the union of its results on the leaves (the tree is a set of facts). | ASSUMED; VERIFIED for the record lanes (`nativeRecordLanes` is per leaf) | T8 |
| A-ORIGIN | A fact under a non-ZERO premise comes from the start fact of that premise (a source rule makes facts under ZERO only). | ASSUMED | gate: SARIF pairs equal |
| A-KEY | Two rows of one lane with the same H1S order key are equal trees, so the sort gives one result for each launch. | ASSUMED (the key holds the header and each decoded leaf) | T19 |

The model has one lane per premise. Production splits a premise into lanes by base, layer and protection class; the
coverage argument is per lane, so it does not change.

NOT CLAIMED: that SA + HZ hands off a subset of the native demand for each program (SA changes in-run facts, and the
in-layer normal form is not monotone, `Vec.sa_alone`); that HZ gives the in-run effect of SA on a non-ZERO premise
(SA stopped the downstream DEMAND work and DEMAND targets in the run; HZ removes exit rows only); termination of a
project.

## Tests (write them first)

| # | Test | Expected |
|---|---|---|
| T1 | `CrossLayerCoverTest.taintRows`: each TAINT row of N.6, with and without exclusions | `remaining` as N.6; `p.[any-taint]/{f}` keeps `p.f.[any]` and removes `p.g.[any]` |
| T2 | `CrossLayerCoverTest.flowRows`: each FLOW row; the mark exclusion is a subset, and is not a subset | as N.6 |
| T3 | `CrossLayerCoverTest.protectedAndReach` | kept |
| T4 | `MustCoverApplyTest.methodReplyCovered`: ZERO caller premise; a saved MUST record and a current DEMAND `[any]` reply on one leaf | the reply is removed; the NORMAL results do not change |
| T5 | `methodReplyReduced`: a reply with a covered leaf and an uncovered leaf | only the uncovered leaf resumes |
| T6 | `methodNonZeroUnchanged`: T4 under a non-ZERO caller premise | the reply resumes; HZ leaves its exit row out when a same-premise NORMAL row covers it |
| T7 | `mustLeafDoesNotCoverOtherLeaf` (the §I.4 example) | the reply of A is removed; the reply of B stays; both sources reach `sink(r.g)` |
| T8 | `perLeafEqualsWholeInput` (A-LEAF): each fixture call under ZERO, with no cover | the union of the per-leaf results equals the CURRENT results |
| T9 | `unchangedCases`: a protected reply, a `PremiseSet` reply, a zero-only offer, run 1, a backward run | CURRENT |
| T10 | `identityCoverPassesAliases` (the §I.4 SA7 example) | native: `y.g.MAY` (DEMAND); SA + SA7: `y.MUST` (NORMAL); the ALIASES stage runs once for `x.MUST` |
| T11 | `blockRowCovered`: ZERO link premise; a loop block; a saved MUST record and a current DEMAND row at the same exit | no completion for the covered value |
| T12 | `blockCoverPerExitAndLeaf`: a cover at exit e1 and a value at e2; a cover from leaf A and a value from leaf B | the value stays |
| T13 | `blockGateOnCoverNotUsed`: the row of the cover grows (gate on) | the value stays |
| T14 | `blockNonZeroUnchanged` | CURRENT |
| T15 | `HandoffCoverTest.samePremise`: a store with NORMAL `a.MUST` and DEMAND `a.f.[any]`, `a.$` under premise P | `demandEdges(FORWARD)` gives nothing; the store keeps the rows |
| T16 | `HandoffCoverTest.zeroUnchanged`: T15 under ZERO | both DEMAND rows are handed off |
| T17 | `HandoffCoverTest.blockStore`: T15 on a port store | as T15 |
| T18 | `HandoffCoverTest.flowRow`: a FLOW DEMAND row and a FLOW NORMAL MUST row of the same premise | left out |
| T19 | `HandoffLaneNormalizationTest.stirlingLane`: the Stirling lane in both orders (port of the prototype test) | the same rows |
| T20 | `HandoffLaneNormalizationTest.unchanged`: FLOW, REACH, mixed protection, one-row lanes | CURRENT; unchanged lanes keep the store order |
| T21 | `conductorVector`: the program of P.7 | native: 1 DEMAND row; with HZ: 0; the report is equal |
| T22 | `MustCoverApplyPairTest` (port from `af275706c`) | each arm is equal |
| T23 | full suites: dataflow, jvm-dataflow, the rule suite; run the included build `opentaint-dataflow-core` by its own task | the report entries are equal; each changed pin is listed for the user before a new expectation |

## Gate

> Solo launches, one per arm unless stated. Compare the SARIF pairs (rule, sink, first trace location), the confirmed
> and provisional counts, the end run and its reason, and the run-7 time.

Arms: native; HZ + H1S; step 1 = HZ + H1S + SA1 + SA7 (methods); step 2 = step 1 + SA2 (blocks).

**Verdict (1 Dec 2026, landing report §6).** Rule 1: pass (each report equal). Rule 2: pass for step 1. Rule 3: step 1
stays (2 of 6 acyclic baselines end; 0 without SA); step 2 gave no measured gain (the same baselines; Conductor and OWASP
equal to HZ + H1S; Stirling-PDF slow form in 6 of 8 launches against 2 of 10 for HZ + H1S, step 1 and `bec5416eb`). Step
2 was withdrawn in `bec5416eb` and returned by the user decision of 1 Dec 2026 (the implementation stays consistent with
the plan). Risk R1 occurred: OWASP still ends at the run limit (next iteration, item O1).

| Measure | Reference values (design record §5; the prototype applied SA on each premise) |
|---|---|
| OWASP | native: run limit, run 11; HZ: run 11; prototype SA + HZ + H1S: `NO_DEMAND_EDGE` at run 7; 2,633 confirmed |
| Conductor to run 7 | native 1m 8s; HZ 27.8 s; prototype SA + HZ + H1S 28 s; 7 confirmed |
| Conductor, 3,000 s | native, HZ and the prototype: out of memory in run 8 |
| Stirling-PDF, 3 launches | native: slow form; H1S and the prototype: fast form 3 of 3, 32 confirmed + 2 provisional |
| Acyclic baselines (of 6) | native 0; HZ 0; prototype SA: 2 |
| `InsideCaseCycleDiagTest` | native and HZ: `arrayLoopDoSome2` POLICY run 13; prototype SA: run 11 |

Pass rules:

1. Each report is equal to native (SARIF pairs, confirmed, provisional). A change fails the gate.
2. No project is slower than the arm HZ + H1S. The peak heap after GC is not larger (Young and Full collections
   only).
3. Step 1 stays only if it gives a gain over HZ + H1S (an earlier end, a faster run, or a baseline that ends).
   Step 2 stays only if it gives a gain over step 1. A step without a gain is withdrawn; HZ + H1S stay.

Risks to check: R1, the OWASP run-7 end can need SA on a non-ZERO premise; R2, under ZERO, SA can uncover finer
DEMAND facts that HZ does not remove (the Conductor mechanism); R3, SA7 alias facts change a report (B2); R4, SA per
leaf removes less than the prototype (which replayed the covers on the whole input).

## Blind spots

* B1. A-LEAF in production: T8 checks the fixtures only.
* B2. SA7 alias facts: the effective fact `x.MUST` gives NORMAL alias facts (`y.MUST`) where native gives DEMAND
  facts (`y.g.MAY`). This is sound (P.1), but a NORMAL fact can confirm a sink before the demand cycle does.
* B3. A NORMAL cover can stop at a later admission where the DEMAND result would continue (A-MONO). The prototype
  gate did not show this.
* B4. Conductor runs out of memory in run 8, and 4 of 6 acyclic baselines do not end, in each measured arm. These
  rules do not address them (design record §10, decision D3 of that record).
* B5. SA2 is not prototyped. It can uncover finer ZERO DEMAND values at a block completion, as SA did at Conductor
  call sites; HZ does not remove ZERO rows. Gate step 2 checks it (R2).

## Decisions

| # | Decision (user) | Date | Effect |
|---|---|---|---|
| D1 | Select SA + HZ + H1S. | 30 Nov | this proposal |
| D2 | SA acts on the ZERO premise only; HZ handles the other premises at the hand-off. | 30 Nov | SA1, SA2, SA5 |
| D3 | The identity test counts each applicable summary before the subsumption, in the 5-step order. | 30 Nov | SA7 (former gap G1) |
| D4 | A tree is a compact form of a set of facts: SA works per input leaf; a MUST leaf cannot change the result of a `$` leaf. The origin condition of the prototype is removed. | 30 Nov | SA1-SA4 (former gap G2) |
| D5 | Landed rules have no flag, no in-code counter and no trace. | standing | §Code |

Open: none for this proposal. Not in this proposal: a cover under the ZERO premise at the hand-off (design record,
decision D3).

## Code map

| Rule | Prototype (`af275706c`) | Landed |
|---|---|---|
| cover relation | `store/CrossLayerCover.kt` :144-188 | `store/CrossLayerCover.kt` (NEW, the three functions only) |
| SA1, SA3, SA7 | `engine/RunMethodCallServices.kt` `applyMustCover`, `savedCoverTrees` (whole input, origin condition, no SA7) | `engine/RunMethodCallServices.kt`: `saOffer`, `applyPerLeaf`, `coverReplies`, `savedCoverSet`, `SavedCover` |
| SA2, SA4 | not prototyped | `engine/BlockSummaryLinks.kt` `deliver`, `output`; `engine/MethodBlockRuntime.kt` `onData`, `onApplied`, `savedCoverSet`, `rowGate`, `viewGate` |
| HZ | `store/RunSummaries.kt` `demandEdges`; `engine/BlockRunState.kt` :52-67 | the same files: the `handoffCover` parameter of `RunSummaryStore` and `PortSummaryStores` |
| H1S | `ap/Groups.kt` `subsumeTaintLane` :399; `driver/ProtoHandoffSubsume.kt`; `driver/HandOff.kt` | `ap/Groups.kt`; `driver/HandoffLaneNormalization.kt` (NEW); `driver/HandOff.kt` |
| Lean | — | `spec/lean/ApSpec/MustCoverApply.lean`; `spec/lean/ApSpec/HandoffLaneSubsume.lean` |
