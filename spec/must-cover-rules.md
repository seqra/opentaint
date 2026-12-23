# MUST cover rules: HTP, MC and MCT

29 November 2026, branch `saloed/bidirectional`. Spec of three rules that
let a NORMAL fact cover a DEMAND fact of the same start. They differ in
where the cover acts.

| Rule | Where it acts | Status |
| --- | --- | --- |
| **HTP** | the forward hand-off: DEMAND summary rows and rule-condition edges | **PROPOSED** (WI candidate; user decisions D1 to D3 open) |
| **MC** | the offer: a callee reply at a call, in the run | **NOT WI** (Conductor run 7 is 2.7 times slower); not part of HTP |
| **MCT** | the sink witness, in the run | **WITHDRAWN**; HTP §I.4.3 replaces it |
| **SA + SA7 + HZ + H1S** | SA: each summary application (method calls and blocks) under the ZERO premise, per input leaf; SA7: the ALIASES guard for the covers that SA used; HZ: the forward hand-off of each summary store, not ZERO; H1S: the hand-off lanes | **SELECTED** (user, 30 Nov); final implementation proposal [must-cover-apply-implementation.md](must-cover-apply-implementation.md), not measured in its final form. HZ = HTP H1 without the ZERO premise; SA = MC on the ZERO premise, per input leaf, with SA7 |

Design records (measurements, attacks, evidence):
[must-subsumption-handoff-20261129.md](../docs/design/must-subsumption-handoff-20261129.md) (HTP),
[must-cover-reply-20261128.md](../docs/design/must-cover-reply-20261128.md) (MC; MCT in §9.1),
[must-subsumption-points-20261129.md](../docs/design/must-subsumption-points-20261129.md) (the cover relation, the escape points).

## Overview

> A DEMAND fact asks the next backward run for refinement. When a NORMAL
> fact of the same start already holds each location of the DEMAND fact,
> that request adds nothing for the sink. The three rules drop such a
> DEMAND fact at different points. Only HTP leaves the current run
> unchanged.

**Parts.**

* [Notation](#notation): the names that all parts use. No run behaviour.
* [Part I, forward run](#part-i-forward-run): the CURRENT behaviour, then
  MC, MCT and HTP.
* [Part II, backward run](#part-ii-backward-run): what the backward run
  gets. No rule changes the backward run.
* [Gate](#gate), [Decisions](#decisions), [Code map](#code-map).

**Status labels.**

| Label | Meaning |
| --- | --- |
| **CURRENT** | `saloed/bidirectional` does this today (the cited code or spec) |
| **CHANGED** | the rule replaces a CURRENT behaviour; the row names it |
| **NEW** | the rule adds this behaviour |

**Claim labels.** **VERIFIED**: read in the code or measured.
**INFERENCE**: argued from VERIFIED facts, not tested directly.

**Criterion** (user, 29 November). A rule may lose tracks: other routes or
field paths to a sink that is already reached. It must keep each reached
sink reached and must not change a confirmed or provisional report.

## Notation

> Patterns, runs, summary rows, offers, sinks and the cover relation. All
> of it is **CURRENT** except the rows marked NEW.

### N.1 Patterns and layers

```text
pattern      base.path.tail(mark)
  tail         $              EXACT: the location base.path                               Tail.EXACT
               [any-taint]/E  MUST:  each location base.path·suffix that E admits         Tail.ANY_TAINT
               *              STAR:  base.path·suffix, the suffix of the premise          Tail.STAR
               [any]          MAY:   some location at or below base.path (DEMAND only)    Tail.ANY
E            exclusion: a set of fields;   admits(E, suffix) ⇔ suffix = [] ∨ first(suffix) ∉ E
exclusion(d) the exclusion of leaf d; empty for [any]
kind         TAINT (concrete mark) | FLOW (abstract mark, with a mark exclusion) | REACH
layer        NORMAL | DEMAND;   NORMAL ⊔ NORMAL = NORMAL, otherwise DEMAND
protected    the fact carries the mark that its own rule assigns (nonSubsumable ≠ null)
```

### N.2 Runs and the hand-off

```text
run k         odd k: forward;  even k: backward
restricted    k > 1: starts and summaries follow the demand of run k−1
hand-off(k)   what forward run k gives backward run k+1:
  demandRows    DEMAND summary rows                        RunSummaryStore.demandEdges(FORWARD)
  targetRows    DEMAND target rows, root and block scopes  outgoingTargetRows, blockOutgoingTargets
  seeds         sink seeds and source seeds                core.sinkSeeds, driver/Seeds.kt
  captureTrees  one field tree per capture key             CaptureTreeStore (backward-condition-progress §I.3)
```

### N.3 Summary rows

```text
summary row   (owner, scope, exit, premise) → conclusion, layer
premise       the start key: one initial pattern, a set of them (ND premise), or ZERO.
              A NORMAL start and a DEMAND start of one premise share the key (PremiseKey).
store law T3  a store never subsumes a row of one layer by a row of the other layer      ap.md
```

### N.4 Offers and replies (MC only)

```text
callerRef     (caller owner, caller premise, caller layer, call, stage)          store/AddedFacts.kt
offer         (callee, callerRef, actual): one caller fact applied at a call
reply         a callee result at the resume point of an offer
  saved reply     from a record of an earlier run                                PersistedSummaryReplay.kt
  current reply   from a publication of this run                                 RunMethodCallServices.applySummary
```

### N.5 Sinks, witnesses and targets

```text
sink          (method, statement, rule), interned to a report id              ReportCatalog.internReached
witness       a firing combination of a sink condition at the statement
                premise = ⊔ of the input premises;  layer = NORMAL iff each input is NORMAL
target row    (owner, scope, premise) → target
  NormalTarget(sink)       a NORMAL start of premise reaches sink in NORMAL
  DemandTarget             a start of premise reaches some sink in DEMAND
  DemandSinkTarget(sink)   as DemandTarget, and names the sink                          NEW (HTP)
propagation   a callee row joins at a call site when the call binds each premise member;
              the caller row has the union of the caller premises.
              NormalTarget passes NORMAL links only; a DEMAND target passes each link.
              A block row goes to the enclosing scope in the same way.
              (RunMethodCallServices.applyTarget, BlockSummaryLinks.deliverTarget)
derived row   a caller or enclosing row that propagation made from a callee or block row
report        NormalTarget(sink) under the ZERO premise ⇒ sink is a confirmed report    Report.prepare (check)
provisional   at a RUN_LIMIT end only: each sink reached in the last forward run and not confirmed   Report.build
seed          sink seed (rule, method, statement, literal): a backward start; a DEMAND witness adds them
capture key   (method, statement, rule, literal);  capture tree = the merged inputs of the literal
witness edge  (scope, premise, sink) of one DEMAND witness                                   NEW (HTP)
capture edge  (scope, premise, layer, sink, input): one input of a witness, under its capture key;
              premise and layer are those of the witness                                    NEW (HTP)
```

### N.6 The cover relation

> One relation for the three rules. `n` is a NORMAL leaf and `d` a DEMAND
> leaf with the same base. At the hand-off (HZ) both have equal protection flags (23 Dec 2026); in SA, MC and
> MCT neither is protected. The rule fixes what else
> must be equal (HTP: owner, scope, exit and premise; MC: the offer; MCT:
> premise and sink). Code: `store/CrossLayerCover.kt` (HTP), `mustCovers`
> (MC), `mustCoverLeaf` (MCT).

```text
covers(n, d), TAINT, the same concrete mark T:
  n = p.[any-taint]/E(T),  d = q.tail(T),  p a prefix of q, and one of:
      |q| > |p| and admits(E, q after p)                         below p: each tail
      q = p and tail = $
      q = p and tail ∈ {[any-taint], [any], *} and E ⊆ exclusion(d)
  n = p.$(T),  d = p.$(T)
covers(n, d), FLOW, markExclusion(n) ⊆ markExclusion(d):
  n = p.[any-taint]/E      d at p, each tail, if E ⊆ exclusion(d);  d below p if admits(E, first step)
  n = p.$  or  n = p.*/E   d at p with the same tail, if E ⊆ exclusion(d)
remaining(d, normals)      the part of tree d that no leaf of normals covers;  none = fully covered.
                           REACH and trees with mixed protection are never covered   crossLayerRemainingAny
```

So `p.[any-taint]/{}(T)` covers `p.[any](T)` and each leaf below `p`.
`p.[any-taint]/{f}(T)` does not cover `p.[any](T)` (`{f} ⊄ {}`), but it
covers `p.g.[any](T)`. MC and MCT use only the TAINT `[any-taint]` case,
leaf by leaf.

## Part I. Forward run

> The three rules act only in a forward restricted run. Run 1 and the
> backward runs do not change.

| Rule | Point | What it drops | Current run changes |
| --- | --- | --- | --- |
| MC | offer | a current DEMAND reply, before it resumes in the caller | yes |
| MCT | sink witness | the target and the seeds of a DEMAND witness | yes |
| HTP | hand-off | DEMAND summary rows, DEMAND target rows, seeds, capture-tree inputs | no |

### I.1 CURRENT behaviour

> The behaviour that the rules change. **CURRENT**.

| Row | Behaviour | Code |
| --- | --- | --- |
| B1 | Each result of a current publication resumes in the caller. DEMAND and NORMAL results go on side by side (T3). | `RunMethodCallServices.applySummary` |
| B2 | A DEMAND witness emits `DemandTarget` under its premise and adds the sink seeds of its statement. A NORMAL witness emits `NormalTarget(sink)`. | `RunMethodLocalServices.witness` |
| B3 | A sink condition merges each input of an `[any]` literal into the capture tree of its key. | `CaptureTreeStore.addSink` |
| B4 | The hand-off has each DEMAND summary row, each DEMAND target row, each seed and each capture tree. | `driver/HandOff.kt` `toCompacted` |

### I.2 Rule MC: the cover at the offer

> A saved NORMAL MUST reply of an offer covers a current DEMAND MAY reply
> of the same offer. The DEMAND reply does not resume. Status: **NOT WI**.

| Row | Label | Rule |
| --- | --- | --- |
| MC1 | CHANGED (B1) | At an offer with caller layer NORMAL and a NORMAL actual (not zero-only), drop a result `f` of a current publication when `f` is a TAINT tree on layer DEMAND, `f` is not protected, each leaf of `f` has the `[any]` tail, and a cover leaf of the offer covers each leaf of `f`. |
| MC2 | NEW | `coverLeaves(callee, callerRef, actual)` = the NORMAL `[any-taint]` leaves with a concrete mark of the results that the saved records give for the offer. Computed with the saved-replay application (`applyRecord`, `applyRecordView`) into a scratch list, without the pending-demotion lanes, once per key per run. |
| MC3 | CURRENT | Saved replay, ND publications, static replies, DEMAND actuals and DEMAND caller premises do not change. |

Example (VERIFIED, `InsideCaseCycleSample#arrayLoopDoSome2`, MC
document §2.2):

| Caller premise | Callee publication | Saved reply | Current reply | MC1 |
| --- | --- | --- | --- | --- |
| `var(16).[any-taint](T)` | `arg(0).B.*` FLOW → `ret.[any]` FLOW, DEMAND | `ret.[any-taint](T)` NORMAL (record `arg(0).B.[any-taint]` → `ret.[any-taint]`, FLOW, NORMAL) | `ret.[any](T)` DEMAND | dropped |

| Claim | Label |
| --- | --- |
| The cover leaves are at the resume point before the reply: saved replay runs before the offer subscribes. | VERIFIED (code) |
| The cover holds each (location, mark) of the reply, and later operations keep the image covered. | INFERENCE (MC document §4) |
| MC changes the current run: after a one-step cleaner the NORMAL leaf narrows to `[any-taint]/{g}`, while the dropped DEMAND `[any]` leaf would stay whole and give a DEMAND witness at `sink(x.g)`. | CONFIRMED in the code (MS document §9, attack 4); no fixture |
| Not WI: on Conductor the dropped coarse reply `var(3).[any](T)` held 34 finer DEMAND facts under the MAY cover of its layer. Without it the finer rows go out, and run 7 takes 2m 59s, against 1m 7s. | VERIFIED (MC document §7) |

### I.3 Rule MCT: the cover at the sink witness

> A NORMAL MUST witness of the same premise and sink covers a DEMAND
> witness. The DEMAND witness makes no target and no seed.
> Status: **WITHDRAWN**.

| Row | Label | Rule |
| --- | --- | --- |
| MCT1 | CHANGED (B2) | Witnesses with one input only. A DEMAND witness (a TAINT tree, not protected) is covered when the `[any-taint]` leaves with a concrete mark of the NORMAL witnesses with the same premise, statement and rule cover each of its leaves. A covered witness still marks the sink as reached. It emits no target and adds no seed. |
| MCT2 | NEW | The test is made when the DEMAND witness arrives. A NORMAL witness that arrives later does not undo it. |

Example (VERIFIED, `arrayLoopDoSome2` run 5, MC document §9.1):

| Premise | DEMAND witness | Covering NORMAL leaf at the same sink | MCT1 |
| --- | --- | --- | --- |
| `var(16).[any-taint](T)` | `arg(0).[any](T)` | `arg(0).[any-taint]/{}(T)` (by N.6, the only form that covers `[any]` at the same path) | covered: no target, no seed |

Why withdrawn:

| Reason | Label |
| --- | --- |
| OWASP keeps a period-2 cycle (run limit, run 11): 44 of the 52 DEMAND witnesses of each forward run from run 7 have no NORMAL witness of the same premise at their sink. | VERIFIED (MC document §9.1) |
| The cause: `DemandTarget` names no sink, so a callee DEMAND target that comes back to a caller through a DEMAND link cannot be compared with the caller's NORMAL target. | INFERENCE (no owner trace) |
| Callers with a DEMAND link get no `NormalTarget`. A covered DEMAND witness can leave such a caller with no target. | CONFIRMED in the code (MS document §9, attack 2) |
| MCT2 makes the result depend on the arrival order. | VERIFIED (code) |

### I.4 Rule HTP: the cover at the hand-off

> HTP keeps the run as it is and filters the hand-off. It covers DEMAND
> summary rows (§I.4.1). With edges captured at the rule conditions
> (§I.4.2), it covers DEMAND target rows by NORMAL target rows of the same
> sink (§I.4.3). It keeps a covered row that a kept row needs (§I.4.4). It
> builds the next seeds from the edges that stay (§I.4.5).
> Status: **PROPOSED**. Dedicated spec, with the report differences
> against native, their tests and the candidate H7':
> [htp-handoff-cover.md](htp-handoff-cover.md).

HTP reads final sets only. The target rows and witness edges are tested
when the run exports are captured: after global quiescence, before the
freeze (`captureJoinedExports`). The summary rows, the closure, the seeds
and the capture trees are computed when the driver builds the hand-off
(`toCompacted`).

#### I.4.1 Summary rows

| Row | Label | Rule |
| --- | --- | --- |
| H1 | CHANGED (B4) | `demandRows` gives `remaining(d, normals)` for each DEMAND summary row `d`, with `normals` = the final NORMAL rows of the same owner, scope, exit and premise. A fully covered row is left out. The store keeps each row, so T3 holds in the run. Root and block stores. |

Example (VERIFIED, native Conductor run 5 store dump,
`ParametersUtils#replace(Map, …)` block 2, premise
`var(3).[any-taint](T)`, MS document §2):

| DEMAND row | Covering NORMAL row | H1 |
| --- | --- | --- |
| `var(3).[any](T)` | `var(3).[any-taint]/{}(T)` | left out |
| `var(9).[any](T)` | `var(9).[any-taint]/{}(T)` | left out |
| `var(3).[any](T)`, protected | — | kept (protected) |
| FLOW `var(3).[any]`, mark exclusion `{xss, path}` | FLOW `var(3).[any-taint]/{}`, mark exclusion `{}` | left out |

#### I.4.2 Edges at rule conditions

| Row | Label | Rule |
| --- | --- | --- |
| H2 | CHANGED (B2) | A DEMAND sink witness emits `DemandSinkTarget(sink)` in place of `DemandTarget`. It records its witness edge `(scope, premise, sink)` and maps each seed that it adds to `sink`. Source targets (forward source witnesses, backward source discharge) keep `DemandTarget`. |
| H3 | CHANGED (B3) | Each input of a witness is recorded as a capture edge `(scope, premise, layer, sink, input)` under its capture key, in place of the bare input tree. |

#### I.4.3 Target cover

| Row | Label | Rule |
| --- | --- | --- |
| H4 | NEW | A target row `(owner, scope, premise) → DemandSinkTarget(sink)` is **covered** when the same owner and scope has `premise → NormalTarget(sink)` in this run, or the saved NORMAL targets of earlier runs have it (`config.normalTargets`). |
| H5 | NEW | A witness edge `(scope, premise, sink)` is covered when its own target row is covered. |

H4 compares sinks, not input geometry. By the criterion, the tracks that
only the DEMAND row carries may be lost.

#### I.4.4 Provenance closure

> A covered row can be the only link of a kept row. Then it must stay, or
> the backward run cannot pass through it to the sink.

| Row | Label | Rule |
| --- | --- | --- |
| H6 | NEW | The run records `derivedFrom(row)` for each `DemandSinkTarget` row: the callee row of a call link (`emitTargetBinding`), the block row of a block link (the block terminal callback). |
| H7 | NEW | `keptBack` = the covered rows that `derivedFrom` reaches, transitively, from an uncovered row. A covered row leaves the hand-off if and only if it is not in `keptBack`. The witness edges of the rows in `keptBack` are not covered (H5 is undone for them). |

Example (VERIFIED, test `MustCoverNdTargetAttackTest`, design record §4):

```text
m(a, b):   sink(a, b)               condition a.$(T) ∧ b.$(U): ND premise {a, b}
root():    m(srcT(), null)          c1: binds a only, NORMAL
           m(null, srcU())          c2: binds b only, NORMAL
           m(srcT(), x.f.g.h)       c3: a NORMAL; b DEMAND while the field limit cuts f.g.h
```

| Run 3 row | Made by | Covered (H4) | Without H7 | With H7 |
| --- | --- | --- | --- | --- |
| `m: {a,b} → NormalTarget(sink)` | `a` of c1 with `b` of c2 | — | | |
| `m: {a,b} → DemandSinkTarget(sink)` | `a` with the DEMAND `b` of c3 | yes | left out; its seeds dropped | kept back; seeds kept |
| `root: ZERO → DemandSinkTarget(sink)` | the row above, joined at c3 | no: the root has no NORMAL target for the sink | kept | kept |
| End | | | sink lost | sink confirmed in run 5, as native |

The NORMAL row joins at no call site: c1 and c2 bind one member each, and
c3 binds `b` as DEMAND.

#### I.4.5 Seeds and capture trees

| Row | Label | Rule |
| --- | --- | --- |
| H8 | CHANGED (B4) | A sink seed with a recorded sink leaves the hand-off when each DEMAND capture edge of its capture key is covered. If its key has no DEMAND edge, the test uses the witness edges of its sink. A seed without a recorded sink stays. |
| H9 | CHANGED (B4) | The capture tree of a key merges its NORMAL edges and its uncovered DEMAND edges. If no edge stays, it merges all its edges, so a seed that stays is never coarser than native. Source captures do not change. |

#### I.4.6 Claims

| Claim | Label |
| --- | --- |
| The current run does not change: HTP only filters the hand-off. | VERIFIED (code) |
| The result does not depend on the order: each input is a final set. | VERIFIED (code) |
| `NormalTarget(sink)` under ZERO is a confirmed report. | VERIFIED (`Report.prepare` check) |
| A NORMAL target with a single-member premise has a NORMAL chain to a ZERO row at a root. | INFERENCE (design record §5, attack 3 refuted) |
| Each reached sink stays reached: a row that leaves the hand-off is under a confirmed report, or no root row leads to it, so the native backward run does not reach it either. | INFERENCE (design record §4.3); root rows with a non-ZERO premise not analyzed |

## Part II. Backward run

> No rule changes the backward run. It gets a smaller hand-off.
> **CURRENT**, with the parts that each rule removes.

### II.1 Use of the hand-off

| Hand-off part | Use in backward run k+1 | Code |
| --- | --- | --- |
| targetRows | navigation: from the roots, the run follows target rows into callees and blocks | `driver/HandoffCompactor.kt`, `store/DemandStore.kt` |
| seeds | backward starts, fired in a method that the navigation reaches | `driver/Seeds.kt`, `RunMethodLocalServices.fireSinkSeeds` |
| captureTrees | the shape of an `[any]` seed (backward-condition-progress §II.4) | `Seeds.sinkTree` |
| demandRows | the restriction of the backward summaries | `store/DemandStore.kt` |

Forward run k+2 starts only from the sources that backward run k+1 hits,
under the demand of run k+1. So a removed seed or target row removes the
demand of its tracks from run k+2.

### II.2 What each rule removes

| Rule | demandRows | targetRows | seeds | captureTrees |
| --- | --- | --- | --- | --- |
| MC | the rows that the dropped replies would make | the `DemandTarget` rows of their witnesses | the seeds of those witnesses | their inputs |
| MCT | — | the `DemandTarget` rows of covered witnesses | their seeds | — |
| HTP | covered parts (H1) | covered rows not kept back (H4, H7) | seeds with no uncovered edge (H8) | covered DEMAND edges (H9) |

## Gate

> VERIFIED. One launch per arm unless stated. Reports compared by SARIF,
> by the reached-sink census and by the report counts.

| Measure | native | MC | MCT | HTP |
| --- | --- | --- | --- | --- |
| OWASP end | run limit, run 11 | NO_DEMAND_EDGE, run 7 | run limit, run 11 | NO_DEMAND_EDGE, run 5 |
| Conductor run 7 | 1m 8s | 2m 59s | 1m 6s | 4.2 s |
| Conductor 3,000 s | out of memory, run 8 | timeout in run 8 | not run | complete, run 11, 1,606 s |
| Stirling-PDF | slow form, 3 of 3 timeouts (queue 57) | equal per form, 3 launches | fast, no cover, 1 launch | fast, 3 of 3, 1m 3s |
| Acyclic baselines that end (of 6) | 0 | 2 | not run | 5 |
| Reports and SARIF | | equal | equal | equal |
| Suites | | 2 end-run assertions fail | 3 dataflow tests fail (MS document §5) | 48 dataflow tests fail; the report is unchanged in each |

HTP ablation (queue 69): without H1, Conductor is close to native (run 7
1m 3s). H1 alone does not end OWASP (it covers no OWASP row). Both parts
are needed.

## Decisions

Open for the user (design record §12):

* **D1.** Land HTP (H1 to H9). MC and MCT are not part of it.
* **D2.** Give new expectations to the 47 tests that pin the CURRENT
  shape (end runs, `DemandTarget`, a root DEMAND target in each run, the
  second track). Add H1 to the reference closure of
  `NaiveClosureFanoutTest`.
* **D3.** Landed form: `DemandSinkTarget` replaces `DemandTarget` for sink
  witnesses; `derivedFrom` is part of the run result (the prototype uses a
  global map); no flags and no counters. Then the proofs of §I.4.6.

## Code map

| Rule | Prototype branch (commit) | Prototype flag | Code |
| --- | --- | --- | --- |
| HTP | `proto/must-subsumption-handoff-prov-20261129` (`b5340262d`) | `mustCoverSummary=handoff`, `mustCoverTargets=on` | `store/RunSummaries.kt` `demandEdges`; `store/CrossLayerCover.kt` (`crossLayerRemaining*`, `TargetProvenance`); `engine/Target.kt`; `engine/RunMethodLocalServices.kt` `witness`, `captureSinkInput`; `engine/BlockRunState.kt` `handoffOutgoingTargets`, `coversDemandTarget`, `evaluateDemandWitnesses`; `engine/RunMethodCallServices.kt` `emitTargetBinding`; `engine/BlockSummaryLinks.kt`, `engine/MethodBlockRuntime.kt` (block provenance); `store/CaptureTreeStore.kt` `liveSeed`, `sinkTrees`; `driver/HandOff.kt` `toCompacted` |
| MC | `proto/must-cover-reply-20261129` (`761f0edb3`) | `mustCoverReply=on` | `engine/RunMethodCallServices.kt` `dropMustCovered`, `savedMustCovers`, `mustCovers` |
| MCT | `proto/must-cover-target-20261128` (`730b5af43`) | `mustCoverTarget=on` | `engine/RunMethodLocalServices.kt` `coveredDemandWitness`, `mustCoverLeaf` |

The flags exist only on the prototype branches. A landed rule has no flag.
