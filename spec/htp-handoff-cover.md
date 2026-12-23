# Rule HTP: the MUST cover at the forward hand-off

29 November 2026, branch `saloed/bidirectional`. This is the dedicated spec
of rule HTP. For HTP it replaces §I.4 of
[must-cover-rules.md](must-cover-rules.md). It compares HTP with the
CURRENT analyzer (native): it lists each report difference, gives a test
for each, and gives a candidate fix (rule H7'). It follows
[proof-guide.md](proof-guide.md).

| Item | Where |
| --- | --- |
| HTP prototype | `proto/must-subsumption-handoff-prov-20261129` (`b5340262d`) |
| Difference tests, H7' prototype | `proto/htp-report-diff-20261129` (`c98d326de`, §8), test `HtpReportDifferenceTest` |
| Lean model | [lean/ApSpec/HtpHandoff.lean](lean/ApSpec/HtpHandoff.lean) (constructive: axioms `propext`, `Quot.sound` only) |
| Design record | [must-subsumption-handoff-20261129.md](../docs/design/must-subsumption-handoff-20261129.md) |
| Data | `cycle-stall-20261126/mstgate` (queue 68), `cycle-stall-20261126/htpdiff-gate` (queue 70) |

## Overview

> HTP does not change the forward run. When the driver builds the
> hand-off, HTP removes the DEMAND requests that a NORMAL result of the
> same start already answers for the same sink. The backward run gets less
> work. HTP keeps each confirmed report. It can remove a **provisional**
> report of an *orphan* sink: a sink whose DEMAND rows no root row needs.
> It can also add provisional reports when native runs out of time.

| Class | What HTP does | Report: HTP against native | Test | H7' |
| --- | --- | --- | --- | --- |
| A | drops the second route to a confirmed sink | equal (tracks lost) | `A second route` | equal |
| B0 | drops an orphan seed that native does not fire | equal (HTP ends earlier) | `B0 orphan …` | equal |
| B | drops an orphan seed that native fires | **provisional entry lost** | `B orphan …` | equal |
| B' | drops the root rows through which native enters the orphan's method | **provisional entry lost** | `B prime …` | equal |
| F | removes the last demand, so the end is NO_DEMAND_EDGE, not RUN_LIMIT | **provisional entry lost** | `F end shift …` | equal |
| C | keeps a covered row that a root row needs (H7) | equal | `C ND sink …` | equal |
| D | drops the seeds of a covered witness whose demand another sink uses | equal (not reproduced) | `D shared demand …` | equal |
| E | ends before a time limit that native passes | **provisional entries added** | `E time limit …` (emulated clock) | as native |

Confirmed entries are equal in each test and on each project (§4.9).
Classes B, B' and F change provisional entries, so HTP as written fails
the criterion below. Rule H7' (§5) removes B, B' and F in the tests, and
it keeps the HTP effect on OWASP; on Stirling-PDF 2 of 3 launches are fast,
as with HTP, and 1 is slow (§5.4).

**Parts.**

* [Notation](#notation): names for all parts. No run behaviour.
* [1. Semantic scope](#1-semantic-scope): the selected changes, the
  unchanged behaviour, the hidden-change check.
* [Part I. Forward run](#part-i-forward-run): rules H1 to H9.
* [Part II. Backward run](#part-ii-backward-run): what the backward run
  gets.
* [Part III. Report](#part-iii-report): how the report follows from the
  runs.
* [4. Report differences](#4-report-differences): each class, its test and
  its cause.
* [5. Candidate rule H7'](#5-candidate-rule-h7-the-anchored-closure).
* [6. Formal model](#6-formal-model), [7. Gate and decisions](#7-gate-and-decisions),
  [8. Tests and diff](#8-tests-and-diff), [Code map](#code-map).

**Status labels.** **CURRENT**: `saloed/bidirectional` does this today.
**CHANGED**: HTP replaces a CURRENT behaviour; the row names it. **NEW**:
HTP adds this behaviour.

**Claim labels.** **VERIFIED**: read in the code or measured.
**PROVED**: a theorem of the Lean model (§6). **OBSERVED**: pinned by a
test of §8. **INFERENCE**: argued from the facts above, not tested.
**ASSUMED**: a hypothesis of a theorem, not shown for the engine.

**Criterion** (user, 29 November). A rule may lose tracks: other routes or
field paths to a sink that is already reached. It must keep each reached
sink reached. A change of a confirmed or a provisional report fails the
gate (there is no ground truth to call it a precision gain).

## Notation

> Patterns, runs, rows, sinks, the report and the cover relation. All of
> it is **CURRENT** except the rows marked NEW.

### N.1 Patterns and layers

```text
pattern      base.path.tail(mark)
  tail         $              EXACT: the location base.path                        Tail.EXACT
               [any-taint]/E  MUST:  each location base.path·suffix that E admits  Tail.ANY_TAINT
               *              STAR:  base.path·suffix, the suffix of the premise   Tail.STAR
               [any]          MAY:   some location at or below base.path           Tail.ANY
E            exclusion: a set of fields; admits(E, suffix) ⇔ suffix = [] ∨ first(suffix) ∉ E
kind         TAINT (concrete mark) | FLOW (abstract mark) | REACH
layer        NORMAL | DEMAND;  NORMAL ⊔ NORMAL = NORMAL, otherwise DEMAND
protected    the fact carries the mark that its own rule assigns
```

### N.2 Runs and the hand-off

```text
run k         odd k: forward;  even k: backward;  run 1 is not restricted
restricted    k > 1: starts and summaries follow the demand of run k−1
hand-off(k)   what forward run k gives backward run k+1                    driver/HandOff.kt toCompacted
  demandRows    DEMAND summary rows (root and block stores)
  targetRows    DEMAND target rows (root scope: T, block scopes: BT)
  seeds         sink seeds and source seeds                              driver/Seeds.kt
  captureTrees  one field tree per capture key                           store/CaptureTreeStore.kt
demand count  the entry pairs that demandRows and targetRows add to the DemandStore, per method
end rule      a forward hand-off with demand count 0 ends the analysis: NO_DEMAND_EDGE
              (IterationDriver: checked before the policy)
```

### N.3 Summary rows

```text
summary row   (owner, scope, exit, premise) → conclusion, layer
premise       the start key: one initial pattern, a set of them (ND premise), or ZERO
store law T3  a store never subsumes a row of one layer by a row of the other layer
```

### N.4 Sinks, witnesses and target rows

```text
sink          (method, statement, rule), one report id                    ReportCatalog
witness       a firing combination of a sink condition at the statement;
                premise = ⊔ of the input premises;  layer NORMAL iff each input is NORMAL
target row    (owner, scope, premise) → target
  NormalTarget(sink)       a NORMAL start of premise reaches sink in NORMAL
  DemandTarget             a start of premise reaches some sink in DEMAND (an object: no sink)
  DemandSinkTarget(sink)   as DemandTarget, and names the sink (a data class)          NEW
row key       (owner, scope, premise, sink) of a DemandSinkTarget row                  NEW
propagation   a callee row joins at a call site when the call binds each premise member;
              NormalTarget passes NORMAL links only; a DEMAND target passes each link;
              a block row goes to the enclosing scope in the same way
derived row   a caller or enclosing row that propagation made from a callee or block row
ROOT ZERO row a target row of a root, in the ROOT scope, with the ZERO premise
orphan row    a row that no ROOT ZERO row reaches through the derived-row links
witness edge  (scope, premise, sink) of one DEMAND witness                             NEW
capture edge  (scope, premise, layer, sink, input): one input of a witness under its capture
              key (method, statement, rule, literal)                                   NEW
```

### N.5 The report and the end

```text
end           (status, run, reason);  reason ∈ NO_DEMAND_EDGE | RUN_LIMIT | POLICY | STOP_RULE | ABNORMAL
              a run with status TIMEOUT, OOM or FAILED ends the analysis with ABNORMAL
confirmed     NormalTarget(sink) under ZERO at a root, in any forward run          Report.prepare
              (check: each retained ZERO NormalTarget, of each run, is an entry)
reached       the sinks that the LAST forward run reached, in any layer            reachedSinkReportIds
provisional   at a RUN_LIMIT end only: each reached sink that is not confirmed     Report.build
report        confirmed ∪ (reason = RUN_LIMIT ? reached ∖ confirmed : ∅)
```

The report has one entry per sink. It has no routes and no traces. So "two
routes against one route" never shows in the report. It shows only as a
change of the runs (class A).

### N.6 The cover relation

```text
covers(n, d), TAINT, the same concrete mark T:
  n = p.[any-taint]/E(T),  d = q.tail(T),  p a prefix of q, and one of:
      |q| > |p| and admits(E, q after p)
      q = p and tail = $
      q = p and tail ∈ {[any-taint], [any], *} and E ⊆ exclusion(d)
  n = p.$(T),  d = p.$(T)
covers(n, d), FLOW, markExclusion(n) ⊆ markExclusion(d):
  n = p.[any-taint]/E      d at p, each tail, if E ⊆ exclusion(d); d below p if admits(E, first step)
  n = p.$  or  n = p.*/E   d at p with the same tail, if E ⊆ exclusion(d)
remaining(d, normals)      the part of tree d that no leaf of normals covers (none: fully covered);
                           REACH and trees with mixed protection are never covered   crossLayerRemainingAny
                           a protected tree needs a protected cover (23 Dec 2026)
```

### N.7 Backward navigation

```text
admitted(m)   m has an entry pair with entry Zero or Target in the hand-off      DemandStore.initials
entered(m)    m is a root and admitted, or an entered method calls m (or encloses block m)
              and m is admitted                                                 RunManager.startRoots
seed fires    a seed fires in backward run k+1 when its method is entered
```

## 1. Semantic scope

> The changes that HTP selects, the behaviour that must stay, and the
> changes that are not selected but come with the prototype.

### 1.1 Selected changes

| Id | Change | CURRENT | NEW (HTP) | Invariants and proofs |
| --- | --- | --- | --- | --- |
| S1 | Summary-row cover (H1) | demandRows has each DEMAND summary row | demandRows has `remaining(d, normals)` | T3 holds in the run (the store keeps each row) |
| S2 | Sink-carrying demand target (H2) | a DEMAND sink witness emits `DemandTarget` | it emits `DemandSinkTarget(sink)` | the projection to entry pairs is the same (`project_forget`) |
| S3 | Capture edges (H3, H9) | a capture tree merges the inputs | edges with premise, layer and sink; the tree merges the kept edges | the tree of a kept seed is never coarser than native (H9 fall-back) |
| S4 | Target cover (H4, H5) | none | a DEMAND row is covered by a NormalTarget row of the same key | a covered ROOT ZERO row is a confirmed sink (`Wf.cover_report`) |
| S5 | Provenance closure (H6, H7) | none | a covered row stays when an uncovered row reaches it | `kept_closed`, `kept_least`, `keptB_iff`, `dropped_ancestor_dropped` |
| S6 | Seed liveness (H8) | each seed goes to the backward run | a seed whose DEMAND edges are all covered does not | `seed_fires`, `lost_seed` |

### 1.2 Unchanged behaviour

| Behaviour | Why it stays | Label |
| --- | --- | --- |
| The forward run: fact transfer, field limits, the FL+1 caps, layers, premise matching, source and sink matching | HTP reads final sets at the export capture (`captureJoinedExports`) and at `toCompacted`; it changes no fact | VERIFIED (code) |
| Store law T3 | the stores keep each row; H1 filters only the hand-off | VERIFIED (code) |
| Run 1 and the backward runs | the rules act only in forward restricted runs (`restricted && !run1`) | VERIFIED (code: `msTargets`, `BlockRunState.mustCoverSummary`) |
| The backward engine, `DemandStore.initials`, seed firing | same code, smaller input | VERIFIED (code) |
| `Report.prepare`, `Report.build`, the end rule, the policies | not touched | VERIFIED (code) |
| Source targets | source witnesses keep `DemandTarget`; they are never covered | VERIFIED (code) |
| MC and MCT | not part of HTP | — |

### 1.3 Hidden-change check

> The changes that come with the representation or the prototype, not with
> the selected rules. Each needs a decision before landing.

| Item | Finding | Effect | Label |
| --- | --- | --- | --- |
| `DemandSinkTarget(id)` is a data class; `DemandTarget` is an object | one target row per (owner, scope, premise, **sink**), not per (owner, scope, premise) | more rows in the stores and more propagation per call; `projectTargetGuidance` forgets the target, so the entry pairs are the same | VERIFIED (code); PROVED (`project_forget`); the extra work: INFERENCE |
| Hand-off origins | one origin per row: more origins with equal projected rows | the kept pairs are the same | INFERENCE |
| **The end rule reads the hand-off** | a removed target row lowers the demand count; at 0 the analysis ends with NO_DEMAND_EDGE | HTP "does not change the run", but it changes the end, and so the provisional entries | OBSERVED (class F, B') |
| Block target rows (BT) | the prototype hands off each block target row; `keptTarget` filters ROOT rows only; a covered block row only loses its seeds | the block navigation is native; the text of H7 says that a covered row leaves the hand-off | VERIFIED (code); decision for landing |
| `TargetProvenance` | a global object, cleared at each hand-off (`dropped` clears it) | per run in one analysis; two analyses in one JVM would share it | VERIFIED (code); landed form: part of the run result (D3) |
| Saved `config.normalTargets` | H4 also uses NormalTarget rows of earlier runs | each saved ZERO row is a confirmed entry (`Report.prepare` check) | VERIFIED (code) |
| Capture trees from kept edges | the tree of a kept seed can be narrower than native | the backward run gets a smaller seed; allowed by the criterion | VERIFIED (code) |

## Part I. Forward run

> HTP keeps the run as it is and filters the hand-off. The witness and
> capture edges are recorded during the run; the tests use final sets
> only. Status: **PROPOSED**.

### I.1 CURRENT behaviour

| Row | Behaviour | Code |
| --- | --- | --- |
| B1 | A DEMAND witness emits `DemandTarget` under its premise and adds the sink seeds of its statement. A NORMAL witness emits `NormalTarget(sink)`. | `RunMethodLocalServices.witness` |
| B2 | A sink condition merges each input of an `[any]` literal into the capture tree of its key. | `CaptureTreeStore.addSink` |
| B3 | The hand-off has each DEMAND summary row, each DEMAND target row, each seed and each capture tree. | `driver/HandOff.kt` `toCompacted` |

### I.2 Summary rows

| Row | Label | Rule |
| --- | --- | --- |
| H1 | CHANGED (B3) | demandRows gives `remaining(d, normals)` for each DEMAND summary row `d`, with `normals` = the final NORMAL rows of the same owner, scope, exit and premise. A fully covered row is left out. Root and block stores. |

### I.3 Edges at rule conditions

| Row | Label | Rule |
| --- | --- | --- |
| H2 | CHANGED (B1) | A DEMAND sink witness emits `DemandSinkTarget(sink)` in place of `DemandTarget`. It records its witness edge and maps each seed that it adds to `sink`. |
| H3 | CHANGED (B2) | Each input of a witness is recorded as a capture edge under its capture key, in place of the bare input tree. |

### I.4 Target cover

| Row | Label | Rule |
| --- | --- | --- |
| H4 | NEW | A row `(owner, scope, premise) → DemandSinkTarget(sink)` is **covered** when the same owner and scope has `premise → NormalTarget(sink)` in this run or in `config.normalTargets`. |
| H5 | NEW | A witness edge `(scope, premise, sink)` is covered when its row is covered and not kept back (H7). |

H4 compares sinks, not the input geometry. The tracks that only the DEMAND
row carries can be lost (class A).

### I.5 Provenance closure

> A covered row can be the only link of a kept row. Then it must stay, or
> the backward run cannot pass through it to the sink.

| Row | Label | Rule |
| --- | --- | --- |
| H6 | NEW | The run records `derivedFrom(row)`: the callee row of a call link (`emitTargetBinding`), the block row of a block link. |
| H7 | NEW | **Kept** = the rows that an uncovered row reaches through `derivedFrom`, transitively, the row itself included. A covered root-scope row that is not kept leaves the hand-off. |

**Concept and optimization.** The concept is `Kept` in the Lean model: an
inductive reachability, the least set that holds the uncovered rows and is
closed under the links (`kept_closed`, `kept_least`). The optimization is
the saturation `keptB` (the code: a breadth-first search in
`TargetProvenance.dropped`, with hash sets). `keptB_iff` proves that they
give the same set. The search visits each row and each link once:
O(rows + links). The concept states no order of work. The complexity
claim is an INFERENCE from the code; the model proves only the
equivalence.

Consequence (PROVED, `dropped_ancestor_dropped`): a row above a dropped
row (a row made from it, transitively) is dropped too. So a dropped row
has only covered, dropped rows above it.

### I.6 Seeds and capture trees

| Row | Label | Rule |
| --- | --- | --- |
| H8 | CHANGED (B3) | A sink seed with a recorded sink leaves the hand-off when each DEMAND capture edge of its key is covered (H5). If its key has no DEMAND edge, the test uses the witness edges of its sink. A seed without a recorded sink stays. |
| H9 | CHANGED (B3) | The capture tree of a key merges its NORMAL edges and its uncovered DEMAND edges. If no edge stays, it merges all edges, so a kept seed is never coarser than native. Source captures do not change. |

## Part II. Backward run

> The backward run does not change. It gets a smaller hand-off: fewer
> entry pairs (so fewer entered methods), fewer seeds and smaller capture
> trees.

### II.1 What HTP removes

| Hand-off part | Use in backward run k+1 | HTP removes |
| --- | --- | --- |
| demandRows | the restriction of the backward summaries; entry pairs | the covered parts (H1) |
| targetRows | navigation (N.7) | the covered root rows that are not kept (H4, H7) |
| seeds | backward starts in entered methods | the seeds with no uncovered edge (H8) |
| captureTrees | the shape of an `[any]` seed | the covered DEMAND edges (H9) |

Forward run k+2 starts only from the sources that backward run k+1 hits.
So a removed seed or row removes the demand of its tracks from run k+2.

### II.2 Which seeds still fire

| Claim | Label |
| --- | --- |
| `entered_chain`: if an uncovered ROOT ZERO row reaches a row, the backward run enters the owner of each row on the way. | PROVED |
| `seed_fires`: a seed of a sink that is not confirmed fires in HTP when one of its rows has a ROOT ZERO row above it. | PROVED |
| `lost_seed`: a seed that HTP does not fire belongs to a confirmed sink, or each of its rows is an orphan row. | PROVED |
| The model hypotheses (`Wf`): a derived row keeps the sink; it is made at a call or block link of its owner; a ROOT ZERO row is a row of a root; a covered ROOT ZERO row has a confirmed sink. | VERIFIED (code: `DemandSinkTarget` keeps its id across propagation; `Report.prepare` check) |
| Seeds without a recorded sink (source seeds) stay, but HTP can stop entering their method when native enters it only through dropped rows. | INFERENCE; no test |

So HTP loses two kinds of seeds: seeds of confirmed sinks (class A) and
orphan seeds (classes B, B'). The report can change only through the
second kind, or through the end (classes F, E).

## Part III. Report

> The report is a function of the end, the confirmed set and the reached
> set (N.5). A rule changes the report only through these three.

| Claim | Label |
| --- | --- |
| The report = confirmed ∪ (RUN_LIMIT ? reached ∖ confirmed : ∅). | VERIFIED (`Report.kt`) |
| HTP does not change the run in which it acts. The confirmed set and the reached set of a run change only through the hand-off of earlier runs. | VERIFIED (code) |
| `report_le`: if HTP ends at RUN_LIMIT only when native does, and HTP's confirmed and reached sets are subsets of native's, then each HTP entry is a native entry, and each confirmed HTP entry is confirmed in native. | PROVED under the hypothesis `Mono` |
| `Mono`: a smaller hand-off gives subsets of confirmed and reached sinks later. | ASSUMED (the engine is not modelled; no test breaks it) |
| `timeout_gain`: with a native time-out (ABNORMAL), `Mono` fails for the end, and HTP can have more entries. | PROVED (instance) |

## 4. Report differences

> One section per class. Each gives the program, the observed outcome of
> native, HTP and H7' (`HtpReportDifferenceTest`, one JVM, three arms),
> and the cause. The end is `reason@run`; an entry is `rule:C` (confirmed)
> or `rule:P` (provisional).

### 4.1 Class A: the second route to a confirmed sink

The program of `UniformCoverageOriginAuditTest` (test `A second route …`):

```text
root():
  1: merged = srcMust()          merged.[any-taint](T), NORMAL
  2: x.f.f.f.f = src()           x.f.f.f.f.$(T): DEMAND while the field limit is below 4
  3: a = x.f    4: b = a.f    5: merged = b.f            (1 → 6;  2 → 3 → 4 → 5 → 6)
  6: r = merged
  7: exit: observer  ContainsMarkOnAnyField(r, T)
policy: IncreasingLimits
```

| Arm | End | Entries | Forward runs that reach the observer in NORMAL, with the leaves |
| --- | --- | --- | --- |
| native | NO_DEMAND_EDGE@5 | observer:C | runs 1, 3: `r.[any-taint]`; run 5: `r.[any-taint]` and `r.f.$` |
| HTP | NO_DEMAND_EDGE@3 | observer:C | runs 1, 3: `r.[any-taint]` |
| H7' | NO_DEMAND_EDGE@5 | observer:C | runs 1, 3: `r.[any-taint]` |

Cause. Run 1 confirms the observer through source 1. In run 3 the route
of source 2 still reaches the observer in DEMAND under ZERO. Its row
`root: ZERO → DemandSinkTarget(observer)` is covered by
`ZERO → NormalTarget(observer)` (H4). No row is above it, so HTP drops it
and its seeds (H7, H8), and the analysis ends after run 3. Native refines
the route: in run 5 the exact leaf `r.f.$(T)` reaches the observer in
NORMAL. The report is equal. This is the "two routes against one" case: it
shows only in the runs. H7': the row is a covered ROOT ZERO row, so it
anchors itself and the seeds go as in HTP; the row stays in the hand-off
(H7'b), so backward run 4 runs without seeds and run 5 ends the analysis.
Model: `second_dropped_anchored`.

### 4.2 Class B0: an orphan seed that native does not fire either

The program of the classes B0, B, B', F, C and E (`ndProgram`):

```text
m(a, b):  exit: nd sink  a.$(T) ∧ b.$(U)                      ND premise {a, b}
root():
  entry: l0 = srcT();  l4 = srcT();  l1 = srcU();  l2.f.g.h.i.j = srcU()
         [B, E]  l5.f.g.h.i.j.k = srcT()
         [B']    l5.f.g.h.i.j.k = srcT();  l5 = srcMustT()       l5.[any-taint](T)
  1: l3 = l2.f.g.h.i.j                                          DEMAND while the field limit is below 5
  2: c1  m(l4, _)      3: c2  m(_, l1)      4: c3  m(_, l3)       [C: c3 m(l0, l3), depth 3]
  5: exit: [B, E] open root sink  l5.f.g.h.i.j.k.$(T)    [B'] open root sink  ContainsMarkOnAnyField(l5, T)
```

No call binds both `a` and `b`, so the nd sink has no real route. In m,
run 3 makes `{a,b} → NormalTarget(nd)` (the inputs of c1 and c2) and
`{a,b} → DemandSinkTarget(nd)` (with the DEMAND `b` of c3). H4 covers the
DEMAND row. It is an orphan row: the premise `{a, b}` joins at no call.

Test `B0 …`: no open root sink, `HardRunLimitPolicy(IncreasingLimits, 5)`.

| Arm | End | Entries | Seeds at m in backward runs 2, 4 |
| --- | --- | --- | --- |
| native | NO_DEMAND_EDGE@5 | — | 2, 2 |
| HTP | NO_DEMAND_EDGE@3 | — | 2, — |
| H7' | NO_DEMAND_EDGE@5 | — | 2, 2 |

Cause. Native hands off the orphan rows of m after run 3, but the root has
no target row in run 3. So backward run 4 does not enter the root (N.7),
and the seeds at m do not fire. Run 5 reaches nothing. HTP drops the rows
and ends after run 3. The reports are equal. Model: `orphan0_not_entered`.

### 4.3 Class B: an orphan seed that native fires

Test `B orphan …`: the open root sink is never confirmed (its exact track
stays DEMAND up to run 5), `HardRunLimitPolicy(IncreasingLimits, 5)`.

| Arm | End | Entries | Seeds at m in run 4 | Runs that reach the nd sink |
| --- | --- | --- | --- | --- |
| native | RUN_LIMIT@5 | nd sink:P, open root sink:P | 2 | 1, 3, 5 |
| HTP | RUN_LIMIT@5 | open root sink:P | 0 | 1, 3 |
| H7' | RUN_LIMIT@5 | nd sink:P, open root sink:P | 2 | 1, 3, 5 |

Cause. The open root sink keeps its root row
`ZERO → DemandSinkTarget(open)` uncovered. Native enters the root through
it in backward run 4, enters m through the orphan row, and fires the nd
seeds. Run 5 reaches the nd sink, and the end is RUN_LIMIT, so the nd sink
is provisional. HTP drops the orphan row and its seeds (H4, H7, H8), so run
5 does not reach the nd sink. **The provisional entry is lost.** H7': no
ROOT ZERO row reaches the orphan row, so it is not anchored and its seeds
stay. Model: `orphan_lost`, `orphan_kept_anchored`.

### 4.4 Class B': an orphan reached only through a confirmed sink

Test `B prime …`: the open root sink is confirmed in run 1 (the MUST source
on `l5`); its DEMAND root row is covered.

| Arm | End | Entries |
| --- | --- | --- |
| native | RUN_LIMIT@5 | nd sink:P, open root sink:C |
| HTP | NO_DEMAND_EDGE@3 | open root sink:C |
| H7' | RUN_LIMIT@5 | nd sink:P, open root sink:C |
| H7'a only (`anchored-drop`) | NO_DEMAND_EDGE@5 | open root sink:C |

Cause. The covered root row of the confirmed sink is the only entry pair
of the root. Native enters the root through it, then m, and fires the
orphan seeds. HTP drops the root row and the orphan row: the hand-off of
run 3 is empty. H7' hands off both rows (H7'b), and the orphan seed is live
(not anchored). With H7'a only, the anchored root row leaves the hand-off,
the root is not entered, and the nd sink is lost as in HTP. So H7'b is
needed. Model: `bprime_h7_not_entered`, `bprime_anchored`.

### 4.5 Class F: the end shifts from RUN_LIMIT to NO_DEMAND_EDGE

Test `F end shift …`: the program of B0, `HardRunLimitPolicy(IncreasingLimits, 3)`.

| Arm | End | Entries | Runs that reach the nd sink |
| --- | --- | --- | --- |
| native | RUN_LIMIT@3 | nd sink:P | 1, 3 |
| HTP | NO_DEMAND_EDGE@3 | — | 1, 3 |
| H7' | RUN_LIMIT@3 | nd sink:P | 1, 3 |

Cause. Each arm reaches the nd sink in run 3, the last forward run. Native
hands off the orphan rows of m: the demand count is above 0, the end is
RUN_LIMIT, and the nd sink is provisional. HTP drops them: the count is 0
and the end is NO_DEMAND_EDGE, which gives no provisional entry. **The same
sink, reached in the same last run, is reported by native and not by
HTP.** H7' hands off each target row, so the count is as native. Model:
`orphan_report`.

### 4.6 Class C: the closure keeps a covered row

Test `C ND sink …`: c3 binds `a` too, the depth is 3,
`FixedLimits(1, 1, 2, 3, 4, 5, 6)`.

| Arm | End | Entries | Confirmed in run |
| --- | --- | --- | --- |
| native, HTP, H7' | NO_DEMAND_EDGE@5 | nd sink:C | 5 |

Cause. In run 3 the covered row of m joins at c3: the root gets
`ZERO → DemandSinkTarget(nd)`, which is not covered (the root has no
NormalTarget(nd) yet). The uncovered root row reaches the covered row, so
H7 keeps it and its seeds. The first prototype (`0fa2a3562`, without H7)
lost this sink (design record §4). Model: `attack1_kept`,
`attack1_lost_without_closure`.

### 4.7 Class D: demand that another sink could use

Test `D shared demand …`:

```text
copy(a): return a
root():
  entry: v = srcMust()          v.[any-taint](T)
         u.f.g.h.i = src()      u.f.g.h.i.$(T)
  1: c = copy(u)
  3: w = v    |    4: w = c                                   (2 → 3, 2 → 4)
  5: exit: S1 "shared demand exact"  w.f.g.h.i.$(T)
           S2 "shared demand any"    ContainsMarkOnAnyField(c, T)
policy: HardRunLimitPolicy(IncreasingLimits, 7)
```

| Arm | End | Entries | Confirmed in run |
| --- | --- | --- | --- |
| native, HTP, H7' | NO_DEMAND_EDGE@5 | S1:C, S2:C | S1: 1, S2: 5 |

Cause. S1 has a NORMAL witness (through `v`) and a DEMAND witness (through
`c`), both under ZERO at the root. HTP covers the DEMAND witness and drops
its seeds. The prediction was that S2 loses the demand on `c`. It does
not: S2 has its own DEMAND witness, and its seeds make the same demand.
Seeds are per sink. Not reproduced. INFERENCE: a relative cap on demand
(C2, C5) could make one sink depend on the seeds of another; here the caps
do not bind.

### 4.8 Class E: native passes the time limit

Test `E time limit …`: the program of B, with an emulated clock: a run
costs 1 plus the sink seeds at m that it gets, and the run that passes the
budget 8 returns TIMEOUT. The test is deterministic: it counts work, not
time.

| Arm | Cost of runs 1 to 5 | End | Entries |
| --- | --- | --- | --- |
| native | 1, 3, 1, 3, 1 (9 > 8 in run 5) | ABNORMAL@5 | — |
| HTP | 1, 3, 1, 1, 1 (7) | RUN_LIMIT@5 | open root sink:P |
| H7' | as native | ABNORMAL@5 | — |

Cause. Native does more work (the orphan seeds of class B) and times out in
run 5. A time-out keeps the confirmed entries only. HTP ends at the run
limit with the open root sink provisional. **HTP adds a provisional
entry.** On Stirling-PDF the same happens with real time (§4.9). Model:
`timeout_gain`.

### 4.9 Projects (queue 68, queue 57)

| Project | native | HTP | Report |
| --- | --- | --- | --- |
| OWASP | RUN_LIMIT, run 11: 2,633 confirmed, 0 provisional | NO_DEMAND_EDGE, run 5: 2,633, 0 | equal (class F did not change it: native has no provisional entry) |
| Stirling-PDF | slow form: ABNORMAL (time-out), runs 9 to 11: 32, 0 (`mcgate`, 3 of 3); fast form: RUN_LIMIT, run 11: 32, 2 (`gate5`, `h2rate`) | RUN_LIMIT, run 11: 32, 2 (3 of 3, 1m 3s) | **class E**: 2 provisional entries more than the slow form; equal to the fast form |
| Conductor | ABNORMAL (out of memory), run 8: 7, 0 | RUN_LIMIT, run 11: 7, 0 | equal (class E without a provisional entry) |

VERIFIED (`BIDI_REPORT_STATISTICS` lines of `mcgate`, `mstgate`). Classes
B, B' and F need a sink that is reached in the last run and never
confirmed. OWASP and Conductor have no provisional entry, so these classes
cannot show there.

## 5. Candidate rule H7': the anchored closure

> H7' removes only the work of confirmed sinks. It keeps the native
> navigation. Status: **CANDIDATE** (prototype mode `anchored`).

### 5.1 Rules

| Row | Label | Rule |
| --- | --- | --- |
| H7'a | CHANGED (H5, H7) | A row is **anchored** when a covered ROOT ZERO row reaches it through `derivedFrom` (the row itself included). A witness edge is covered only when its row is covered, not kept (H7) and anchored. |
| H7'b | CHANGED (H7) | Each target row goes to the hand-off. HTP removes no target row. |

H1, H2 to H4, H6, H8 and H9 do not change. H8 uses the witness edges of
H7'a.

### 5.2 Claims

| Claim | Label |
| --- | --- |
| `droppedA_sub`: H7' drops a subset of the witness edges that H7 drops. | PROVED |
| `anchored_lost_confirmed`: a seed with a row that native fires and H7' does not fire belongs to a confirmed sink. The navigation is native (H7'b). | PROVED |
| So H7' loses only tracks of confirmed sinks (class A). The orphan classes B and B' cannot occur. | PROVED (model) and OBSERVED (tests B, B') |
| H7'b is needed: with H7'a only, test B' loses the orphan sink as HTP does. | OBSERVED (ablation mode `anchored-drop`); PROVED (`bprime_h7_not_entered`) |
| The end can still shift: H1 removes summary rows, and dropped seeds of confirmed sinks can remove rows of later runs. | INFERENCE; not seen in a test or a project |

### 5.3 Instances (Lean)

| Case | Theorem |
| --- | --- |
| B | `orphan_lost` (H7 loses it), `orphan_kept_anchored` (H7' keeps it) |
| B' | `bprime_h7_not_entered` (H7: m is not entered), `bprime_anchored` (H7': m is entered, the seed is live) |
| A | `second_dropped_anchored` (H7' drops the second route as H7 does) |

### 5.4 Projects (queue 70)

| Project | HTP (queue 68) | H7' (queue 70) |
| --- | --- | --- |
| OWASP | NO_DEMAND_EDGE, run 5: 2,633 confirmed, 0 provisional; hand-off rows after runs 3, 4: 115, 0 | NO_DEMAND_EDGE, run 5: 2,633, 0; hand-off rows after runs 3, 4: 303, 110 |
| Stirling-PDF | fast form 3 of 3: RUN_LIMIT, run 11: 32, 2 (1m 3s) | fast form 2 of 3: RUN_LIMIT, run 11: 32, 2 (1m 15s); slow form 1 of 3: time-out in run 11, ABNORMAL: 32, 0 (as the native slow form) |
| Conductor | run 7 in 4.2 s; complete, run 11, in 1,606 s | not run |

VERIFIED (`scripts/gate-queue70.out`, one launch per row unless stated;
the machine load was 10 to 14 from other jobs).

* OWASP: H7' keeps the HTP end. Each covered row of run 3 is anchored (160
  seeds dropped, as HTP). The extra rows of H7'b give one backward run
  with 110 rows and no seed.
* Stirling-PDF: in the slow launch, run 3 had 68 witness edges with 9
  covered; in the fast launches 95 with 36. The run-3 sets depend on the
  order (the known Stirling order dependence). One slow launch of 3 is not
  a measured difference from HTP (3 of 3 fast). INFERENCE: H7' keeps more
  rows, so it can take the slow form more often. The slow launch is class E
  against H7' itself.
* Conductor: its effect comes from H1 (queue 69 ablation), and H7' does
  not change H1. INFERENCE: the same as HTP; not measured.

## 6. Formal model

> `spec/lean/ApSpec/HtpHandoff.lean`. The model is the hand-off level: rows,
> cover, links, navigation, seeds and the report. It does not model facts.
> Each theorem is constructive (`#print axioms`: `propext` and `Quot.sound`
> only, some none).

| Name | Kind | Statement |
| --- | --- | --- |
| `Inst`, `Reach`, `Kept`, `Dropped` | model | rows, cover (H4), links (H6), the closure concept (H7) |
| `newSrc`, `step`, `iter`, `keptB` | optimization | the saturation that the driver runs |
| `kept_closed`, `kept_least` | theorem | `Kept` is the least closed set over the uncovered rows |
| `keptB_iff` | theorem | `keptB I r = true ↔ Kept I r` (termination by the measure of rows not yet held) |
| `dropped_ancestor_dropped` | theorem | a row above a dropped row is dropped |
| `Nav`, `Admitted`, `Entered`, `entered_mono` | model | N.7; more handed-off rows enter more methods |
| `Seed`, `live`, `Wf`, `SeedWf` | model | H8 and the code facts of II.2 |
| `entered_chain`, `seed_fires`, `lost_seed` | theorem | II.2 |
| `orphan0_not_entered` | instance | B0: native does not enter the root either |
| `orphan_lost`, `attack1_kept`, `attack1_lost_without_closure` | instance | B; C with and without H7 |
| `Anchored`, `DroppedA`, `liveA` | model | H7' |
| `droppedA_sub`, `anchored_lost_confirmed`, `orphan_kept_anchored`, `bprime_h7_not_entered`, `bprime_anchored`, `second_dropped_anchored` | theorem, instance | §5 |
| `End`, `entries`, `report_le`, `timeout_gain`, `orphan_report` | report | Part III |
| `Tgt`, `project`, `project_forget` | theorem | S2: the projection forgets the sink |

Build: `cd spec/lean && lake build` (module `ApSpec.HtpHandoff`).

**Abstraction limits.** The model takes the cover test, the links and the
seed rows as inputs. It does not show that the engine makes them as `Wf`
says (VERIFIED by reading the code, not proved). `Mono` is ASSUMED. The
time limit is outside the model.

## 7. Gate and decisions

| Gate item | HTP | H7' |
| --- | --- | --- |
| Confirmed entries (tests, projects) | equal | equal |
| Provisional entries (tests) | **changed**: B, B', F lose one; E adds one | equal in each test (in E, H7' costs as native) |
| Provisional entries (projects) | equal except Stirling slow form (E) | equal except Stirling slow form (E) |
| OWASP end | NO_DEMAND_EDGE, run 5 | NO_DEMAND_EDGE, run 5 |
| Stirling-PDF | fast, 3 of 3 | fast, 2 of 3; 1 slow (time-out, 32 confirmed, 0 provisional) |
| Conductor | run 7 in 4.2 s; complete in 1,606 s | not run (its effect comes from H1, which H7' keeps: INFERENCE) |

Class E is not a fault of HTP: native gives the same entries when it ends
in time (fast form). It is a change of the report, so the user decides it.

Decisions for the user:

* **D4.** HTP with H7 (classes B, B', F change provisional entries) or
  HTP with H7' (only class A; native navigation; more backward runs than
  HTP, for example test A ends in run 5, not run 3).
* **D5.** Class E: accept that a faster rule can add provisional entries
  that the time limit hid.
* **D6.** Block target rows: H7 text (remove) or the prototype (keep the
  row, drop the seeds). H7' keeps them in each case.
* D1 to D3 of [must-cover-rules.md](must-cover-rules.md) stay open.

## 8. Tests and diff

> Branch `proto/htp-report-diff-20261129` (`c98d326de`) on `b5340262d`. The prototype
> modes are set per analysis by `MustCoverModes.with(summary, targets)`:
> native = (`off`, `off`), HTP = (`handoff`, `on`), H7' = (`handoff`,
> `anchored`), H7'a only = (`handoff`, `anchored-drop`). The modes exist
> only on the prototype branch.

Run:

```text
cd core && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
    --tests 'org.opentaint.dataflow.bidi.HtpReportDifferenceTest' --offline -x :opentaint-ir:go:buildGoServer
```

Diff of `proto/htp-report-diff-20261129` (`c98d326de`) against the HTP
prototype `b5340262d`:

```diff
diff --git a/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandOff.kt b/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandOff.kt
index 89083f005..44c7b4c62 100644
--- a/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandOff.kt
+++ b/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandOff.kt
@@ -61,12 +61,19 @@ class HandOff(val demand: DemandStore, val seeds: SeedIndex, demandEdges: Map<Me
                                 candidates += org.opentaint.dataflow.bidi.store.TargetRowKey(terminal.method, terminal.scope, row.premise, it.id.value) }
                     }
                     val pulled = HashSet<org.opentaint.dataflow.bidi.store.TargetRowKey>()
-                    val dropped = org.opentaint.dataflow.bidi.store.TargetProvenance.dropped(candidates, pulled)
+                    val anchored = org.opentaint.dataflow.bidi.store.MUST_COVER_TARGETS_ANCHORED
+                    val anchors = if (!anchored) null else candidates.filter {
+                        it.method in config.roots && it.scope == org.opentaint.dataflow.bidi.store.BlockScope.ROOT && it.premise.isZero }
+                    val dropped = org.opentaint.dataflow.bidi.store.TargetProvenance.dropped(candidates, pulled, anchors)
                     org.opentaint.dataflow.bidi.store.MustCoverTargetsCounts.pulled.addAndGet(pulled.size.toLong())
                     val stores = result.analyzers.associate { it.key to it.captures }
                     for (k in pulled) stores[k.method]?.coveredWitnesses?.remove(
                         org.opentaint.dataflow.bidi.store.CaptureTreeStore.WitnessEdge(k.scope, k.premise, k.sink))
-                    dropped
+                    // Mode `anchored`: a witness edge stays covered only when its own row is dropped.
+                    if (anchored) for ((method, store) in stores) store?.coveredWitnesses?.retainAll {
+                        org.opentaint.dataflow.bidi.store.TargetRowKey(method, it.scope, it.premise, it.sink) in dropped }
+                    // Mode `anchored`: every target row is handed off (the navigation of the backward run is native).
+                    if (org.opentaint.dataflow.bidi.store.MUST_COVER_TARGETS_KEEP_ROWS) emptySet() else dropped
                 } else emptySet()
             fun keptTarget(method: MethodKey, scope: org.opentaint.dataflow.bidi.store.BlockScope,
                            row: org.opentaint.dataflow.bidi.engine.TargetSummary): Boolean {
diff --git a/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/CrossLayerCover.kt b/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/CrossLayerCover.kt
index 78fba47a5..29711b71c 100644
--- a/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/CrossLayerCover.kt
+++ b/core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/CrossLayerCover.kt
@@ -12,18 +12,28 @@ import java.util.concurrent.atomic.AtomicLong
  *  - below a NORMAL MUST leaf (first step admitted by its exclusion): every mark.
  * Publication drops the covered part of an offered DEMAND packet; the forward hand-off drops the covered part of
  * each DEMAND summary row against the final NORMAL rows. */
-internal val MUST_COVER_SUMMARY_MODE: String = System.getProperty("org.opentaint.bidi.mustCoverSummary")
+/** Proto only (report-difference tests): a test sets both modes for one analysis and resets them. */
+object MustCoverModes {
+    @Volatile var summary: String? = null
+    @Volatile var targets: String? = null
+    fun <T> with(summaryMode: String, targetsMode: String, body: () -> T): T {
+        summary = summaryMode; targets = targetsMode
+        try { return body() } finally { summary = null; targets = null }
+    }
+}
+private val summaryProperty: String = System.getProperty("org.opentaint.bidi.mustCoverSummary")
     ?: System.getenv("OPENTAINT_BIDI_MUST_COVER_SUMMARY") ?: "off"
-internal val MUST_COVER_SUMMARY: Boolean = MUST_COVER_SUMMARY_MODE == "on" || MUST_COVER_SUMMARY_MODE == "shadow" ||
+internal val MUST_COVER_SUMMARY_MODE: String get() = MustCoverModes.summary ?: summaryProperty
+internal val MUST_COVER_SUMMARY: Boolean get() = MUST_COVER_SUMMARY_MODE == "on" || MUST_COVER_SUMMARY_MODE == "shadow" ||
     MUST_COVER_SUMMARY_MODE == "handoff"
 /** Mode `handoff`: only the forward hand-off filter; publication is unchanged. */
-internal val MUST_COVER_AT_PUBLICATION: Boolean = MUST_COVER_SUMMARY_MODE == "on" || MUST_COVER_SUMMARY_MODE == "shadow"
+internal val MUST_COVER_AT_PUBLICATION: Boolean get() = MUST_COVER_SUMMARY_MODE == "on" || MUST_COVER_SUMMARY_MODE == "shadow"
 /** `-Dorg.opentaint.bidi.mustCoverNoIdentity=true`: the identity part of a NORMAL call-summary conclusion (the part
  * equal to the start fact, which the ALIASES stage does not forward) is not a cover, in the root summary store and in
  * the saved covers of rule MC. */
 internal val MUST_COVER_NO_IDENTITY: Boolean = (System.getProperty("org.opentaint.bidi.mustCoverNoIdentity")
     ?: System.getenv("OPENTAINT_BIDI_MUST_COVER_NO_IDENTITY")) == "true"
-internal val MUST_COVER_SUMMARY_SHADOW: Boolean = MUST_COVER_SUMMARY_MODE == "shadow"
+internal val MUST_COVER_SUMMARY_SHADOW: Boolean get() = MUST_COVER_SUMMARY_MODE == "shadow"
 
 /** Prototype rule MS-T (the cover of rule-condition edges at the hand-off):
  * `-Dorg.opentaint.bidi.mustCoverTargets=on|demand` (env OPENTAINT_BIDI_MUST_COVER_TARGETS). In a forward restricted
@@ -32,14 +42,20 @@ internal val MUST_COVER_SUMMARY_SHADOW: Boolean = MUST_COVER_SUMMARY_MODE == "sh
  * premise and sink (this run or a saved one). Covered target rows are not handed off; a sink seed is kept when an
  * uncovered DEMAND witness edge of its sink remains; the capture trees use the NORMAL edges (mode `on`, not `demand`)
  * and the uncovered DEMAND edges. */
-val MUST_COVER_TARGETS_MODE: String = System.getProperty("org.opentaint.bidi.mustCoverTargets")
+private val targetsProperty: String = System.getProperty("org.opentaint.bidi.mustCoverTargets")
     ?: System.getenv("OPENTAINT_BIDI_MUST_COVER_TARGETS") ?: "off"
-val MUST_COVER_TARGETS: Boolean = MUST_COVER_TARGETS_MODE == "on" || MUST_COVER_TARGETS_MODE == "demand" ||
-    MUST_COVER_TARGETS_MODE == "geo"
+val MUST_COVER_TARGETS_MODE: String get() = MustCoverModes.targets ?: targetsProperty
+val MUST_COVER_TARGETS: Boolean get() = MUST_COVER_TARGETS_MODE == "on" || MUST_COVER_TARGETS_MODE == "demand" ||
+    MUST_COVER_TARGETS_MODE == "geo" || MUST_COVER_TARGETS_MODE == "anchored" || MUST_COVER_TARGETS_MODE == "anchored-drop"
+/** Mode `anchored` (spec htp-handoff-cover §5, H7'): every target row is handed off; a covered witness edge stays
+ * covered only when its row is dropped, and a row is dropped only when a covered ROOT ZERO row reaches it.
+ * Mode `anchored-drop` (ablation): the same, but the dropped target rows are not handed off. */
+val MUST_COVER_TARGETS_ANCHORED: Boolean get() = MUST_COVER_TARGETS_MODE == "anchored" || MUST_COVER_TARGETS_MODE == "anchored-drop"
+val MUST_COVER_TARGETS_KEEP_ROWS: Boolean get() = MUST_COVER_TARGETS_MODE == "anchored"
 /** Mode `geo`: an own DEMAND witness edge is covered only when the NORMAL inputs of the same scope, premise and sink
  * cover each of its DEMAND inputs (the cover relation of [crossLayerRemaining]) and the NORMAL target exists. */
-val MUST_COVER_TARGETS_GEO: Boolean = MUST_COVER_TARGETS_MODE == "geo"
-val MUST_COVER_TARGETS_DEMAND_TREE: Boolean = MUST_COVER_TARGETS_MODE == "demand"
+val MUST_COVER_TARGETS_GEO: Boolean get() = MUST_COVER_TARGETS_MODE == "geo"
+val MUST_COVER_TARGETS_DEMAND_TREE: Boolean get() = MUST_COVER_TARGETS_MODE == "demand"
 
 /** Proto MS-T: one DEMAND target row (owner, scope, premise, sink) and the provenance of propagated rows. A covered
  * row is still handed off when a handed-off row was derived from it (a caller row over a call link, or an enclosing
@@ -54,9 +70,18 @@ object TargetProvenance {
     }
     /** The covered rows that a kept row needs, transitively ([pulled]), and the covered rows that no kept row needs
      * (the result: they are not handed off). Clears the run state. */
-    fun dropped(candidates: Collection<TargetRowKey>, pulledOut: MutableSet<TargetRowKey>): Set<TargetRowKey> {
+    fun dropped(candidates: Collection<TargetRowKey>, pulledOut: MutableSet<TargetRowKey>,
+                anchors: Collection<TargetRowKey>? = null): Set<TargetRowKey> {
         val pulled = pulledOut
         val all = candidates.toHashSet()
+        // Mode `anchored`: the rows that a covered ROOT ZERO row reaches through the provenance links.
+        val anchored: Set<TargetRowKey>? = anchors?.let { roots ->
+            val queue = ArrayDeque(roots.filter { it in all && it in covered })
+            val reached = HashSet<TargetRowKey>(queue)
+            while (queue.isNotEmpty()) for (source in derived[queue.removeFirst()].orEmpty())
+                if (source in all && reached.add(source)) queue += source
+            reached
+        }
         val kept = ArrayDeque(candidates.filter { it !in covered })
         val seen = HashSet<TargetRowKey>(kept)
         while (kept.isNotEmpty()) {
@@ -67,7 +92,7 @@ object TargetProvenance {
                 kept += source
             }
         }
-        val dropped = candidates.filterTo(HashSet()) { it in covered && it !in pulled }
+        val dropped = candidates.filterTo(HashSet()) { it in covered && it !in pulled && (anchored == null || it in anchored) }
         derived.clear(); covered.clear()
         return dropped
     }
diff --git a/core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/HtpReportDifferenceTest.kt b/core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/HtpReportDifferenceTest.kt
new file mode 100644
index 000000000..f49ceaa5f
--- /dev/null
+++ b/core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/HtpReportDifferenceTest.kt
@@ -0,0 +1,309 @@
+package org.opentaint.dataflow.bidi
+
+import org.opentaint.dataflow.ap.ifds.AccessPathBase
+import org.opentaint.dataflow.bidi.ap.*
+import org.opentaint.dataflow.bidi.driver.*
+import org.opentaint.dataflow.bidi.engine.*
+import org.opentaint.dataflow.bidi.engine.Target
+import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
+import org.opentaint.dataflow.bidi.interp.*
+import org.opentaint.dataflow.bidi.interp.CallPoint.*
+import org.opentaint.dataflow.bidi.interp.StageKind.*
+import org.opentaint.dataflow.bidi.store.MustCoverModes
+import org.opentaint.ir.api.common.cfg.CommonInst
+import kotlin.test.Test
+import kotlin.test.assertEquals
+import kotlin.time.Duration.Companion.seconds
+
+/**
+ * Spec htp-handoff-cover.md §4: each case runs the same program three times in one JVM: native (both prototype modes
+ * off), HTP (`mustCoverSummary=handoff`, `mustCoverTargets=on`) and H7' (`mustCoverTargets=anchored`, spec §5). It
+ * pins the difference of the reports.
+ */
+class HtpReportDifferenceTest {
+    /** One analysis: the end, the report entries (`rule:C` confirmed, `rule:P` provisional) and per-run notes. */
+    private data class Outcome(val end: String, val entries: List<String>, val notes: Map<String, Any?>)
+
+    /** native, HTP, and HTP with the anchored closure H7' (spec §5). */
+    private data class Arms(val native: Outcome, val htp: Outcome, val anchored: Outcome)
+
+    private fun both(build: (DriverFixtures) -> Outcome): Arms {
+        val native = MustCoverModes.with("off", "off") { DriverFixtures().use(build) }
+        val htp = MustCoverModes.with("handoff", "on") { DriverFixtures().use(build) }
+        val anchored = MustCoverModes.with("handoff", "anchored") { DriverFixtures().use(build) }
+        println("HTP_DIFF native=$native")
+        println("HTP_DIFF htp=$htp")
+        println("HTP_DIFF anchored=$anchored")
+        return Arms(native, htp, anchored)
+    }
+
+    private fun outcome(f: DriverFixtures, report: Report, notes: Map<String, Any?> = emptyMap()) = Outcome(
+        "${report.end.reason}@${report.end.run}",
+        report.entries.map { "${it.descriptor.key.ruleId}:${if (it.provisional) "P" else "C"}" }.sorted(),
+        notes + ("confirmedIn" to confirmedRuns(f)) + ("reachedIn" to reachedRuns(f)))
+
+    /** Rule id -> the forward runs in which a root has its NormalTarget under ZERO. */
+    private fun confirmedRuns(f: DriverFixtures): Map<String, List<Int>> {
+        val out = sortedMapOf<String, MutableList<Int>>()
+        for (r in f.results) if (r.direction == Direction.FORWARD) for (an in r.analyzers) for (row in an.targets) {
+            val target = row.target as? Target.NormalTarget ?: continue
+            if (!row.premise.isZero || an.key !in f.configs.first().roots) continue
+            out.getOrPut(f.shared.reportCatalog.descriptor(target.id).key.ruleId.toString(), ::ArrayList) += r.runIndex
+        }
+        return out.mapValues { it.value.distinct() }
+    }
+
+    /** Rule id -> the forward runs that reach the sink (any layer). */
+    private fun reachedRuns(f: DriverFixtures): Map<String, List<Int>> {
+        val out = sortedMapOf<String, MutableList<Int>>()
+        for (r in f.results) if (r.direction == Direction.FORWARD) for (an in r.analyzers) for (id in an.reachedSinkReportIds)
+            out.getOrPut(f.shared.reportCatalog.descriptor(id).key.ruleId.toString(), ::ArrayList) += r.runIndex
+        return out.mapValues { it.value.distinct() }
+    }
+
+    private fun transfer(from: AccessPathBase, to: AccessPathBase, path: List<Int>) = StatementSummary(
+        setOf(AccessPathBase.Zero, from, to),
+        listOf(MicroEdge.of(ZERO_KEEP), MicroEdge.of(keepEdge(from)), MicroEdge.of(starEdge(from, path, to, emptyList()))),
+        emptyList(), emptyMap())
+
+    /** A call of [callee] that binds caller bases to callee bases and, with [back], the callee return to a local. */
+    private fun call(f: DriverFixtures, method: MethodKey, index: Int, callee: MethodKey,
+                     bind: List<Pair<AccessPathBase, AccessPathBase>>, back: AccessPathBase? = null) =
+        f.program.call(method, index, CallPlan(bind.map { it.first }.toSet() + listOfNotNull(back), listOf(
+            CallStage.Edges(BEFORE, BOUND, BIND_IN, f.summary(*bind.map { (from, to) ->
+                starEdge(from, emptyList(), to, emptyList()) }.toTypedArray(), ZERO_KEEP)),
+            CallStage.Actions(BOUND, ADDED, emptyList()),
+            CallStage.Callees(ADDED, RETURNED, listOf(callee)),
+            CallStage.Actions(RETURNED, REWRITTEN, emptyList()),
+            CallStage.Edges(REWRITTEN, AFTER, BIND_BACK, if (back == null) f.summary(ZERO_KEEP)
+                else f.summary(ZERO_KEEP, starEdge(AccessPathBase.Return, emptyList(), back, emptyList()))),
+        ), emptyList(), BEFORE, AFTER))
+
+    // ---- Case A: a second route to a confirmed sink (spec §4.1) --------------------------------------------------
+
+    /** UniformCoverageOriginAuditTest program: source 1 gives `merged.[any-taint](T)` NORMAL; source 2 gives
+     * `x.f.f.f.f.$(T)`, which reaches the observer at `r` through three one-field reads. The observer is
+     * `ContainsMarkOnAnyField(r, T)` at the root exit. Notes: the NORMAL leaves at the observer per forward run. */
+    private fun secondRoute(f: DriverFixtures): Outcome {
+        val p = f.program
+        val graph = listOf(listOf(1, 2), listOf(6), listOf(3), listOf(4), listOf(5), listOf(6), listOf(7), emptyList())
+        val root = p.method("htp second route", graph, 7).key()
+        val x = AccessPathBase.LocalVar(0); val a = AccessPathBase.LocalVar(1); val b = AccessPathBase.LocalVar(2)
+        val merged = AccessPathBase.LocalVar(3); val r = AccessPathBase.LocalVar(4)
+        val field = p.field("f")
+        val mark = MarkSlot.Concrete(p.mark("T"))
+        p.statement(root, 1, f.summary(ZERO_KEEP,
+            PathEdge(ZERO_FACT, PathFact(merged, emptyList(), Tail.ANY_TAINT, mark), ExclusionSet.Empty)))
+        p.statement(root, 2, f.summary(ZERO_KEEP,
+            PathEdge(ZERO_FACT, PathFact(x, List(4) { field }, Tail.EXACT, mark), ExclusionSet.Empty)))
+        p.statement(root, 3, transfer(x, a, listOf(field)))
+        p.statement(root, 4, transfer(a, b, listOf(field)))
+        p.statement(root, 5, transfer(b, merged, listOf(field)))
+        p.statement(root, 6, transfer(merged, r, emptyList()))
+        val observer = SinkRule(f.rule("second route observer"), 0,
+            listOf(p.pattern(r, tail = Tail.ANY, mark = mark)), emptyList())
+        val end = p.inst(root, 7)
+        p.exit(root, 7, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(observer)),
+            false, emptySet()))
+        val routes = sortedMapOf<Int, MutableSet<String>>()
+        val driver = f.driver(IncreasingLimits, 20.seconds, invokeRun = { config, owner, timeout ->
+            val factory = RunMethodHandlers(MethodLocalServicesFactory { core ->
+                val native = RunMethodLocalServices(core)
+                object : MethodLocalServices by native {
+                    override fun checkSinksAt(premise: PremiseKey, node: CommonInst, facts: Facts,
+                                              sinks: List<SinkRule>, at: OperationInput): Triggers {
+                        val result = native.checkSinksAt(premise, node, facts, sinks, at)
+                        if (config.direction == Direction.FORWARD && node == end && facts.layer == Layer.NORMAL &&
+                            result.fired.any { it.second == Layer.NORMAL })
+                            for (leaf in f.ops.leaves(facts)) routes.getOrPut(config.index, ::sortedSetOf) +=
+                                "${leaf.fact.base}.${leaf.fact.path.size}.${leaf.fact.tail}"
+                        return result
+                    }
+                }
+            }, MethodCallServicesFactory(::RunMethodCallServices))
+            f.configs += config
+            RunManager(config, owner, factory, quantum = 1).run(timeout).also(f.results::add)
+        }, run1MarkMode = MarkMode.FULL)
+        return outcome(f, driver.analyze(listOf(root)), mapOf("normalRoutes" to routes.mapValues { it.value.toList() }))
+    }
+
+    @Test fun `A second route - HTP keeps the confirmed sink but drops the demand of its second route`() {
+        val (native, htp, anchored) = both(::secondRoute)
+        assertEquals(native.entries, htp.entries, "the report is the same")
+        assertEquals(listOf("second route observer:C"), htp.entries)
+        assertEquals("NO_DEMAND_EDGE@5", native.end)
+        assertEquals("NO_DEMAND_EDGE@3", htp.end)
+        assertEquals(mapOf(1 to listOf("var(4).0.ANY_TAINT"), 3 to listOf("var(4).0.ANY_TAINT"),
+            5 to listOf("var(4).0.ANY_TAINT", "var(4).1.EXACT")), native.notes["normalRoutes"],
+            "native: in run 5 the exact route of source 2 reaches the sink in NORMAL")
+        assertEquals(mapOf(1 to listOf("var(4).0.ANY_TAINT"), 3 to listOf("var(4).0.ANY_TAINT")),
+            htp.notes["normalRoutes"], "HTP: only the route of source 1")
+        assertEquals(htp.entries, anchored.entries)
+        assertEquals(htp.notes["normalRoutes"], anchored.notes["normalRoutes"],
+            "H7': the root row is a covered ROOT ZERO row, so the second route goes as in HTP")
+        assertEquals("NO_DEMAND_EDGE@5", anchored.end, "H7' hands off the target rows: backward run 4 runs without seeds")
+    }
+
+    // ---- Cases B0, B, B', F, C, E: an ND sink whose inputs come from different call sites (spec §4.2 to §4.6, §4.8)
+
+    /** m(a, b) has the conjunctive sink `a.$(T) ∧ b.$(U)` at its exit. The root calls
+     *   c1: m(srcT(), _)      c2: m(_, srcU())      c3: m(c3A ? srcT() : _, deep)
+     * where `deep` is read from `l2.f^depth` and stays DEMAND while the field limit is below [depth].
+     * [sustain] adds the open root sink (its deep exact track stays DEMAND up to run 5); [confirmedRoot] makes it
+     * confirmed in run 1. [workBudget]: an emulated clock (spec §4.8): a run costs 1 plus the sink seeds at m that
+     * it gets; the run that passes the budget returns TIMEOUT. */
+    private fun ndProgram(f: DriverFixtures, c3BindsA: Boolean, depth: Int, policy: IterationPolicy,
+                          sustain: Boolean = false, confirmedRoot: Boolean = false, workBudget: Int? = null): Outcome {
+        val p = f.program
+        val a = AccessPathBase.Argument(0); val b = AccessPathBase.Argument(1)
+        val l = List(6) { AccessPathBase.LocalVar(it) }
+        val far = listOf("f", "g", "h", "i", "j", "k").map(p::field)
+        val t = MarkSlot.Concrete(p.mark("joint T"))
+        val u = MarkSlot.Concrete(p.mark("joint U"))
+        val path = listOf("f", "g", "h", "i", "j", "k").take(depth).map(p::field)
+        val root = p.method("htp nd root", List(6) { if (it == 5) emptyList() else listOf(it + 1) }, 5).key()
+        val m = p.method("htp nd m", listOf(listOf(1), emptyList()), 1).key()
+        p.entry(root, RuleStatement(f.summary(ZERO_KEEP,
+            PathEdge(ZERO_FACT, PathFact(l[0], emptyList(), Tail.EXACT, t), ExclusionSet.Empty),
+            PathEdge(ZERO_FACT, PathFact(l[4], emptyList(), Tail.EXACT, t), ExclusionSet.Empty),
+            PathEdge(ZERO_FACT, PathFact(l[1], emptyList(), Tail.EXACT, u), ExclusionSet.Empty),
+            PathEdge(ZERO_FACT, PathFact(l[2], path, Tail.EXACT, u), ExclusionSet.Empty),
+            *(if (sustain) arrayOf(PathEdge(ZERO_FACT, PathFact(l[5], far, Tail.EXACT, t), ExclusionSet.Empty))
+              else emptyArray()),
+            *(if (confirmedRoot) arrayOf(PathEdge(ZERO_FACT, PathFact(l[5], emptyList(), Tail.ANY_TAINT, t), ExclusionSet.Empty))
+              else emptyArray())),
+            StatementSummary.EMPTY, emptyList()))
+        // The open root sink: the deep exact track stays DEMAND up to run 5. With [confirmedRoot] the sink is
+        // `ContainsMarkOnAnyField(l5, T)` and a MUST source on l5 confirms it in run 1 (its DEMAND witness is covered).
+        if (sustain) p.exit(root, 5, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY,
+            listOf(SinkRule(f.rule("htp open root sink"), 0,
+                listOf(if (confirmedRoot) p.pattern(l[5], tail = Tail.ANY, mark = t) else p.pattern(l[5], far, Tail.EXACT, t)),
+                emptyList()))), false, emptySet()))
+        p.statement(root, 1, MicroEdgeBuilder().apply { read(l[3], l[2], path) }.build())
+        call(f, root, 2, m, listOf(l[4] to a))
+        call(f, root, 3, m, listOf(l[1] to b))
+        call(f, root, 4, m, if (c3BindsA) listOf(l[0] to a, l[3] to b) else listOf(l[3] to b))
+        val sink = SinkRule(f.rule("htp nd sink"), 0, listOf(p.pattern(a, mark = t), p.pattern(b, mark = u)), emptyList())
+        p.exit(m, 1, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(sink)), false, emptySet()))
+        var spent = 0
+        val driver = f.driver(policy, 60.seconds, invokeRun = { config, owner, timeout ->
+            spent += 1 + config.seeds.at(m, p.inst(m, 1)).size
+            if (workBudget != null && spent > workBudget) RunResult(RunStatus.TIMEOUT, emptyList(), config.index, config.direction)
+            else f.run(config, owner, timeout)
+        }, run1MarkMode = MarkMode.FULL)
+        val report = driver.analyze(listOf(root))
+        val rows = f.results.filter { it.direction == Direction.FORWARD }.associate { r ->
+            r.runIndex to r.analyzers.flatMap { an -> an.targets.map { row ->
+                "${an.key.method.name}:${if (row.target is Target.NormalTarget) "N" else "D"}" +
+                    (if (row.premise.isZero) "0" else "${(row.premise as? PremiseSet)?.members?.size ?: 1}") } }.sorted() }
+        val seeds = f.configs.filter { it.direction == Direction.BACKWARD }.associate { it.index to it.seeds.at(m, p.inst(m, 1)).size }
+        return outcome(f, report, mapOf("targetRows" to rows, "backwardSeedsAtM" to seeds))
+    }
+
+    @Test fun `B0 orphan ND sink under a root without a target row - reports equal, HTP ends earlier`() {
+        val (native, htp, anchored) = both { ndProgram(it, c3BindsA = false, depth = 5, HardRunLimitPolicy(IncreasingLimits, 5)) }
+        assertEquals(native.entries, htp.entries)
+        assertEquals(listOf<String>(), htp.entries)
+        assertEquals("NO_DEMAND_EDGE@5", native.end, "native: the root has no target row, the orphan seed does not fire")
+        assertEquals("NO_DEMAND_EDGE@3", htp.end)
+        assertEquals(native.entries, anchored.entries)
+    }
+
+    @Test fun `B orphan ND sink under an entered root - native reports it provisional, HTP does not`() {
+        val (native, htp, anchored) = both {
+            ndProgram(it, c3BindsA = false, depth = 5, HardRunLimitPolicy(IncreasingLimits, 5), sustain = true)
+        }
+        assertEquals("RUN_LIMIT@5", native.end)
+        assertEquals("RUN_LIMIT@5", htp.end)
+        assertEquals(listOf("htp nd sink:P", "htp open root sink:P"), native.entries)
+        assertEquals(listOf("htp open root sink:P"), htp.entries, "HTP drops the orphan sink")
+        assertEquals(native.entries, anchored.entries, "H7' keeps the orphan seed: no ROOT ZERO row above it")
+        assertEquals(native.end, anchored.end)
+    }
+
+    @Test fun `B prime orphan ND sink under a root entered only through a confirmed sink - H7' needs the target rows`() {
+        val (native, htp, anchored) = both {
+            ndProgram(it, c3BindsA = false, depth = 5, HardRunLimitPolicy(IncreasingLimits, 5), sustain = true,
+                confirmedRoot = true)
+        }
+        assertEquals("RUN_LIMIT@5", native.end)
+        assertEquals(listOf("htp nd sink:P", "htp open root sink:C"), native.entries)
+        assertEquals(listOf("htp open root sink:C"), htp.entries, "HTP drops the orphan sink")
+        assertEquals(native.entries, anchored.entries, "H7' keeps the root rows, so the backward run enters m")
+        val rowsDropped = MustCoverModes.with("handoff", "anchored-drop") { DriverFixtures().use {
+            ndProgram(it, c3BindsA = false, depth = 5, HardRunLimitPolicy(IncreasingLimits, 5), sustain = true,
+                confirmedRoot = true) } }
+        println("HTP_DIFF anchoredDrop=$rowsDropped")
+        assertEquals(htp.entries, rowsDropped.entries,
+            "H7' without the target rows: the root is not entered, the orphan seed does not fire")
+    }
+
+    @Test fun `F end shift - native ends at the run limit with the orphan sink provisional, HTP ends without demand`() {
+        val (native, htp, anchored) = both { ndProgram(it, c3BindsA = false, depth = 5, HardRunLimitPolicy(IncreasingLimits, 3)) }
+        assertEquals("RUN_LIMIT@3", native.end, "native hands off the orphan rows of m: the demand count stays above 0")
+        assertEquals(listOf("htp nd sink:P"), native.entries)
+        assertEquals("NO_DEMAND_EDGE@3", htp.end, "HTP drops the orphan rows: no demand")
+        assertEquals(listOf<String>(), htp.entries, "the sink is reached in run 3, but the end is not RUN_LIMIT")
+        assertEquals(native.end, anchored.end)
+        assertEquals(native.entries, anchored.entries)
+    }
+
+    @Test fun `E time limit - native passes the budget in run 5, HTP ends at the run limit with a provisional entry`() {
+        val (native, htp, anchored) = both {
+            ndProgram(it, c3BindsA = false, depth = 5, HardRunLimitPolicy(IncreasingLimits, 5), sustain = true, workBudget = 8)
+        }
+        assertEquals("ABNORMAL@5", native.end, "native: 1 + 3 + 1 + 3 + 1 = 9 > 8")
+        assertEquals(listOf<String>(), native.entries, "a time-out keeps the confirmed entries only")
+        assertEquals("RUN_LIMIT@5", htp.end, "HTP: 1 + 3 + 1 + 1 + 1 = 7")
+        assertEquals(listOf("htp open root sink:P"), htp.entries)
+        assertEquals(native.end, anchored.end, "H7' keeps the orphan seeds, so it costs as native")
+        assertEquals(native.entries, anchored.entries)
+    }
+
+    @Test fun `C ND sink with a joining DEMAND row - the closure keeps the route, reports equal`() {
+        val (native, htp, anchored) = both { ndProgram(it, c3BindsA = true, depth = 3, FixedLimits(listOf(1, 1, 2, 3, 4, 5, 6))) }
+        assertEquals(native.entries, htp.entries)
+        assertEquals(listOf("htp nd sink:C"), htp.entries)
+        assertEquals(native.notes["confirmedIn"], htp.notes["confirmedIn"])
+        assertEquals(native.entries, anchored.entries)
+    }
+
+    // ---- Case D: demand of a covered witness that another sink can use (spec §4.7) -------------------------------
+
+    /** root: v = srcMust() gives `v.[any-taint](T)`; `u.f.g.h.i = src()`; c = copy(u); w = (*) ? v : c;
+     *  exit sinks S1 `w.f.g.h.i.$(T)` (EXACT) and S2 `ContainsMarkOnAnyField(c, T)`.
+     *  S1 has a NORMAL witness (through v) and a DEMAND witness (through c) under ZERO: HTP covers the DEMAND one and
+     *  drops its seed. Native keeps the deep exact demand of S1 on the copy route, which S2 also uses. */
+    private fun sharedDemand(f: DriverFixtures, lastForwardRun: Int): Outcome {
+        val p = f.program
+        val t = MarkSlot.Concrete(p.mark("T"))
+        val v = AccessPathBase.LocalVar(0); val u = AccessPathBase.LocalVar(1)
+        val c = AccessPathBase.LocalVar(2); val w = AccessPathBase.LocalVar(3)
+        val a = AccessPathBase.Argument(0)
+        val deep = listOf("f", "g", "h", "i").map(p::field)
+        val copy = p.method("htp copy", listOf(listOf(1), listOf(2), emptyList()), 2).key()
+        p.statement(copy, 1, transfer(a, AccessPathBase.Return, emptyList()))
+        val root = p.method("htp shared demand root",
+            listOf(listOf(1), listOf(2), listOf(3, 4), listOf(5), listOf(5), emptyList()), 5).key()
+        p.entry(root, RuleStatement(f.summary(ZERO_KEEP,
+            PathEdge(ZERO_FACT, PathFact(v, emptyList(), Tail.ANY_TAINT, t), ExclusionSet.Empty),
+            PathEdge(ZERO_FACT, PathFact(u, deep, Tail.EXACT, t), ExclusionSet.Empty)),
+            StatementSummary.EMPTY, emptyList()))
+        call(f, root, 1, copy, listOf(u to a), back = c)
+        p.statement(root, 3, transfer(v, w, emptyList()))
+        p.statement(root, 4, transfer(c, w, emptyList()))
+        val s1 = SinkRule(f.rule("shared demand exact"), 0, listOf(p.pattern(w, deep, Tail.EXACT, t)), emptyList())
+        val s2 = SinkRule(f.rule("shared demand any"), 0, listOf(p.pattern(c, tail = Tail.ANY, mark = t)), emptyList())
+        p.exit(root, 5, ExitRules(RuleStatement(StatementSummary.EMPTY, StatementSummary.EMPTY, listOf(s1, s2)),
+            false, emptySet()))
+        val driver = f.driver(HardRunLimitPolicy(IncreasingLimits, lastForwardRun), 60.seconds, run1MarkMode = MarkMode.FULL)
+        return outcome(f, driver.analyze(listOf(root)))
+    }
+
+    @Test fun `D shared demand - the other sink makes its own demand, reports equal`() {
+        val (native, htp, anchored) = both { sharedDemand(it, 7) }
+        assertEquals(native.entries, htp.entries)
+        assertEquals(native.entries, anchored.entries)
+        assertEquals(native.notes["confirmedIn"], htp.notes["confirmedIn"], "the relative caps do not bind here")
+    }
+}
```

## Code map

| Part | Code (prototype `b5340262d` + §8) |
| --- | --- |
| H1 | `store/RunSummaries.kt` `demandEdges`; `store/CrossLayerCover.kt` `crossLayerRemaining*` |
| H2, H3 | `engine/Target.kt`; `engine/RunMethodLocalServices.kt` `witness`, `captureSinkInput`, `msTargets` |
| H4, H5 | `engine/BlockRunState.kt` `handoffOutgoingTargets`, `coversDemandTarget`, `evaluateDemandWitnesses` |
| H6, H7, H7' | `engine/RunMethodCallServices.kt` `emitTargetBinding`; `engine/BlockSummaryLinks.kt`; `store/CrossLayerCover.kt` `TargetProvenance.dropped`; `driver/HandOff.kt` `toCompacted` |
| H8, H9 | `store/CaptureTreeStore.kt` `liveSeed`, `sinkTrees` |
| Report | `driver/Report.kt` `ReportBuilder.prepare`, `build`; `driver/IterationDriver.kt` end rule |
| Navigation | `driver/HandoffCompactor.kt` `projectTargetGuidance`; `store/DemandStore.kt` `initials`; `engine/RunManager.kt` `startRoots` |
