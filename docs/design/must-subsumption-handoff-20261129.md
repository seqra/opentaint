# Rule MS-T: MUST subsumption at the hand-off, on captured rule edges

Status: PROTOTYPE, gated 29 November 2026. Follows
[must-subsumption-points-20261129.md](must-subsumption-points-20261129.md)
(rule MS, "the MS document") and
[must-cover-reply-20261128.md](must-cover-reply-20261128.md) (rule MC).
Verdict (§11): **proposed WI.** On every reference project and suite the
reports are unchanged, and the rule removes the long or failing tails:
OWASP ends in run 5, Stirling-PDF reaches the run limit in 1 minute in 3
of 3 launches, and Conductor completes 11 runs where native runs out of
memory in run 8. Before landing: the user's decisions of §12, new
expectations for 48 tests (§6.6), the landed form without flags, proofs.

Decisions of the user (29 November), after the MS document:

1. "Agree: apply the rule at the hand-off phase."
2. "For the rule conditions, it makes sense to capture the edges, not
   only a conclusion. Then, during the hand-off, we can apply the
   subsumption correctly. After that, we can build a correct fact tree
   for the next iteration seed."
3. "It is OK if we miss some tracks due to the subsumption. The only
   criterion we need: if the sink was reachable, it remains reachable."

Earlier (same day): "The subsumption rule is sound and correct itself.
We should carefully design the application points. But we shouldn't
have exclusions like the ZERO premise."

What this document gives:

- The rule applies at one phase only: the hand-off of a forward
  restricted run. Nothing in the current run changes (§2).
- A rule condition records edges: (scope, premise, layer, sink, input).
  A DEMAND target keeps its sink. The hand-off covers a DEMAND edge with
  a NORMAL edge of the same scope, premise and sink. The seeds and the
  capture trees of the next backward run are built from the edges that
  stay (§2, §3).
- MC (the offer) and MCT (the cover at the witness, in the run) are not
  necessary any more. OWASP ends in run 5 without them (§6.3).
- A reviewer found one way to lose a sink: a NORMAL target with a premise
  of several members that joins at no call site. A fixture reproduces it.
  The fix is part of the application point: a covered row stays when a
  row that stays was made from it (§4, §5).
- No premise exclusions, no scope switches.

Design rules: [design-guide.md](../../spec/design-guide.md).

Branches (not pushed):

- `proto/must-subsumption-handoff-20261129` (`0fa2a3562`, on
  `proto/must-subsumption-refine-20261129` `4e11bda1e`): the first form
  (arms HT, HG). Flag `-Dorg.opentaint.bidi.mustCoverTargets=on|geo|demand`
  (environment variable `OPENTAINT_BIDI_MUST_COVER_TARGETS`), together
  with `mustCoverSummary=handoff` of the MS document.
- `proto/must-subsumption-handoff-prov-20261129` (`b5340262d`): the
  provenance closure (§4) and the attack fixture
  `MustCoverNdTargetAttackTest`. Arm name in the gate: HTP.

Data paths are relative to
`/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/`. Code paths
are relative to
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`.

Labels: **VERIFIED** means measured in a launch or a test, or read in
the code. **INFERENCE** means a conclusion from VERIFIED facts that no
launch tested directly.

## 0. Summary

| Item | Result |
| --- | --- |
| Application phase | The forward hand-off of a restricted run (index > 1). The current run is not changed. |
| Rows that the hand-off covers | (H) DEMAND summary rows, by CL against the NORMAL rows of the same premise (MS document R2). (T) DEMAND target edges `(scope, P, sink S)`, by a NORMAL target edge `(P, S)` of the same owner and scope. |
| Next-run seed | A sink seed stays when one DEMAND witness edge of its literal (or of its sink) stays. The capture tree of a literal is built from the edges that stay. |
| Provenance closure | A covered DEMAND target row stays when a row that stays was made from it (caller row from callee row, enclosing row from block row). |
| Fixture `arrayLoopDoSome2` | NO_DEMAND_EDGE in run 5 (native: POLICY, run 13). |
| Acyclic baselines | 5 of 6 end (native: 0 of 6); the reports are the same. |
| ND attack fixture | native: confirmed in run 5. First form: the sink is lost. HTP: confirmed in run 5. |
| OWASP | NO_DEMAND_EDGE in run 5 (native: run limit, run 11). Results, SARIF and reached sinks equal (§6.3). |
| Conductor, run 7 | 4.2 s against 1m 8s native; H7 18,155 against 86,694. SARIF equal (§6.4). |
| Stirling-PDF, 3 launches | All 3 in the fast form: run limit (run 11) after 1m 3s. Native queue 57: 3 of 3 slow form, timeout. Reached sinks equal; SARIF equal to every native fast-form launch (32 confirmed, 2 provisional) (§6.5). |
| Suites | jvm equal; rule suite byte-identical; dataflow 48 new failures, all with the native report: end-run pins, the new target kind, per-run DEMAND-target pins, and one hand-off view test (§6.6). |
| Conductor, 3,000 s | COMPLETE at the run limit, run 11, after 1,606 s; run 8 heap at most 5.67 GB, no Full GC. Native: out of memory in run 8. SARIF byte-identical (§6.7). |

## 1. Notation

The notation is that of the MS document §1: runs, HN (the hand-off rows
of run N), layers N and D, the fact text `base.path.TAIL/MARK`, CL (the
cross-layer cover of the MS document §1.2). New words:

| Word | Meaning |
| --- | --- |
| sink id `S` | The report id of one sink statement and rule (`ReportCatalog.internReached`, key = method, statement, rule). |
| target edge | A row `(owner, scope, premise P) -> target`. `NormalTarget(S)`: from a NORMAL start of `P`, sink `S` is reached in the NORMAL layer. CURRENT `DemandTarget`: from `P`, some sink is reached in the DEMAND layer. NEW `DemandSinkTarget(S)`: the same, with the sink. |
| witness edge | The target edge that a sink witness makes in its own method: `(scope, P, S)`. `P` is the union of the premises of the inputs of the condition. |
| capture edge | One input of a rule condition at a witness: `(scope, P, layer, S, input tree)`, per capture key (method, statement, rule, literal). |
| derived row | A target row of a caller (call link) or of an enclosing block (block link) that the run made from a target row of the callee or of the block. |
| HT | The cover of target edges at the sink level (§2, R4). |
| HG | HT plus a geometric test: CL must cover every DEMAND input of the witness with the NORMAL inputs of the same edge. |
| HTP | HT plus the provenance closure (R6). |

## 2. Rows

All NEW rows act only in a forward restricted run. Run 1 and backward
runs are not changed.

| Row | Label | Rule | Code |
| --- | --- | --- | --- |
| R0 | CURRENT | Layers never subsume each other in a store (ap.md, store law T3). The current run keeps every row. | |
| R1 | NEW (MS document R2) | At the hand-off, `demandEdges(FORWARD)` removes the CL-covered part of each unprotected DEMAND summary row, against the final NORMAL rows of the same premise. | `mustCoverSummary=handoff` |
| R2 | NEW | A DEMAND sink witness emits `DemandSinkTarget(S)` in place of `DemandTarget`. It records the witness edge `(scope, P, S)` and maps each of its seeds to `S`. | `RunMethodLocalServices.witness` |
| R3 | NEW | A rule condition records each input as a capture edge `(scope, P, layer, S, input)`. It replaces the capture of the input tree alone. | `RunMethodLocalServices.captureSinkInput`, `CaptureTreeStore.addSinkEdge` |
| R4 | NEW | When the run exports are captured (after quiescence, before the freeze), a target row `(P, DemandSinkTarget(S))` of an owner and scope is covered when the same state has `(P, NormalTarget(S))`, or the saved NORMAL targets of earlier runs have it. | `BlockRunState.computeHandoffTargets`, `coversDemandTarget` |
| R5 | NEW | A witness edge is covered when its own target row is covered (HG: and the geometric test passes). | `BlockRunState.evaluateDemandWitnesses` |
| R6 | NEW | Provenance closure. The run records which row was made from which (`emitTargetBinding` for call links, the block-link terminal callback for block links). At the hand-off, a covered row is dropped only when no row that stays was made from it, directly or through other rows. The witness edges of the rows kept back are not covered any more. | `TargetProvenance`, `HandOff.toCompacted` |
| R7 | NEW | Seeds. A sink seed is dropped when every DEMAND capture edge of its literal is covered. A literal without DEMAND edges uses the edges of its sink. A seed without a recorded sink stays. | `CaptureTreeStore.liveSeed` |
| R8 | NEW | Capture trees. The tree of a capture key is built from its NORMAL edges and its DEMAND edges that are not covered. If a live literal has no such edge, it keeps the tree of all its edges (never a coarser seed than native). | `CaptureTreeStore.sinkTrees` |

Rules that this form does not use: MC (offer, rule O), P (publication),
MCT (the witness cover in the run), the identity rule of the MS
document R5, and every premise exclusion.

## 3. The user's three points

### 3.1 The hand-off phase

The hand-off is the only place where a DEMAND fact of a forward run
leaves the run. In the current run, a DEMAND row is input to other rows
(callers, blocks, rules). The MS document found five in-run attacks of
the cover (MS document §9, attacks 1, 3, 4, 5, and MCT attack 2). Each
needs a change of the current run. At the hand-off, all rows are final,
so the cover does not depend on the order (VERIFIED: the cover is
computed after the global quiescence, `RunManager.kt` captures the
exports before the freeze, and it uses only sets).

### 3.2 Edges of the rule conditions

The CURRENT capture keeps the input trees of a sink condition, and the
CURRENT DEMAND target keeps no sink. So the hand-off cannot tell which
DEMAND target a NORMAL target covers. With R2 and R3, each DEMAND fact
that a condition consumes has an edge with its premise and its sink.
The hand-off compares edges of the same owner, scope, premise and sink.

### 3.3 The fact tree of the next seed

The capture tree is the backward seed of the next run. R8 builds it
from the edges that stay. When a covered DEMAND input leaves the tree,
the backward run does not start from it. R7 drops the seed when no
DEMAND edge of its literal stays. A NORMAL edge alone does not keep a
seed. NORMAL inputs stay in the tree of a live seed. (Mode `demand`
also drops the NORMAL inputs; it was not run.)

### 3.4 Tracks against sinks

The cover is per sink, not per input geometry (arm HT). A NORMAL target
`(P, S)` and a DEMAND target `(P, S)` of the same owner and scope tell
the same thing about the sink: a start of `P` reaches `S`. The DEMAND
target can carry other tracks to `S` (other routes, other field paths).
By decision 3 these tracks may be lost. The geometric arm HG keeps more
tracks and ends less (§6).

## 4. The provenance closure

### 4.1 The attack

The reviewer (§5, attack 1) found this shape. VERIFIED in the fixture
`MustCoverNdTargetAttackTest` (`mst-fixture-20261129/nd-*.txt`):

```java
void m(String a, String b) { sink(a, b); }      // CM(a,T) AND CM(b,U)
void root() {
    m(srcT(), null);                // c1: a only, NORMAL
    m(null, srcU());                // c2: b only, NORMAL
    m(srcT(), x.f.g.h);             // c3: a NORMAL; b DEMAND while the field limit cuts f.g.h
}
```

- The conjunction at `m` joins by rule and statement. It makes a NORMAL
  witness `{a, b} -> S` from c1 and c2, and a DEMAND witness
  `{a, b} -> S` with the DEMAND `b` of c3. Run 3 of the fixture: `m`
  has `N2` and `D2` with the same premise set.
- The NORMAL row joins at no call site: c1 and c2 give one member each,
  and c3 gives `b` as DEMAND. The DEMAND row joins at c3 and makes the
  root row `(ZERO, D)`.
- Native: the backward run 4 goes from the root row through `m`'s row
  to the sink seed. Run 5 (field limit 4) supplies `b` as NORMAL at c3.
  The sink is confirmed.
- First form (HT and HG on `0fa2a3562`): R4 covers `m`'s DEMAND row. The
  only witness edge of `S` is covered, so R7 drops both seeds. The
  backward run 4 has no seed. The sink is lost (no entry).

### 4.2 The fix (R6)

A covered row is a valid drop only when it is not a link of a row that
stays. The root row of c3 is not covered (the root has no NORMAL target
for `S`), so it stays, and the closure keeps `m`'s row and its witness
edge. Then R7 keeps the seeds. HTP: run 3 keeps 1 row back
(`pulled=1`), seeds 2 kept, the sink is confirmed in run 5, as native.

This is an application-point rule, not an exclusion: it does not test
the premise kind. It applies the cover only to rows that do not escape
through another row.

### 4.3 Why a covered row that no kept row needs can go

INFERENCE from the code, not a proof:

- The backward run starts at the roots and follows target rows into
  callees and blocks. It fires sink seeds only in a method that it
  reaches in this way. (Reviewer, read in `HandoffCompactor.kt`,
  `DemandStore.kt`, `RunManager.kt`.)
- A row that is not kept back has only covered rows above it. Follow
  them up. Each top row has no derived row. Either it is a root row,
  or the run did not join it at any caller.
- A root row: its cover is a NORMAL target at a root. With the ZERO
  premise it is a report: `Report.prepare` requires that every ZERO
  NORMAL target is a report entry (VERIFIED, `driver/Report.kt`). Other
  premises at a root: not analyzed (§10).
- A non-root top row is not reached by the native backward run either,
  because no root row leads to it in this run.

So a dropped row is either under a confirmed report or out of reach of
the native backward run. The sink stays reached.

## 5. Reviewer attack

A read-only reviewer got the code of `0fa2a3562` and the claim "every
sink that native reaches stays reached, and the reports are unchanged;
only tracks to an N-reached sink may be lost", with the task to break
it. VERIFIED in the code, verdicts checked again:

| # | Attack | Verdict | Response |
| --- | --- | --- | --- |
| 1 | An ND NORMAL target that joins at no call site covers the only DEMAND route; the sink is lost. | CONFIRMED (fixture) | R6 (§4). The fixture passes with HTP. |
| 2 | A callee's covered DEMAND row has an uncovered derived caller row. The caller row goes out but the backward run cannot pass the callee. | CONFIRMED | The mechanism of attack 1. R6. |
| 3 | A NORMAL target with one premise member and no NORMAL chain to a ZERO premise. | REFUTED | A NORMAL start needs a NORMAL supply, and the same subscription carries the NORMAL target back to the caller. A chain of single premises ends at a ZERO row at a root, which is a report. |
| 4 | A stale ND NORMAL row in the saved NORMAL targets covers in each later run. | CONFIRMED (persistence) | Same loss as attack 1; R6 applies to saved covers too. |
| 5 | A dropped seed of a confirmed sink also removes source seeds that another sink needs in a later run. | PLAUSIBLE | The other sink has its own witness from run 1 (run 1 is not restricted). Measured: the sink sets of all projects (§6). |
| 6 | An earlier NO_DEMAND_EDGE end adds no provisional entries (`Report.build` adds `latestReached` only at the run limit). | PLAUSIBLE | Native has 0 provisional entries where HTP ends earlier (OWASP, the 5 baselines). The baseline with a provisional entry still ends at the run limit with it. |
| 7 | A capture key keeps no edge while its seed stays live; the seed becomes the coarse literal. | CONFIRMED in the first form | R7 per literal, R8 fall-back to the native tree. |
| 8 | HG: NORMAL inputs of a mixed DEMAND witness count as covers; propagated rows skip the geometric test. | CONFIRMED | Only tracks. HG is not the recommended form. |
| 9 | HG with protected or FLOW/REACH inputs. | REFUTED | Conservative: a null or protected input is not covered. |
| 10 | A `== Target.DemandTarget` test or an exhaustive `when` misses `DemandSinkTarget`. | REFUTED | The remaining tests run in run 1 only; `LoopConsumerObservation` was updated. |
| 11 | One DEMAND row per (premise, sink) in place of one per premise: more rows and joins. | PLAUSIBLE | Measured: §7. |
| 12 | Timing, freeze, order. | REFUTED | After quiescence, before the freeze, sets only. |
| 13 | Seeds: an uncaptured scope, several literals, run 1. | REFUTED | An uncaptured scope keeps its edge uncovered. Run 1 is excluded. |

## 6. Gate

### 6.1 Fixtures and acyclic baselines

VERIFIED (`mst-fixture-20261129/ms3-fixture*.out`, `ms4-fixture-a.out`):

| Case | native | HG | HT | HTP |
| --- | --- | --- | --- | --- |
| `arrayLoopDoSome2` | POLICY, run 13 | run 5 | NO_DEMAND_EDGE, run 5 | run 5 |
| other fixture arms (14) | | | several end earlier (for example `exactTwoLoopDoSome2` 9 → 5) | equal to HT |
| baselines that end | 0 of 6 (run limit 101) | 2 (global cut 5, root MAY 7) | 5 (overwrite 7, nested 7, global cut 5, protected global cut 5, root MAY 7) | equal to HT |
| `exact-origin nested write` | RUN_LIMIT, provisional 1 | RUN_LIMIT, provisional 1 | RUN_LIMIT, provisional 1 | RUN_LIMIT, provisional 1 |
| reports | | equal | equal (confirmed 1 each) | equal |
| ND attack (§4) | confirmed, run 5 | lost | lost | confirmed, run 5 |

HTP keeps back 0 rows in every fixture arm and baseline (`pulled=0`).

### 6.2 Reached sinks

The gate of decision 3 is the set of reached sinks (sink statement and
rule) of the route census (`scripts/sinkcmp.py`), plus equal SARIF
(`scripts/sarifcmp.py`) and equal confirmed and provisional counts.

### 6.3 OWASP

VERIFIED (`gate-queue67.out`, `gate-queue68.out`):

| Arm | End | Rows H2 / H3 / H4 / H5 | Confirmed / provisional | Sinks (native 2,633) | SARIF |
| --- | --- | --- | --- | --- | --- |
| native (queue 57) | RUN_LIMIT, run 11 | | 2,633 / 0 | | |
| HG | NO_DEMAND_EDGE, run 7 | 18,971 / 156 / 106 / 3 | 2,633 / 0 | equal | equal |
| HT | NO_DEMAND_EDGE, run 5 | 18,964 / 47 / 0 / 0 | 2,633 / 0 | equal | equal |
| HTP | NO_DEMAND_EDGE, run 5 | 18,971 / 115 / 0 / 0 | 2,633 / 0 | equal | equal |

HT, run 3: 129 witness edges, all covered; 257 target rows, all
covered; 160 seeds dropped. The backward run 4 has no seed, so run 5 has
no DEMAND row. INFERENCE: the escaping STAR-premise row `ret.MAY` of the
MS document §4.1 is still in H3 (R1 does not cover it), but no seed and
no target row lead the backward run to it, so it makes no demand.

### 6.4 Conductor

Run 7 (`--last-forward-run 7`). VERIFIED (`gate-queue67.out`,
`gate-queue68.out`):

| Arm | Run 6 (backward) | Run 7 | H5 | H6 | H7 | Results |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| native (queue 67, same build, flags off) | 6m 30s | 1m 8s | 25,104 | 150,020 | 86,694 | 7 / 0 |
| HG | 5m 19s | 30.1 s | 18,035 | 80,491 | 38,837 | SARIF equal |
| HT | 5m 20s | 29.8 s | 18,147 | 80,876 | 40,376 | SARIF equal |
| HTP | 5m 33s | 4.2 s | 18,636 | 83,189 | 18,155 | SARIF equal |
| HI (MS document) | | 35.5 s | 20,991 | 87,154 | 44,975 | SARIF equal |

The run-1 engine time (load control) is 23.0 to 23.1 s in all four
arms.

HTP keeps back 18 / 380 / 38 rows in runs 3 / 5 / 7, drops no seed and
no capture edge. HT drops 1 / 2 / 0 seeds and 24 / 12 / 21 capture edges,
so some live seeds of HT have a smaller or coarse tree (attack 7).
INFERENCE: the coarser HT seeds make the extra backward work that HTP
does not have (H7 40,376 against 18,155).

### 6.5 Stirling-PDF

VERIFIED (`gate-queue68.out`; native references `mcgate/` queue 57 and
the native fast-form launches `gate5/Stirling-PDF-native-{1,2}`,
`h2rate/Stirling-PDF-native-3`):

| Launch | End | Engine time | H3 / H5 / H7 | Confirmed / provisional | Reached sinks | SARIF |
| --- | --- | --- | --- | --- | --- | --- |
| native 1 to 3 (queue 57) | TIMEOUT, runs 11, 9, 9 (slow form) | 17m 34s to 17m 39s | 1,204 to 1,223 (H5) | 32 / 0 | 32 | |
| native fast form (3 older launches) | RUN_LIMIT | 1m 16s to 1m 41s | 1,571 / 1,204 / 939 (`gate5` 1) | 32 / 2 | | |
| HTP 1 | RUN_LIMIT, run 11 | 1m 3s | 1,494 / 684 / 501 | 32 / 2 | equal to native 1 | equal to each native fast-form launch |
| HTP 2 | RUN_LIMIT, run 11 | 1m 3s | 1,494 / 684 / 501 | 32 / 2 | equal to native 2 | equal |
| HTP 3 | RUN_LIMIT, run 11 | 1m 3s | 1,494 / 684 / 501 | 32 / 2 | equal to native 3 | equal |

The 2 provisional entries come from the run-limit end (`Report.build`).
A timeout end has none, so the SARIF of native queue 57 has 32 results
and HTP has 34. Every native launch that reaches the run limit has the
same 34 results. Run-1 engine time (load control): 23.4 to 24.3 s. Heap
after a Young or Full GC: at most 5.5 GB (run 1).

INFERENCE: HTP removes the demand that the slow form needs. The 3 HTP
launches have the same rows in every hand-off. The slow form depends on
the order of IdentityHashMap slots (cycle document, Stirling split), so 3
launches do not prove that it cannot come back.

### 6.6 Suites

Queue 68 against native of queue 64 (`msgate/*-native`; same base build
with the flags off). VERIFIED:

| Suite | Result |
| --- | --- |
| jvm (474 tests) | equal |
| rule suite | SARIF and `test-result.json` byte-identical |
| cycle fixtures (38 tests) | 11 new failures (all in the dataflow list below) |
| dataflow (2,808 tests, with the new attack test) | 48 new failures |

To test the reports, the 26 failing classes ran again with the flags off
and with HTP on the same build, with report-entry printing
(`mstgate/entries-native`, `mstgate/entries-HTP`). The native run passes
all of them. In 39 failing tests the printed report entries (rule,
method, statement, provisional) are the same. The other 9 print no
entries; their messages show the cause.

| Class of failure | Tests | Report |
| --- | --- | --- |
| End run or end reason pinned (the run ends earlier): `AcyclicTerminationBaselineTest` x5, `DifferentUniformReplyCycleTest`, `ProvisionalMustReplayCycleTest`, `ProvisionalUniformReplayCycleTest` (101 → 5), `RecursiveWrapperTerminationTest` x4, `DistinctMarkOriginServiceTest` x2 (5 → 3), `LoopMarkOriginServiceTest` x4 (13 or 17 → 5; the test-only retirement policy is not reached), `UniformCoverageOriginAuditTest` (5 → 3, the second track), `G6DropFormFixtureTest` x5 (for example `NO_DEMAND_EDGE@3`, expected `@5`; published `[A]` as expected), `BranchingWriteReadTerminationTest` x2 (a rewrite of a later run) | 26 | same |
| The new target kind or a DEMAND target pinned in each run: assertions `target == Target.DemandTarget` in `SinkEndFactTest` x3, `DemandLinkTest`, `ConcreteDesignDifferentialTest`, `FlowBackedEngineTest`, `LoopBlockDeepNoLeaveTest`, `DescendantCleanerTerminationTest` x3, and "the root keeps its DEMAND target in every run" in `AlternatingConditionalCycleTest`, `ConditionalMarkMayCycleTest`, `DeeperExcludedGuardCycleTest`, `ExactInputGuardCycleTest`, `ExcludedGuardCycleTest`, `ProtectedOriginalCycleTest` x2, `ProtectedReturnCycleTest`, `RelevantProtectedReturnCycleTest`, `UnadmittedFieldCycleTest`, `UnadmittedReturnCycleTest` | 21 | same |
| `NaiveClosureFanoutTest`: R1 removes the producer's DEMAND EXACT cells `y.$/U`, `y.$/V` under ZERO (the NORMAL EXACT cells of the same premise cover them); the finite reference closure does not model R1. Note: `RunObservation.assertEquivalent` prints the production view as `expected` and the closure as `actual`. | 1 | no report in the test |

No failure changes a report. The tests pin the CURRENT shape (end runs,
the target kind, a DEMAND target in each run, the second track). If
MS-T lands, they need new expectations (decision 3 makes the second
track optional).

### 6.7 Conductor, 3,000 s

VERIFIED (`scripts/longtable.py`; native `mcgate/conductor-native-long`,
UR `msgate/conductor-UR-long`):

| Run | native | HTP | UR (MS document) |
| --- | ---: | ---: | ---: |
| 1 (load control) | 23.0 s | 23.1 s | 23.1 s |
| 2 | 45.3 s | 45.3 s | 45.6 s |
| 3 | 8.9 s | 9.2 s | 9.0 s |
| 4 | 1m 54s | 1m 58s | 1m 57s |
| 5 | 8.6 s | 8.1 s | 8.3 s |
| 6 | 6m 22s | 5m 21s | 6m 5s |
| 7 | 1m 4s | 4.3 s | 30.9 s |
| 8 | out of memory after 35m 52s | 7m 7s | out of memory after 35m 12s |
| 9 | - | 4.6 s | - |
| 10 | - | 8m 59s | - |
| 11 | - | 4.8 s | - |
| End | OOM in run 8 | COMPLETE, run limit, run 11 | OOM in run 8 |
| Confirmed / provisional | 7 / 0 | 7 / 0 | 7 / 0 |
| SARIF against `gate/conductor-native-1` | byte-identical | byte-identical | byte-identical |
| Wall / peak RSS | 2,894 s / 9.85 GB | 1,606 s / 9.47 GB | 2,809 s / 9.56 GB |
| Run 8: max heap after a Young or Full GC (8 GB heap) | 7.22 GB, 8 Full GC | 5.67 GB, 0 Full GC | 7.28 GB, 4 Full GC |

| Hand-off rows | native | HTP |
| --- | ---: | ---: |
| H5 / H6 / H7 | 24,955 / 149,605 / 84,874 | 18,676 / 83,044 / 18,221 |
| H8 / H9 / H10 / H11 | - | 115,083 / 18,663 / 116,469 / 18,761 |

The backward runs still grow (run 6 5m 21s, run 8 7m 7s, run 10 8m 59s).
The forward hand-off is constant (about 18,700 rows from run 7).

## 7. Execution site and volume

| Operation | Site | Volume, Conductor forward runs 3 / 5 / 7 (HTP; HT in brackets) |
| --- | --- | --- |
| capture edge (R3) | each input of a sink condition at a witness | tree edges kept 72 / 45 / 24, dropped 0 (HT: kept 48 / 33 / 12, dropped 24 / 12 / 21) |
| witness edge (R2) | each DEMAND sink witness | 7 / 5 / 3, covered 3 / 4 / 2 (HT: 7 / 4 / 3) |
| target cover test (R4) | each DEMAND target row at the hand-off | 5,042 / 3,674 / 1,462, covered 199 / 482 / 38 (HT: 5,042 / 2,881 / 1,096) |
| seed test (R7) | each sink seed at the hand-off | kept 12 / 6 / 4, dropped 0 (HT: dropped 1 / 2 / 0) |
| provenance record (R6) | each DemandSinkTarget row made from another row (call or block link) | not counted |
| closure (R6) | once per hand-off, over the DemandSinkTarget rows | rows kept back 18 / 380 / 38 |

OWASP, run 3 (HTP): 129 witness edges, 257 target rows, 160 seeds, 43,168
tree edges, 0 rows kept back. All operations are per row of the hand-off or per witness.
None is per fact or per offer. Run 5 of Conductor takes 8.4 to 8.6 s in
all arms.

## 8. Trivial alternatives

| Alternative | Result |
| --- | --- |
| R1 alone (H of the MS document) | OWASP RUN_LIMIT, run 11; covers 0 OWASP rows (MS document §6.2). |
| MC at the offer (HI) | Ends OWASP in run 7, but MC changes the current run (MC attacks) and widens Conductor without H. Not needed with T at the hand-off. |
| MCT (the witness cover in the run) | Fails the second-route tests and has the D-link attack (MS document §5, §9 attack 2). In this form the same cover is at the hand-off, per sink. |
| HG (geometric) | Fewer ends (OWASP run 7, 2 baselines), the same results. Keeps more tracks, which decision 3 does not need. |
| No closure (first form) | Loses the sink of the ND fixture (§4). |
| TP: T with the closure, without R1 (queue 69) | Fixtures, baselines, OWASP (run 5) and Stirling-PDF (3 of 3 fast, 1m 3s, SARIF equal) as HTP. Conductor run 7: 1m 3s, H6 144,517, H7 81,156, close to native. Dataflow: the 47 failures of HTP without `NaiveClosureFanoutTest`. So R1 gives the Conductor effect, and T gives the OWASP, Stirling-PDF and baseline effect. Both are needed. |

## 9. Source rules

The question of the MS document §7 (a source rule gives an N and a D
conclusion):

- The two conclusions of a conditional source are summary rows of the
  same premise. R1 covers the unprotected pair at the hand-off. No new
  rule.
- The capture edges of source conditions are not changed in this form:
  only sink conditions record edges (R3). The source capture trees stay
  native. INFERENCE: a source capture is used by the backward run only
  when a sink seed leads to it, so a dropped seed already removes it.
- Protected pairs stay (MS document §7).

## 10. Blind spots

- §4.3 is an argument, not a proof. Root rows with a non-ZERO premise
  (for example a static premise at a root) are not analyzed.
- Attack 5 (source seeds that another sink needs later) and attack 6
  (provisional entries at an earlier end) have no fixture. They are
  checked only by the project gate.
- The prototype keeps the provenance in a global map, cleared at each
  hand-off. A landed form needs the map in the run result.
- One launch per arm on OWASP and Conductor (run 7). Stirling-PDF: 3
  launches per arm, all fast; the slow form is order-dependent (§6.5).
- Conductor 3,000 s: the backward runs still grow (runs 6, 8, 10); no
  launch shows whether Conductor would end.
- ThingsBoard: run 1 goes out of memory; the rule acts from run 3.
- The test suites pin the CURRENT shape at places (end runs, second
  tracks). They need new expectations if the rule lands (§6.6, D2).

## 11. Withdrawal condition and classification

Withdrawal condition: withdraw MS-T if (1) a reference project changes a
confirmed or provisional result, (2) the set of reached sinks of the
route census loses a sink, (3) a suite changes a result for a reason
other than an earlier end or a lost track to a reached sink, or (4) a
reference project is slower or uses more memory in equal time.

**Classification: proposed WI** (design-guide rule 12), for HTP = R1 + R2
to R8. VERIFIED:

- No reference project changes a confirmed or provisional result. SARIF
  equal on OWASP, Conductor (run 7 and 3,000 s, byte-identical) and
  Stirling-PDF (equal to every native launch that reaches the run limit).
  Reached sinks equal on OWASP and Stirling-PDF.
- jvm suite equal; rule suite byte-identical; the 48 dataflow failures keep
  the native report (§6.6).
- Better on each project: OWASP NO_DEMAND_EDGE in run 5 (native: run 11,
  run limit); Stirling-PDF 1m 3s, 3 of 3 (native queue 57: 3 of 3
  timeouts); Conductor 3,000 s complete in 1,606 s with 5.67 GB heap in
  run 8 (native: out of memory in run 8); 5 of 6 acyclic baselines end
  (requirement "acyclic code converges").
- Both parts are needed (§8, TP).

Not yet done: proofs (§13), the landed form (§10), fixtures for attacks 5
and 6.

## 12. Decisions for the user

**D1.** Accept HTP as the form of rule MS to land: the cover at the
hand-off only, on DEMAND summary rows (R1) and on captured rule-condition
target edges with their sink (R2 to R8), with the provenance closure (R6).
MC, MCT, P and the identity rule are not part of it.

**D2.** Give new expectations to the 47 tests that pin the CURRENT shape:
end runs, the target kind `DemandTarget`, a DEMAND target at the root in
every run, and the second track (`UniformCoverageOriginAuditTest`,
`DistinctMarkOriginServiceTest`, `LoopMarkOriginServiceTest`; decision 3
makes the second track optional). Give the reference closure of
`NaiveClosureFanoutTest` the R1 cover.

**D3.** Landed form: `DemandSinkTarget` replaces `DemandTarget` for sink
witnesses (source witnesses keep `DemandTarget`); the provenance is part
of the run result, not a global map; no flags and no counters (diagnostics
stay on the proto branch). Then the spec rows and the proofs of §4.3
(design-guide rule 13).

## 13. Checklist

```text
[x] Failure class and real trace                          MS document §2, §4.1; §6.3
[x] Ablation (per row)                                    §6.1 (HG, HT, first form vs HTP), §8
[x] Native prototype: results, time, memory               §6
[x] Execution site and volume                             §7
[x] Semantic scope: changed / unchanged                   §2
[ ] Proof scope and model differences                     after D1 to D3 (§4.3 is an argument)
[x] Withdrawal condition, classification                  §11
[ ] Shadow mode                                           not run for this form (counters only)
[x] Reviewer attack, with a fixture for the CONFIRMED one §5, §4
[x] Trivial alternatives                                  §8
[x] Equal-time gate (Conductor 3,000 s)                   §6.7
[x] Suites                                                §6.6
```

## 14. Evidence paths

- `mstgate/`: queue 67 (`scripts/gate-queue67.sh`, `gate-queue67.out`):
  `OWASP-{HG,HT}-1` with `.routes`, `conductor-{HG,HT,N}-7`; queue 68
  (`scripts/gate-queue68.sh`, `gate-queue68.out`): `*-HTP-*` (OWASP with
  `.routes`, `conductor-HTP-7`, `Stirling-PDF-HTP-{1,2,3}` with
  `.routes`, suites `fixtures-HTP`, `unit-dataflow-HTP`, `unit-jvm-HTP`,
  `rule-HTP`, `conductor-HTP-long`).
- Queue 69 (`scripts/gate-queue69.sh`, `gate-queue69.out`): ablation TP
  (`*-TP-*`, `entries-TP`). Report-entry reruns of the failing classes:
  `entries-native`, `entries-HTP`.
- `mst-fixture-20261129/`: fixture outputs of the first form
  (`ms3-fixture*.out`) and of HTP (`ms4-fixture-a.out`, `ot-ms4-HT.txt`,
  `ms4-base-HT.txt`); the ND attack fixture (`nd-a.out` native,
  `nd-b.out` four arms, `nd-wt-ms*-*.txt` full output).
- Native references: `mcgate/` (queue 57: OWASP, Stirling-PDF 1 to 3;
  queue 60: `conductor-native-long`), `msgate/*-native` (queue 64 suites),
  `mstgate/conductor-N-7`.
