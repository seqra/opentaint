# Rule MC: a NORMAL MUST reply covers a DEMAND reply at the call

Status: PROTOTYPE, gated 28-29 November 2026. Direction O2 of
[owasp-cycle-stirling-split-20261126.md](owasp-cycle-stirling-split-20261126.md) §2.8.
Verdict (§12): **not WI alone.** MC ends OWASP and two acyclic baselines
with equal results and routes, but on Conductor it makes run 7 2.7 times
slower (root cause in §7). Decisions: §15.
Follow-up (29 November): [must-subsumption-points-20261129.md](must-subsumption-points-20261129.md)
(rule MS). The same cover at the hand-off removes the Conductor cost of
MC; the cover at the sink (MCT) is not valid.

Question of the user: "whenever we have 2 edges like X -> smth.MUST and
X -> smth.MAY, can we subsume the second one?" This document designs that
rule (MC) at the call, gives the prototype and its gate, and gives the
root cause of its cost.

Design rules: [design-guide.md](../../spec/design-guide.md),
[proof-guide.md](../../spec/proof-guide.md).

Branches (not pushed):

- `proto/must-cover-reply-20261129` (`761f0edb3`): the prototype. Flag
  `-Dorg.opentaint.bidi.mustCoverReply=on|shadow` (environment variable
  `OPENTAINT_BIDI_MUST_COVER_REPLY`). Off by default.
- `proto/must-cover-diag-20261128` (`a0b31e6eb`): the prototype, the
  hand-off and store dumps, and the diagnostic mode `all` (§7.3).
- `proto/must-cover-target-20261128` (`730b5af43`, on top of the
  diagnostic branch): the alternative MCT (§9.1). Flag
  `-Dorg.opentaint.bidi.mustCoverTarget=on|shadow`.

Data paths are relative to
`/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/`. Code paths
are relative to
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`.

Labels: **VERIFIED** means measured in a launch or read in the code.
**INFERENCE** means a conclusion from VERIFIED facts that no launch
tested directly.

## 0. Summary

| Item | Result |
| --- | --- |
| Problem | OWASP does not end: from H7 the hand-off is an exact period-2 repeat, to the run limit. The plain-Java fixture `arrayLoopDoSome2` has the same cycle (§2). |
| Rule | MC: in a forward restricted run, at a call where the caller fact and the actual are NORMAL, drop a DEMAND reply when each of its leaves is a MAY leaf that a NORMAL MUST leaf of the same call, caller premise and actual covers. The covers come from the saved records of earlier runs (§3). |
| Fixture | `arrayLoopDoSome2` ends with NO_DEMAND_EDGE in run 11 (native: the run limit, run 13). All 14 other arms are unchanged. 2 of the 6 acyclic baselines that natively stay at the run limit end in run 7, with the same report (§6.1). |
| OWASP | Ends with NO_DEMAND_EDGE in run 7 (native: the run limit, run 11). 2,633 confirmed, 0 provisional, SARIF identical, every native NORMAL sink fact covered. 23 drops, all in run 3 (§6.2). |
| Conductor | Results equal (7 / 0). Run 7 takes 2m 59s against 1m 7s, H7 has 187,480 rows against 85,526 (§6.3). |
| Stirling-PDF | Not ended in either arm (run limit in the fast form, timeout in the slow form). Results, SARIF and route census equal in each form; 1 % to 6 % fewer hand-off rows (§6.4). |
| Suites | Equal, except the two baseline end assertions: dataflow 2,807 tests, jvm 474 tests, rule suite 786 successes with 0 false negatives and 0 false positives, the same SARIF (§6.5). |
| Alternative MCT (the cover at the sink) | Ends the fixture, but not OWASP; finds no cover on Conductor and Stirling-PDF (§9.1). |
| Root cause of the Conductor cost | MC removes the coarse DEMAND reply `var(3).MAY/T,D` of the recursive calls in the loop body of `ParametersUtils#replace`. Inside the DEMAND layer this reply covered the finer DEMAND facts of the same start. Without it the finer DEMAND rows go out, the backward run gives finer entries, and in run 7 C2 makes FLOW STAR starts one field deeper, with the container fan-out of the loop (§7). MC for replies of every tail does not change this (§7.3). |

## 1. Notation

The notation is the notation of the cycle document §1: runs, HN, the
fact text `base.path.TAIL/MARK,LAYER`, C2, C5, DT / NT, CURRENT / NEW.
Additional terms:

- **Offer.** One application of a caller fact to a callee at a call: the
  caller reference ρ = (caller owner, caller premise π, caller layer, call,
  stage) (`store/AddedFacts.kt`) and the actual `a` (the caller fact at
  the callee base).
- **Reply.** A result that a callee summary gives at an offer. A
  **saved reply** comes from a record of an earlier run
  (`engine/PersistedSummaryReplay.kt`). A **current reply** comes from a
  publication of the current run (`applySummary`).
- **Cover leaf.** A leaf `μ = b.p.MUST{E}/T,N` of a saved reply, with a
  concrete mark `T`.
- **Covers.** `μ` covers a leaf `λ = b'.q.τ/T',ℓ` when `b = b'`,
  `T = T'`, `p` is a prefix of `q`, and either `q` is longer than `p` and
  `E` admits `q[|p|]`, or `q = p` and `E ⊆ E(λ)`. For a MAY leaf
  (`E(λ)` is empty) the second case needs `E` empty.

## 2. Problem and real trace

### 2.1 OWASP

Launch `mcgate/OWASP-native-1` (native, run limit 11, gate queue 57).
VERIFIED:

| Hand-off | H2 | H3 | H4 | H5 | H6 | H7 | H8 | H9 | H10 | H11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| rows | 18,967 | 303 | 529 | 82 | 172 | 117 | 176 | 117 | 176 | 117 |

The reports are final at run 3 (2,633 confirmed, 0 provisional). From
H7 the hand-off repeats with period 2. The cycle document gives the
chain (§2.3 correction, §2.8): the helper `doSomething` answers the
NORMAL MUST start `var(27).MUST/T` of the post-loop block with the
DEMAND reply `{ret.MAY/T},D` (an inside read of a FLOW STAR premise),
next to the NORMAL reply `{ret.MUST/T},N` of its MUST record. The DEMAND
reply reaches the sink and makes `DemandTarget(var(27).MUST/T)`, which
the hand-off writes as the block entry `var(27).MAY/T`. That is the
entry that made the start. So no row gets finer.

### 2.2 Plain-Java reduction

`InsideCaseCycleSample#arrayLoopDoSome2` (cycle document §2.7) has the
same chain with plain Java code. Native: POLICY (the run limit) in run
13; forward demand edges 9, 4, 6, 10, 10, 10, 10 in runs 1 to 13
(VERIFIED, shadow arm of §6.1, which has native behavior). The repeated
reply is
`callerPremise=var(16).MUST/T pub=arg(0).B.*/FLOW->{ret.MAY/FLOW},D results=[{ret.MAY/T},D]`,
next to the saved NORMAL reply `{ret.MUST/T},N` of the record
`arg(0).B.MUST/FLOW -> {ret.MUST/FLOW},N` at the same offer.

### 2.3 Why a cover rule

Without MUST there is no cycle (cycle document §2.9): an EXACT start at
the entry depth matches no deeper callee premise, and a deep EXACT start
gives a target below the entry. The cycle needs a NORMAL MUST start that
also receives a DEMAND reply. That start already has a NORMAL reply that
covers the DEMAND reply. The store never compares the two, because
layers never subsume each other (ap.md, store law T3). MC is the cover
at the one place where both replies meet: the offer.

## 3. Statement

| Row | Label | Rule |
| --- | --- | --- |
| R0 | CURRENT | `applySummary` gives every result of a current publication to the resume point of the offer. DEMAND and NORMAL results go on side by side. |
| R1 | NEW | In a forward restricted run, at an offer with caller layer N and an actual on layer N (not zero-only), let `f` be a result of a current publication with a DEMAND conclusion. Drop `f` when (a) `f` is a TAINT tree on layer D, (b) `f` is not protected (`nonSubsumable == null`), (c) each leaf of `f` has the MAY tail, and (d) a cover leaf of the same offer covers each leaf of `f`. |
| R2 | NEW | The cover leaves of an offer are the NORMAL MUST leaves with a concrete mark of the results that the saved records of earlier runs give for the same callee, caller reference and actual, computed with the same application as saved replay (`applyRecord`, `applyRecordView`), without pending-demotion lanes. |
| R3 | CURRENT | Saved replay, ND publications, static replies, run 1, backward runs, DEMAND actuals and DEMAND caller premises are unchanged. |

The rule does not change the NORMAL layer, the cover relation of the
store, C2, C5, the hand-off or the driver.

## 4. Why the dropped reply is redundant in its run

1. **The cover is there first.** In a restricted run, `enterCallees`
   replays the saved records of an offer synchronously before the offer
   subscribes (`engine/RunMethodCallServices.kt`, `replayPersistedSummaries`
   before `runnerPort.subscribe`). The saved replay resumes its NORMAL
   results at the same resume point. A current publication reaches the
   offer only through the subscription. So each cover leaf of R2 is at
   the resume point before the reply that it covers. VERIFIED (code;
   the reviewer confirms that this is the only non-zero-only subscribe
   path in restricted runs).
2. **The cover holds every location of the reply.** A MAY leaf `q.MAY/T`
   stands for "some location at or below `q` carries `T`". A cover leaf
   `p.MUST{E}/T` with `p` a prefix of `q` and `E` admitting the next
   accessor holds `T` at every location at or below `q`. So the DEMAND
   fact adds no (location, mark) pair to the caller state at the resume
   point that the NORMAL layer does not already hold.
3. **The images stay covered.** Each operation after the resume point
   maps the MUST fact to facts that cover the image of the MAY fact:
   field reads and writes, calls, returns, sinks on a specific field, type
   filters and cleaners (an EXACT cleaner keeps a MUST fact; a cleaner one
   accessor below gives MUST with a wider exclusion; a deeper cleaner
   demotes the MUST fact to a DEMAND MAY fact at the MUST path, which
   still covers the deeper MAY fact). INFERENCE from the code (reviewer
   attack 5, §10).
4. **What changes.** Only the DEMAND consequences of `f` that the NORMAL
   cover does not make: DEMAND witnesses, `DemandTarget` rows, backward
   seeds, and DEMAND summary rows. These are demand rows, not facts of
   the NORMAL layer. Across runs MC is therefore not exact: other demand
   rows give other entries and other starts in later runs (§7).

## 5. Prototype

`engine/RunMethodCallServices.kt` (branch `proto/must-cover-reply-20261129`):

- `applySummary` calls `dropMustCovered(part, results)` for a current
  publication with a DEMAND conclusion, before `resumeCallees`.
- `savedMustCovers(part)` computes R2 once per key
  (callee, caller reference, actual) and keeps it for the run. It replays
  the saved records into a scratch list: no resume, no statistics, no
  `countRecordCrossing`. The record set of a run is fixed, so the value
  depends only on the key.
- `mustCovers(μ, λ)` is the relation of §1.
- Mode `shadow` counts and logs each drop and keeps the reply. The driver
  prints `BIDI_MUST_COVERED run=N` with the checks, the memo misses, the
  checks with a cover, the drops, the fully covered replies with a
  non-MAY leaf (`coveredNotMay`) and the cover leaves.

One known difference from native saved replay: the scratch replay does
not repeat the `RuntimeDataDomain` guards of `applyRecord` and
`applyRecordView`. They reject only constant bases
(`ap/RuntimeDataDomain.kt`). A constant-base cover leaf can never have
the base of a reply leaf that passed the same guard, so the difference
cannot change a decision. VERIFIED (code).

An earlier form of the rule (acyclic-convergence-proposal §5.4, 23
November) kept the covers per caller reference as saved replay delivered
them. A reply that arrived before the replay of another offer at the same
reference was kept, so the decision depended on the arrival order. This
form keys the covers by the offer and computes them from the record set.

## 6. Gate

Gate queue 57, worktree `wt-mc`, `761f0edb3`. Arms: native (flag off)
and MC (`mustCoverReply=on`), the same build, one launch at a time under
the projects lock. OWASP and Stirling-PDF with the route census.

### 6.1 Fixture

`InsideCaseCycleDiagTest`, 15 entries (the `DoSome2` arms of cycle
document §2.7 and §2.9, `mustOneField`, `mustTwoFields`). VERIFIED:

| Entry | native (shadow) | MC |
| --- | --- | --- |
| `arrayLoopDoSome2` | POLICY, run 13; forward edges 9, 4, 6, 10, 10, 10, 10 | NO_DEMAND_EDGE, run 11; forward edges 9, 4, 5, 7, 3, 0 |
| 14 other arms (`NoRead`, `NoWrite`, `AnyOnly`, `ifDoSome2`, 8 exact-source arms, `mustOneField`, `mustTwoFields`) | NO_DEMAND_EDGE, runs 3 to 9 | the same end and run in each arm |

The report is `inside-case-sink` confirmed in every arm and mode. MC
drops 2 replies in run 5 (`{ret.MAY/T},D` and `{ret.A.MAY/T},D` under
`var(16).MUST/T`) and 5 in run 7 (under `var(16).B.MUST/T`), and none in
the other arms. The shadow arm logs the same drops in runs 5 and 7 and
5 in each of runs 9, 11 and 13: the native cycle (`mc-fixture-20261128/`).

**Acyclic baselines.** `AcyclicTerminationBaselineTest` has 6 acyclic
programs (no loop, no recursion) that natively do not end: each test
asserts RUN_LIMIT at run 101. This is the main acceptance criterion
(acyclic code must reach zero demand rows), recorded as a failing state.
MC makes 2 of them end. VERIFIED (gate queue 57, `fixtures-{mc,native}`):

| Case | native | MC |
| --- | --- | --- |
| `rootMayRenewal` ("root MAY") | RUN_LIMIT, run 101; 4 demand edges, 1 target | **NO_DEMAND_EDGE, run 7**; 0 edges, 0 targets |
| `globalCutGrowth` ("global cut") | RUN_LIMIT, run 101; 4 edges, 1 target | **NO_DEMAND_EDGE, run 7**; 0 edges, 0 targets |
| `protectedGlobalCutGrowth`, `nestedSavedReplay`, `overwriteSavedReplay`, `exactOriginNestedWrite` | RUN_LIMIT, run 101; 7, 5, 5, 2 edges | the same |

The report of each case is the same in both arms (1 confirmed, or 1
provisional for `exactOriginNestedWrite`). So the two tests fail with
MC only on the asserted end (`expected: <RUN_LIMIT> but was:
<NO_DEMAND_EDGE>`). A landing must change these two assertions. The
other 36 tests of the fixture set pass in both arms, and their report
entries are the same.

### 6.2 OWASP

| Arm | End | Results | Hand-off rows H3..H11 | Wall | Drops |
| --- | --- | --- | --- | ---: | --- |
| native | RUN_LIMIT, run 11 | 2,633 / 0 | 303, 529, 82, 172, 117, 176, 117, 176, 117 | 219 s | - |
| MC | NO_DEMAND_EDGE, run 7 | 2,633 / 0 | 286, 481, 18, 31, 0 | 215 s | run 3: 119 checks, 23 drops; no check from run 5 |

VERIFIED. SARIF: the same 2,633 results (rule, file, line, level).
Route census: native 5,370 NORMAL sink entries, MC 5,324. The 46 entries
only in native are all covered by a MC entry (`routecmp.py`: 0 uncovered).
They are the K-dependent EXACT sink leaves that native makes in runs 8 to
11 (cycle document §2.4). The H5 to H7 values of MC (18, 31, 0) are the
values of M1 (cycle document §6.4), without a change of C2.

### 6.3 Conductor

Timeout 1,080 s, one launch per arm. VERIFIED:

| Arm | H5 | H6 | H7 | Run 4 | Run 5 | Run 6 | Run 7 | Run 8 at the timeout | Results |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| native | 25,165 | 149,533 | 85,526 | 1m 53s | 9.2 s | 6m 17s | 1m 7s | 6m 25s | 7 / 0 |
| MC | 25,272 | 136,102 | 187,480 | 1m 54s | 9.3 s | 6m 22s | 2m 59s | 4m 27s | 7 / 0 |

Run 1 control: 22.9 s and 23.1 s (quiet). Peak RSS: native 9.59 GB,
MC 9.55 GB. SARIF: the same 7 results. MC drops 184, 6,929 and 10,948
replies in runs 3, 5 and 7, of 34,868, 40,569 and 54,311 checks. So MC
costs 1m 52s in run 7, and the launch reaches run 8 about 2 minutes
later.

Shadow arm (gate queue 57): native behavior (H6 149,609, H7 85,012,
run 7 1m 6s). It logs 170, 6,674 and 10,005 drops in runs 3, 5 and 7,
and does not make them.

**Equal time, 3,000 s** (gate queue 60, one launch per arm). VERIFIED:

| Arm | End | Run 7 | Run 8 | H6 | H7 | Peak RSS | Heap after GC, last 5 minutes |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| native | OOM in run 8, 2,894 s | 1m 4s | 35m 52s (OOM) | 149,605 | 84,874 | 9.85 GB | 6,743 to 7,393 MB |
| MC | TIMEOUT in run 8, 3,047 s | 3m 38s | 35m 56s (timeout) | 135,367 | 182,181 | 9.57 GB | 7,176 to 7,373 MB |

Heap after Young and Full collections (`gc.log`, cap 8,192 MB) is the
same in both arms to minute 35. After that it grows in both arms to
about 7.4 GB. MC reaches that level about 3 minutes later, which is
close to its later start of run 8 (2m 34s). So the native OOM and the
MC timeout are the same state: neither arm ends run 8, and MC does not
get further in equal time.

### 6.4 Stirling-PDF

Gate queue 57 (three launches per arm, 1,080 s) and the MCT launch of
gate queue 61. Stirling-PDF has two forms (cycle document §6.11: the
identity-hash slot order of the premise groups): a fast form that ends at the run limit in about
155 s with 32 confirmed and 2 provisional, and a slow form that is still
in run 9 or 11 at the timeout with 32 confirmed. VERIFIED:

| Launch | Form | End | Results | Wall | Peak RSS | Run 7 / run 9 | Drops runs 3 / 5 / 7 / 9 / 11 |
| --- | --- | --- | --- | ---: | ---: | --- | --- |
| native 1 | slow | TIMEOUT in run 11 | 32 / 0 | 1,112 s | 9.44 GB | 11.9 s / 3m 25s | - |
| native 2 | slow | TIMEOUT in run 9 | 32 / 0 | 1,112 s | 9.48 GB | 1m 33s / timeout | - |
| native 3 | slow | TIMEOUT in run 9 | 32 / 0 | 1,112 s | 9.62 GB | 1m 53s / timeout | - |
| MC 1 | slow | TIMEOUT in run 11 | 32 / 0 | 1,112 s | 9.83 GB | 24.8 s / 7m 19s | 9 / 86 / 32 / 32 / 10 |
| MC 2 | fast | RUN_LIMIT, run 11 | 32 / 2 | 159 s | 9.60 GB | 2.1 s / 2.3 s | 9 / 96 / 37 / 39 / 39 |
| MC 3 | fast | RUN_LIMIT, run 11 | 32 / 2 | 159 s | 9.34 GB | 2.0 s / 2.3 s | 9 / 93 / 34 / 36 / 36 |
| MCT 1 (no cover found, so native behavior) | fast | RUN_LIMIT, run 11 | 32 / 2 | 152 s | 9.39 GB | 1.4 s / 1.4 s | - |

- SARIF: the slow arms have the same 32 results; the fast arms
  (MC 2, MC 3, MCT 1) have the same 34 results.
- Route census: 126 NORMAL sink entries at 32 sinks in every launch;
  0 native entries uncovered in each MC launch.
- Hand-off rows: MC has 1 % to 6 % fewer rows in each hand-off of the
  same form (slow form H5 to H10: native 1 1,204, 1,298, 952, 1,088,
  851, 1,082; MC 1 1,147, 1,214, 913, 1,028, 814, 1,022).
- MC does not end Stirling-PDF: in the fast form it is at the run limit,
  as native. This document does not analyze the demand that stays.
- The form counts (native 0 of 3 fast, MC 2 of 3 fast) are not a result:
  the form comes from identity-hash slots, and native had 2 of 3 fast in
  the gate of the cycle document. No claim.

### 6.5 Suites

Gate queue 57, the same build, flag on and off. VERIFIED:

| Suite | native | MC |
| --- | --- | --- |
| Fixture set of the termination campaign (dataflow, 38 tests, with report entries) | 38 pass | 36 pass; `rootMayRenewal` and `globalCutGrowth` fail on the asserted end only (§6.1); report entries equal |
| dataflow unit tests | 2,807 pass | 2,805 pass; the same 2 failures |
| jvm unit tests | 474 pass | 474 pass |
| rule suite (bidirectional mode) | 786 successes, 0 false negatives, 0 false positives, 22 disabled | the same; `test-result.json` byte-identical; SARIF 519 results and 1,073 code flows, no difference |

## 7. Root cause of the Conductor cost

Gate queues 58 and 59, worktree `wt-mcd`, Conductor to run 7 with the
hand-off dump (`mcdiag/conductor-{native,mc,all}-d/handoff-runN.txt`).
Row text: `owner | scope | exit | (conclusion => premise)`; a MUST premise
prints as MAY.

### 7.1 The coarse DEMAND reply that MC removes

`ParametersUtils#replace(Map, DocumentContext, String)` calls
`replaceList` and `replace` in its loop body (block 2, entry and exit
port 40). The NORMAL MUST start `var(3).MUST/T` (T = the path-traversal
source mark) offers `arg(0) = var(3).MUST/T` to the recursive calls. Their
DEMAND reply `{arg(0).MAY/T},D` is covered by the saved NORMAL reply
`{arg(0).MUST/T},N`. The 24 November drop log shows this pair as the
most frequent drop in this block (234 drops). VERIFIED.

H5, block 2 of `replace` (default context), exit port 40, premise
`var(3).MUST/T`. VERIFIED:

| Arm | Rows | Rows only in this arm |
| --- | ---: | --- |
| native | 4 | `var(3).MAY/T`, `var(9).MAY/T` |
| MC | 36 | 34 EXACT and MAY rows below `var(3)`: `var(3).$`, `var(3).Bindings#entries.$`, `var(3).HttpHeaders#headerValue.$`, `var(3).ImmutablePair#left.$`, `var(3).HeaderElementIterator#headerElements.MAY`, ... |

In one layer a MAY leaf covers every fact at or below its path
(`ap/Groups.kt`, `subtractSubsumed`, `may`). So natively the reply
`var(3).MAY/T,D` holds the 34 finer DEMAND facts of the same start under
it, and the summary publishes one coarse row. MC removes that reply. The
NORMAL fact `var(3).MUST/T` of the same start covers the 34 facts too,
but MC acts only on the call reply, so the 34 facts go out as rows.

**Statement.** MC is not closed under the DEMAND layer's own cover. It
removes a DEMAND leaf that also held other DEMAND leaves of the same
start, and it keeps those leaves.

### 7.2 How the finer rows widen run 7

The difference grows over the next two hand-offs. VERIFIED
(`dumpdiff.py`):

| Hand-off | native rows | MC rows | only native | only MC |
| --- | ---: | ---: | ---: | ---: |
| H5 | 26,057 | 26,471 | 345 | 759 |
| H6 | 151,788 | 138,079 | 22,182 | 8,473 |
| H7 | 87,838 | 200,048 | 13,731 | 125,941 |

The three loop bodies (block 2 of `replace` in two contexts and of
`replaceList`) hold most of the difference in each hand-off. H7 rows of
these loop bodies by the premise of the row. VERIFIED (`premdepth.py`):

| Premise kind | native premises / rows | MC premises / rows |
| --- | --- | --- |
| FLOW `*`, depth 3 | 24 / 2,460 | 25 / 15,579 |
| FLOW `*`, depth 4 | 2 / 2 | 21 / 53,907 |
| concrete `*`, depth 2 | 257 / 9,335 | 258 / 36,071 |
| concrete `$`, depth 2 | 203 / 4,768 | 239 / 17,711 |
| all kinds | 76,750 rows | 187,308 rows |

A FLOW STAR premise at depth 4, for example
`var(3).Iterator#Element.Map$Entry#Value.Iterable#Element.Iterator#Element.*/FLOW`,
has 3,400 rows in MC: FLOW MAY conclusions at depth 3 over the
pass-through fields of the container models
(`HeaderElementIterator#headerElements`, `Bindings#…`, `HttpHeaders#…`,
`Map#…`, …). Native has 2 such premises with one row each.

So the chain is (INFERENCE for the link from H6 to the C2 starts, which
no owner trace tested): MC removes the coarse DEMAND rows of the loop
bodies; H6 has fewer coarse entries (22,182 rows only native) and
finer ones; in run 7 C2 starts the finer entries one counted field
lower; the deeper FLOW STAR premises publish the depth-3 fan-out of the
container fields. This is the depth family of the cycle document §6.5
and §6.8 (the loop of `ParametersUtils#replace` over its iterator
aliases). Native keeps this fan-out under coarse DEMAND rows that the
redundant reply renews in each forward run.

### 7.3 MC for replies of every tail does not remove the cost

Diagnostic mode `all` (`a0b31e6eb`) also drops covered DEMAND replies
with EXACT, STAR and MUST tails (an EXACT leaf at the MUST path is
covered). Conductor to run 7. VERIFIED:

| Arm | Drops runs 3 / 5 / 7 | H6 | H7 | Run 7 |
| --- | --- | ---: | ---: | ---: |
| native | - | 149,595 | 84,905 | 1m 13s |
| MC | 170 / 6,682 / 11,149 | 136,083 | 188,385 | 2m 58s |
| MC, all tails | 361 / 9,799 / 16,038 | 133,933 | 179,076 | 3m 50s |

In the `all` arm the MUST-premise rows of §7.1 are gone. But the
DEMAND STAR starts of the same loop body (for example
`var(3).Map$Entry#entryData.*/T`, on layer D by the STAR start rule) now
publish the 30 finer rows (native: 2 rows). MC does not act under a
DEMAND start, and its DEMAND replies are the DEMAND replies of the same
recursive callees, whose own summaries changed. H7 has the same depth-4
FLOW fan-out (21 premises, 53,207 rows). So the cost is not in the tail
of the dropped reply. It is in the demand that the coarse rows held.

## 8. Execution site and volume

| Operation | Site | Volume (largest project, Conductor, per forward run 3 / 5 / 7) |
| --- | --- | --- |
| check | each DEMAND current reply at a NORMAL offer | 34,868 / 40,569 / 54,311 |
| cover computation (one scratch saved replay) | each new key (callee, ρ, actual) | 5,415 / 5,069 / 6,802 |
| cover test | each leaf of a checked reply against each cover leaf | cover leaves 375 / 3,128 / 7,130 |
| drop | each covered reply | 184 / 6,929 / 10,948 |

OWASP: 119 checks, 88 cover computations, 23 drops (run 3 only).
Stirling-PDF: 825 to 1,493 checks and 9 to 96 drops per forward run.
The checks are cheap relative to the run. The cost of MC on Conductor is
the widening of §7, not the checks: run 5, with 6,929 drops, takes
9.3 s in both arms.

## 9. Trivial alternatives

| Alternative | Result |
| --- | --- |
| No rule | OWASP stays on its period-2 cycle to the run limit (§2.1). |
| Covers per caller reference, in arrival order (§5.4 of the acyclic-convergence proposal) | Order dependent (§5). Measured 23 November: the same Conductor widening (H7 181,935). |
| MC for replies of every tail | Tested (§7.3): the same widening. |
| MC only for acyclic callees | A scope switch. Rejected by the user (memory: scope switches). The 23 November data shows that the growth is in a caller loop body, not in a cyclic callee. |
| MCT: drop the `DemandTarget` and the backward seed of a DEMAND sink witness when a NORMAL MUST witness of the same start at the same sink covers it (at the sink, not at the reply) | Tested (§9.1): it closes the fixture, but **not OWASP**. |
| O1: the target keeps the address of the callee premise | Not tested (cycle document §2.8). |

### 9.1 MCT: the cover at the sink

Branch `proto/must-cover-target-20261128` (`730b5af43`, on the diagnostic
branch), flag `-Dorg.opentaint.bidi.mustCoverTarget=on|shadow`. In a
forward restricted run, a DEMAND sink witness with one edge (a TAINT
tree, not protected) is covered when the NORMAL MUST witnesses of the
same start, sink and rule cover each of its leaves (the relation of §1).
A covered witness still marks the report as reached. It makes no
`DemandTarget` and no backward seed. The DEMAND facts and their summary
rows stay, so the coarse rows of §7.1 stay. The prototype counts a
DEMAND witness that a NORMAL witness covers only after it arrived
("late").

VERIFIED (fixture output `mc-fixture-20261128/ot-mct-{on,shadow}.txt`,
gate queue 61):

| Case | native (shadow) | MCT |
| --- | --- | --- |
| `arrayLoopDoSome2` | POLICY, run 13 | NO_DEMAND_EDGE, run 11. Covered witnesses: 3 in run 5 (`{arg(0).MAY/T},D` under `var(16).MUST/T`), 4 in run 7 (under `var(16).Node#b.MUST/T`). Run 3: 6 witnesses, 3 covered late. |
| 14 other fixture arms | NO_DEMAND_EDGE, runs 3 to 9 | the same end and run in each arm; no covered witness |
| OWASP | RUN_LIMIT, run 11; H7 to H11: 117, 176, 117, 176, 117 | **RUN_LIMIT, run 11**; H3 to H11: 300, 511, 65, 146, 88, 146, 88, 146, 88. 2,633 / 0, SARIF equal, route census 0 uncovered. DEMAND witnesses / covered per run 3, 5, 7, 9, 11: 86/22, 22/2, 52/8, 52/8, 52/8 |
| Conductor to run 7 | H6 149,595, H7 84,905, run 7 1m 13s (dump launch, queue 58) | H6 149,587, H7 85,120, run 7 1m 6s; 69 DEMAND witnesses per forward run, 0 covered |
| Stirling-PDF | §6.4 | fast form, the same as native; 238, 180, 155, 85, 85 DEMAND witnesses, 0 covered |

On Conductor and Stirling-PDF MCT finds no cover, so it changes
nothing there. It does not widen Conductor, and it does not end anything.
So MCT keeps a period-2 cycle on OWASP: 44 of the 52 DEMAND witnesses
of each forward run from run 7 have no NORMAL witness of the same start
at their sink. INFERENCE (no owner trace): the uncovered DEMAND reply
also goes into callees as a DEMAND actual. There it makes a DEMAND start,
whose sink witness has no NORMAL witness of the same start. The callee
`DemandTarget` then goes back to the NORMAL MUST start of the caller
through a DEMAND link, and `DemandTarget` carries no sink, so the caller
cannot test it against its NORMAL target. MC acts before the reply goes
into any callee, so it does not have this gap.

## 10. Reviewer attack

A read-only reviewer got the code and the intended claim (not this
document) with the task to break MC. Verdicts: CONFIRMED (true in the
code), PLAUSIBLE (possible, not shown in a launch), REFUTED.

| # | Attack | Verdict | Response |
| --- | --- | --- | --- |
| A1 | A NORMAL target never crosses a DEMAND link (`applyTarget`: a `NormalTarget` is skipped when the caller layer, the selected actual or the link is DEMAND). If the dropped reply was the only DEMAND witness under a NORMAL start P at a sink, a caller H that reaches P only through a DEMAND link loses `DemandTarget(P)` and the backward seed, so its route is not served. | PLAUSIBLE | Starts are kept per (initial, layer) (`addInitial`, `AdmittedInitial`), so a DEMAND actual that C2 admits gets its own DEMAND start, whose facts are DEMAND and whose replies MC never drops. The attack needs a DEMAND link to the NORMAL start without a DEMAND start. Measured: OWASP route census 0 uncovered (§6.2); Stirling-PDF route census equal in all 6 launches (§6.4). No fixture yet. |
| A2 | The decision depends on the arrival order. A publication that arrives after two offers `x.f.MUST` and `x.g.MUST` meets the merged actual `x{f,g}` and sees both covers; one that arrives between them sees one. A tree with one leaf under each is dropped in the first order and kept in the second. | CONFIRMED (code) | Keying by the offer removes the dependence on the replay order of other offers (§5), but not on how the subscription merges actuals. The same holds for any drop rule in a monotone engine: a fact that arrives before its cover goes on. Not separable in the launches: MC 2 and MC 3 (the same form) drop 96 / 37 / 39 / 39 and 93 / 34 / 36 / 36 replies, but native launches of one form also differ (H5 1,204 and 1,223). Results and routes are equal in all launches. |
| A3 | The alias stage of a call admits DEMAND facts always and NORMAL facts only when they are not an identity part (`Guard.MemoryEffect`, `interp/CallPlan.kt`). So the DEMAND reply can reach an alias of the actual that the NORMAL identity cover does not reach. | PLAUSIBLE (low) | It breaks only when the call-site alias set is wider than what earlier writes and copies covered (static-field aliases, unknown aliases). Not tested. |
| A4 | The scratch replay differs from native saved replay. | REFUTED (code) | It mirrors `applyRecord` and `applyRecordView`, without pending-demotion lanes; the missing guards only reject constant bases (§5); the merged actual gives at most the union of the covers of its offers. |
| A5 | An operation after the resume point separates the DEMAND fact from its cover (cleaner, write, read, sink on a field, type filter). | REFUTED (code) | See §4 item 3. Provisional reports: `reachedSinkReportIds` is filled for both layers, and a covered DEMAND witness has a NORMAL witness at the same sink. |
| A6 | Conjunctive (ND) summaries, return to the caller's caller, zero-only subscriptions, DEMAND actuals, FLOW marks, protected replies, the hand-off compactor. | REFUTED (code) | ND and static replies are never dropped; the guards exclude the others; the compactor selects within an owner group. |
| A7 | (Found by the gate.) MC widens Conductor. | CONFIRMED | §6.3, root cause §7. |

## 11. Blind spots

- One launch per arm on OWASP and Conductor (1,080 s and 3,000 s). One
  MCT launch per project.
- No fixture for A1 and A2. The route census covers A1 only on the
  projects that have it (OWASP, Stirling-PDF), not on Conductor.
- The link from the H6 entries to the deeper C2 starts of run 7 (§7.2) is
  an inference from the row counts; no owner trace of `replace` block 2
  was made on the current base.
- ThingsBoard: run 1 goes out of memory; MC acts only from run 3.
- No Lean model and no proof: the design guide asks for proofs only for a
  WI rule.

## 12. Withdrawal condition and WI classification

Withdrawal condition: withdraw MC if (1) a reference project changes a
confirmed or provisional result, (2) the route census loses an uncovered
NORMAL sink entry, (3) a suite changes a result, or (4) a reference
project is slower or uses more memory in equal time.

**Classification: not WI alone.**

For MC (VERIFIED):

- OWASP ends with NO_DEMAND_EDGE in run 7 instead of the run limit
  (§6.2).
- The plain-Java fixture ends (§6.1).
- 2 of the 6 acyclic baselines end in run 7, with the same report
  (§6.1). This is progress on the main acceptance criterion.
- Results, SARIF and the route census are equal on all projects, in
  each form of Stirling-PDF (§6.2 to §6.4). The suites are equal,
  except the two baseline end assertions (§6.5).

Against MC (VERIFIED): on Conductor, run 7 takes 2m 59s against 1m 7s,
and H7 has 2.2 times the rows (§6.3). In equal time (3,000 s) both arms
stop in run 8 at the heap limit, so withdrawal condition (4) does not
fire on the end state. But the run-7 cost is a negative consequence,
and the design guide permits WI only without negative consequences.

Where the cost comes from: the dropped reply is redundant in its run
(§4). The cost is in later runs. The coarse DEMAND rows that the reply
renewed in each forward run held finer demand in the loop bodies of
`ParametersUtils#replace`. Without them the finer demand goes one field
deeper and meets the container fan-out of that loop (§7). INFERENCE: this
is the family of cycle document §6.5 and §6.8, so the maker is the loop
fan-out, not MC.

MCT, the cover at the sink, is not a replacement: it does not end OWASP
(§9.1).

Open items for a WI claim: (a) the Conductor run-7 cost; (b) A1 has no
fixture; (c) A2 is CONFIRMED in the code (§10).

## 13. Checklist

```text
[x] Failure class and real trace (project, run, owner, count)        §2.1
[x] Ablation result on the real case                                  cycle document §2.6, §2.7; §6.1
[x] Native prototype result: findings, time, memory, 3 launches       §6 (Stirling-PDF 3 + 3)
[x] Execution site and measured volume of each new operation          §8
[x] Selected semantic scope: changed / unchanged                      §3 (R0-R3), §4
[ ] Proof scope, and each difference between model and production    not WI: no model
[x] Withdrawal condition                                              §12
[x] WI classification                                                 §12
[ ] Proofs                                                            not WI
[x] Shadow mode on the fixture                                        §6.1
[x] Reviewer attack                                                   §10
[x] Root cause of the measured cost (Conductor)                       §7
[x] Trivial alternative: replies of every tail                        §7.3
[x] Trivial alternative: the cover at the sink (MCT)                  §9.1
[x] Equal-time gate (Conductor, 3,000 s)                              §6.3
[x] Suites (fixtures, dataflow, jvm, rule suite)                      §6.5
[ ] Fixtures for reviewer attacks A1 and A2                           §10, §11
```

## 14. Evidence paths

- `mc-fixture-20261128/`: fixture output with MC on (`ot-mc-on.txt`) and
  in shadow mode (`ot-mc-shadow.txt`), the reduced trace of
  `arrayLoopDoSome2` with MC (`mcA.txt`), the sed filter `sh2.sed`, and
  the MCT fixture output (`ot-mct-on.txt`, `ot-mct-shadow.txt`).
- `mcgate/`: gate queue 57 (`scripts/gate-queue57.sh`, log
  `gate-queue57.out`): `OWASP-{native,mc}-1`, `conductor-{native,mc}-1`,
  `Stirling-PDF-{native,mc}-{1,2,3}` with `.routes`, the suites
  (`fixtures-*`, `unit-dataflow-*`, `unit-jvm-*`, `rule-*`), the Conductor
  shadow arm `conductor-shadow-1`; gate queue 60 (`conductor-{native,mc}-long`).
- `mctgate/`: gate queue 61 (`scripts/gate-queue61.sh`, log
  `gate-queue61.out`): `OWASP-mct-1`, `conductor-mct-d` (to run 7, with
  the hand-off dump), `Stirling-PDF-mct-1`, with `.routes`.
- `mcdiag/`: gate queues 58 and 59: `conductor-{native,mc,all}-d` with
  `handoff-run3..7.txt` and `store-run5..7.txt` (owners `ParametersUtils`).
- Tools: `scripts/dumpdiff.py`, `scripts/routecmp.py`; the per-premise
  diff and depth counts of §7 come from `scripts/premdiff.py` and
  `scripts/premdepth.py`; the SARIF comparison from `scripts/sarifcmp.py`.

## 15. Decisions for the user

**D1. Fix the maker first, then gate MC again (recommended).** Trace
run 7 of `ParametersUtils#replace` block 2 with MC on. Find the rule
that starts the depth-4 FLOW STAR premises of §7.2, with their
3,400-row fan-out, and fix it there. This is direction O3 of the cycle
document, now with a concrete target. Reason: the rows that MC exposes
come from the loop fan-out, so the fix belongs at that maker and not in
a switch on MC. Also, INFERENCE: the same fan-out family stops native
Conductor in run 8.

**D2. Land MC now, as a non-WI rule.** OWASP and two acyclic baselines
end, and no result or route changes. The two baseline tests change from
RUN_LIMIT to NO_DEMAND_EDGE. The price is the Conductor run-7 cost and
a larger H7 into run 8. Conductor ends in the same run in both arms in
1,080 s and in 3,000 s.

**D3. Stop O2 and try O1.** O1 (the target keeps the address of the
callee premise, cycle document §2.8) changes targets, not replies. It is
not tested. MCT (§9.1) shows that a target-level cover at the sink alone
does not end OWASP.
