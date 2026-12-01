# MUST cover landing (SA, SA7, HZ, H1S): implementation and performance

Date: 30 November - 1 December 2026. Final build: `saloed/bidirectional`
at `e3f1d7d59`: rules SA1-SA4, SA7, HZ and H1S, as planned. Rules SA2
and SA4 (the block form of SA) were withdrawn by the gate in `bec5416eb`
(§6) and returned by the user decision of 1 December: the implementation
stays consistent with the plan. The engine code of the final build is
that of `4e3f0c60c`, and the project launches of §3-§5, §7-§9 are of
that build ("the landed build", "new"). §4.3 is a record of the build
without SA2 (`bec5416eb`).
Implementation proposal:
[must-cover-apply-implementation.md](../../spec/must-cover-apply-implementation.md)
(revision 4). Design record:
[must-cover-apply-20261130.md](../design/must-cover-apply-20261130.md).
Parent: `e79ecdf43` (engine code = `ba69bbb72`, the backward condition
landing), measured in
[bidirectional-backcond-landing-20261126.md](bidirectional-backcond-landing-20261126.md).
Baseline: the legacy analyzer at `54ad708fe`, saved runs (not run again).
Next iteration:
[bidirectional-next-iteration-mustcover-20261130.md](../design/bidirectional-next-iteration-mustcover-20261130.md).

## 0. Summary

- **Implementation.** SA1-SA4, SA7, HZ and H1S are landed as planned,
  as plain semantics, with no switch, census or counter. The gate found
  no gain of SA2 over SA1 (§6); SA2 stays by the user decision. The
  module suite (2,837 tests), the jvm suite (474) and the rule suite
  (786 OK, 0 FP, 0 FN, 22 disabled) pass. Two pins of
  `AcyclicTerminationBaselineTest` changed: SA ends `root MAY` (run 9)
  and `global cut` (run 5) by empty demand, with the same report
  (§1.3). **Please review this pin change.**
- **No result changed.** On all four projects the confirmed and
  provisional results are those of the parent. Conductor and
  Stirling-PDF SARIF files are byte-identical; OWASP has the same 2,633
  results and code flows (§3).
- **False negatives against the baseline:** OWASP, Conductor and
  Stirling-PDF none (the 8 Stirling-PDF "missing" occurrences are the
  known location twins). ThingsBoard all 15: run 1 stops at the memory
  guard at 4.33 M events, as in the parent (§9).
- **Performance** (paired, interleaved launches on the same machine
  state, §4.2):

  | Project | End | Change against the parent |
  | --- | --- | --- |
  | OWASP | run limit, run 11 (as before) | none: 118.9-125.1 s parent, 120.6-130.0 s new |
  | Conductor | timeout in backward run 8 (as before) | runs 4, 6, 7: −14%, −14%, −59% (88 / 283 / 26 s against 103 / 327 / 62 s); −24% CPU in these runs |
  | ThingsBoard | OOM in run 1 (as before) | none: the same wall at the same event count |
  | Stirling-PDF | run limit, run 11 | **no stall** in 18 launches with HZ + H1S (parent: 3 of 7 stall to a timeout); 63-67 s (fast form) or 87-92 s (slow form, the parent's time without a stall); the landed build is slow in 6 of 8 launches, the code without SA2 in 2 of 10 |

  HZ and H1S give all the project gains: the arm without SA has the same
  times. SA's gain is the 2 acyclic baselines. The rules cost at most
  0.06% of the samples of a launch (§8.1).
- **Last reached run:** OWASP 11, Conductor 8 (timeout), ThingsBoard 1
  (OOM), Stirling-PDF 11 (§5).
- **OWASP still does not end by empty demand** (risk R1 of the
  proposal). A diagnostic launch shows the cycle: 5 servlets with a
  parameter loop and a Base64 helper; the rows are FLOW `[any]` DEMAND
  rows next to STAR NORMAL rows, and ZERO block rows in the backward
  runs, which no rule covers (§6.4).
- **Hot spots** are those of the parent: the loop output restriction
  (58-71% of Conductor runs 4, 6, 8), form building (35-80% of run 1),
  and a full record re-index at each barrier (4-9% of OWASP and
  Stirling-PDF) (§8).
- **ThingsBoard memory:** most of the 6.3 GB engine state belongs to
  open work; a release of complete actors frees only 0.5-0.8 GB (the
  parent estimate was 3.5 GB). Loop runtimes, caller inputs and the
  collection structures must shrink together (§9).
- **Next iteration:**
  [bidirectional-next-iteration-mustcover-20261130.md](../design/bidirectional-next-iteration-mustcover-20261130.md),
  ranked: ThingsBoard run-1 memory (T1-T3), a run-level memo of loop
  observations for the Conductor timeout (L1), a FLOW normal form for
  the launch-dependent hand-offs (F1), the OWASP cover gaps (O1), then
  cost items (C1, R1, E1). The user selected L1, F1 and O1 for the next
  iteration.

## 1. Implementation

> The four rules are landed as plain semantics: no switch, no census, no
> counter. The code follows the proposal, with one correction of the
> proposal itself (§1.2).

### 1.1 Commits

| Commit | Content |
| --- | --- |
| `0c9a75f00` | Rules SA, SA7, HZ and H1S (proposal §Code C1-C5) |
| `4e3f0c60c` | SA4: the block cover replay selects the saved records with `selectSavedRecords`, not with `savedRows`. `savedRows` increments diagnostic selection counters, and a landed rule must not touch them. |
| `9a9b08394` | Tests T1-T3, T15-T20: cross-layer cover, HZ at the hand-off, H1S lane normalization |
| `076ce06cd` | Tests T4-T14, T21, T22: SA and SA7 at method offers, SA2 at block offers, whole-run tests |
| `d8ff8d7af` | Changed pins: two acyclic termination baselines now end by empty demand (§1.3) |
| `bec5416eb` | SA2 and SA4 withdrawn by the gate (§6): `BlockSummaryLinks` and `MethodBlockRuntime` are back to the parent code; T11-T14 pin the native block outcome |
| `e3f1d7d59` | SA2 and SA4 returned (user decision): the code and tests of `d8ff8d7af` |

Code (paths below
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`):

| Rule | Where | Change |
| --- | --- | --- |
| Cover relation (C1) | `store/CrossLayerCover.kt` (NEW) | `crossLayerRemaining` (TAINT), `crossLayerRemainingFlow` (FLOW), `crossLayerRemainingAny` |
| SA1, SA3, SA7 (C2) | `engine/RunMethodCallServices.kt` | under a ZERO caller premise, in a forward restricted run, a DEMAND reply of an `InitialAp` publication is applied per input leaf; the remaining part of each leaf result goes on; a used NORMAL identity cover is sent again once with the identity flag false |
| SA2, SA4 (C3) | `engine/BlockSummaryLinks.kt`, `engine/MethodBlockRuntime.kt` | the same at a block completion under a ZERO link premise, before `parent.addCompletion`; the cover set is the gate-off scratch replay of the saved block records of the leaf, relabeled NORMAL. Withdrawn in `bec5416eb`, returned in `e3f1d7d59` (§6). |
| HZ (C4) | `store/RunSummaries.kt`, `engine/BlockRunState.kt` | the forward restricted hand-off read removes from each non-ZERO `InitialAp` DEMAND row the part that the NORMAL rows of the same premise cover |
| H1S (C5) | `ap/Groups.kt` (`subsumeTaintLane`), `driver/HandoffLaneNormalization.kt` (NEW), `driver/HandOff.kt` | runs ≥ 2, both directions: each TAINT lane (premise, base, layer, protection class) with two or more rows loses the coordinates that the other rows cover, in a launch-independent order |

### 1.2 Differences from the proposal

| # | Proposal | Landed | Reason |
| --- | --- | --- | --- |
| 1 | Row HZ2 says that PremiseSet rows do not change; the code snippet C4 did not skip them | The code skips PremiseSet rows. The proposal is corrected: HZ1 now says "an `InitialAp` that is not ZERO", and the C4 snippet has the skip. | The rule text (HZ2) is the decision; the snippet was wrong. |
| 2 | SA4 used `savedRows` in the snippet | `selectSavedRecords` (`4e3f0c60c`) | `savedRows` changes diagnostic counters (decision D5: no in-code counter in a landed rule). |

The engine-level tests found no other difference between the landed code
and the proposal. Each native value in T4-T14 and T22 was computed on the
parent `e79ecdf43` as well.

### 1.3 Suites and changed pins

| Suite | Result |
| --- | --- |
| `opentaint-dataflow` module (included build, own task) | 2,837 tests; 2 failures before the pin change, 0 after |
| `jvm` module | 474 tests, 0 failures |
| Rule suite, bidirectional mode (`docs/rule-testing.md`) | OK 786, FP 0, FN 0, disabled 22 |

The two failures were pins of `AcyclicTerminationBaselineTest`. That test
pins the run limit (run 101) for 6 acyclic programs. Rule SA ends two of
them by empty demand. The report entries do not change:

| Case | Before (parent) | Now |
| --- | --- | --- |
| `root MAY` | RUN_LIMIT at run 101, 1 target demand, 1 confirmed | NO_DEMAND_EDGE at run 9, 0 target demand, 1 confirmed |
| `global cut` | RUN_LIMIT at run 101, 1 target demand, 1 confirmed | NO_DEMAND_EDGE at run 5, 0 target demand, 1 confirmed |
| other 4 cases | RUN_LIMIT at run 101 | unchanged |

The new pins are in `d8ff8d7af`. **Please review this pin change.** It
is the expected effect of SA (proposal §Gate, "acyclic baselines: native 0,
prototype SA 2").

## 2. Configuration

- Harness: `scripts/benchmark_bidi_projects.py`. It runs the Gradle task
  `runProjectAnalyzer` directly, not the CLI.
  - Continuous JFR (profile settings) for the whole launch.
  - async-profiler 30 s CPU windows: 60 s into run 1 (`normal`), 60 s into
    each run of `--profile-runs`, and at the time limit minus 60 s
    (`near-limit`).
  - A heap snapshot when the MemoryManager guard reports OOM.
- Project parameters as in the configuration (OWASP as in
  `.github/workflows/ci-analyzer-owasp.yaml`):

| Project | Heap | Analysis timeout |
| --- | --- | --- |
| OWASP | 8 GiB | 1,000 s |
| Conductor | 8 GiB | 1,080 s |
| ThingsBoard | 12 GiB | 1,080 s |
| Stirling-PDF | 8 GiB | 1,080 s |

- One launch at a time under the shared projects lock. Each launch waits
  for a 1-minute load below 5 (at most 30 minutes). The machine has 20
  CPUs. The load includes the analyzer threads.

| Launch | Build | Load median (max) |
| --- | --- | --- |
| OWASP | `4e3f0c60c` | 3.0 (4.0) |
| Conductor | `4e3f0c60c` | 3.5 (10.1) |
| ThingsBoard | `4e3f0c60c` | 8.2 (14.5) |
| Stirling-PDF 1, 2, 3 | `4e3f0c60c` (+ test commits) | 5.9 (7.3), 6.1 (8.7), 5.7 (7.9) |
| Paired control, OWASP and Conductor (§4.2) | parent `e79ecdf43`, new `d8ff8d7af`, arm HZ + H1S | 3.2-5.5 |
| Paired control, Stirling-PDF (§4.2) | parent, arm HZ + H1S, step 1 `60927e640`, new | 2.8-7.2 |
| Build without SA2 (§4.3) | `bec5416eb` | 3.6-7.1 |

  The parent launches of 26 November ran at a load median of 8-22
  (Stirling-PDF 10.4-14.2). So a single launch of this campaign is not
  comparable with a single parent launch: the paired control (§4.2) is the
  time evidence.
- Heap after GC: Young and Full pauses only (G1 Remark and Cleanup pauses
  report a heap that includes new allocation).
- Captures of the parent campaign (hprof, JFR, async-profiler files) were
  deleted before the launches. The captures of this campaign (the
  ThingsBoard hprof, 186 JFR and async-profiler files, 7.4 GB) were
  deleted after the analyses of §7-§9. The derived tables were kept.
- Campaign data: `/drive-testcomp/opentaint-go-rules/mustcover-landing-20261130/`.

| Directory | Content |
| --- | --- |
| `projects/`, `projects-stirling-{2,3}/` | launches of the landed build |
| `final/` | launches of the build without SA2, `bec5416eb` (§4.3); `unit-final/`, `rule-suite-final/` its suites |
| `diag/` | the hand-off diagnostic launches (OWASP, Stirling-PDF) |
| `control/` | paired control launches and the gate arms (§4.2, §6) |
| `compare*/` | comparison with the baseline (`scripts/compare_bidi_projects.py`) |
| `analysis/sarif-vs-parent.jsonl` | SARIF comparison with the parent |
| `analysis/perf/hotspots.md` (+ `data/`, `tools/`) | hot spots per run, new-rule cost, run-1 transition |
| `analysis/heap/heap-thingsboard.md` (+ tables) | ThingsBoard heap census at the guard |
| `unit/`, `rule-suite/`, `scripts/` | suites and scripts |
| branches `proto/mustcover-nosa-20261130`, `proto/mustcover-step1-20261130`, `proto/mustcover-diag-20261130` | the gate arms and the hand-off diagnostic (not for landing; the worktrees were removed) |

## 3. Reported vulnerabilities

### 3.1 Against the baseline

The key is rule ID, sink fingerprint, full method signature and
occurrence count (`scripts/compare_bidi_projects.py`).

| Project | Baseline | New | Shared | Missing | Extra | Missing: cause |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| OWASP | 2,633 | 2,633 | 2,633 | 0 | 0 | — |
| Conductor | 7 | 7 | 7 | 0 | 0 | — |
| ThingsBoard | 15 | 0 | 0 | 15 | 0 | run-1 OOM (§9), pre-existing |
| Stirling-PDF, each of 3 launches | 24 | 34 (32 confirmed + 2 provisional) | 16 | 8 | 18 | 8 location twins, pre-existing |

- The 6 missing keys (8 occurrences) and the 9 extra keys (18
  occurrences) of Stirling-PDF are, in each launch, the same JSON sets as
  in the complete parent launch (`compare*/Stirling-PDF-{removed,added}.json`
  against `backcond-landing-20261126/compare-stirling-3/`). The cause is
  known (P3 report §3.1-3.2): the same confirmed findings at another
  `return` of the same method, and the `xss#sink#1` method pairs. They
  are not false negatives.
- **False negatives:** OWASP, Conductor and Stirling-PDF have none.
  ThingsBoard has 15, all from the run-1 OOM. The rules of this landing
  do not act in run 1 (§9).

### 3.2 Against the parent: no result changed

| Project | New against parent | Data |
| --- | --- | --- |
| OWASP | the same 2,633 results and the same code flows; only the order differs | `analysis/sarif-vs-parent.jsonl` |
| Conductor | byte-identical SARIF (7 confirmed) | same |
| ThingsBoard | no report in either build (run-1 OOM) | same |
| Stirling-PDF, launches 1-3 | each byte-identical to the complete parent launch (32 confirmed + 2 provisional) | same |

The parent timeout launches of Stirling-PDF have 32 confirmed and no
provisional result. Their 2 provisional results come at the end of the
analysis, which those launches did not reach. The 2 provisional results
(`java.security.xss#sink#1` in `UserController`) are provisional in each
complete launch of both builds.

The rule suite has the same result as the parent (786 OK). The gate rule
1 of the proposal ("each report is equal to native") holds.

## 4. Performance overview

### 4.1 Launches of the landed build

Engine seconds per run (`BIDI_RUN_END`). `*` marks the run that ended
the launch.

| Project | End | Engine s | Runs 1-11 |
| --- | --- | ---: | --- |
| OWASP | RUN_LIMIT, run 11 | 122.9 | 80.7, 22.6, 8.5, 1.2, 0.9, 0.1, 0.2, 0.0, 0.1, 0.1, 0.1 |
| Conductor | TIMEOUT in run 8 | 1,054.3 | 18.6, 38.8, 7.5, 89.2, 8.6, 286.7, 23.8, 568.2* |
| ThingsBoard | OOM in run 1 | 195.7 | 195.7* |
| Stirling-PDF 1 | RUN_LIMIT, run 11 | 89.8 | 20.7, 13.0, 4.1, 3.1, 0.9, 3.5, 1.4, 12.1, 2.2, 14.9, 4.1 |
| Stirling-PDF 2 | RUN_LIMIT, run 11 | 88.6 | 20.7, 13.1, 3.9, 3.3, 0.9, 3.4, 1.3, 11.8, 2.1, 14.8, 3.9 |
| Stirling-PDF 3 | RUN_LIMIT, run 11 | 63.0 | 20.6, 13.2, 3.9, 3.0, 0.9, 2.2, 0.6, 3.7, 0.5, 4.5, 0.6 |

The parent launches (26 November, higher load):

| Project | End | Engine s | Runs |
| --- | --- | ---: | --- |
| OWASP | RUN_LIMIT, run 11 | 144.5 | 90.8, 29.0, 9.8, 1.3, 1.1, 0.2, 0.4, 0.2, 0.2, 0.1, 0.3 |
| Conductor | TIMEOUT in run 8 | 1,046.2 | 24.2, 48.0, 9.4, 122.5, 10.5, 408.4, 75.0, 330.3* |
| ThingsBoard | OOM in run 1 | 354.0 | 354.0* |
| Stirling-PDF 1, 2 | TIMEOUT in run 9 | 1,058.7, 1,053.6 | run 7: 99.0, 125.9; run 9: 867.0*, 836.9* |
| Stirling-PDF 3 | RUN_LIMIT, run 11 | 116.2 | 25.2, 16.4, 5.9, 4.2, 1.7, 10.1, 2.3, 15.8, 3.0, 15.3, 3.4 |

### 4.2 Paired control: the same machine state

> Interleaved launches of three builds under the same machine state:
> parent `e79ecdf43`, the landed build, and the arm HZ + H1S (SA1, SA2
> and SA7 off; `proto/mustcover-nosa-20261130`, `dfdd942ff`). The first
> launch in a fresh worktree compiles it and is a warm-up.

**Conductor** (one launch per arm, load median 3.5-3.7). Engine seconds
per run:

| Run | Direction | Parent | New | HZ + H1S |
| ---: | --- | ---: | ---: | ---: |
| 1 | forward | 19.7 | 18.5 | 18.5 |
| 2 | backward | 39.0 | 38.4 | 39.4 |
| 3 | forward | 7.7 | 7.5 | 7.6 |
| 4 | backward | 102.5 | 88.1 (−14%) | 86.6 |
| 5 | forward | 9.1 | 8.2 | 8.2 |
| 6 | backward | 327.2 | 282.9 (−14%) | 281.2 |
| 7 | forward | 62.0 | 25.5 (−59%) | 27.6 |
| 8 | backward | 470.4, TIMEOUT | 570.2, TIMEOUT | 572.2, TIMEOUT |
| total | | 1,051.6 | 1,053.5 | 1,054.6 |

| Measure | Parent | New | HZ + H1S |
| --- | ---: | ---: | ---: |
| Process CPU s, runs 4 / 6 / 7 | 302 / 801 / 155 | 205 / 664 / 82 | 201 / 663 / 82 |
| Heap after GC, max per run 4 / 6 / 7 / 8, MB | 5,865 / 6,077 / 5,639 / 5,178 | 5,876 / 5,801 / 5,601 / 5,220 | 5,887 / 5,769 / 5,543 / 5,288 |
| Heap after GC, launch max, MB (run 2, a failed evacuation, §7) | 8,113 | 8,111 | 8,112 |
| GC pause time, s | 20.2 | 20.5 | 21.1 |

- Runs 4, 6 and 7 are shorter by 14.4 s, 44.3 s and 36.5 s, and use 24%
  less CPU together (951 s against 1,258 s). Run 8 gets the time that
  the earlier runs save, and still times out. All three builds time out
  in run 8, so the total is the time limit.
- The arm HZ + H1S has the same times, CPU and heap as the landed build.
  So **HZ and H1S give the whole Conductor gain**; SA adds none.
- The single new launch of §4.1 agrees (runs 4, 6, 7: 89.2, 286.7,
  23.8 s).

**OWASP** (load median 3.2-5.5). Analysis seconds (`BIDI_ANALYSIS_END`):

| Build | Launches | Run 1 | Run 2 | Peak heap after GC, MB | GC pause s |
| --- | --- | --- | --- | --- | --- |
| Parent | 121.1, 125.1, 118.9 (warm-up 121.9) | 76.5-78.7 | 22.5-23.6 | 6,037-6,664 | 5.6-6.0 |
| New | 120.6, 130.0 (§4.1: 122.9) | 78.6-81.9 | 22.1-27.4 | 6,170-6,526 | 5.8-6.0 |
| HZ + H1S | 121.0, 126.6 (warm-up 123.0) | 78.0-80.5 | 23.4-25.5 | 6,680-6,838 | 5.9-6.0 |

- No difference beyond the spread of one build. Each launch of each
  build ends at the run limit (run 11). The launch at 130.0 s ran at the
  highest load (median 5.5); its run 1, which has no new code, is also
  the slowest (81.9 s).

**Stirling-PDF** (load median 2.8-7.2; the parent launches of 26
November ran at 10.4-14.2). Each launch ends at the run limit (run 11),
except one parent launch that times out. The analysis time falls into
three groups: a fast form (63-67 s), a slow form (87-92 s) and a stall
(timeout). Runs 1-5 are the same in each group; the forms differ from
run 6 on (runs 8 and 10: 3.7-5.3 s fast, 11.8-15.3 s slow).

| Arm | Launches | Stall (timeout) | Slow form | Fast form | Analysis s |
| --- | ---: | ---: | ---: | ---: | --- |
| Parent | 4 | 1 (run 9: 178 s, run 11: 786 s, timeout) | 3 | 0 | 87.6, 90.9, 92.0; 1,058.4 |
| HZ + H1S | 5 | 0 | 1 | 4 | 63.5, 63.6, 64.5, 64.7; 90.2 |
| Step 1 (HZ + H1S + SA1 + SA7) | 3 | 0 | 1 | 2 | 62.9, 64.1; 88.8 |
| Step 2 (landed `4e3f0c60c`, with SA2) | 8 (3 in §4.1, 3 control, 2 diagnostic) | 0 | 6 | 2 | 63.0, 67.3; 88.6-90.0 |

- **HZ + H1S remove the stall.** No launch of an arm with HZ + H1S stalls
  (0 of 16). The parent stalls in 1 of 4 launches here and in 2 of 3 on
  26 November (3 of 7; one-sided Fisher test against 0 of 16: p = 0.02).
  The stall is not a load effect: the stalled launch ran at the lowest
  load (median 2.8).
- **The slow form is the parent's time.** The parent launches without a
  stall take 87.6-92.0 s, the same as the slow form of the new arms.
- **SA2 makes the slow form more frequent.** 6 of 8 launches with SA2 are
  slow, against 2 of 8 without SA2 (HZ + H1S and step 1 together;
  one-sided Fisher test p = 0.07; with the build of §4.3, 2 of 10
  and p = 0.03). This is the direction that gate rule 2 does not allow
  (§6).
- All complete launches of all arms give a SARIF file byte-identical to
  the complete parent launch of 26 November (32 confirmed + 2
  provisional). The parent timeout launch has the 32 confirmed results.

**ThingsBoard:** no control. Run 1 has no new work (§9), and the guard
comes at the same event count as in the parent.

### 4.3 The build without SA2, `bec5416eb` (a record)

> The build after the withdrawal of SA2 (rules SA1, SA3, SA7, HZ, H1S)
> passes each suite, gives the same reports, and has the times of the
> arm HZ + H1S on all three projects that complete or time out.

Suites: dataflow 2,837 tests (0 failures, the pins of §1.3), jvm 474 (0
failures), rule suite OK 786, FP 0, FN 0, disabled 22. One launch of
OWASP and Conductor, two of Stirling-PDF (load median 3.6-7.1):

| Project | End | Analysis s | Engine s per run | Peak heap after GC, MB | Report |
| --- | --- | ---: | --- | ---: | --- |
| OWASP | run limit, run 11 | 118.7 | 1: 74.2, 2: 23.1, 3: 8.3, runs 4-11: 0.1-1.8 | 6,098 | 2,633 results, the same as §3 (results and code flows) |
| Conductor | timeout in run 8 | 1,054.1 | 1: 18.3, 2: 39.4, 3: 7.6, 4: 88.4, 5: 8.6, 6: 286.6, 7: 23.2, 8: 567.4 (timeout) | 8,179 (barrier 2); run 8: 5,250 | byte-identical to §4.1 |
| Stirling-PDF | run limit, run 11 | 64.0, 64.8 (fast form) | runs 8 / 10: 3.7 / 4.5 and 4.1 / 5.0 | 5,554, 5,661 | byte-identical to the parent (32 + 2 provisional) |

- Conductor runs 4, 6 and 7 equal the landed build and the arm HZ + H1S
  of §4.2 (88.1 / 282.9 / 25.5 and 86.6 / 281.2 / 27.6 s).
- OWASP is in hand-off state B (82 / 117 / 176 rows at barriers 5 / 7 /
  8, §5), one of the four states of every build.
- With these launches, the code without SA2 (HZ + H1S, step 1, final)
  is in the Stirling-PDF slow form in 2 of 10 launches, the code with SA2
  in 6 of 8 (one-sided Fisher test p = 0.03). No launch of the 18 with
  HZ + H1S stalls; the parent stalls in 3 of 7 (p = 0.015).
- The two Stirling-PDF launches have the same rows from barrier 4 on
  (893 at barrier 5); step 1 had 903 in both its fast launches. The
  fast form is a family of hand-offs, not one hand-off (§5, F1).

## 5. Iterations: the last reached run and the hand-off

| Project | Last run | End | Run 1 | Slowest later run |
| --- | ---: | --- | ---: | --- |
| OWASP | 11 | RUN_LIMIT | 77-82 s | run 2, 22-27 s; runs 4-11 together 2-3 s |
| Conductor | 8 | TIMEOUT in backward run 8 | 18.5-19.7 s | run 8 (> 470 s); run 6, 281-327 s |
| ThingsBoard | 1 | OOM in run 1 | 196 s (to the guard) | — |
| Stirling-PDF | 11 | RUN_LIMIT | 20.6-21.6 s | runs 8 and 10: 12-15 s (slow form) or 3.7-4.6 s (fast form) |

**Conductor hand-off** (rows kept at each barrier; barrier N hands off
the results of run N, `BIDI_HANDOFF_COMPACTION`). HZ acts at the
barriers after the forward runs (3, 5, 7):

| Barrier | after | Parent | New | HZ + H1S |
| ---: | --- | ---: | ---: | ---: |
| 2 | backward 2 | 478,001 | 477,722 | 477,825 |
| 3 | forward 3 | 17,500 | 17,196 | 17,242 |
| 4 | backward 4 | 29,924 | 28,837 | 28,840 |
| 5 | forward 5 | 25,220 | 18,882 (−25%) | 18,901 |
| 6 | backward 6 | 149,487 | 82,993 (−44%) | 83,021 |
| 7 | forward 7 | 85,098 | 43,121 (−49%) | 43,166 |

The smaller forward hand-off at barrier 5 gives a smaller backward run 6
and a smaller hand-off at barrier 6. This is where the time of runs 6
and 7 goes down. SA does not change the hand-off (new against HZ + H1S:
±0.3%).

**OWASP hand-off.** Barriers 2-4 are the same in each launch. From
barrier 5 on, the hand-off depends on the launch, in each build. Rows at
barriers 5 / 7 / 8 (then barriers 9-11 repeat barriers 7-8):

| State | Rows | Parent launches | New launches | HZ + H1S launches |
| --- | --- | ---: | ---: | ---: |
| A | 53 / 63 / 90 | 3 | 2 | 1 |
| B | 82 / 117 / 176 | 2 | 1 | 0 |
| C | 79 / 103 / 154 | 0 | 2 (diagnostic) | 1 |
| D | 108 / 157 / 240 | 0 | 0 | 1 |

The time does not change with the state (runs 4-11 take 2-3 s in each).
§6.4 gives the rows of the cycle.

**Stirling-PDF hand-off.** Two forms, the same in each launch of a form:

| Barrier | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| New, fast form (launch 3, diagnostic a) | 1,498 | 4,587 | 892 | 781 | 662 | 550 | 576 | 491 | 617 |
| New, slow form (launches 1, 2, diagnostic b) | 1,498-1,500 | 4,587 | 970-980 | 855-877 | 759-769 | 684-712 | 769-779 | 666-688 | 959-969 |
| Parent (control launch 1, complete) | 1,571 | 4,821 | 1,204 | 1,297 | 939 | 1,082 | 838 | 1,076 | 917 |

- The slow form takes 12-15 s in runs 8 and 10; the fast form 3.7-4.6 s.
- In the diagnostic launches (`diag/stirling-{a,b}`,
  `scripts/diag_diff.py`) the forms differ first in the owner
  `EmlProcessingUtils#decodeMimeHeader`: at barrier 5 the slow form has
  49 more kept origins there (43 of them FLOW DEMAND rows of its loop
  blocks), and the fast form has no origin of its own. The origin count
  differs already at barrier 3 (1,404 against 1,352). This is the owner
  of the parent stall.
- At barriers 5-10 the hand-offs of both forms are 19-49% smaller than
  in the parent launch (at barrier 11 the slow form has 959-969 rows
  against 917). The rules do not remove the two forms: H1S normalizes
  TAINT lanes only, and the differing rows are mostly FLOW rows.

## 6. The gate: SA steps 1 and 2

> The proposal gate (§Gate) keeps a step only if it gives a gain over
> the step before. Step 1 (SA on method calls) ends 2 of the 6 acyclic
> baselines that HZ + H1S do not end, and stays. Step 2 (SA2, the block
> form) gives no gain over step 1, and Stirling-PDF runs in its slow form
> more often with it. SA2 and SA4 were withdrawn (`bec5416eb`) and then
> returned by the user decision (`e3f1d7d59`): the implementation stays
> consistent with the plan. The Stirling-PDF forms are item F1 of the
> next iteration.

### 6.1 Arms

| Arm | Build | Rules |
| --- | --- | --- |
| native | parent `e79ecdf43` | — |
| HZ + H1S | `proto/mustcover-nosa-20261130` `dfdd942ff` | HZ, H1S |
| step 1 | `proto/mustcover-step1-20261130` `60927e640` (`coverSet = null`); `bec5416eb` (code removed) | HZ, H1S, SA1, SA7 |
| step 2 | `d8ff8d7af`; final build `e3f1d7d59` (the same code) | HZ, H1S, SA1, SA2, SA7 |

### 6.2 Results

| Measure | native | HZ + H1S | step 1 | step 2 |
| --- | --- | --- | --- | --- |
| Reports (SARIF, confirmed, provisional) | reference | equal | equal (§4.3; Stirling-PDF control) | equal (§3.2) |
| Acyclic baselines ending by empty demand (of 6) | 0 | 0 | 2: `global cut` run 5, `root MAY` run 9 | 2: the same runs |
| T21 `conductorVector` (reduced Conductor program) | RUN_LIMIT at run 5 | NO_DEMAND_EDGE at run 3 | — | NO_DEMAND_EDGE at run 3 |
| OWASP end | run limit (5 launches) | run limit (3) | run limit (1, §4.3) | run limit (5) |
| Conductor runs 4 / 6 / 7, s | 102.5 / 327.2 / 62.0 | 86.6 / 281.2 / 27.6 | 88.4 / 286.6 / 23.2 (§4.3) | 88.1 / 282.9 / 25.5 |
| Conductor end | timeout, run 8 | timeout, run 8 | timeout, run 8 | timeout, run 8 |
| Stirling-PDF: stall / slow / fast (launches) | 1 / 3 / 0 (4) | 0 / 1 / 4 (5) | 0 / 1 / 4 (5: 3 control, 2 final) | 0 / 6 / 2 (8) |

### 6.3 Verdict against the pass rules

1. **Each report is equal to native.** Pass (§3).
2. **No project is slower than HZ + H1S; the peak heap is not larger.**
   Pass: Conductor and OWASP are equal within the spread (§4.2).
3. **Step 1 has a gain over HZ + H1S.** Yes: 2 acyclic baselines end by
   empty demand (0 without SA). Step 1 stays.
   **Step 2 has a gain over step 1.** No: the baselines are the same,
   and on Conductor and OWASP the build with SA2 equals the arm without
   any SA. On Stirling-PDF it is in the slow form in 6 of 8 launches,
   against 2 of 10 without SA2 (p = 0.03, §4.2, §4.3): slower.
   Step 2 was withdrawn in `bec5416eb`, which is step 1. It
   passes each suite and has the times of step 1 on the projects (§4.3).
   **User decision (1 December): SA2 and SA4 return** (`e3f1d7d59`),
   so that the implementation stays consistent with the plan. The
   Stirling-PDF forms go to item F1 of the next iteration.

### 6.4 Risks of the proposal

| Risk | Outcome |
| --- | --- |
| R1: the OWASP run-7 end can need SA on a non-ZERO premise | **Occurred.** OWASP ends at the run limit in each arm. The diagnostic launch (`proto/mustcover-diag-20261130`, `scripts/diag_classes.py`) shows the cycle from run 7 on: 5 servlets with the same code (a parameter loop in `doPost`, a Base64 helper `Test#doSomething`). Forward runs: 59 Target rows of the loop scope, 20 FLOW DEMAND origins of the helper under non-ZERO premises (`ret.[any]` next to a NORMAL `ret.*`), 14 method Target rows. Backward runs: the same FLOW pattern on `arg(1)`, and ZERO block rows of the loop (`var(7).[any]` DEMAND next to exact NORMAL leaves). SA acts only under ZERO and only forward; HZ acts only forward, skips ZERO, and the FLOW law of N.6 does not let `p.*` cover `p.[any]`. Next iteration O1. |
| R2: under ZERO, SA can uncover finer DEMAND facts that HZ does not remove | Not observed: the Conductor hand-offs of the landed build and the arm HZ + H1S differ by at most 0.3%. |
| R3: SA7 alias facts change a report | Not observed: the reports are equal. |
| R4: SA per leaf removes less than the prototype | Not separable from R1: the OWASP cycle rows are outside the scope of SA. |
| B5: SA2 can uncover finer ZERO DEMAND values at a block completion | Not shown directly. SA2 changes the Stirling-PDF hand-offs (fast form, barrier 5: 892 rows with SA2, 893-903 for step 1 and `bec5416eb`, 909-919 for HZ + H1S) and makes the slow form more frequent. |

## 7. Run 1 and the transition to run 2

> The rules do not act in run 1 or at the first barrier. The transition
> costs 1-2.4 s; the memory peak is at the second barrier.

Source: `analysis/perf/hotspots.md` T7, `analyzer.log`, `gc.log`.

| Measure | Conductor | OWASP | Stirling-PDF 1 | Stirling-PDF 3 |
| --- | ---: | ---: | ---: | ---: |
| Run 1 wall s | 20.1 | 81.1 | 21.2 | 21.0 |
| Heap after GC, last in run 1, MB | 6,062 | 6,248 | 3,504 | 5,026 |
| Barrier 1 wall s | 1.79 | 2.36 | 0.81 | 0.78 |
| — of it: report preparation (`ReportBuilder.prepare`), samples | 69 of 109 | 66 of 134 | 21 of 47 | 14 of 41 |
| — of it: `HandOff.of` → `toBackward`, samples | 17 | 20 | 13 | 12 |
| Run 2 wall s | 38.8 | 22.6 | 13.0 | 13.2 |
| Run 2 GC pauses (count / s) | 309 / 5.78 | 24 / 0.97 | 29 / 1.26 | 38 / 1.30 |
| Heap after GC, max in run 2, MB | 7,373 | 6,631 | 4,417 | 5,389 |
| Barrier 2 wall s; compaction s / rows | 4.92; 3.31 / 477,919 | 0.88; 0.20 / 18,967 | 2.44; 1.41 / 265,844 | 2.33; 1.33 / 265,844 |

- **Run 1.** Form building is the largest cost of run 1 in every project:
  Conductor 61.5%, OWASP 49.1%, Stirling-PDF 79-80%, ThingsBoard 35.3% of
  the analyzer samples (call plans `JIRCallPlanBuilder.build` 18-49%,
  alias analysis 10-41%, rule lookup `configForMethod` 7-32%).
- **OWASP run 1 is one or two workers.** It uses 2.38 cores for 81 s.
  From 20 s to 30 s one worker has 401 of 452 worker samples, and it
  builds forms (66-70% of its samples). The other workers wait for work.
- **Barrier 1.** The report preparation tests `actor.key !in config.roots`
  on an `ArrayList` (`driver/Report.kt:38`, `engine/RunConfig.kt:41`). This
  list scan is 62% of the Conductor barrier and 49% of the OWASP barrier
  (about 1.1 s each). The backward hand-off is 11-20 samples.
- **Run 2.** Conductor run 2 is restricted-initial work (29.9%: demand
  scans, `RestrictedInitialPolicy`) and call-site flow (24.4%). OWASP
  run 2 is 56% form building: run 2 builds the call plans of call sites
  that run 1 did not reach (INFERENCE: the forms stay in the cache for the
  whole analysis, and OWASP has no soft-reference cleanup).
- **Memory peak at barrier 2 (Conductor).** The guard fired at 7,731 MB,
  23.8 s into run 2, and cleared 84,748 soft references. It fired again in
  barrier 2, during the compaction of 477,919 rows (8,568 MB, a failed
  evacuation). The Full GC after it gave 5,385 MB of live data. The
  8,171 MB "heap after GC" of run 2 is a failed evacuation, not live data.
- The hand-off rows at barriers 1-4 are those of the parent within 3%.

## 8. Hot spots

> The new rules cost almost no CPU. The long runs have the parent hot
> spots: the loop output restriction in the backward runs, form building
> in run 1, and the record re-index at each barrier.

Source: `analysis/perf/hotspots.md` (continuous JFR cut by the run
windows; shares of analyzer samples).

### 8.1 Cost of the new rules

| Launch | New-rule frames (samples) | Share of the launch's analyzer samples |
| --- | --- | ---: |
| Conductor | barrier 2: 23 (`HandoffLaneNormalization.normalize`); run 3: 1 (`applyPerLeaf` → `savedCoverSet`) | 0.05% |
| OWASP | none | 0% |
| Stirling-PDF 1-3 | barrier 2: 6-7 (`normalize`); runs 2, 3, 9: 1 each | 0.04-0.06% |
| ThingsBoard | none | 0% |

`subsumeTaintLane` (H1S proper) and `crossLayerRemainingAny` (HZ) have 0
samples in every launch. All `normalize` samples are the summary-store
read below it, which was in `demandEdges` before H1S.

### 8.2 Engine areas per run (exclusive, % of analyzer samples)

| Project, run | wall s | Largest areas |
| --- | ---: | --- |
| Conductor r1 | 20.1 | form building 61.5, run-1 cover 9.2, call-site flow 8.6 |
| Conductor r2 | 38.8 | restricted initials 29.9, call-site flow 24.4, call summary application 20.5 |
| Conductor r4 | 89.2 | loop output restriction 66.1, block links 8.8, call-site flow 7.9 |
| Conductor r6 | 286.7 | loop output restriction 58.1, call-site flow 14.1, saved replay 10.7 |
| Conductor r7 | 23.8 | recompact 27.7, saved replay 23.0, loop output restriction 11.8 |
| Conductor r8 (timeout) | 568.2 | loop output restriction 71.4, saved replay 24.8 |
| OWASP r1 / r2 / r3 | 81.1 / 22.6 / 8.5 | form building 49.1 / 56.0 / 47.6; call-site flow 15.9 / 26.1 / 22.8 |
| Stirling-PDF r1 | 21.0-21.2 | form building 78.7-80.2 |
| Stirling-PDF r2 | 13.0-13.2 | call-site flow 36-38, restricted initials 19-21 |
| Stirling-PDF r8, r10 (slow launches) | 12-15 | call-site flow 70-75 (`FlowGroup.addAll` 33-36), loop output restriction 14-18 |
| ThingsBoard r1 (OOM) | 195.7 | form building 35.3, run-1 cover 18.8, call summary application 16.9 |

### 8.3 Findings

- **Conductor run 8 has the parent profile.** One worker for 568 s. The
  event count stays at 15,227 for about four minutes and ends at 15,279
  (parents: 15,265 and 15,635, also timeouts). `replaySaved` is 93.4%
  inclusive; the loop output restriction is 71.4%: baseline observation
  30.2%, trials 33.6%, limit cut 3.5%. The observations spend their time in
  frozen-demand queries (`FrozenDemandTrie` 36.6%, admissions and
  initials 28.6%). The saved-record application inside an observation is
  only 6.9%.
- **The restriction repeats observations.** Each scalar output gets a
  baseline observation and one trial for each budget from 1
  (`engine/LoopOutputRestriction.kt:153-196`);
  `LoopRestrictionSession.certifiedFirstBudget` returns null. The only
  cache (`LoopQueryScratch`) lives for one work quantum and holds 32
  answers of at most 128 rows. All inputs of an observation are frozen
  during a run. The repeat count is not measured (INFERENCE from the code
  and the shares).
- **Conductor run 6 restriction time is unchanged** (166.6 s against
  170 s). Run 6 is shorter because the other work shrinks with the
  smaller hand-off (§5).
- **Conductor run 7 recompact** takes 6.6 s (parent about 35 s).
- **Each barrier re-indexes the whole record store.**
  `PersistentRecordStore.persist` and `persistScoped` call
  `rebuildIndexes()` (`store/RecordStore.kt:149-162, 239-248`). This is
  69-100% of every barrier from barrier 3 on, about 0.5 s also for 53
  rows: 5.1 s per OWASP launch (4.2% of the analysis) and 5.7-5.9 s per
  Stirling-PDF launch (6.4-9.2%).
- **Alias analysis copies a full element set for small operations.**
  `IntDisjointSets.allElements` (`ap/ifds/analysis/alias/IntDisjointSets.kt:157`)
  builds a new hash set on each `equals`, `removeAll` and
  `prepareRemoveAll`. It is the top deepest engine frame of Stirling-PDF
  run 1 (13.9%), OWASP run 1 (6.9%) and Conductor run 1 (4.8%).
- **`RestrictedInitialPolicy.fitsBudget`** is the top deepest engine frame
  of every Conductor backward run (5.4-9.1%), as in the parent.
- **GC in the single-thread Conductor runs.** Non-Java CPU is 50-58% of
  the process CPU in runs 4, 6 and 8. Run 8 has 112 concurrent mark
  cycles; the old generation stays at about 5.0 GB, so each cycle frees
  almost nothing. Allocation in run 8 is about 2.3 GB/s.

## 9. ThingsBoard OOM: the source of memory consumption

> The same wall as the parent, at the same event count. The new rules add
> 4.67 MB of empty memos. A new census shows that finished work is not
> the main part of the wall: most bytes belong to open work.

Source: `analysis/heap/heap-thingsboard.md` (Eclipse MAT, census plugin
of the parent campaign with a new `completion` phase).

| Measure | New `4e3f0c60c` | Parent `ba69bbb72` |
| --- | ---: | ---: |
| Live heap after the last Full GC | 11,061 MiB | 11,062 MiB |
| Events at the guard | 4.317 M (last progress 4,326,795) | 4.329 M (4,330,211) |
| Reachable heap | 11.388 GB, 302.6 M objects | 11.370 GB, 302.7 M objects |
| Engine state | 6.295 GB | 6.270 GB |
| IR / rules cache / interpreter entries | 3.079 / 0.797 / 0.764 GB | 3.083 / 0.797 / 0.767 GB |
| Heap growth per event | 1,271 B | 1,267 B |
| Engine bytes per point or completion membership | 378.4 B | 379.4 B |
| DEMAND share of the point and completion memberships | 90.8% | 90.6% |

- **The same owners.** No owner, field, collection or class differs by
  30 MB or more. Actors 3.635 GB, caller inputs 1.808 GB, loop runtimes
  1.587 GB, callee storages 0.824 GB, point edges 0.976 GB, publication
  indexes 0.744 GB; engine-owned collection structures 3.97 GB.
- **New owners are empty.** 82,344 empty `savedCovers` maps in
  `RunMethodCallServices` and 1,276 in `MethodBlockRuntime`: 4.67 MB
  (0.07% of the engine state). No `SavedCover`, no
  `HandoffLaneNormalization` object. The rule frames have 0 CPU and 0
  allocation samples in run 1.
- **Root cause.** Run 1 stores each result with a fixed cost per
  membership (378 B of engine state) and keeps it until the run-1
  barrier. The release code did not change, so the root cause of the
  parent report ("run 1 keeps the working state of every actor until the
  barrier") still holds in the code. But the new completion census shows
  that most of the state belongs to open work:
  - 13.4% of the actors are active and hold 53% of the actor bytes.
  - With the tabled-completion rule (a caller stays open while a callee is
    open), 69% of the actors are complete; they hold 25% of the actor
    bytes.
  - 964 of the 1,276 loop actors are active; they hold 1.45 GB of the
    1.59 GB loop runtimes.
  - 90% of the caller-input bytes have an open caller or an open callee.
  - A release of complete subgoals frees 0.72-0.77 GB at this guard
    (0.49-0.51 GB if static readers stay open). The parent upper bound
    was 3.5 GB.
- **What it takes.** Run 1 needs about 7.9-9.9 M events (earlier 16 GB
  launches). At 1,271 B per event, the engine bytes per membership must
  fall by about 45-56% (2.8-3.5 GB at this guard). 0.75 GB moves the
  guard by about 0.6 M events only.
- **Ranked candidates (bytes at this guard):** one store set per loop
  method 1.0-1.3 GB (estimate); release of complete subgoals 0.49-0.77 GB
  (measured); store each published summary once, up to 0.32 GB (new);
  representation and sharing changes about 2.1-2.4 GB together (caller
  families 0.7 GB, small-key interning 0.43 GB, one Target row 0.48 GB,
  shared tries and headers 0.34 GB, lazy replacement indexes 0.30 GB).
- A run-1 form of the cross-layer cover would not help: NORMAL TAINT rows
  are 0.52% of the run-1 memberships, so there is almost nothing to cover
  with.

## 10. Answers per project

> The questions of `task.md`: false negatives and their cause; the
> change of performance; the optimization points (run-1 time, the
> transition from run 1 to run 2, hot spots, the source of an OOM). The
> item numbers refer to the
> [next-iteration proposal](../design/bidirectional-next-iteration-mustcover-20261130.md).

### OWASP

- **False negatives:** none (2,633 of 2,633).
- **Performance:** no change. Paired control: parent 118.9-125.1 s, new
  120.6-130.0 s, arm HZ + H1S 121.0-126.6 s; `bec5416eb` 118.7 s. Each launch ends at the run
  limit (run 11), as in the parent. The hand-off from barrier 5 on
  depends on the launch in each build (§5); the cycle is in §6.4.
- **Run 1:** 77-82 s, about 65% of the analysis. Form building is
  49.1% of the samples; one or two workers run for most of the run;
  `IntDisjointSets.allElements` is 6.9% (C1).
- **Transition:** barrier 1 is 2.4 s, and about 1.1 s of it is the scan
  of the root list (E1). Run 2 (22-27 s) is 56% form building (C1).
- **Hot spots:** form building in runs 1-3; the record re-index at each
  barrier, 5.1 s per launch (R1).
- **Memory:** no OOM; peak heap after GC 6.0-6.8 GB of 8 GB (run 2).
- **Next:** C1, R1, E1 for time; O1 for the end by empty demand; F1 for
  repeatable hand-offs.

### Conductor

- **False negatives:** none (7 of 7).
- **Performance: better in runs 4, 6, 7; the end does not change.**
  Paired control: runs 4, 6, 7 take 88.1, 282.9, 25.5 s against 102.5,
  327.2, 62.0 s (−14%, −14%, −59%; −24% CPU). HZ and H1S give all of it.
  The build without SA2 has the same times (88.4, 286.6, 23.2 s; §4.3).
  Backward run 8 times out in each build.
- **Run 1:** 18.5-19.7 s, form building 61.5%.
- **Transition:** barrier 1 is 1.8 s (the root list scan is 62% of it).
  Run 2 (38-39 s) is restricted-initial work (30%), call-site flow (24%)
  and call summary application (21%). The memory peak of the launch is
  in barrier 2: a failed evacuation at 8.1 GB during the compaction of
  478 K rows; the live heap after it is 5.4 GB.
- **Hot spots:** the loop output restriction is 66%, 58% and 71% of runs
  4, 6 and 8; in run 8 the frozen-demand queries of its observations are
  28.6% (L1). `fitsBudget` is the top deepest frame of each backward
  run (E1). GC uses 50-58% of the process CPU in the single-thread runs
  (G1).
- **Memory:** no OOM in 1,080 s (heap after GC in run 8: 5.2 GB).
- **Next:** L1 for the run-8 timeout; E1; G1.

### ThingsBoard

- **False negatives:** 15 of 15. Cause: run 1 stops at the memory guard
  (OOM) at 4.33 M events, so no report is written. This is pre-existing
  and the same wall as in the parent.
- **Performance:** no change of the code path. Run 1 reached the guard
  in 196 s against 354 s in the parent; the load was 11 against 27, and
  the guard came at the same event count, so the difference is the
  machine.
- **Run 1:** form building 35.3% (87-91% of the first 50 s), the run-1
  cover 18.8%, call summary application 16.9%; rule lookup
  `configForMethod` 17.9% inclusive (N10). GC pauses 47 s, 19 Full GCs.
- **Transition:** not reached.
- **Source of the memory:** §9. The open working set of run 1 at
  378 B per stored membership; 90.8% of the stored rows are DEMAND rows.
  Loop runtimes (1.59 GB, mostly in active loop actors), caller inputs
  (1.81 GB), engine collection structures (3.97 GB).
- **Next:** T1, T2, T3 together.

### Stirling-PDF

- **False negatives:** none. The 8 "missing" occurrences are the known
  location twins (§3.1).
- **Performance: better.** HZ + H1S remove the stall of the parent (0
  of 18 launches against 3 of 7; §4.2, §4.3). The landed build (with
  SA2) runs in the slow form (87-92 s, the parent's time without a
  stall) in 6 of 8 launches and in the fast form (63-67 s) in 2. The
  code without SA2 is fast in 8 of 10 launches. The slow form is item F1.
- **Run 1:** 20.6-21.6 s, form building 79-80%;
  `IntDisjointSets.allElements` 13.9% (C1).
- **Transition:** barrier 1 is 0.8 s. Run 2 (13 s) is call-site flow
  (36-38%) and restricted-initial work (19-21%). Barrier 2 compacts
  265,844 rows in 1.3-1.4 s.
- **Hot spots:** in the slow form, runs 8 and 10 run on one worker in
  call-site flow (`FlowGroup.addAll` 33-36%). The record re-index costs
  5.7-5.9 s per launch, 6.4-9.2% of the analysis (R1).
- **Memory:** no OOM; peak heap after GC 5.0-6.9 GB of 8 GB (run 2;
  5.6-5.7 GB in the launches of §4.3).
- **Next:** F1 (the two forms), R1, C1.

## 11. Blind spots

- Conductor: one launch per arm in the paired control. The run-4/6/7
  gain is large against the spread of the earlier campaigns (run 7:
  61-75 s in 2 parent launches), but the run-8 time is the remainder of
  the time limit and is not a measure.
- Step 1 has project launches only for Stirling-PDF (control) and
  `bec5416eb` (one OWASP, one Conductor, two Stirling-PDF). Its gain over
  HZ + H1S is measured on the unit baselines only; on the projects it
  equals HZ + H1S.
- The SA2 Stirling-PDF effect rests on 18 launches (p = 0.03). The
  mechanism is not shown: SA2 changes the hand-off rows from barrier 5
  on, and the forms split in `EmlProcessingUtils#decodeMimeHeader`.
- The OWASP and Stirling-PDF hand-offs depend on the launch. Each
  comparison of hand-off rows in this report names the state or form.
- Hot-spot shares come from JFR samples (Java threads only), not from
  call counts. Repeated work in §8.3 is an inference from the code and
  the shares.
- The ThingsBoard completion census is at actor level. A release per
  premise inside active actors is not measured.
- The diagnostic launches run the landed code with extra logging. The
  logging changes the time, not the results; their hand-off rows equal
  those of the measured launches of the same form.
