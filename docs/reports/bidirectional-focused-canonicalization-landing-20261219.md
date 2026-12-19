# Focused canonicalization landing (Q2, Q4): implementation and performance

Date: 19 December 2026. Build: `saloed/bidirectional`.
Implementation proposal:
[focused-canonicalization-implementation.md](../../spec/focused-canonicalization-implementation.md)
(rev 3, decisions D-1 to D-6). Spec:
[next-iteration-q1-q2-q4.md](../../spec/next-iteration-q1-q2-q4.md) §3 (Q2) and §4 (Q4).
Parent: `e0d20fe02` (the summary application landing and Part V), measured in
[bidirectional-summary-application-landing-20261217.md](bidirectional-summary-application-landing-20261217.md).
Baseline: the legacy analyzer at `54ad708fe`, saved runs (not run again).
Next iteration:
[bidirectional-next-iteration-focus-20261219.md](../design/bidirectional-next-iteration-focus-20261219.md).

Measured commit: **`d0f518c6e`** (Q2 + Q4, the latest engine commit).

Data: `C` = `/drive-testcomp/opentaint-go-rules/focus-landing-20261219`.
The launch bundles are in `C/landed/{projects,projects-stirling-2,projects-stirling-3,projects-conductor-2,control-parent}`.
The analyses are in `C/analysis/perf` (hot spots, `hotspots.md`) and `C/analysis/heap`
(ThingsBoard heap, `heap-thingsboard.md`). The shadow check G5 is in `C/g5`.

## 0. Summary

- **Implementation: complete.** Two commits, `3c077cdbd` (Q2) and `d0f518c6e` (Q4), as in the implementation
  proposal. No switch, no counter. Five new test classes (1,536 lines) compare the new code with copies of the
  CURRENT code on random inputs: 0 differences. Each of five planted defects fails at least one test (§1).
- **Suites.** Dataflow 3,028 tests, 0 failures; jvm 460, 0 failures; root analysis 834, the same 18 failures as the
  parent. Rule suite (bidirectional, docs/rule-testing.md): OK 786, FP 0, FN 0, disabled 22, the same as the
  parent.
- **Results: no change.** Each launch gives the same results, with the same code flows, as each parent launch with
  the same end. Against the baseline: OWASP 2,633 of 2,633; Conductor 7 of 7; Stirling-PDF 16 of 24 shared, the 8
  missing are the known location twins (the same list as the parent), 20 extras; ThingsBoard 0 of 15 (OOM in run 1,
  pre-existing). **No new false negative** (§3).
- **Performance: large gain where the groups were the cost, no change elsewhere** (§4; work = GC-freed GB, because
  the shared machine had a load of 12-31):
  - Stirling-PDF B6: 6.5 times less work (147-152 GB in all three landed launches against 940-963 GB in all
    four parent launches); 75.9-113.2 s against 465-719 s. B4: half the work.
  - Stirling-PDF B8/B10: 13-15 % less work (`FlowGroup.canonicalize` −82 % samples). The longer B8/B10 wall times
    of landed launch 1 are the machine load (§4.2).
  - Stirling-PDF to the run limit: 470.8 s against 1,016.0 s paired.
  - OWASP: the same work in every run; 287.2 s against 305.6 s paired.
  - Conductor: the same work as the paired parent (±4 %) and the same time at the same load (B4 295.3 against
    297.0 s); all launches end at the time limit in B6, in the loop output restriction.
  - ThingsBoard: the same memory wall in run 1 (4.37 M events, 11,061 MiB live; the same owners) (§7).
- **Open problems (not changed by the landing):**
  - KI1: in some arrival orders, Stirling-PDF F7 grows for minutes: in landed launches 2 and 3 of 3 (the parent:
    2 of 4). Launch 2 hangs to the time limit; launch 3 completes F7 after 526 s and then ends at the time limit
    in B9. Such a launch reports 33 results, not 36 (the 3 provisional results). Most of the KI1 work is in the
    loop output restriction (57-62 %).
  - Conductor: the loop output restriction is 67-76 % of B4/B6.
  - ThingsBoard: run 1 keeps every row until the barrier; 1,436 B per event.
  - OWASP run 1 runs on one core: one Java package holds 2,740 of 2,766 classes, and the engine runs one coroutine
    per package (§5).
- **Shadow check G5: pass.** 0 differences between the focused code and the CURRENT code on the same calls: the
  dataflow suite (7.3 M FLOW, 1.6 M TAINT calls); Stirling-PDF to the B6 barrier (about 7 M FLOW and 7-12 M TAINT
  calls per launch); Stirling-PDF B8-B11 with the shadow from run 8 (18.2 M FLOW calls; focused 71.0 s against
  CURRENT 108.5 s).
- **Last reached / complete run:** OWASP 7/7; Conductor 6/5 (both launches); Stirling-PDF 11/11 (launch 1), 7/6
  (launch 2), 9/8 (launch 3); ThingsBoard 1/none (§8). The same as the parent for each end class.
- **Next iteration:** [proposal](../design/bidirectional-next-iteration-focus-20261219.md): P1 run-1 memory, P2 KI1
  design round, P3 run-wide memo of the loop restriction, P4 run-1 parallelism, P5 group no-change test, P6 form
  cache, P7 technical fixes.

## 1. Implementation

### 1.1 Commits

| Commit | Content | Main lines | Test lines |
| --- | --- | --- | --- |
| `3c077cdbd` | Q2 (C1, C2): `TrieOps.subtractOn` (the `OnKey` walk); `TaintGroup.addAll` gives the packet root as the focus of `canonicalize` (N1); a rule step makes the walk FULL (N2); `walk` and `subtractSubsumed` use `subtractOn` with `ANY_MARK_BELOW` (N3); `restoreCurrent` sets the lane bit of `restored: Int`, and the next storing call on that lane is FULL (N5); the comment of invariant F | +116 / −11 | T1, T3, T5: +849 |
| `d0f518c6e` | Q4 (C3-C5): `FlowGroup.Focus` (`fresh`, `wide`, `full`; a call-local parameter); `subtractSubsumed` on the visible nodes (`subtractOn` with `WIDE_LEAF_BELOW`); `compactOn` (L-1); `kindJoin` skips a pair of two stored rows and reads the common part on `fresh` (`intersectFlowOn`); `coversBelow` (D-3) for the four uses; the comment of F | +167 / −31 | T2, T4: +687 |

Both commits follow the proposal code of §I.2, §II.2-§II.6 and §III. The main sources have no switch, no
counter and no new `System.getProperty` or `getenv` (gate G1: 0 hits for the 14 prototype names).

### 1.2 Differences from the proposal

| # | Item | Proposal | Code | Why |
| --- | --- | --- | --- | --- |
| 1 | Commit 1, compaction guard | §II.6 puts `coversBelow` in commit 2 | commit 1 keeps the CURRENT expression; commit 2 changes it to `coversBelow(value.anyTail, value.anyKind)` | the order of the proposal (C4 is in commit 2) |
| 2 | Steps 2 and 4 (the gates of each commit) | the Q2 gate on commit 1, then the full gate on commit 2 | the unit tests T1, T3, T5, T6 on commit 1 (131 tests, 0 failures); the project gate only on commit 2 | the task measures the latest commit; a Q2-only launch is necessary only if commit 2 fails its gate |
| 3 | G7 (L-1 per call) | a proto branch with `canonicalize` timers | the JFR samples and allocation of `FlowGroup.addAll` in runs 1-3 (paired launches) and the per-call timing of the G5 shadow launches | the shadow launches time both forms on the same calls; no separate timer build was necessary (§1.4) |
| 4 | G6, Stirling-PDF | at least 3 launches, each against a reference launch of the same end | 3 landed launches; references: 1 paired parent launch and the 3 parent launches of 18 Dec | the reference launches of each end class exist: run limit (paired, 18 Dec 1) and time limit (18 Dec 2, 3) |

### 1.3 Tests

| # | Test | Lines | Commit | Content and result |
| --- | --- | ---: | --- | --- |
| T1 | `CurrentTaintGroupReference` | 248 | 1 | copy of the CURRENT `TaintGroup` (`Groups.kt:244-453` of `e0d20fe02`); new: the name and test counters |
| T3 | `FocusedTaintGroupTest` | 321 | 1 | E1-E4 by name; G1 through `DiagonalRelations` (rows `{f, h}`); random sequences of `restoreCurrent` and `addAll` against T1: 12,000 sequences, 97,974 operations, 6,438 rule steps, 9,686 restored-lane calls, 59,263 packets with an any mark, 5,378 packets that change nothing; a second test with large lanes, 51,138 operations. 0 differences |
| T5 | `SubtractOnTest` | 280 | 1 | 4,000 FLOW and 4,000 TAINT tries with shared sub-tries: (a) `on = n`, (b) a random focus closed upward, also with the real widening of each caller, (c) widening at the root. Equal values and the same objects as `subtract` |
| T2 | `CurrentFlowGroupReference` | 316 | 2 | copy of the CURRENT `FlowGroup` (`Groups.kt:7-242`); new: the name, test counters, and `noteDelta` (returns its argument) to see the insert deltas |
| T4 | `FocusedFlowGroupTest` | 371 | 2 | E1-E6 by name; random calls against T2 with the identity pattern and F: 31,938 calls, 705 `kindJoin` steps, 1,157 T2 header changes, 12,203 calls with `wide` ≠ ∅, 5,851 calls with `Focus.full`, 1,213 calls with two or more iterations, 278 MUST merges, 297 promotions. 0 differences |

Mutation check (in a temporary copy, never in the tree): each of five defects fails at least one test: no N5
flag (E4, E4b, G1, T3 random); no widening below an any mark (E2, T3 random); no widening below a `wide` leaf
(E1, E5, E5b, T4 random); `compactOn` without widening (E3, E6, T4 random); the `kindJoin` insert result not in the
focus (T4 random).

### 1.4 Gate of the proposal

| # | Check | Result |
| --- | --- | --- |
| G1 | build; prototype names; switches | pass: 0 hits |
| G2 | dataflow suite | pass: 3,028 tests (3,005 + 23 new), 0 failures, 137 skipped |
| G3 | jvm, root, rule suites | pass: jvm 460 / 0; root 834, the same 18 failures as the parent final commit (the known list of the parent report §1.5), 22 skipped; rule suite OK 786, FP 0, FN 0, disabled 22 (parent: the same) |
| G4 | Lean | not changed by the landing (`FocusImpl.lean` is part of the proposal; build 232 jobs, audit clean on 19 Dec) |
| G5 | shadow differential (proto branch `proto/focus-landing-g5-20261219`, head `f71b0bebc`; each `addAll` runs the CURRENT code on a copy with the same rows, then the focused code, and compares the stored lists, the returned parts and, for FLOW, the identity pattern) | pass: 0 differences everywhere. Dataflow suite: 3,028 tests, 1,621,159 TAINT and 7,265,299 FLOW calls. Stirling-PDF full shadow, 4 launches: TAINT about 7.4 M calls to the B6 barrier in each of 2 launches (B6 alone 6.2 M) plus 2.9-4.6 M in F7; FLOW 6.6-6.9 M calls to the B6 barrier in each of 4 launches (these launches stalled in F7). Stirling-PDF FLOW shadow from run 8 (`g5/late4`, run limit): B8 6,360,425 calls, F9 339,542, B10 10,912,763, F11 577,719; 18,195,344 in total, 0 differences; CURRENT 108.5 s, focused 71.0 s. Positive controls: no N5 bit gives 5 TAINT differences, no wide focus gives 9 FLOW differences (also with the from-run option). Not covered: TAINT after B6 (TAINT calls are 0.3-0.9 GB of B8/B10, §6) |
| G6 | launches against `e0d20fe02` | pass. OWASP: run 7, empty demand, SARIF 2,633 equal. Conductor ×2: 7 equal with the same flows (launch 1 byte-identical to the paired parent), time limit in B6 as the parent. Stirling-PDF ×3: 36 equal at the run limit (launch 1); 33 equal to the parent time-limit launches (launches 2, 3) |
| G7 | L-1 cost in runs 1-3 | pass (approximate): Stirling runs 1-3 `FlowGroup.addAll` samples equal within noise (36/41, 61/58, 17/17); shadow timing: the focused form is faster in runs 1-3 of every shadow launch (§4.2; `hotspots.md` §4) |
| G8 | Conductor F5 (D-5) | pass: F5 work 131.4 and 158.7 GB in the two landed launches, 128.1 and 152.9 GB in the two parent launches. The spread is the F5 order effect, the same in both builds; the landing adds no F5 cost outside it. Landed 2 F5 61.9 s against 49.6 s paired (the 158.7 GB order) |

## 2. Configuration

- Harness: `scripts/benchmark_bidi_projects.py`, the Gradle task `runProjectAnalyzer` (no CLI). OWASP as in
  `.github/workflows/ci-analyzer-owasp.yaml`; Conductor, ThingsBoard and Stirling-PDF from `../opentaint-test`
  with their configuration parameters only.
- Limits: OWASP 8 GB, 1,000 s; Conductor and Stirling-PDF 8 GB, 1,080 s; ThingsBoard 12 GB, 1,080 s.
- Profiles: continuous JFR; async-profiler CPU windows of 30 s at 1 minute into run 1, near the time limit, and
  at 1 minute into runs 2, 3, 5, 7, 8, 9, 11; JFR dumps at the end of these runs; `guard-live.hprof` when
  MemoryManager reports OOM; GC log.
- All launches run one at a time under the shared projects lock. **The machine was loaded by other users:** the
  1-minute load was 12-31 during the launches (18 Dec: 9-20). The same parent engine took 1.5-2 times longer for
  the same work than on 18 Dec. Thus this report compares paired launches (the parent in the same campaign) and
  the work (allocated bytes, which do not change with the CPU speed), not single wall times.
- Launches: landed OWASP, Conductor ×2, Stirling-PDF ×3, ThingsBoard; parent (`e0d20fe02` engine, worktree
  `C/wt-parent`) OWASP, Conductor, Stirling-PDF; the rule suite (docs/rule-testing.md).
- Before the campaign, the JFR files of the two previous campaigns (16 GB) were deleted; no heap dump was left.

## 3. Reported vulnerabilities

### 3.1 Against the baseline

Compared with `scripts/compare_bidi_projects.py` (sink identity) against the saved baseline runs of `54ad708fe`
(`C/landed/compare-*`).

| Project | Launch | End | Baseline | Landing | Shared | Missing (FN) | Extra |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| OWASP | 1 | run 7, no demand edge | 2,633 | 2,633 | 2,633 | 0 | 0 |
| Conductor | 1 | time limit in B6 | 7 | 7 | 7 | 0 | 0 |
| Conductor | 2 | time limit in B6 | 7 | 7 | 7 | 0 | 0 |
| Stirling-PDF | 1 | run limit (run 11) | 24 | 36 | 16 | 8 | 20 |
| Stirling-PDF | 2 | time limit in F7 (KI1 stall) | 24 | 33 | 16 | 8 | 17 |
| Stirling-PDF | 3 | time limit in B9 (after a 526-s F7) | 24 | 33 | 16 | 8 | 17 |
| ThingsBoard | 1 | OOM in run 1 | 15 | 0 | 0 | 15 | 0 |

- **No new false negative.** The missing results are the same as in the parent.
- **Stirling-PDF:** the 8 missing occurrences (6 sink identities) are the known location twins of the earlier
  reports, the same list as the parent launches (the removed lists are identical). They are 8 xss sinks
  (`AdminSettingsController:381`, `ConvertEmlToPDF:133`, `InviteLinkController:242`, `:387`, `:477`,
  `JobController:278`, `PipelineController:90`, `UserController:518`). For each, the analyzer reports the same sink
  of the same method at a second line (for example `ConvertEmlToPDF:148`, `InviteLinkController:246`). This is a
  location difference, not a lost flow.
- **Stirling-PDF extras:** the 20 extras are the same as in the parent. A launch that ends at the time limit
  (launches 2 and 3) shows 17: the 3 that it does not show are the 3 provisional results of §3.2.
- **ThingsBoard:** all 15 are lost because run 1 runs out of memory. This is pre-existing (the parent and earlier
  builds end the same way); §7 gives the cause.

### 3.2 Against the parent

Each landed SARIF is compared with each parent SARIF of the same project and the same end: the paired control of
this campaign and the `e0d20fe02` launches of 17-18 Dec (`C/landed/analysis/sarif-vs-parent.jsonl`; results with
their code flows).

| Project | Landed launch | Parent launch | Results landed / parent | Different |
| --- | --- | --- | --- | --- |
| OWASP | 1 | paired control; 17-18 Dec ×2 | 2,633 / 2,633 | 0 |
| Conductor | 1 | 17 Dec (both time limit in B6) | 7 / 7 | 0 |
| Conductor | 2 | paired control | 7 / 7 | 0 |
| Stirling-PDF | 1 (run limit) | paired control; 18 Dec launch 1 (run limit) | 36 / 36 | 0 |
| Stirling-PDF | 2 (F7 stall) | 18 Dec launches 2 and 3 (F7 stall) | 33 / 33 | 0 |
| Stirling-PDF | 3 (time limit in B9) | 18 Dec launches 2 and 3 (time limit) | 33 / 33 | 0 |
| ThingsBoard | 1 (OOM) | 18 Dec (OOM) | 0 / 0 | 0 |

- **The landing changes no result.** Each landed launch gives the same results, with the same code flows, as each
  parent launch with the same end.
- **Stirling-PDF, the 3 provisional results.** `AdminLicenseController:337` (path traversal), `UserController:753`
  and `:768` (xss) are published only at a run-limit end (`ReportBuilder.build` adds the reached entries of the last
  committed run only at a RUN_LIMIT end). A launch that ends at the time limit (launch 2 in F7, launch 3 in B9) does not
  show them. This is the same in the parent (decision D-3 of the proposal).

## 4. Performance

### 4.1 Launch times

Engine time (s) from `launch_summary.py`. "Paired" = the parent engine in this campaign, under the same machine
state as far as the shared machine allows. The 17-18 Dec launches are the same parent engine on a quieter day: valid
for work, not for wall time.

| Project | Landed | Paired parent | Parent 17-18 Dec (same engine) | End (all) |
| --- | --- | --- | --- | --- |
| OWASP | 287.2 | 305.6 | 191.0, 175.3 | run 7, no demand edge |
| Stirling-PDF (run limit) | 470.8 (launch 1) | 1,016.0 | 714.2 | run 11, run limit |
| Stirling-PDF (F7 stall) | 1,054.7 (launch 2) | — | 1,054.7, 1,053.2 | time limit in F7 |
| Stirling-PDF (KI1, slow F7) | 1,050.5 (launch 3) | — | — | time limit in B9 |
| Conductor | 1,009.2 (launch 1), 1,032.7 (launch 2) | 1,030.4 | 1,035.8 | time limit in B6 |
| ThingsBoard | 512.8 | — | 299.0 | OOM in run 1 |

Per run (s):

| Launch | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| OWASP landed | 194.4 | 48.3 | 20.6 | 3.1 | 2.7 | 0.3 | 0.2 | | | | |
| OWASP paired parent | 205.1 | 53.3 | 21.4 | 2.9 | 3.0 | 0.2 | 0.3 | | | | |
| Stirling-PDF landed 1 | 37.3 | 24.6 | 6.1 | 12.9 | 4.4 | 113.2 | 4.8 | 67.6 | 6.9 | 149.2 | 19.5 |
| Stirling-PDF paired parent | 35.3 | 18.6 | 4.8 | 23.5 | 4.1 | 718.8 | 10.5 | 55.4 | 7.5 | 102.5 | 13.3 |
| Stirling-PDF landed 2 | 27.4 | 16.0 | 4.3 | 9.2 | 2.4 | 77.9 | 901.7* | | | | |
| Stirling-PDF landed 3 | 27.8 | 15.5 | 4.0 | 8.9 | 3.1 | 75.9 | 526.1 | 109.3 | 264.9* | | |
| Stirling-PDF parent 18 Dec, 1 | 25.0 | 14.2 | 3.8 | 17.4 | 2.2 | 468.6 | 6.4 | 47.7 | 6.2 | 92.2 | 12.8 |
| Stirling-PDF parent 18 Dec, 2 | 24.7 | 13.5 | 4.2 | 17.5 | 3.2 | 475.6 | 505.3* | | | | |
| Conductor landed 1 | 46.2 | 61.6 | 47.0 | 511.6 | 87.3 | 232.1* | | | | | |
| Conductor landed 2 | 31.6 | 41.4 | 27.9 | 295.3 | 61.9 | 559.6* | | | | | |
| Conductor paired parent | 41.2 | 53.4 | 55.2 | 297.0 | 49.6 | 517.8* | | | | | |
| Conductor parent 17 Dec | 27.2 | 35.7 | 25.6 | 256.9 | 53.8 | 623.3* | | | | | |
| ThingsBoard landed | 512.7* | | | | | | | | | | |
| ThingsBoard parent 18 Dec | 299.0* | | | | | | | | | | |

`*` = the run in which the launch ended (time limit or OOM).

### 4.2 Work per run

The machine load changed between launches and inside them (§2). The work measure is the heap that the GC pauses
free per run (`gc_runs.py`); with a stable live set this is the allocation. MEASURED, GB:

| Run | Stirling L1 | Stirling L2 | Stirling L3 | Stirling paired P | Stirling 18 Dec P1 / P2 / P3 | OWASP L | OWASP paired P |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| 1 | 50.0 | 54.2 | 54.6 | 55.4 | 57.1 / 58.9 / 57.2 | 121.4 | 122.3 |
| 2 | 40.6 | 41.7 | 39.5 | 40.4 | 39.5 / 38.6 / 40.9 | 36.0 | 36.3 |
| 3 | 10.2 | 7.8 | 6.8 | 7.8 | 10.9 / 8.6 / 10.6 | 16.1 | 16.2 |
| 4 (B4) | 23.2 | 22.4 | 23.8 | 46.9 | 45.0 / 49.8 / 45.4 | 4.2 | 4.1 |
| 5 | 4.2 | 7.5 | 8.2 | 4.3 | 4.4 / 8.2 / 8.5 | | |
| 6 (B6) | 147.3 | 146.9 | 152.1 | 963.2 | 940.1 / 960.7 / 958.3 | | |
| 7 (F7) | 8.8 | 1,454.4 (stall) | 869.3 (526 s) | 8.2 | 9.0 / 915.9 (stall) / 939.6 (stall) | | |
| 8 (B8) | 70.8 | | 167.7 | 84.0 | 80.9 / — / — | | |
| 9 | 12.8 | | 456.8 (time limit) | 12.9 | 13.0 / — / — | | |
| 10 (B10) | 129.4 | |  | 151.1 | 155.1 / — / — | | |
| 11 | 26.7 | |  | 30.6 | 30.5 / — / — | | |

Findings (MEASURED unless marked):

- **Stirling-PDF B6 (Q2): 6.5 times less work.** 147-152 GB in all three landed launches against 940-963 GB in
  all four parent launches. `TaintGroup.addAll` falls from 37,489 to 1,856 samples and from 946.9 to 74.8 GB; the rest of
  the run does the same work (74.6 / 72.4 GB). Wall: 113.2 s (load 25.5), 77.9 s and 75.9 s (load 14-15) against
  718.8 s paired (load 20.9) and 465-476 s on 18 Dec. The shadow timing of the same calls agrees: TAINT CURRENT 689-1,525 s,
  focused 34-71 s.
- **Stirling-PDF B4 (Q2 + Q4): half the work.** 22-23 GB against 45-50 GB; 12.9 s against 23.5 s at the same load
  (27). `TaintGroup.addAll` 30.9 → 5.5 GB.
- **Stirling-PDF B8/B10 (Q4): 13-15 % less work.** `FlowGroup.canonicalize` −82 % samples (B8 625 → 112, B10
  1,128 → 207) and −75 to −77 % allocation (19.3 → 4.7 GB, 34.2 → 7.8 GB); `kindJoin` 286 → 25 and 456 → 40
  samples. The full `FlowGroup.addAll` chain −22 / −27 % allocation; the whole run −13 / −15 % allocation. The work
  outside both group chains is equal (37.6 / 38.3 GB, 67.4 / 65.7 GB).
- **The B8/B10 wall times are longer in L1 (67.6 / 149.2 s against 55.4 / 102.5 s), but this is the machine
  state, not the build.** L1 ran B8/B10 at load 24 / 22; the paired parent ran them at load 12.7 / 12.5, because the
  load fell during its launch. Unchanged frames outside the changed code slow down by the same factor in L1
  (`restrict` 1.84 / 2.08, `observe` 2.05 / 1.77). INFERENCE: at the speed of the parent per unit of work, L1 B8
  takes about 40-48 s and B10 about 74-87 s (`C/analysis/perf/hotspots.md` §1.4 gives the method).
- **Stirling-PDF to the run limit: 470.8 s against 1,016.0 s paired** (714.2 s on 18 Dec). The B6 gain is most of
  the difference.
- **Runs 1-3 and OWASP: the same work.** OWASP 121.4 / 122.3 GB in run 1, 36.0 / 36.3 in run 2, 16.1 / 16.2 in run
  3. OWASP 287.2 s against 305.6 s paired (−6 %, inside the noise of the load). The new code is 0.8-3.2 % of run 1.
  In Stirling-PDF runs 2-3, `FlowGroup` allocates up to 0.5 GB more (the `compactOn` path copies), less than 2 % of
  the run; the `FlowGroup.addAll` samples are equal within the noise (G7, §1.4).
- **KI1 occurs in 2 of 3 landed launches of the campaign (the parent `e0d20fe02`: 2 of 4), in two shapes.**
  With the 4 G5 launches that run the plain landed code to run 8 (`g5/late1` to `late4`: 3 stalled, 1 passed), the
  landed code has KI1 in 5 of 7 launches. These numbers are too small to show a change of the frequency.
  - Landed 2: F7 does 1,454 GB in 901.7 s with +0 events after the first 10 s, and the time limit stops it.
  - Landed 3 (new shape): F7 does 869 GB and completes after 526.1 s (normal: 4.8-10.5 s, 8-9 GB). Its extra
    rows then make B8 2.4 times larger (167.7 against 70.8 GB) and B9 36 times larger (456.8 GB, time limit;
    normal 12.8 GB).
  - The parent F7 stalls of 18 Dec did 916-940 GB in 505-513 s and the time limit stopped them. With Q2, B6 ends
    about 400 s earlier, so F7 gets about 900 s. Thus the KI1 growth is finite in some orders (landed 3) and
    larger than 1,454 GB in others (landed 2).
  - Where the KI1 work goes (async profiles of landed 3): `MethodBlockRuntime.replaySaved` 64-67 %, inside it the
    loop output restriction 57-62 % (`LoopConsumerObservation.observe` 49-53 %), in F7 and in B9. In B8 the extra
    work is `FlowGroup.addAll` (37 %).
  - **F5 is a sign of the order, in one direction (MEASURED, 25 launches of both builds: design round, this
    campaign, G5; `g5/scripts/run5_freed.py`).** Every F7 that ends in seconds has 4.2-4.4 GB in F5 (4 design-round
    launches, landed 1, the paired parent, `g5/late4`). Every launch with 7.1-8.5 GB in F5 has a slow F7 (KI1); 5 of
    them complete F7 after 7-9 min (landed 3 and 4 design-round launches), the others hang until a limit or a
    watchdog stops them. A low F5 does not guarantee a fast F7: 2 launches with 4.26-4.27 GB also stalled
    (`q2-3`, `g5/late3`). B4 does not separate the orders (22.4-23.8 GB landed in both). This agrees with the spec
    round (`spec/next-iteration-q1-q2-q4.md` §2.9: the split shows first in F5; the stalling order has 1,365 EXACT N
    leaves in F5), and it shows that the order is not the only cause.
- **Conductor: the same work and the same time as the parent.** MEASURED, GB per run, landed 1 / landed 2 /
  paired parent / 17 Dec parent: run 1 55.5 / 56.2 / 55.9 / 54.3; run 2 72.8 / 74.1 / 73.9 / 72.5; run 3 47.6 /
  48.8 / 49.9 / 50.0; B4 480.2 / 476.5 / 462.5 / 469.1; F5 131.4 / 158.7 / 128.1 / 152.9.
  - B4: +2-4 % allocation in both landed launches. INFERENCE: the `compactOn` path copies (U3 in §6); P7 of the
    proposal removes them. The time is the same: landed 2 295.3 s against 297.0 s paired at about the same load
    (15 against 18). Landed 1 took 511.6 s at load 22 and 0.94 GB/s.
  - F5: the work changes from launch to launch in both builds (128-159 GB). This is the F5 order effect of the
    design round (D-5), not the landing.
  - B6 ends at the time limit in all launches, at the same speed (landed 2: 971 GB in 559.6 s; paired: 919 GB in
    517.8 s).
  - The Q2/Q4 chains are 4-22 % of each Conductor run, so the landing cannot change the Conductor time much. The
    time is in the loop output restriction (67.2 % of B4, 75.8 % of B6).
  - Results: 7, with the same code flows, in both landed launches; landed 1 is byte-identical to the paired parent.
- **ThingsBoard: the same work to the wall.** 4.37 M events and 11,061 MiB live at the heap-dump GC against 4.38 M
  and 11,061 MiB; 223.8 against 227.0 KB allocated per event (§7). The longer time (512.8 against 299.0 s) is the
  load (6.7 against 9.4 cores for the analyzer).

## 5. Run 1 and the transition to run 2

Source: `C/analysis/perf/hotspots.md` §3. L = landed, P = paired parent. Barrier 1 (b1) = `BIDI_RUN_END run=1` to
`BIDI_RUN_START run=2`.

| Launch | Run 1 wall s | Run 1 process / worker / JIT CPU s | Run 1 freed GB | Three largest areas of run 1 (%) | b1 wall s | b1: `ReportBuilder.prepare` / records persist / `HandOff.of` (samples) |
| --- | ---: | --- | ---: | --- | ---: | --- |
| OWASP L | 195.7 | 417 / 174 / 156 | 121.4 | form building 45.7, call-site flow 17.3, run-1 cover 16.2 | 7.2 | 204 / 72 / 43 of 349 |
| OWASP P | 207.7 | 406 / 189 / 219 | 122.3 | form building 45.5, call-site flow 17.9, run-1 cover 16.1 | 7.6 | 214 / 80 / 36 of 353 |
| Stirling-PDF L | 38.3 | 230 / 92 / 156 | 50.0 | form building 74.3, other engine 5.5, run-1 cover 5.4 | 2.3 | 31 / 41 / 20 of 96 |
| Stirling-PDF P | 36.5 | 228 / 116 / 114 | 55.4 | form building 74.9, other engine 5.7, call-site flow 5.5 | 1.2 | 20 / 20 / 12 of 53 |
| Conductor L | 50.3 | 315 / 115 / 168 | 55.5 | form building 53.4, run-1 cover 11.8, other engine 10.2 | 4.9 | 183 / 23 / 48 of 261 |
| ThingsBoard L | 512.7 (OOM) | 3,048 / 1,290 / 234 | 907.2 | form building 49.3, call summary application 13.6, run-1 cover 12.9 | — | — |

- **The landing does not change run 1.** MEASURED: the run-1 work is the same in L and P (OWASP 121.4 / 122.3 GB
  freed; Stirling-PDF 55.2 / 56.9 GB allocated). The new frames are 0.8-3.2 % of run 1 (mostly `subtractOn` in
  `TaintGroup`). In OWASP run 1, `subtractOn` has 220 samples against 199 samples of `subtract` in P, with 44 %
  less allocation (3.3 against 5.9 GB).
- **Run 1 is mostly rule-form building.** MEASURED: `FormsCache.payload` is 45.7 % of the OWASP run-1 samples
  (63 % in the async window at 60-90 s), 74 % in Stirling-PDF, 53 % in Conductor and 49 % in ThingsBoard. In
  OWASP, 88 % of it is `JIRCallPlanBuilder.build`: the alias queries (`LocalAliasAnalysis.findAlias`, 43 % of the
  forms; `IntDisjointSets.allElements` is 26.5 % of that) and the sink-rule compilation (21 %). Each form slot is
  built once in OWASP (no cache reset). INFERENCE: the work repeats across slots, because a call plan is built
  for each (entry point, call site) and the rule conditions are compiled again for each call site.
- **OWASP run 1 runs on about one core.** MEASURED: 10 workers, 173.5 worker CPU s in 195.7 s (0.89 worker
  cores). The workers wait for a task 88 % of the time (`DelayedWorkQueue.take`). The parent and the 18 Dec launch
  show the same. Run 1 is 68 % of the OWASP analysis (§6 of the next-iteration proposal).
- **ThingsBoard run 1.** MEASURED: form building is 88-91 % of the first 130 s. From 153.8 s, 25 memory events
  clear all form caches; form building rises again to 19-36 % at 380-420 s (repeated work near the OOM). From
  370 s: 24 full GCs, 116.8 s of pauses.
- **The transition run 1 → run 2.** MEASURED: barrier 1 takes 1.2-7.6 s on one thread. `ReportBuilder.prepare` is
  58 % (OWASP) and 70 % (Conductor) of it; 97-98 % of that is the linear test `actor.key !in config.roots`
  (`driver/Report.kt`). GC in barrier 1 is at most 0.33 s. Barrier 2 is mostly `records persist`.

## 6. Hot spots

Source: `C/analysis/perf/hotspots.md` §2 and `C/analysis/perf/data/hotspots-L-*.md`. "New" = the inclusive share of
the Q2/Q4 frames (`subtractOn`, `compactOn`, `intersectFlowOn`, `Focus.add`, `TaintGroup.walk`).

| Run (L) | Wall s | Alloc GB | Three largest areas (%) | Largest deepest frames (%) | New % |
| --- | ---: | ---: | --- | --- | --- |
| Stirling-PDF B6 | 113.2 | 158.4 | call-site flow 69.3, saved replay 12.1, loop output restriction 10.6 | `mergeNodeLoop` 8.1, `minusNode` 3.5, `NodePair.equals` 3.0 | 13.9 |
| Stirling-PDF B8 | 67.6 | 75.4 | call-site flow 87.0, loop output restriction 5.2 | `SubtractKey.<init>` 4.5, `ApManager.intern` 3.9, `mergeNodeLoop` 3.8 | 3.4 |
| Stirling-PDF B10 | 149.2 | 139.4 | call-site flow 89.3, loop output restriction 3.4 | `subtract` 4.2, `mergeNodeLoop` 4.2, `SubtractKey.equals` 3.9 | 3.4 |
| Conductor B4 | 511.6 | 505.9 | loop output restriction 67.2, block summary links 13.7, saved replay 5.3 | `fitsBudget` 2.9, `PathFact.hashCode` 2.8, `forEachLeaf` 2.7 | 5.3 |
| Conductor F5 | 87.3 | 140.4 | loop output restriction 28.5, saved replay 20.9, recompact 12.0 | `TrieNode.child` 2.5, `forEachLeaf` 2.5, `FlowGroup.compactOn` 2.4 | 13.1 |
| Conductor B6 (time limit) | 232.1 | 464.1 | loop output restriction 75.8, saved replay 13.4 | `forEachLeaf` 7.7, `firstFieldEnd` 3.8, `ApManager.path` 3.7 | 2.0 |
| OWASP run 1 | 195.7 | 129.9 | form building 45.7, call-site flow 17.3, run-1 cover 16.2 | `IntDisjointSets.allElements` 5.3, `ApManager.intern` 2.6 | 3.2 |
| ThingsBoard run 1 (OOM) | 512.7 | 972.0 | form building 49.3, call summary application 13.6, run-1 cover 12.9 | `collectAnyArgumentClassifiers` 2.8, `matched` 2.7 | 1.6 |

What remains in the group chains:

- Stirling-PDF B8/B10, `FlowGroup.addAll` (41 / 45 % of the run): `insert` → FULL `subtract` 34.5 / 36.5 % of the
  chain, `insert` → `mergeAddDelta` 19.4 / 19.8 %, `newPart` → `minusNode` 17.2 %, `canonicalize` only 13 / 12 %.
- Stirling-PDF B6, `TaintGroup.addAll` (42.5 % of the run): the new part of each retained row (`minusNode`) 33.6 %
  of the chain (14.3 % of the run), `mergeHeader` → `mergeAdd` 20.0 %, `canonicalize` 28.9 %.
- Conductor F5, `FlowGroup.addAll` (11.8 %): `compactOn` 33.6 % of the chain (`TrieNode.child` 17.2 %, the
  `ArrayDeque` of each call 8.3 %, the path copy per child 4.0 %).

Unexpected workload patterns (MEASURED unless marked):

- **U1. Many group calls change nothing, but each does the full `insert`.** In shadow launch 2, the calls that
  change a stored list are 25-82 % of the `FlowGroup.addAll` calls and 40-73 % of the `TaintGroup.addAll` calls
  per run. A `FlowGroup` call with no change still does a FULL `subtractSubsumed(pending, list)` of the whole
  packet against each stored row, then `mergeAddDelta`. In Stirling-PDF B8/B10 this is the largest operation of
  the run: 14.2 / 16.4 % (about 9.6 and 24.5 s).
- **U2. The new part is computed again by a pair walk.** `FlowGroup.newPart` walks each row against the old rows:
  7.4 / 8.3 % of B8/B10. `TaintGroup.addAll` does the same for each retained row: 14.3 % of B6. Each `insert`
  already returns its delta, and Q4 keeps their union in `Focus.fresh`.
- **U3. `compactOn` is expensive in Conductor F5:** 5.2 % of the run, 4.9 GB (35 % of the `FlowGroup` allocation of
  F5): a path copy for each pushed child, one frame per child and one `ArrayDeque` per call, and a focus lookup
  also for children off the focus.
- **U4. HashMap tree bins:** `HashMap$TreeNode.getTreeNode` is 2.9 % of L B10 against 0.9 % in P, 58 % of it in
  `mergeNodeLoop` (`NodePair` keys). INFERENCE: the `NodePair` hash collides for some node pairs.
- **U5. OWASP run 1 on one core** (§5).

## 7. ThingsBoard memory

Source: `C/analysis/heap/heap-thingsboard.md` (MAT 1.17 with the plugins of the parent census, run under the
projects lock). The snapshot is `C/landed/projects/thingsboard/bidi/guard-live.hprof` (18.6 GB, written by the
MemoryManager guard in run 1).

| Quantity | Landed `d0f518c6e` | Parent `e0d20fe02` (18 Dec census) |
| --- | --- | --- |
| Events at the heap-dump GC | 4,368,345 | 4,380,475 |
| Live heap at that GC | 11,061 MiB | 11,061 MiB |
| Engine bytes per event | 1,436 B | 1,433 B |
| Live slope (first full GC to the dump) | 1,268 B per event | 1,257 B per event |
| Allocation per event | 223.8 KB | 227.0 KB |
| Reachable heap | 11.379 GB | 11.383 GB |
| Engine state | 6.2736 GB | 6.2754 GB |
| Engine time to the snapshot | 441.6 s (load 24.0, 6.7 cores) | 256.7 s (load 10.6, 9.4 cores) |

- **The wall and the owners are the same.** MEASURED: the wall is 0.28 % earlier in events with the same live heap.
  The largest owners: actors 3.59 GB (loop runtimes 1.59 GB), caller inputs 1.82 GB, point edges 1.00 GB,
  publication indexes 0.75 GB. No owner moved by more than 34 MB. The only stored change of the landing is the
  `Int` field of `TaintGroup` (24 → 32 B per object, +3.9 MB on 484,119 objects). The dump has 1 `FlowGroup$Focus`
  and 0 `CompactFrame` objects (call-local).
- **The root cause of the OOM.** MEASURED: run 1 keeps every row until one release point at the run-1 barrier
  (`RunManager.prepareJoined`, which calls `freeze` for each actor): 367 B of engine state per stored row, 1,436 B
  per event. 91 % of the 17.08 M rows are DEMAND rows (85 % TAINT DEMAND). Per event: actors 822 B (loop runtimes
  363 B, point edges 229 B), caller inputs 418 B, callee storages 180 B. The point rows are a duplicate gate only:
  production calls only `addAll` and `addDiagonal` on them and reads no row.
- **Releasable state.** MEASURED: complete actors hold 0.69-0.74 GB; 973 active loop actors hold 92.5 % of the
  loop-runtime bytes (completion cannot release them); the second and later type contexts of a method hold
  1.45 GB (sharing them can change results: decision D-2 of the previous proposal).
- **Time.** INFERENCE: the longer engine time to the wall (441.6 against 256.7 s) is the machine load (24.0 against
  10.6; 6.7 against 9.4 cores for the analyzer), because the allocation per event and the work are the same.
- Earlier 16 GB runs needed 7.9-9.9 M events to end run 1 (INFERENCE that this still holds), so run 1 needs a cut
  of 2.8-3.5 GB at the 12 GB limit. The memory items of the next-iteration proposal target this.

## 8. Last reached and last complete run

| Project | Launch | Last reached run | Last complete run | End | Parent (same end class) |
| --- | --- | --- | --- | --- | --- |
| OWASP | landed 1 | 7 | 7 | no demand edge | 7 / 7 (paired control; 17-18 Dec ×2) |
| Conductor | landed 1 | 6 (B6) | 5 (F5) | time limit | 6 / 5 (17 Dec) |
| Conductor | landed 2 | 6 (B6) | 5 (F5) | time limit | 6 / 5 (paired control) |
| Stirling-PDF | landed 1 | 11 | 11 | run limit | 11 / 11 (paired control; 18 Dec launch 1) |
| Stirling-PDF | landed 2 | 7 (F7) | 6 (B6) | time limit (KI1 stall) | 7 / 6 (18 Dec launches 2, 3) |
| Stirling-PDF | landed 3 | 9 (B9) | 8 (B8) | time limit (after a 526-s F7) | — |
| ThingsBoard | landed 1 | 1 | none | OOM in run 1 | 1 / none (18 Dec) |

The landing moves no project to a later run. Stirling-PDF reaches the run limit in fewer seconds (§4); Conductor
still ends in the loop output restriction of B6; ThingsBoard still ends at the memory wall of run 1.
