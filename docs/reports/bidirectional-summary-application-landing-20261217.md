# Summary application landing: implementation and performance

Date: 17-18 December 2026. Build: `saloed/bidirectional`.
Implementation proposal:
[summary-application-implementation.md](../../spec/summary-application-implementation.md)
(steps 1-6 and Part V). Spec:
[summary-application.md](../../spec/summary-application.md).
Parent: `74d6b63a0` (the `[any]` kinds landing), measured in
[bidirectional-anykinds-landing-20261207.md](bidirectional-anykinds-landing-20261207.md).
Baseline: the legacy analyzer at `54ad708fe`, saved runs (not run again).
Next iteration:
[bidirectional-next-iteration-sapp-20261218.md](../design/bidirectional-next-iteration-sapp-20261218.md).

Two commits are measured:

- **Landing** = `691a7f5c1`: PJ, PR, K8 and RR1 (steps 1-5). The paired
  launches against the parent use this commit.
- **Final** = `e0d20fe02`: the landing plus Part V (R1-R7, the removal of
  code that production never runs). This is the latest commit. The
  final campaign uses it.

Data: `C` = `/drive-testcomp/opentaint-go-rules/sapp-landing-20261217`.
The launch bundles are in `C/landing`, `C/final` and `C/step5/c5`. The
analyses are in `C/analysis/perf` (hot spots), `C/ki1` (the KI1 stall
and the slow lanes) and `C/analysis/heap` (ThingsBoard heap).

## 0. Summary

- **Implementation.** Steps 1-5 of the proposal are landed: PJ in C2
  (L1-L3), the PJ links and PR on rows and target rows (L4-L6), K8 and
  the read from above through the MAY form (L7, RR1), and the removal of
  `SummaryReadRole` (L8). The gate C1-C7 passes (§1.3). Then Part V
  R1-R7 removes the code that production never runs: main sources
  −6,131 / +613 lines in 147 files; the `bidi` package goes from 27,344
  to 22,207 lines (§1.4). No flag, switch or counter is added.
- **Tests at the final commit:** dataflow module 3,005 tests, 0
  failures, 137 skipped; jvm module 460, 0 failures; root analysis tests
  834, 18 failures (the known list of the parent, §1.5), 22 skipped;
  rule suite OK 786, FP 0, FN 0, disabled 22.
- **Please review §1.4:** Part V disables **148 tests** and does not
  re-pin them (plan §V.9). 133 of them pin the GROUP run-1 mark mode and
  fail in FULL, the production mode. §1.4 also lists five open cleanup
  items.
- **Results.** OWASP (2,633) and Conductor (7) are equal to the head,
  with the same code-flow locations. Stirling-PDF gives 33 confirmed
  results in every launch. It gives the 3 provisional results of the
  parent (36 in total) only when the launch ends at the run limit. The
  KI1 stall (below) ends most launches at the time limit, and a
  launch that ends at the time limit does not publish provisional
  results (§3.2). ThingsBoard has no result (run-1 OOM, as before).
- **False negatives against the baseline:** OWASP and Conductor none.
  Stirling-PDF: the 8 known location twins, the same 8 as the parent
  (§3.1). ThingsBoard: all 15 (run-1 OOM, pre-existing).
- **Performance** (paired launches, landing against the parent, §4.1):

  | Project | End, landing (parent) | Change against the parent |
  | --- | --- | --- |
  | OWASP | empty demand, run 7 (same) | equal: 188.1 / 188.9 s against 183.0 / 182.3 s; the +3 % is in run 1, whose code and work did not change |
  | Conductor | timeout in backward run 6 (timeout in forward run 5) | **faster**: runs 2-5 take 421 s; the parent needs 558 s for runs 2-4. Backward run 4 279.5 s (440.7 s); forward run 5 70.3 s (432 s, not complete) |
  | Stirling-PDF | **timeout in forward run 7** in 5 of 6 launches; run limit, run 11 in 1 of 6 (run limit, run 11) | **regression (KI1)**: forward run 7 stalls until the time limit; the parent completes it in 4.5-5.2 s. Backward run 6 is equal (455-510 s in both) |
  | ThingsBoard | OOM in run 1 (same) | none: the same wall at the same event count (4.32-4.38 M events, §8) |

  The final commit gives the same ends and the same results, with run
  times inside the spread of the landing launches (§4.2). This is the R8
  check of Part V. When a Stirling-PDF launch does not stall, it ends at
  the run limit with the parent SARIF, but 8 % later (714.2 against
  661.1 s): backward runs 8 and 10 take 47.7 and 92.2 s (parent 34.1 and
  64.9 s).

- **Cause of the Stirling-PDF regression (KI1, §7).** It is the loop
  replay of spec §8.1 in `EmlProcessingUtils#decodeMimeHeader(String)`.
  The loop output restriction keeps a long word only because the cut
  admits one N start fewer at the loop's own repeat port. Thus the loop
  observes itself, and its words grow to the field limit (×3.4 per
  forward run). The stall depends on the arrival order: 5 of 6 campaign
  launches on the landed semantics stall.
- **Hot spots (§6).** The new code is not a hot spot: 0.7-3.2 % of the
  samples, about as much as the EA1/IA code that it replaces (2.3 %).
  The slow runs are the lane canonicalization of `TaintGroup.addAll`
  (Stirling-PDF backward run 6 in both builds, 89 %; forward run 7 in
  the landing) and the loop output restriction (Conductor runs 4-6,
  65-77 %). The slower Stirling-PDF backward runs 8 and 10 are
  `FlowGroup.addAll` (56-61 %), with larger FLOW trees than in the
  parent. In Conductor, about half of the process CPU is G1 concurrent
  marking.
- **ThingsBoard OOM (§8).** Run 1 keeps every stored row until the run-1
  barrier, at 1,450 bytes of engine state per event. The heap wall comes
  at 4.3 M events; earlier 16 GB runs needed 7.9-9.9 M events to end
  run 1. Part V removes about 0.11 GB of run-1 state. This does not move
  the wall enough.
- **Last reached / last complete run:** OWASP 7 / 7 (empty demand);
  Conductor 6 / 5 (timeout); Stirling-PDF 7 / 6 (timeout) or 11 / 11
  (run limit); ThingsBoard 1 / 0 (OOM).

## 1. Implementation

### 1.1 Commits

Landing (`a6a44d0d5..691a7f5c1`; main Kotlin +271 / −127 lines in 17
files):

| Commit | Content |
| --- | --- |
| `f91824b61` | step 1: the tests T2-T7, T9, T11-T14 and their Java samples, on the head engine |
| `fbf573b5a` | step 2, L1-L3: PJ in C2 (`pjApplies`, `project`; `emitBase` is C2 without the EA1 case); no C5 image above the entry (IA1); no pair lookup below a start (IA3); `PjCellTest` (T1) |
| `5e03ce7cc` | step 3, L4-L6: C2 at a call tells a link sink each start and the PJ flag; `pjLinks` per run; PR reads a row (`applyProjected`) and a target row with the MAY form of each linked STAR leaf; `ApOps.mayInputs` |
| `73f19f387` | step 4, L7 in the role form: K8 at the call replay, the loop replay and the loop observation |
| `6b8b6b7a8` | step 4 re-pins T8, T10, T15 (decisions D-2, D-3) |
| `691a7f5c1` | step 5, RR1 (L7 in the MAY form, L8): a STAR leaf never selects a premise strictly below it; each read from above is the offer plus each MAY input `x.q.[ro-any]/∅` D; the SA3/SA4 covers do not read from above; `SummaryReadRole` goes; the test edits T3, T6, T16 |

Part V (`691a7f5c1..e0d20fe02`):

| Commit | Content | Main lines |
| --- | --- | --- |
| `3b4cba165` | R1: unused and write-only code (R1.1-R1.15) | −128 / +2 |
| `4041639ac` | R2: the `[any]` witnesses and the loop certificate (`certifiedFirstBudget` always gave null) | −121 / +10 |
| `4528baef6` | R4: unused parameters (R4.1-R4.9) | −40 / +31 |
| `e700cb9f0` | R3.1-R3.5: the unchanged static initial (always null), end facts, conjunctive edges, request-queue stubs, `initialize()` | −392 / +82 |
| `2f04de1df` | R3.6-R3.11: only the production forms of the joined preparation, summary stores, C5 views, saved records, loop views, prepared exits | −237 / +60 |
| `465aefc3f` | R3.12-R3.17: constant returns, cause counters, default hooks, equality-only fields, the scalar batch arm, predefined roots | −71 / +33 |
| `7ce5caad7` | R5 (a, c): test-only wrappers, the dead flag, write-only counters | −671 / +42 |
| `d7218fe20` | R5 (b): the test oracles and fixtures move to `testFixtures` (D-6) | −770 / +12 |
| `59f6b1697` | R6: the gated diagnostics (units 1-5, 7-10, 12-14) | −2,766 / +248 |
| `7b18a57ea` | R6: the always-on diagnostics (units 6, 11, 15-22) and their script options | −370 / +47 |
| `1520b5e27` | R7: the RUN_INDEX field-limit schedule and the run-1 statics ablation | −105 / +23 |
| `fadf9996e` | R7: the GROUP run-1 mark mode | −535 / +98 |
| `e0d20fe02` | tests: two test bodies get the `Unit` type (R6 follow-up; see §1.4) | 0 |

The order is R1, R2, R4, R3, R5, R6, R7, as plan §V.10 gives it. R8
(the project launches on the final commit) is §4.2: the same findings
as the landing commit, so it passes.

### 1.2 Differences from the proposal

| # | Item | Proposal | Code | Why |
| --- | --- | --- | --- | --- |
| 1 | T16 oracle, `RecordReadViewsTest` (RR1 block) | the MAY-form read selects the premise | the test asserts that the selection is equal to the oracle `satisfies(view.premise, mayPattern, false)` | the MAY form of a FLOW STAR input reads only a `*` premise; for a premise with a concrete mark `satisfying` gives null, and the oracle agrees |
| 2 | T16 oracle, `NaiveClosure` | reads through the role | a view applies when `satisfies(premise, added)` or when the MAY form of a STAR `added` strictly above the premise satisfies it (`mayFormSatisfies`) | the oracle must follow RR1 |
| 3 | R3.6, `RunCleanupTest` (3 tests) | re-pin with a stub actor | `@Disabled` | a stub needs a main seam (fake actors skip the joined preparation); the R5 probe found no seam that is not a new main hook |
| 4 | R5 (b), `DemandStore.explicitRows` | move to `testFixtures` | stays in main as `internal` | it reads the private maps `byMethod` and `controls` of `DemandStore`; a move needs these maps opened |
| 5 | R7, `MarkMode` | remove the GROUP mode | the type stays with the one value FULL; the mode parameters of `runtimeAtom` and `runtimeFact` stay (identity for FULL), and `ApMode.markMode` stays | the commit removes the behavior only; a later cleanup can remove the type and the parameters (no behavior change) |
| 6 | R6, log lines | remove the diagnostics | `BIDI_BARRIER_END` and `BIDI_HANDOFF_COMPACTION` go with them | the barrier time must now come from the `BIDI_RUN_END` → `BIDI_RUN_START` time stamps (§5); `compare_bidi_projects.py` can show `latest_accepted_forward_report` as UNAVAILABLE |

### 1.3 Gate C1-C7 (landing commit `691a7f5c1`)

| # | Check | Result |
| --- | --- | --- |
| C1 | build; no diagnostic or role name in the main and test code | pass: 0 hits for the 28 names |
| C2 | dataflow suite | pass: 3,150 tests, 0 failures (the 5 WordChunk tests pass) |
| C3 | jvm, root, rule suites | pass: jvm 474 / 0; root 835 tests, the 20 failures of the clean head and no other; rule suite OK 786, FP 0, FN 0, disabled 22 |
| C4 | T4, T5 | pass: every case equal to the landing arm |
| C5 | OWASP, Conductor, Stirling-PDF | pass: OWASP forward run 7, 2,633 confirmed. Conductor 7 confirmed, SARIF byte-identical to the head; backward run 6 starts after 442 s of engine time (the paired parent does not reach it). Stirling-PDF 33 confirmed (KI1 stall in forward run 7) |
| C6 | `lake build` in `spec/lean` | pass: 228 jobs; `propext` and `Quot.sound` only |
| C7 | RR1 differential | pass: (a) T17: 0 differences in 771,510 loop-form cases, 300,000 call-form cases and 930,540 view cases against the step-4 role read; (b) S1 corpus: 3,916 programs, the same confirmed reports (9,961), the same provisional reports (362) and the same end per program on steps 4 and 5; (c) the dataflow and root suites of steps 4 and 5 have the same status for each test; only the T16 test names change |

No withdrawal condition applies. The Stirling-PDF time is worse than the
head, but this is the KI1 stall, the one exception of the withdrawal
rule.

### 1.4 Part V: what goes, and the disabled tests

Part V deletes code in eight classes (plan §V.1): UNUSED, TRANSITIVE,
CONST (a branch that a constant production value never takes),
UNUSED-PARAM, WRITE-ONLY, TEST-ONLY, DIAG and SWITCH. The production
value of each constant stays. Each commit runs the changed test classes,
and the series ends with the full suites (§1.5).

Disabled tests. Plan §V.9: a test that fails after the change of a
non-production value is not re-pinned. It gets
`@Disabled("Part V <item>: <reason>; reported")`. All 148:

| Item | Tests | Reason |
| --- | ---: | --- |
| R3.1 | 4 (`OrdinaryStaticRequestGateTest`) | a non-null unchanged static initial; production passes null |
| R3.3 | 3 (`FormApplierTest`, `MicroEdgeBuilderTest`, `StatementSummaryReversalTest`) | the expected values include a conjunctive-edge result; production forms have no conjunctive edges |
| R3.6 | 4 (`RunCleanupTest` 3, `JoinedStaticWriterBindingTest` 1) | fake actors skip the joined preparation, or the test reads the summary storage after the binding; production seals it before |
| R3.7 | 1 (`Run1StaticGroupProtocolRemovalTest`) | a summary store that is not flow-backed; production stores are flow-backed |
| R3.14 | 1 (`BlockCfgDeliveryCacheTest`) | a `boundaryTarget` hook; production gives none |
| R7 RUN_INDEX | 2 (`FieldLimitScheduleAdmissionTest`) | the test pins the RUN_INDEX schedule (run 2 with field limit 2); production is REPEAT_RUN1 (field limit 1) |
| R7 GROUP | 133 in 53 classes (122 dataflow, 11 root) | the test pins the GROUP run-1 mark mode; FULL gives other values (for example, FULL run-1 taint can be NORMAL where GROUP gives DEMAND) |

For the 133 GROUP tests, a differential check shows that the failure
comes from the pin, not from a change of the main code: each test fails
with the same message on the commit before the GROUP removal when only
the test is switched to FULL (`C/removal/r7/group-triage.md`). The full
list is in `C/removal/disabled-tests.tsv`. **Decision for the user:**
re-pin these tests to the FULL values, delete them, or keep them
disabled (proposal, item Q9).

Other open items:

- `EngineAlgebra.applyEdge` and `MethodServices.sourcePredicate` /
  `sourcePredicateAt` have no caller in main after R5; tests call them.
  A later R1-type pass can delete them or move them to `testFixtures`.
- `DemandStore.explicitRows` stays in main (§1.2, item 4).
- `MarkMode` has one value (§1.2, item 5).
- `scripts/demand_experiments/run101/owasp.py` still passes
  `-Dopentaint.bidi.run1MarkMode=FULL`. The engine ignores the property
  now.
- R6 made two tests invisible to JUnit: a Kotlin test with the
  expression body `= Fixture().use { ... }` that returns a value is not a
  test for JUnit 5. `e0d20fe02` gives both the `Unit` type. A search
  finds 64 more invisible `@Test` functions in the dataflow tests; they
  were invisible before this work (proposal, item Q9).

Behavior review of Part V. An independent review read every hunk of
the main diff `691a7f5c1..e0d20fe02` that adds or changes lines, and the
deletions of calls with a possible side effect or a used result. It
found **no possible change** of a production result (production = FULL
marks, REPEAT_RUN1 field limits, run-1 statics on, no diagnostic
property). Notes without a result change:

- Four fallbacks that production never used are now checks that stop
  the run if the invariant breaks: `PublicationIndex.kt:32`
  (`checkNotNull(backed)`), `DeltaWorklist.kt:54`
  (`checkNotNull(batches)`), the casts to `C5StaticDemandView` in
  `StaticPairLookup.kt:11` and `:40`, and the non-null
  `RecordStore.byExitPositions`.
- Each object keeps fewer fields: the `groupSlots` array of
  `FormsCache`, the two RUN1_GROUP `JIRRuleForms` of `JIRInterpreter`,
  about 25 counter fields of `BlockRunState`, the loop counters of
  `MethodBlockRuntime`.
- The hash values of `ActionId` and `TemporaryKey` change (two fields
  go). Their keys already hold enum values with identity hashes, so the
  hash order already changes from launch to launch.
- Log lines that go: `BIDI_MARK_MODE`, `BIDI_FIELD_LIMIT_SCHEDULE`, the
  statics-ablation line, `BIDI_STATIC_*`, `BIDI_JOINED_RELEASE`,
  `BIDI_FLOW_BACKED_STATISTICS` (and the R6 lines of §1.2, item 6).

### 1.5 Suites

| Suite | Landing `691a7f5c1` | Final `e0d20fe02` |
| --- | --- | --- |
| Dataflow module | 3,150 tests, 0 failures | 3,005 tests, 0 failures, 137 skipped (the Part V disables in this module) |
| jvm module | 474, 0 failures | 460, 0 failures (18 tests of deleted code go; 4 tests have new names) |
| Root, `org.opentaint.jvm.sast.dataflow.*` | 835, 20 failures, 11 skipped | 834, 18 failures, 22 skipped |
| Rule suite (bidirectional) | OK 786, FP 0, FN 0, disabled 22 | OK 786, FP 0, FN 0, disabled 22 |
| Lean (`lake build`) | pass | not changed |

The 20 root failures of the landing are the failures of the clean head
`a6a44d0d5` (C3). At the final commit, 2 of them are among the GROUP
disables (`JIRBidiSequenceAcceptanceTest`: "factory strong backward
records ...", "getter shares its abstract demand ..."). The other 18
still fail; no test changes from pass to fail. `SpringDispatcherAcceptanceTest`
(outside the root filter) has 2 failures on `a6a44d0d5` too.

## 2. Configuration

- Harness: `scripts/benchmark_bidi_projects.py`, the Gradle task
  `runProjectAnalyzer` (no CLI). OWASP as in
  `.github/workflows/ci-analyzer-owasp.yaml`; Conductor, ThingsBoard and
  Stirling-PDF from `../opentaint-test` with their configuration
  parameters only.
- Limits: OWASP 8 GB, 1,000 s; Conductor and Stirling-PDF 8 GB, 1,080 s;
  ThingsBoard 12 GB, 1,080 s.
- Profiles: continuous JFR; async-profiler CPU windows of 30 s after 1
  minute and near the time limit; `guard-live.hprof` when MemoryManager
  reports OOM; GC log.
- All launches run one at a time under the shared lock of the machine.
  Before each launch, the script waits up to 15 minutes for a 1-minute
  load below 10. The machine is shared (load 8-22 during the launches),
  so the parent runs paired with the landing in the same campaign.
- Launches: the gate launches (`C/step5/c5`, landing commit); the
  landing campaign (`C/landing`: OWASP ×2, Conductor, Stirling-PDF ×2,
  ThingsBoard, and the parent OWASP ×2, Conductor, Stirling-PDF ×2); the
  final campaign (`C/final`: OWASP ×2, Conductor, Stirling-PDF ×3,
  ThingsBoard, and the parent OWASP and Stirling-PDF); the rule suite.
- Baseline: the saved runs of `54ad708fe`
  (`report-data-archive/.../demand-refinement-performance-20261118.DS91bH/projects/<p>/main`),
  compared with `compare_bidi_projects.py`.

## 3. Reported vulnerabilities

### 3.1 Against the baseline

| Project | Baseline | Landing | Shared | Missing (FN) | Extra | Final commit |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| OWASP | 2,633 | 2,633 | 2,633 | 0 | 0 | 0 missing, 0 extra (×2) |
| Conductor | 7 | 7 | 7 | 0 | 0 | 0 missing, 0 extra |
| Stirling-PDF | 24 | 33 | 16 | 8 | 17 | 8 missing (the same 8); extra 20 (final-1) or 17 (final-2, final-3) |
| ThingsBoard | 15 | 0 | 0 | 15 | 0 | 15 missing (OOM) |

- Stirling-PDF: the 8 missing occurrences are the known location twins
  of the parent report (§3.1 there). They are the same 8 in the parent,
  in both landing launches and in the final launches: 8 xss sinks
  (`AdminSettingsController:381`, `ConvertEmlToPDF:133`,
  `InviteLinkController:242`, `:387`, `:477`, `JobController:278`,
  `PipelineController:90`, `UserController:518`). For each, the new
  analyzer reports the same sink of the same method at a second line
  (for example, `ConvertEmlToPDF:148`, `InviteLinkController:246`,
  `:391`, `:482`). This is a location difference, not a lost flow.
- The 17 extra Stirling-PDF results are a subset of the 20 extras of the
  parent. The 3 that the landing does not show are the 3 provisional
  results of §3.2.
- ThingsBoard: all 15 are lost because run 1 runs out of memory. This is
  pre-existing (§8).

### 3.2 Against the parent

- **OWASP:** 2,633 = 2,633 in every launch, with the same code flows.
- **Conductor:** 7 confirmed; the SARIF is byte-identical to the head
  campaign of 7 December. The paired parent launch confirms only 5,
  because it stops at the time limit in forward run 5.
- **Stirling-PDF:** 33 confirmed in every launch. The parent also gives
  3 provisional results: `UserController:753` (`getApiKey`, xss),
  `UserController:768` (`updateApiKey`, xss) and
  `AdminLicenseController:337` (`uploadLicenseFile`, path traversal). No
  parent run confirms them. The landing reaches them in forward runs 3
  and 5 (KI1 census). `ReportBuilder.build` adds the reached entries of
  the latest committed run only when the end reason is RUN_LIMIT. A
  launch that stalls in forward run 7 ends with TIMEOUT, so it publishes
  none. The final launch that completes (run limit, run 11) gives 36 =
  36, the SARIF of the parent. Thus the difference is from the stall,
  not from a lost route.
- **ThingsBoard:** none in both (OOM in run 1).

## 4. Performance

### 4.1 Paired launches: landing against the parent

Engine time per run (s). `*` = the run did not complete. B = backward,
F = forward.

OWASP:

| Run | L | L-2 | Gate | P | P-2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| F1 | 124.7 | 120.8 | 121.4 | 120.2 | 115.3 |
| B2 | 34.0 | 38.6 | 40.7 | 35.4 | 38.8 |
| F3 | 14.7 | 13.7 | 13.6 | 13.0 | 12.5 |
| B4-F7 | 3.4 | 4.0 | 3.6 | 3.3 | 5.3 |
| End | empty demand, 188.1 | 188.9 | 189.5 | 183.0 | 182.3 |

Conductor:

| Run | L | Gate | P |
| --- | ---: | ---: | ---: |
| F1 | 34.9 | 28.2 | 29.8 |
| B2 | 41.6 | 37.8 | 51.8 |
| F3 | 29.7 | 26.1 | 65.0 |
| B4 | 279.5 | 296.7 | 440.7 |
| F5 | 70.3 | 53.2 | 432.0* |
| B6 | 555.2* | 578.5* | — |
| End | timeout, 1,025.7 | timeout, 1,032.9 | timeout, 1,031.8 |
| Last reached / complete | 6 / 5 | 6 / 5 | 5 / 4 |

Stirling-PDF:

| Run | L | L-2 | Gate | P | P-2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| F1 | 26.0 | 26.0 | 25.6 | 26.6 | 25.5 |
| B2 | 15.1 | 15.3 | 15.2 | 18.3 | 19.1 |
| F3 | 4.3 | 4.2 | 4.4 | 3.6 | 4.2 |
| B4 | 18.1 | 17.5 | 18.4 | 17.8 | 18.4 |
| F5 | 3.0 | 3.1 | 2.9 | 1.8 | 2.0 |
| B6 | 469.2 | 482.4 | 509.9 | 464.9 | 455.2 |
| F7 | 507.5* | 493.1* | 467.8* | 5.2 | 4.5 |
| B8-F11 | — | — | — | 32.0 / 4.2 / 62.5 / 7.6 | 31.8 / 3.0 / 58.8 / 5.0 |
| End | timeout, 1,053.6 | 1,051.4 | 1,053.5 | run limit, 661.1 | 646.4 |
| Last reached / complete | 7 / 6 | 7 / 6 | 7 / 6 | 11 / 11 | 11 / 11 |

ThingsBoard: the landing runs out of memory in run 1 at 314.2 s (the
reference build of 7 December: 286.2 s). The final commit: 299.0 s.

Work counters (the Progress lines and the hand-off rows):

- Run 1 does the same work in both builds: Conductor 11,133 analysed
  methods and 130,767 / 130,770 demand edges; OWASP 111,438 / 111,472
  demand edges; Stirling-PDF 68,495 analysed methods in both.
- The hand-offs are smaller in the landing: Conductor barrier 2 60,621
  rows (parent 77,648), barrier 3 45,873 (63,914), barrier 4 47,464
  (95,163); Stirling-PDF barrier 2 27,132 (36,346). OWASP is equal
  (14,455). Stirling-PDF barrier 6 is larger: 2,626 (1,689).

Heap after GC (Young and Full pauses, per run): Conductor 4.8-5.4 GB in
runs 4-6 of both builds (8 GB heap); Stirling-PDF 2.5-3.2 GB in runs 6-7
of both builds. No launch of OWASP, Conductor or Stirling-PDF is near the
heap limit. The landing uses no more memory than the parent.

### 4.2 Final commit `e0d20fe02`

Engine time per run (s). Final = `e0d20fe02`; P = the parent
`74d6b63a0`, launched in the same campaign.

OWASP:

| Run | Final-1 | Final-2 | P |
| --- | ---: | ---: | ---: |
| F1 | 121.5 | 107.7 | 120.9 |
| B2 | 39.6 | 39.4 | 37.4 |
| F3 | 13.7 | 13.3 | 11.9 |
| B4-F7 | 5.4 | 3.9 | 3.8 |
| End | empty demand, 191.0 | 175.3 | 184.0 |

Conductor (final only; the paired parent is in §4.1):

| Run | F1 | B2 | F3 | B4 | F5 | B6 | End |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Final | 27.2 | 35.7 | 25.6 | 256.9 | 53.8 | 623.3* | timeout, 1,035.8 |

Stirling-PDF:

| Run | Final-1 | Final-2 | Final-3 | P |
| --- | ---: | ---: | ---: | ---: |
| F1 | 25.0 | 24.7 | 25.6 | 27.2 |
| B2 | 14.2 | 13.5 | 14.0 | 18.5 |
| F3 | 3.8 | 4.2 | 4.2 | 3.8 |
| B4 | 17.4 | 17.5 | 17.7 | 17.5 |
| F5 | 2.2 | 3.2 | 2.8 | 1.8 |
| B6 | 468.6 | 475.6 | 465.5 | 461.0 |
| F7 | 6.4 | 505.3* | 512.7* | 6.3 |
| B8 | 47.7 | — | — | 34.1 |
| F9 | 6.2 | — | — | 3.2 |
| B10 | 92.2 | — | — | 64.9 |
| F11 | 12.8 | — | — | 5.8 |
| End | run limit, 714.2 | timeout, 1,054.7 | timeout, 1,053.2 | run limit, 661.1 |

ThingsBoard: OOM in run 1 at 299.0 s.

- The final commit behaves as the landing commit, as Part V intends:
  the same ends, the same results, and run times within the spread of
  the landing launches (OWASP 175.3-191.0 s against 188.1-189.5 s;
  Conductor B4 256.9 s against 279.5-296.7 s; Stirling-PDF B6
  465.5-475.6 s against 469.2-509.9 s).
- Stirling-PDF final-1 does not stall in F7 (6.4 s, as the parent), so
  it ends at the run limit with the parent SARIF (36 = 36,
  byte-identical). But its later backward runs are slower than in the
  parent: B8 47.7 against 34.1 s, B10 92.2 against 64.9 s, and the
  launch takes 714.2 against 661.1 s (+8 %). §6.3 gives the B10 profile.
- Final-2 and final-3 stall in F7 (KI1).

### 4.3 Last reached and last complete run

| Project | Landing | Final | Parent |
| --- | --- | --- | --- |
| OWASP | 7 / 7, empty demand | 7 / 7, empty demand (×2) | 7 / 7, empty demand |
| Conductor | 6 / 5, timeout | 6 / 5, timeout | 5 / 4, timeout |
| Stirling-PDF | 7 / 6, timeout (3 of 3) | 11 / 11, run limit (1 of 3); 7 / 6, timeout (2 of 3) | 11 / 11, run limit |
| ThingsBoard | 1 / 0, OOM | 1 / 0, OOM | 1 / 0, OOM |

## 5. Run 1 and the transition to run 2

Run 1:

| Pair | Wall s (L / P) | Three largest areas, L (%) | Three largest areas, P (%) |
| --- | --- | --- | --- |
| OWASP | 125.3 / 121.1 | form building 46.7, call-site flow 17.2, run-1 cover 16.4 | 48.9, 16.5, 14.9 |
| OWASP 2 | 121.6 / 115.8 | form building 46.7, call-site flow 17.5, run-1 cover 15.5 | 48.9, 17.0, 14.9 |
| Conductor | 36.9 / 31.8 | form building 57.8, run-1 cover 10.2, call-site flow 8.4 | 57.9, 10.2, 7.8 |
| Stirling-PDF 1 | 26.9 / 27.2 | form building 77.5, call-site flow 5.4, run-1 cover 5.0 | 76.1, 4.7, 4.9 |
| ThingsBoard | 314.2 / 286.2 (reference) | form building 38.9, call summary application 16.8, run-1 cover 16.6 | 38.5, 17.1, 16.9 |

- The landing does not change run 1. The new code has 0-1 samples in
  run 1. The area shares agree within 2.2 points, and the work counters
  are equal. The wall differences are in the noise of the shared machine.
- Run 1 is 66 % of the OWASP analysis, 3 % of Conductor and 2.5-4 % of
  Stirling-PDF.
- The largest run-1 area is form building (`FormsCache.payload`). In it,
  `IntDisjointSets.allElements` (alias analysis) is the largest deepest
  frame: 12.3 % of Stirling-PDF run 1, 6.5 % of OWASP run 1 (about 8 s).
  It copies the full set for each small query. This is not new.

Transition (barrier time = `BIDI_RUN_END` of run 1 to `BIDI_RUN_START`
of run 2; the final commit has no barrier log line):

| Launch | Barrier 1 s | Barrier 2 s | Run 2 s | Barrier-2 compaction rows |
| --- | ---: | ---: | ---: | ---: |
| OWASP L / L-2 / P / P-2 | 4.9 / 5.1 / 4.2 / 4.0 | 1.5 / 1.6 / 1.8 / 1.7 | 34.0 / 38.6 / 35.4 / 38.8 | 14,455 (all) |
| OWASP final | 4.0 | 1.3 | 39.6 | — |
| Conductor L / P | 4.2 / 3.3 | 2.6 / 3.0 | 41.6 / 51.8 | 60,621 / 77,648 |
| Conductor final | 3.1 | 2.8 | 35.7 | — |
| Stirling-PDF L-1 / L-2 / P-1 / P-2 | 1.3 / 1.4 / 1.3 / 1.4 | 2.6 / 2.3 / 2.5 / 3.4 | 15.1 / 15.3 / 18.3 / 19.1 | 27,132 / 27,117 / 36,346 / 36,361 |
| Stirling-PDF final 1 / 2 | 1.3 / 1.3 | 2.4 / 2.8 | 14.2 / 13.5 | — |

- The transition costs 1-5 s per barrier. Run 2 is shorter in the
  landing for Conductor (−20 %) and Stirling-PDF (−18 %), and its output
  (the barrier-2 hand-off) is 22-25 % smaller. The run-1 work is equal,
  so the difference comes from the run-2 rules (PJ in place of EA1 and
  IA).
- 43-72 % of barrier 1 is `ReportBuilder.prepare` (final and landing):
  it tests `actor.key !in config.roots` on a list, with deep `equals` of
  JIR objects (`driver/Report.kt:38`, `engine/RunConfig.kt:41`). This is
  2-3 s per launch.
- On the final commit, barrier 1 takes 4.0-4.4 s in OWASP (parent
  3.9 s), 3.1 s in Conductor and 1.2-1.3 s in Stirling-PDF (parent
  1.4 s). Barrier 2 is equal to the parent. Run 1 of the final commit is
  equal to the landing and the parent: the area shares agree within 2.3
  points, the run-1 allocation within 4 %.
- Run-2 GC is normal: the heap after GC stays below 7 GB of 8 GB, with
  1.2-2.8 s of pauses.

## 6. Hot spots

The source is the JFR samples per run and the async-profiler windows
(`C/analysis/perf/hotspots.md`: Part A = final commit, Part B =
landing). Shares are of the analyzer samples. The final commit has the
same profile as the landing in each slow run; the removed diagnostics
cost about 0 % of the landing samples. The tables below give the landing
values (with the paired parent); the final values are in the bullets.

### 6.1 Cost of the new code

| Launch | New code, whole launch | Largest run | Old EA1/IA code (parent) |
| --- | ---: | --- | ---: |
| Conductor L | 2.9 % | B6 4.5 % | 2.3 % |
| Conductor gate | 3.2 % | B6 5.0 % | — |
| Stirling-PDF L-1 | 0.7 % | F5 3.1 % | 0.1 % |
| OWASP L | 0.05 % | F3 1.0 % | — |
| ThingsBoard L | 0 % | — | — |
| Conductor final | 3.15 % | — | — |
| Stirling-PDF final | 0.2-0.9 % | — | — |

- `pjApplies` is about 95 % `fitsBudget`: it counts the boxed path of
  the demand and of the actual fact before the cheap tail, size and
  prefix tests (`ap/RestrictedInitialPolicy.kt:75-85`).
- `mayInputs` is about 1 % of a run. It walks all leaves below the
  premise and then drops each leaf that is not strictly above it.
- `applyProjected` and `projectedParts` are at most 1.9 % (Conductor
  F3). `matchRecordFromAbove` (K8) is 3.5-3.6 % (OWASP F3, Stirling-PDF
  F7).

### 6.2 Conductor runs 4-6

| Run | Wall s | Three largest areas (%) | Largest deepest frames (%) |
| --- | ---: | --- | --- |
| L B4 | 279.5 | loop output restriction 65.1, block links 9.2, saved replay 7.3 | `fitsBudget` 6.8, `forEachLeaf` 3.5, `SubtractKey.equals` 2.6 |
| P B4 | 440.7 | loop output restriction 56.7, block links 14.3, saved replay 9.6 | `fitsBudget` 6.1, `forEachLeaf` 2.8, `ApManager.intern` 2.6 |
| L F5 | 70.3 | loop output restriction 39.7, saved replay 16.6, recompact 11.0 | `forEachLeaf` 6.1, `SubtractKey.equals` 3.2 |
| P F5* | 432.0 | loop output restriction 28.9, call-site flow 20.1, call summary application 19.4 | `CallerMarkRelations.root` 6.7, `fitsBudget` 5.2 |
| L B6* | 555.2 | loop output restriction 76.6, saved replay 15.9, restricted initials 2.4 | `fitsBudget` 11.9, `forEachLeaf` 5.4 |

- The landing removes the parent's F5 hot spot (`CallerMarkRelations.root`
  6.7 % → 0.27 %, `SubscriptionManager.onDelivery` 30.6 % in the
  parent). Thus F5 takes 70 s and not more than 432 s.
- B6 is one worker for most of the run: from about 200 s to the end,
  `replaySaved` is 95-98 % and the loop restriction 75-83 % of the
  samples. The work is mostly in `ParametersUtils#replace` (a recursive
  method, 7,495 block starts). The restriction keeps 58 % of the D
  queries raw in B4 (3.31 M of 5.68 M), and the leaves grow linearly in
  B6 (about 9,800 per minute) until the time limit.
- The restriction repeats its work: 98-99 % of the admission probes and
  of the cut observations repeat a context in the same run (Conductor B4:
  9.68 M probes for 78,646 contexts). The C2 cache of the probe keeps 32
  entries and is cleared after each work quantum.
- `fitsBudget` is 11.9 % of B6 (92.6 % self time). One admission
  computes the same path count up to 5 times.
- Final commit: the same profile. B6 is 76 % loop output restriction on
  one worker; `fitsBudget` is 12.1 % of B6, and about 28 % of its calls
  come from `pjApplies`.

### 6.3 Stirling-PDF backward run 6 and forward run 7

| Run | Wall s | Three largest areas (%) | Largest deepest frames (%) |
| --- | ---: | --- | --- |
| L-1 B6 | 469.2 | call-site flow 79.0, saved replay 13.8, statement transfer 6.2 | `SubtractKey.equals` 38.5, `subtract` 21.9, `mapChildren` 11.7 |
| P-1 B6 | 464.9 | call-site flow 79.3, saved replay 13.8, statement transfer 6.2 | `SubtractKey.equals` 44.3, `mapChildren` 11.3, `subtract` 11.3 |
| L-1 F7* | 507.5 | saved replay 68.7, loop output restriction 30.7 | `SubtractKey.equals` 21.1, `subtract` 20.4, `mapChildren` 6.9 |
| P-1 F7 | 5.2 | call-site flow 38.0, loop output restriction 19.0, saved replay 14.1 | (142 samples) |

- B6 is equal in both builds, and the cause is not new. It is the lane
  of `SettingsController#updateConnectionsSettings(Map)`: 6.13 M
  `TaintGroup.addAll` calls, 1.87 M fresh parts, the largest lane 25,210
  nodes. `TrieOps.subtract` is 89 % of the run. Each `addAll` calls
  `canonicalize` on the whole lane: the self-compaction of each `[any]`
  tree and the subsumption of each tree against every other tree, with
  a new memo map each time. The memo keys share hashes (tree bins,
  `HashMap$TreeNode.getTreeNode` 12-14 %).
- F7 is the KI1 stall (§7). `replaySaved` is in 99.7 % of the samples.
  The `TaintGroup` self-compaction (`ap/Groups.kt:336`) grows from about
  30 % to about 75 % of the samples during the run, so one lane grows
  and the run cost is about quadratic.
- Final-2 and final-3 F7 (the stall): `TrieOps.subtract` is 50-53 % of
  F7, all of it the self-compaction in `TaintGroup.canonicalize`. Its
  share grows from 24 % to 52-69 % during the run. The tree-bin lookups
  are only 2 % here (landing 12.4 %), so the cost is the number of memo
  lookups, not a bad hash.
- Final-1 (no stall) B8 / B10 / F11 take 47.7 / 92.2 / 12.8 s (parent
  34.1 / 64.9 / 5.8 s). These runs do the same kind of work as the
  parent, but more of it: B8 and B10 have 41-42 % more samples at the
  same rate on one worker; after the first 10 s one method is in flight
  to the end. 56-61 % of B8 and B10 is one chain: `emitAfter → … →
  ScopedEdgeStore.addAll → FlowGroup.addAll` (`subtract`,
  `mergeNodeLoop`, `minusNode`); it has 59 % and 46 % more samples than
  in the parent, about 27 s of the extra 51 s. F11 has 2.4 times the
  samples of the parent, mostly the loop output restriction (54 %
  against 42 %). The heap after GC is equal (2.7-3.0 GB). INFERENCE:
  PJ and K8 give F7 and F9 larger FLOW trees, which reach B8 and B10,
  and each add compacts the whole tree again. In F7, the admissions are
  6.9 % of the samples (parent 4.1 %), and `matchRecordFromAbove` is
  1-4 % of F7, F9 and F11. The long B10 worker is
  `LicenseKeyChecker#resyncLicense()` (INFERENCE from the census launch;
  the final logs have no frontier lists).

### 6.4 OWASP

- The profiles of the two pairs are almost equal (the largest change of
  a deepest frame is 2.6 points).
- Run 1 is form building (46.7-48.9 %); `IntDisjointSets.allElements`
  is 6.2-6.8 %.
- B2 and F3 are rule-form work (`SignedConditionNormalizer$Compiler`,
  `JIRRuleForms.pos`, 2-4 % each).

### 6.5 GC and CPU outside Java

| Run | Process CPU s | Not Java (share) | G1 mark cycles | Pauses s | Allocation GB/s |
| --- | ---: | --- | ---: | ---: | ---: |
| Conductor L B4 | 664 | 342 (51 %) | 41 | 2.75 | 1.65 |
| Conductor P B4 | 1,224 | 655 (53 %) | 71 | 5.02 | 1.88 |
| Conductor L B6* | 1,635 | 868 (53 %) | 104 | 4.33 | 1.86 |
| Stirling-PDF L-1 B6 | 792 | 302 (38 %) | 66 | 1.66 | 2.04 |
| Stirling-PDF L-1 F7* | 781 | 243 (31 %) | 51 | 2.60 | 1.81 |
| ThingsBoard L F1* | 2,483 | 1,161 (47 %) | 35 (19 Full GCs) | 63.71 | 2.71 |
| Conductor final B6* | — | 968 (54 %) | 115 | — | — |
| ThingsBoard final F1* | — | — | 18 Full GCs | 61.5 | — |

- In Conductor, G1 runs a concurrent mark cycle every 5-6 s while about
  5 GB stays live. INFERENCE: the live set stays above the start
  threshold of G1, so G1 starts a new cycle soon after each mixed phase.
  4 GC workers × 215 s of marking is about the 868 s of CPU outside Java.
  The pauses are small; the cost is CPU on a shared machine.
- Only ThingsBoard is near the heap limit (11,081 of 12,288 MB after GC).

Async-profiler windows (CPU, 30 s, after 1 minute and near the time
limit), final commit:

| Window | Cores | GC share | Main analyzer frames |
| --- | ---: | ---: | --- |
| Conductor B6, near the limit | 3.1 | 67 % | loop output restriction |
| Stirling-PDF F7 (final-2/3), 60-90 s | 1.5 | 32-36 % | `subtract` 23-25 % |
| Stirling-PDF F7 (final-2/3), near the limit | 1.5 | 32-36 % | `subtract` 36-40 % |
| ThingsBoard run 1, 60-90 s | 7.2 | — | `FormsCache` 79 % |

## 7. KI1: the Stirling-PDF forward-run-7 stall

Source: `C/ki1/README.md`, with census launches on a proto branch that
is not merged (`proto/sapp-ki1-diag-20261218`).

- **Where.** `EmlProcessingUtils#decodeMimeHeader(String)`, the
  `while (matcher.find())` loop. Frames: `offerChild` → `replaySaved` →
  `onApplied`, then `restrictScalar` (25-35 %) and `Entry.addCompletion`
  → `TaintGroup.addAll` (59-71 %; the compaction `subtract` is
  56-69 %). This is the replay of spec §8.1.
- **Size.** 177 block starts. The leaves are mostly T.EXACT / N. They
  grow linearly from 17,687 to 133,327 in 5 minutes (depth 4 / 5 / 6 =
  12,173 / 38,061 / 77,909). In a launch that completes, F7 has 729
  leaves and no EXACT leaf.
- **Mechanism.** The loop output restriction keeps a raw word only when
  each prefix cut changes the observation. In the unit model of the same
  loop (`StallRegexLoopTest.jAnyReal`), each kept word differs only in
  the repeat family: the cut admits the same starts at the loop's own
  repeat port minus one N start. The enclosing results (the data and the
  targets at the loop exit) and the adjacent starts never differ. Thus
  the loop observes itself: the kept word makes one more N start, the
  start makes longer words in the next iteration, and only the field
  limit stops it. The kept words grow ×3.4 per forward run (302, 1,056,
  3,588 in F5, F7, F9 of the unit model).
- **Order.** The stall depends on the arrival order at the loop lanes.
  Stall count of the campaign launches on the landed semantics: 5 of 6 (the gate, landing ×2, final ×3; only final-1 completes). With the two census launches of the KI1 analysis: 6 of 8 (the census launch that completes has the Q2 prototype of the proposal). The order already
  differs in F5: the launches that stall offer 1,365 EXACT N leaves of
  the loop in F5; the launches that complete offer 0, because the
  `[any-taint]` and STAR values arrive first and cover them. INFERENCE:
  a fresh part is offered only when it arrives before the lane value
  that covers it.
- **Class.** Spec §8.1: a gap of the core, not of PJ. The stalling F7
  starts (`arg(0).$(T91)`, `arg(0).input.$(T91)`, `arg(0).group.$(T91)`)
  come from the CURRENT C2, because the B6 D rows give EXACT entries; no
  PJ start is on their path. The head engine has the same growth without
  PJ in the unit test `StallRegexLoopTest.jAnyReal`. The landing changes
  the arrival order, so the stall now occurs in most launches. LB1 (a D
  EXACT start at a loop boundary becomes STAR) hides the trigger and is
  not the fix (spec §8.1).
- **Fix candidates** (proposal items Q1, Q2): only a rule change of the
  restriction stops the growth (the repeat family must not be an
  observation of the loop itself). The focused lane canonicalization
  makes each step 2-3 times cheaper, but does not stop the growth.

## 8. ThingsBoard OOM: the source of memory consumption

Source: `C/analysis/heap/heap-thingsboard.md`. The snapshots
(`guard-live.hprof`, 18.6 GB each) are deleted after the census.

| | Landing `691a7f5c1` | Final `e0d20fe02` | Parent |
| --- | --- | --- | --- |
| Events at the heap-dump GC | 4.317 M | 4.380 M | 4.363 M |
| Live heap | 11,055 MiB | 11,061 MiB | 11,068 MiB |
| Engine state | 6.258 GB | 6.275 GB | 6.278 GB |
| Engine bytes per event | 1,450 | 1,433 | — |
| Engine bytes per stored row | 387.0 | — | 389.6 |

- **Root cause.** Run 1 stores every result that it computes and keeps
  all of it until the run-1 barrier (`RunManager.prepareJoined`). 90 %
  of the stored rows are DEMAND rows that run 1 computes for the run-2
  hand-off. Most bytes belong to open work: the per-block store sets of
  935 active loop actors (1.38 GB), the caller inputs of open callees
  (1.79 GB), and the point stores (1.00 GB; production uses them only as
  a duplicate gate). IR, the rules cache and the interpreter entries
  take 5.12 GB, which leaves about 6.3 GB for the engine. At 1,450 bytes
  per event this is 4.3 M events. Earlier 16 GB runs needed 7.9-9.9 M
  events to end run 1, so run 1 needs a cut of 2.8-3.5 GB.
- **New.** Each actor is one (method, context) pair. Context sensitivity
  gives 72,206 actors for 50,501 methods. The second and later actors of
  a method hold 1.47 GB (41 % of the actor bytes). The parent has the
  same split.
- **The landing** does not change run 1 (0 JFR samples of the new code
  in run 1; the same owners within 0.3 %).
- **Part V** removes about 110 MB of run-1 state (summary-store group
  maps and interners 40.5 MB, GROUP predicate stores about 30 MB, child
  counters 13.9 MB). The wall moves by 63 k events (+1.5 %), inside the
  spread of four launches.
- **Side finding.** The final heap has 2.3-3.3 times as many `[any]`
  marks in TAINT DEMAND rows to the `ClassStatic` base (under 25 MB).
  The review of §1.4 finds no code change in run 1 that adds or keeps
  such rows, and the landing launch used the production settings (FULL,
  REPEAT_RUN1, statics on). INFERENCE: launch-to-launch variance of the
  arrival order (the static base is one value that run 1 copies into
  every callee), or a later census point (the wall moves by 63 k
  events). It is not a memory cause.

Ranked candidates (bytes at this wall): one store set per loop method
(1.0-1.25 GB); release the working state of complete subgoals
(0.75-0.80 GB); share the context-free state of a method across its
contexts (up to 1.47 GB; it can change results, a user decision); store
each published summary once (up to 0.34 GB); representation changes
(1.5-2.0 GB net). No one candidate is enough; the algorithmic ones and
the representation changes together give 3.5-4.4 GB (proposal, Q5).

## 9. Answers per project

### OWASP

- False negatives: none (2,633 = 2,633 with the baseline and the
  parent).
- Performance: equal. All builds end by empty demand in forward run 7.
  Paired: 188.1 / 188.9 s against 183.0 / 182.3 s; the difference is in
  run 1, whose code and work are equal. Final: 175.3 and 191.0 s against 184.0 s for the parent in the same campaign.
- Optimizations: run 1 is 66 % of the time; form building is 47 % of
  it. `IntDisjointSets.allElements` (6.5 % of run 1, about 8 s) and the
  barrier-1 roots scan (2-3 s) are technical fixes (Q7).

### Conductor

- False negatives: none (7 = 7).
- Performance: **better**. Runs 2-5 are faster (B4 279.5 against
  440.7 s, F5 70.3 against more than 432 s), and the launch reaches
  backward run 6 for the first time since the `[any]` kinds landing. It
  still ends at the time limit in B6.
- Run-1 time 27-35 s; the transition 3-4 s plus run 2 (36-42 s, parent
  52 s).
- Hot spots: the loop output restriction (65-77 % of B4 and B6) in
  `ParametersUtils#replace`; `fitsBudget` (7-12 %); G1 concurrent marking
  (about 50 % of the process CPU).
- Optimizations: the run-wide memo of the restriction probe and the
  observations (Q3), the KI1 rule (Q1; INFERENCE: the B6 growth has the
  same cause), `fitsBudget` (Q6), G1 marking (Q8).

### ThingsBoard

- False negatives: all 15, from the run-1 OOM (pre-existing).
- Performance: equal; OOM in run 1 at the same event count.
- Memory source: §8. Optimizations: Q5.

### Stirling-PDF

- False negatives against the baseline: none new (the 8 location twins
  of the parent). Against the parent: 3 provisional results are not
  published when the launch stalls (§3.2).
- Performance: **worse** in most launches. Forward run 7 stalls (KI1)
  until the time limit in 5 of 6 campaign launches. When it does not
  stall, the launch ends at the run limit in 714.2 s (final-1; parent
  646-661 s), with the parent SARIF. Its backward runs 8 and 10 are
  slower than in the parent (47.7 and 92.2 s against 34.1 and 64.9 s).
- Run-1 time 25-26 s; transition 1.3 s plus run 2 (14-15 s, parent
  18-19 s).
- Hot spots: backward run 6 (455-510 s in both builds; the
  `TaintGroup` lane canonicalization), forward run 7 (KI1), backward run
  10 (`FlowGroup.addAll`).
- Optimizations: the KI1 rule (Q1), the focused lane canonicalization
  (Q2: B6 564 → 77 s, measured on a proto branch, the same SARIF), the
  same focus for `FlowGroup` (Q4).

## 10. Blind spots

- The arrival-order cause of KI1 is INFERENCE: no launch traced the
  first EXACT offer per lane in both orders.
- "Conductor B6 has the KI1 cause" is INFERENCE: the reason counters
  were not in the Conductor census build.
- The machine is shared (load 8-22). Only paired differences larger than
  the spread of the two pairs are claimed.
- The 148 disabled tests no longer check the code paths that they pinned
  (§1.4). The differential check shows that the main code did not
  change their FULL results; it does not show that the FULL values are
  right.
