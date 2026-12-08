# `[any]` kinds landing: implementation and performance

Date: 7-8 December 2026. Build: `saloed/bidirectional`. The project
campaign measured `40f248924`; the latest commit with main code is
`74d6b63a0` (one header test, §1.2 item 11), checked by the launches of
§4.3.
Implementation proposal:
[any-kinds-implementation.md](../../spec/any-kinds-implementation.md)
(revision 3). Spec: [any-kinds.md](../../spec/any-kinds.md) (round 43).
Parent: `a8ddb2222` (engine code = `e3f1d7d59`, the MUST cover landing),
measured in
[bidirectional-mustcover-landing-20261130.md](bidirectional-mustcover-landing-20261130.md).
Baseline: the legacy analyzer at `54ad708fe`, saved runs (not run again).
Next iteration:
[bidirectional-next-iteration-anykinds-20261208.md](../design/bidirectional-next-iteration-anykinds-20261208.md).

"New" = `40f248924`. Values in parentheses are parent values.

## 0. Summary

- **Implementation.** Steps 1-3 of the proposal are landed: the C2/C5
  rules (NF1, CP1, SC1, EA1, EE1, IA1-IA4, CL10), the kind in the fact
  with its creation sites and the store law, and the readers (the key
  rule, ES1-ES3). New unit tests (197, `AnyKind*Test`) found five sites
  that gave `rw` where the spec gives `ro` or `wo`, and one more C5 site
  (the prepared loop path) that dropped the kind. T-COVER found one
  header test without the kind (`withoutPart`, fixed in `74d6b63a0`).
  These are fixed (§1.2). No flag, switch or counter is added.
- **Tests and gates of the plan.** All planned tests are written and pass
  (§1.4): T-STORE, T-ORDER, T-HEADER, T-DELIVER, T-TRANSPORT, T-C2,
  T-KEY, T-START, T-ORACLE in the module; T-COVER and T-RW on proto
  branches (T-RW has one open point: run 1 handles at most 0.02% fewer
  events). Gates G-1, G-2, G-3 are run per step (§1.5); the G-2
  delivery difference is closed leaf by leaf (no leaf without DV-K, DV1
  or an arrival-order cause).
- **Suites at the latest commit `74d6b63a0`:** dataflow module 3,055
  tests, 0 failures; jvm module (the analysis tests) 474, 0 failures;
  rule suite 786 OK, 0 FP, 0 FN, 22 disabled (the parent the same). Four
  recursive termination tests are re-pinned to the EA1 behaviour, and
  two acyclic pins changed (§1.3). **Please review §1.3 and the
  decisions of §9.**
- **Results.** OWASP (2,633), Conductor (7) and ThingsBoard (none, OOM)
  are equal to the parent, with the same code-flow locations.
  Stirling-PDF has **2 results more** in every launch (36 against 34): one
  confirmed and one provisional. Both are traced (§3.3, §7.3):
  `InviteLinkController:285` to EA1; `AdminLicenseController:337` to EA1
  and, at the head, also to the cleaner kinds. The second is not a true
  positive in the source code (its path is a constant). No result is
  lost.
- **False negatives against the baseline:** OWASP, Conductor and
  Stirling-PDF none (the 8 Stirling-PDF "missing" occurrences are the
  known location twins). ThingsBoard all 15 (run-1 OOM, pre-existing).
- **Performance** (paired launches under one machine state, §4.1):

  | Project | End (parent) | Change against the parent |
  | --- | --- | --- |
  | OWASP | **empty demand, run 7** (run limit, run 11) | **ends naturally for the first time**; 168-181 s against 177-185 s |
  | Conductor | timeout in backward run 6 (backward run 8) | **slower**: runs 3, 4, 5 take 46.6, 372.8, 247.4 s (11.7, 136.9, 12.7 s) |
  | ThingsBoard | OOM in run 1 (same) | none: the same wall at the same event count (§8) |
  | Stirling-PDF | run limit, run 11 (same) | **7.4 times slower**: 644-653 s (88 s); backward run 6 takes 449-465 s (3 s) |

- **Cause of the slowdowns.** Not the cost of the kind code (1-3.4% of
  the samples, §7.1). Stirling-PDF (rule ablation, §7.3): **two planned
  rules, each enough for a slow run**: EA1 with IA1 and IA3 (step 1;
  forward run 7; on step 1 it alone makes the slow run, and step 1 with
  all other rules on is fast) and the cleaner kinds CL2 and LF9 (the fix
  `a9c64bf35`; backward run 6 at the head). With both removed, the head
  takes 91.3 s against 87.6 s and gives the 34 parent results exactly;
  NF1, CP1, SC1, EE1, CL10 do not make it. Both rules are implemented as
  the spec gives them, so the fix is a design item (proposal). 95% of run 6 is one method,
  `SettingsController#updateConnectionsSettings(Map)`: 6.15 M packets
  reach one DEMAND lane of nested-map paths (19,048 nodes), and
  `TaintGroup.addAll` canonicalizes the whole lane for each packet.
  Conductor: the hand-offs at barriers 3-5 are 3-8 times larger, from
  EA1 + IA (without them, barriers 3-4 and runs 3-5 are near the parent,
  §7.3); run 6 is still slower than the parent (774-785 s against 426 s,
  under heap pressure). A prototype that skips covered packets (proposal K1,
  part 1) is exact but saves only 12% of the Stirling-PDF run 6.
- **Last reached run:** OWASP 7 (end), Conductor 6 (timeout),
  ThingsBoard 1 (OOM), Stirling-PDF 11 (run limit).

- **User answers (8 Dec):** the slowdowns are accepted for this
  iteration and fixed next through K7/K6; the re-pinned recursive tests
  (D-1) and the T-RW difference (D-8) are accepted; the 2 extra
  Stirling-PDF results stay until K6/K7, whose gate removes
  `AdminLicenseController:337` (D-5). See the proposal, "User answers".

## 1. Implementation

### 1.1 Commits

| Commit | Content |
| --- | --- |
| `006a18bac` | step 1: C2/C5 rules NF1, CP1, SC1, EA1, EE1, IA1-IA4 and CL10 |
| `5f52cb2c2` | step 2: `AnyKind` in the `FlowTree`/`TaintTree` header (equality, hash, `GroupKey`, `Results` keys, `DiagonalRelations` headers, `DiagonalDelta`, `CallerInputValues`); rule K at the transports; creation kinds (`KindRule` in `EdgeApplication`, `cutKind`, S3); the store law (E0, KJ2, C1, C2, KJ; E0T, C1T, C2T, KJT; LJ4, LJ4-D, E0I, LJ8); C5 `restrictNew`, NZ5c; `EntryInfo(kind, excl)` and the pair kind |
| `59a14efab` | step 3: the key rule (`EdgeApplication.keyRule`); ES1-ES3 in `RestrictedInitialPolicy.emitAdmissions` |
| `76e935f1c` | tests: step-1 expectations (41 tests; NF1, CP1, EA1, IA, SC1) |
| `671dbaf81` | tests: 197 new unit tests in 5 classes (T-STORE, T-HEADER, T-DELIVER, T-ORDER, T-C2, T-KEY, T-TRANSPORT) |
| `a9c64bf35` | fix: kinds at the cleaners, the TAINT cut and the record views (§1.2, items 5-7) |
| `708971dcf` | tests: step 2-3 expectations (14 tests; RV2, LJ4/DV-K, ES1; two acyclic pins) |
| `40f248924` | fix: the prepared C5 programs keep the `restrictNew` and NZ5c kinds (§1.2, item 8) |
| `426d75ce7` | tests: the 4 recursive termination tests pinned to the EA1 behaviour (§1.3, §9) |
| `f111c4506`, `909945739`, `2d7e9fb25`, `03676d0cc` | tests: T-C2 (VK4, EX2-EX5), T-TRANSPORT (CL8, CL11, CL12), T-KEY (K1 as an engine program), T-START (test-side audit), T-ORACLE (engine against Lean) (§1.4) |
| `74d6b63a0` | fix: `withoutPart` reads the kind in its TAINT header test (§1.2, item 11; found by T-COVER) |

### 1.2 Differences from the proposal

| # | Item | Proposal | Code | Why |
| --- | --- | --- | --- | --- |
| 1 | Statement edges | `statementEdge = true` → `Statement` | `Statement` for an edge that is not may, not a source and has no rule action; else `Rule` (`EngineAlgebra.kt`, `NeutralRelationBatch.kt:117`) | the engine flag `statementEdge` is the run-1 identity flag, not "statement or rule" |
| 2 | `KindRule` shape | `Statement(start, run1)`, `Row(kind, KindCtx)`, `View` | `Statement`, `Rule`, `Row(rowKind, start, role)`; a record view applies as `Row(view kind, start, SAVED_OPPOSITE)` | the view kind (RV1, RV2: `wo`) is in `Conclusion.kind`; T-KEY checks RV1, RV2 and MV9 against Lean |
| 3 | Read role | from `KindCtx` | summary rows `CURRENT`; record views `SAVED_OPPOSITE` | each view is the reversed leaf of an opposite-direction record; Lean `callKind` reads only `savedOpposite` |
| 4 | Cut kinds | statement cut, call cut, C5 cut | the same, plus the run-1 static summary cuts; other `limit` callers give `rw` (rule R) | no premise there; `rw` is sound |
| 5 | `entryExcl` | §7.3 | only for a STAR leaf with the mark `*` (Lean `guidanceEntryNew`) | step 1 kept it for every STAR leaf; step 2 follows Lean |
| 6 | Cleaner kinds (`Clean.kt`) | C site `:87` (§I.3) | the kept tree keeps its kind (CL2); a selected-mark cleaner keeps tail and kind (§3.3, LF9); residuals `rw` | missed in step 2; found by T-TRANSPORT (`a9c64bf35`) |
| 7 | TAINT cut join (K.4) | only the cut leaves join | `cutLeaves` folds the subtrees that the cut moves, before they become `[any]` | step 2 also joined a `$` leaf that stays above the cut (CT1); found by T-TRANSPORT |
| 8 | Prepared C5 (`PreparedOutputPrograms`) | not in the inventory | `restrictedKind` and the NZ5c cut kind, as the native C5; the program key holds the premise class | the loop-block path gave `rw` for the same query (blind spot BS2) |
| 9 | T-COVER, T-RW | engine checks | on proto branches (§1.4) | T-COVER needs a debug hook; T-RW needs every kind forced to `rw`; neither may land |
| 10 | T-ORACLE domain | all Lean `applyNew` inputs | 476 of 504 cases compared with Lean; the other 28 (a must row in a backward run or in run 1) are asserted as rejected | the engine rejects these inputs by design (`Summary.kt:38`, ap.md W8 (c): a must premise exists only in a forward restricted run); Lean has no such domain limit |
| 11 | `withoutPart` (`Summary.kt:275`) | not in the inventory (A-COVER) | the TAINT header test reads the kind | an `ro` part could remove the equal any marks of a `wo` tree (C1T); found by T-COVER, fixed in `74d6b63a0` |

Not covered by tests: the engine sites that choose the `KindRule` (only
through the engine tests), and the production `runEngine` paths of
`DriverTest` and `DriverIntegrationTest` in T-START.

### 1.3 Suites, changed pins and failing tests

| Suite | Result |
| --- | --- |
| Dataflow module (`opentaint-dataflow`) | `74d6b63a0`: 3,055 tests, 0 failures (`40f248924`: 3,034 tests, 4 failures, before the re-pins and the tests of §1.4) |
| jvm module (`opentaint-jvm-dataflow`, the analysis tests) | `74d6b63a0`: 474 tests, 0 failures |
| Rule suite (`docs/rule-testing.md`, `runProjectAnalyzer`) | `74d6b63a0`: OK 786, Skip 0, FP 0, FN 0, Disabled 22 (parent the same) |

Changed pins (**please review**):

- `AcyclicTerminationBaselineTest`: `rootMayRenewal` ends at run 5 (9);
  `globalCutGrowth` ends at run 7 (5). Both end by empty demand with the
  same report. The step-3 readers cause both changes (an ablation per
  rule: the key rule alone gives 7 and 7, ES1-ES3 give 7 and 5, ES3
  alone gives 5 and 9). In `globalCutGrowth` the must added fact at the
  `arg.[ro-any]` entry gets the `$` start (ES1), and no N must row covers
  its D rows, so barrier 5 hands off 5 pairs: a delay, not a loss.
- `RepeatedDemandHiddenRenameTest`: the guide that the test cuts is no
  longer necessary. With DV-K and ES1 the helper guide is 3 pairs, and
  the U sink stays after a cut of all helper origins. The test now pins
  the 3 rows and "the cut keeps U". Its name is now false: **decide**
  whether it needs a new witness or can go.
- 55 other expectation changes: the removed FLOW form (NF1), the
  companion only at a FLOW entry (CP1), the EA1 start, the `wo` kind of
  must-record views (RV2), and the `ro` FLOW row that no longer removes
  an unprotected TAINT tree (LJ4/DV-K, `FlowBackedEngineTest`). No check
  that guards a finding became weaker.

Re-pinned recursive tests (`426d75ce7`; **please review**, §9). G-1
permits a change that is traced to EA1 (EAE1). Each change below is the
EA1 start with the IA4 exit (spec B29); the findings stay:

| Test (old name) | Old pin | New pin |
| --- | --- | --- |
| `RecursiveWrapperTerminationTest` "mutual recursion preserves its earlier natural run5 completion" (now "… stops at run7 through one adapted transition with the EA1 start") | empty demand at run 5, no adapted transition | empty demand at run 7, one adapted transition (as the single-origin case) |
| `RecursiveWrapperTerminationTest` "mutual recursion already completes naturally without the adapter" (now "… repeats demand through diagnostic run101 without the adapter") | empty demand at run 5 | run limit 101 (the store repeats, period 4) |
| `WordChunkWriteReadTerminationTest` "two sided recursive writer diagnostic" | empty demand at run 5 | run limit 101 (period 4 from run 6) |
| `WordChunkWriteReadTerminationTest` "long shared-word baseline diagnostic is unaffected by the certificate" | complete, empty demand | the 30 s wall limit through the diagnostic branch (period 6 from run 5); 0 confirmed, as before |

### 1.4 The planned tests

| Test (plan) | Where | Result |
| --- | --- | --- |
| T-STORE, T-ORDER, T-HEADER, T-DELIVER | `AnyKindStoreTest`, `AnyKindOrderTest` (`671dbaf81`) | pass; T-ORDER: 5,832 sequences against a Kotlin copy of Lean `insertNew` |
| T-TRANSPORT | `AnyKindTransportTest` (`671dbaf81`, `f111c4506`, `74d6b63a0`): every K and C site of §I.3, CL8, CL11, CL12, `withoutPart` | pass |
| T-C2 | `AnyKindEmissionTest` (`671dbaf81`, `f111c4506`): the §4 matrices, EAE1, VK1-VK4, EX1-EX5, EE1 | pass |
| T-KEY | `AnyKindKeyRuleTest` (`671dbaf81`, `909945739`): K1-K13; K1 also as a whole forward restricted run (root → w → m) | pass |
| T-START | `fixtures/StartAudit.kt` and a JUnit extension over every test of the dataflow module (`2d7e9fb25`) | pass: no start with an `[any]` tail |
| T-ORACLE | `AnyKindOracleTest` (`03676d0cc`): `emitNew` (runs 2-4, 660 cases each), `applyNew` (476), `restrictNew` (260), `c2New` (288 each for runs 3, 4), store claims (103 arrival sequences), against Lean `#eval` values | pass (§1.2 item 10) |
| T-COVER | proto `proto/ak-tcover-20261208` (`84d298bd5`): a check at every cover site and header test | **pass**: 0 violations in the dataflow suite (one record in a test that merges two kinds on purpose; the engine refuses that merge), the jvm suite and an OWASP launch (138,556 C1 checks, 514,035 LJ4 inputs with kinds). It found the `withoutPart` gap (item 11) by code reading: no kinded tree reached that branch |
| T-RW | proto `proto/ak-trw-20261208` (`d1863985d`): every created kind is `rw`, compared with step 1 | **pass** on the jvm suite (same outcome per test), the OWASP SARIF and runs 1-4 (equal hand-off rows and demand edges). Open: run 1 handles 6-27 fewer events (at most 0.02%); cause not found. Runs 5-11 depend on the iteration order in both arms |

The analysis tests (jvm module) and the rule suite are the recall gate of
every step.

### 1.5 Gates per step (G-1, G-2, G-3)

One launch per step and project, solo, under the campaign load (data
`gate/`, `g2census/`, `bisect/`). Step 1 = `006a18bac`, step 2 =
`5f52cb2c2`, step 3 = the head.

| Gate | Criterion (plan) | Result |
| --- | --- | --- |
| G-1 | analysis tests pass | **pass**: jvm 474 / 0 at step 1 |
| G-1 | reports equal on the gate projects, or each difference traced to EA1 (EAE1) or NF1 | OWASP 2,633 and Conductor 7: equal to the parent. Stirling-PDF: `InviteLinkController:285` is **traced to EA1** (the head without the EA1 start does not report it, `ablation/stirling-noea1`); `AdminLicenseController:337` comes with step 1 (the complete step-1 launch reports it): **step 1 without EA1 + IA does not report it**; at the head the cleaner kinds of `a9c64bf35` are a second source (K2 ablation, §7.3); 2 `UserController` xss results are missing in the 2 step-1 launches that stop at the time limit in run 9 (the storm, next row) |
| G-1 | Stirling run-7 storm rate measured (spec G1) | **3 of 3 step-1 launches**: run 7 takes 206.7-227.9 s (parent 1.1 s); 2 of 3 also stop at the time limit in run 9. Spec G1 had 3 of 13 launches on the proto branch of 4 Dec |
| G-2 | reports equal to G-1 | **pass**: OWASP 2,633 equal; Conductor byte-identical; Stirling-PDF 36, the results of the complete step-1 launch |
| G-2 | rows and events differ only by DV-K and DV1 (proto census) | **stored rows: pass, exact** (barrier-1 difference = stored DV-K rows: OWASP 16,876 = 16,876, Stirling-PDF 102 = 102). **Deliveries: pass only if DV-K and DV1 include their results** (callers that apply the kept rows, larger hand-offs, another arrival order; the spec text of DV-K includes them). **Leaf by leaf: pass, closed** (`g2census/result.md` §10; a leaf dump at run 1 on both proto branches, 2 launches per step). Main pair: +20,204 path-edge leaves only in step 2 = DV-K 5,969 + DV1 4,280 (= the census DV1 count) + arrival order 10,368 + 16 that print two accessors with one name; **no leaf without a cause** (class (e) = 0); 429 leaves only in step 1 each have an `rw` cover at the same point in step 2 (no loss). The order class: 10,523 of 10,545 leaves are in a method with DV-K or DV1 leaves and come after the first of them (DV-K and DV1 change the work order of the method). One step-2 launch has 44-56 more leaves of one family (`StrBuilder#buffer` on the receiver of a reflective virtual call); the two step-2 launches differ by the same family, so this is launch spread of one jar, not a step difference. One Stirling-PDF result (`ProcessExecutor#runCommandWithOutputHandling`, os-command injection) is confirmed at run 3 instead of run 5 |
| G-2 | time and memory solo against G-1 | OWASP 175.7 s against 173.9 s, heap after GC 7,105 against 7,122 MB. Conductor: runs 4-5 287.5 / 200.2 s against 287.9 / 128.2 s, both stop at the time limit in run 6. Stirling-PDF run 7: 423.6 s (one launch) against 206.7-227.9 s |
| G-3 | every source/sink pair kept; a change only by DV-N | **pass**: no result changes from step 2 to step 3 on any project |
| G-3 | two launches compared: a difference only by OR2 or OR3 | **pass**: OWASP 4 launches, Stirling-PDF 5, Conductor 2: equal results |

What each step does to the hand-off (rows kept at barriers 2-5):

| Build | OWASP b2 / b5 / end | Conductor b2 / b3 / b4 / b5 |
| --- | --- | --- |
| parent | 18,967 / 53 / run limit 11 | 477,919 / 17,209 / 29,154 / 19,995 |
| step 1 | 13,658 / 79 / run limit 11 | 78,787 / 62,001 / 89,364 / 108,170 |
| step 2 | 14,396 / 112 / run limit 11 | 79,500 / 63,762 / 94,899 / 170,133 |
| step 3 (head) | 14,455 / 18 / **empty demand, run 7** | 77,918 / 63,875 / 94,365 / 165,239 |

- The smaller barrier 2 and the larger Conductor barriers 3-4 come with
  step 1 (the C2/C5 rules). Step 2 makes Conductor barrier 5 larger.
- The OWASP natural end comes with step 3 (the readers).

## 2. Configuration

- Harness: `scripts/benchmark_bidi_projects.py` (the Gradle task
  `runProjectAnalyzer`, not the CLI). Continuous JFR; async-profiler
  30 s CPU windows 60 s into run 1, 60 s into runs 2, 3, 5, 7, 8, 9, 11
  and at the time limit minus 60 s; a heap snapshot when the
  MemoryManager guard reports OOM.
- Project parameters (OWASP as in `.github/workflows/ci-analyzer-owasp.yaml`):

| Project | Heap | Analysis timeout |
| --- | --- | --- |
| OWASP | 8 GiB | 1,000 s |
| Conductor | 8 GiB | 1,080 s |
| ThingsBoard | 12 GiB | 1,080 s |
| Stirling-PDF | 8 GiB | 1,080 s |

- One launch at a time under the shared projects lock. The machine has
  20 CPUs. Another user's IDE used about 3.5 CPUs all the time, so the
  1-minute load stayed at 9-20 (parent campaign 3-6). Each launch waited
  for a load below 9 (at most 30 minutes). Load medians: campaign
  11.5-15.1, paired control 10.2-12.6.
- So single launches of this campaign do not compare with single parent
  launches. **The paired control (§4.1) is the time evidence**: parent
  (`a8ddb2222`, worktree) and new launches interleaved, OWASP 2 + 2,
  Conductor 1 + 1, Stirling-PDF 2 + 2, after one warm-up launch.
- Heap after GC: Young and Full pauses only.
- The captures of the earlier campaigns (238 hprof, JFR and
  async-profiler files, about 4 GB) were deleted before the launches.
  The ThingsBoard hprof of this campaign was deleted after the census
  (§8); the JFR and async-profiler files were deleted after the
  analyses of §6-§7. The derived tables are kept.
- A first campaign on `76e935f1c` (before the fixes of §1.2 items 6-8)
  ran OWASP and Conductor only; it is kept as a record
  (`prefix-76e935f1c/`): the same shape (OWASP end at run 7, Conductor
  timeout in run 6).
- Campaign data: `/drive-testcomp/opentaint-go-rules/anykinds-landing-20261207/`.

| Directory | Content |
| --- | --- |
| `projects/`, `projects-stirling-{2,3}/` | launches of the new build |
| `control/` | paired control launches |
| `prefix-76e935f1c/` | the first campaign (record) |
| `bisect/` | the Stirling-PDF bisect launches and `stirling-run6.md` (§7.3) |
| `ea1-cycle/design.md` | the EA1 cycle study (§9) |
| `analysis/perf/hotspots.md` (+ `data/`, `tools/`) | run 1, the transition, hot spots (§6-§7) |
| `analysis/heap/heap-thingsboard.md` (+ tables) | the ThingsBoard census at the guard (§8) |
| `compare*/`, `analysis/sarif-vs-parent.jsonl` | comparisons with the baseline and the parent |
| `unit-s1/`, `unit-s3/`, `unit-fix/`, `rule-suite/` | suites |
| `gate/` | gates G-1 and G-2 (step launches), the re-pin runs, suites at `03676d0cc` |
| `k2abl/` | the rule ablation of §7.3 (Stirling-PDF and Conductor arms; logs `k2*.log`, scripts `scripts/k2*.sh`) |
| `g2census/`, `tcover-trw/`, `plan-tests/` | the G-2 census, T-COVER and T-RW (`result.md` each), the planned-test runs |
| `ablation/`, `k1proto/` | the no-EA1 and NF1-revert arms; the K1 part-1 prototype |
| `final/` | suites, rule suite and project launches at `74d6b63a0` |

## 3. Reported vulnerabilities

### 3.1 Against the baseline

Key: rule ID, sink fingerprint, full method signature, occurrence count
(`scripts/compare_bidi_projects.py`).

| Project | Baseline | New | Shared | Missing | Extra | Missing: cause |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| OWASP | 2,633 | 2,633 | 2,633 | 0 | 0 | — |
| Conductor | 7 | 7 | 7 | 0 | 0 | — |
| ThingsBoard | 15 | 0 | 0 | 15 | 0 | run-1 OOM (§8), pre-existing |
| Stirling-PDF, each of 3 launches | 24 | 36 | 16 | 8 | 20 | 8 location twins, pre-existing |

**False negatives:** OWASP, Conductor and Stirling-PDF none. The 8
Stirling-PDF occurrences are the known location twins (the same findings
at another `return` of the same method, P3 report §3.1-3.2), as in the
parent. ThingsBoard has 15, all from the run-1 OOM.

### 3.2 Against the parent

| Project | New against parent |
| --- | --- |
| OWASP | the same 2,633 results with the same code-flow locations; only the order differs |
| Conductor | the same 7 results with the same code-flow locations |
| ThingsBoard | no report in either build (run-1 OOM) |
| Stirling-PDF, 3 launches and 2 control launches | the 34 parent results, plus 2 (§3.3) |

### 3.3 The 2 extra Stirling-PDF results

| Rule | Location | State |
| --- | --- | --- |
| `java.security.xss#sink#1` | `InviteLinkController`, line 285 (`listInviteLinks`, a `ResponseEntity` body) | confirmed, no code flow (as every `xss#sink#1` result) |
| `java.security.path-traversal` | `AdminLicenseController`, line 337 (license upload: a backup path from the upload file name) | provisional |

Both are in every new launch and in no parent launch. The bisect
launches (§7.3) show where they start:

| Build | End | Results | `InviteLinkController:285` | `AdminLicenseController:337` |
| --- | --- | ---: | --- | --- |
| `006a18bac` (step 1), 3 launches | complete 1, time limit in run 9: 2 | 36 / 33 / 33 | yes / yes / yes | yes / no / no |
| `5f52cb2c2` (step 2) and each later build | complete | 36 | yes | yes |
| head without the EA1 start (`proto/ea1-noea1-20261207`) | complete | 35 | **no** | yes |
| head with the FLOW form back (NF1 revert, `proto/nf1-revert-20261208`) | time limit in run 6 | 33 | yes | no |
| step 1, all but EA1, IA1, IA3 (K2, §7.3) | complete | 34 | no | **no** |
| head, all but EA1, IA1, IA3, cleaner kinds reverted (§7.3) | complete | 34 | no | **no** |

A launch that stops at the time limit misses 2 `UserController`
`xss#sink#1` results that later runs find; this is not a loss of the
rules.

- Both results come with the C2/C5 rules of step 1; the kinds (steps 2,
  3) change no report.
- `InviteLinkController:285` comes from **EA1**: an EAE1 route that the
  parent lost (the EAE1 recall gap that EA1 closes by design). Line 285
  is the last return of `listInviteLinks()` (a `catch` block with a
  constant body); the parent reports the same location form at
  `InviteLinkController:391`. The return that can carry data is line
  281: the invite list that the method reads from the repository (the
  method has no parameter). The result has no code flow, so its source
  is not known; it is the same class as the parent's stored-data results
  (`UserController:753`, `:768`).
- `AdminLicenseController:337` has the same two sources as the slow
  run (§7.3): on step 1 it needs EA1 + IA (step 1 without them does not
  report it); at the head it also comes from the cleaner kinds (the head
  without EA1 reports it; the head without EA1 and with the cleaner part
  of `a9c64bf35` reverted does not). Without both sources the head gives
  the 34 parent results exactly.
- **Correction (8 Dec).** Line 337 is `Files.createDirectories(backupDir)`
  with `backupDir = configPath.resolve("backup")` and
  `configPath = Paths.get(InstallationPathConfig.getConfigPath())` (a
  static path; environment and system properties are not sources in the
  rule set). The upload file name reaches only `targetPath =
  configPath.resolve(filename)`; the parent already reports the sinks of
  `targetPath` (lines 335, 342, 347). So line 337 is **not a true
  positive in the source code**. A route needs `configPath` to get the
  taint as the receiver of `resolve(filename)`: a may claim of the call
  model (INFERENCE, the route is provisional and has no code flow). This
  is a precision loss against the parent, not a recall gain.
- **Decision for the user.** By the rule "no unverified precision
  gains", a result change fails the gate. Accept both as recall gains,
  or review them first?

## 4. Performance

### 4.1 Paired control (same machine state)

| Launch | Parent: end, engine s, runs | New: end, engine s, runs |
| --- | --- | --- |
| OWASP 1 | run limit 11, 184.7 s; r1 110.0, r2 38.0, r3 18.7 | **empty demand, run 7**, 181.0 s; r1 117.9, r2 35.6, r3 12.5 |
| OWASP 2 | run limit 11, 177.1 s; r1 109.2, r2 37.5, r3 13.2 | **empty demand, run 7**, 167.7 s; r1 111.6, r2 30.1, r3 12.4 |
| Conductor | timeout in run 8; r1 29.2, r2 59.2, r3 11.7, r4 136.9, r5 12.7, r6 426.4, r7 42.9 | timeout in run 6; r1 26.3, r2 45.2, **r3 46.6, r4 372.8, r5 247.4**, r6 > 286 |
| Stirling-PDF 1 | run limit 11, 87.6 s; r6 2.9, r8 5.5, r10 7.1 | run limit 11, **652.5 s**; r4 16.5, **r6 456.0**, r8 32.3, r10 69.6 |
| Stirling-PDF 2 | run limit 11, 88.3 s; r6 3.0, r8 6.2, r10 7.1 | run limit 11, **644.1 s**; r4 16.5, **r6 448.7**, r8 33.9, r10 69.7 |

- **Run 1 does not change.** Under the same load, run 1 takes the parent
  time (OWASP 112-118 s against 109-110 s; Conductor 26.3 against
  29.2 s; Stirling-PDF 25.0-25.5 against 25.6-25.8 s). The +40% of the
  campaign launches against the parent campaign is machine load (§6).
- **OWASP ends by empty demand.** The hand-off goes to 0 rows at
  barrier 7 (§5). The parent repeats 63/90 rows from barrier 7 on.
- **Conductor and Stirling-PDF are slower in the restricted runs.** The
  backward run 6 of Stirling-PDF is 150 times longer; Conductor reaches
  run 6 instead of run 8 before the timeout.

### 4.2 Campaign launches

| Launch | End | Engine s | Runs (engine s) |
| --- | --- | ---: | --- |
| OWASP | empty demand, run 7 | 175.4 | 1:114.4 2:34.2 3:12.5 4:1.7 5:1.6 6:0.1 7:0.1 |
| Conductor | timeout in run 6 | 1,039.6 | 1:27.8 2:43.8 3:46.5 4:360.3 5:274.1 6:>269.9 |
| ThingsBoard | OOM in run 1 | 286.2 | 1:286.2 |
| Stirling-PDF 1 | run limit 11 | 642.7 | 1:25.9 2:17.2 3:3.4 4:17.9 5:2.0 6:445.9 7:6.1 8:33.8 9:3.2 10:63.4 11:7.8 |
| Stirling-PDF 2 | run limit 11 | 648.7 | 1:26.0 2:17.7 3:3.2 4:17.8 5:1.8 6:457.6 7:5.9 8:31.9 9:3.8 10:60.3 11:4.6 |
| Stirling-PDF 3 | run limit 11 | 661.7 | 1:25.7 2:18.4 3:3.3 4:17.3 5:1.9 6:465.3 7:3.5 8:34.5 9:3.5 10:65.6 11:7.1 |

The three Stirling-PDF launches have one form (the parent had a fast and
a slow form). Peak heap after GC: OWASP 6.9 GB, Conductor 7.4 GB,
Stirling-PDF 5.8-6.9 GB (of 8 GB); ThingsBoard 11.4 GB (of 12 GB).

### 4.3 The latest commit (`74d6b63a0`)

One launch per project after the `withoutPart` fix (§1.2 item 11), solo,
load 8.7-12.8 at the start (`final/`):

| Project | End | Engine s | Runs (engine s) | Results against `40f248924` |
| --- | --- | ---: | --- | --- |
| OWASP | empty demand, run 7 | 179.5 | 1:117.5 2:31.8 3:12.1 4:6.5 5:1.6 6:0.1 7:0.1 | 2,633, the same results and code flows |
| Conductor | timeout in run 6 | 1,039.6 | 1:27.2 2:43.3 3:47.5 4:406.8 5:245.3 6:>254.1 | byte-identical (7) |
| ThingsBoard | OOM in run 1 | 258.3 | 1:258.3 | none (OOM, as before) |
| Stirling-PDF | run limit 11 | 640.3 | 1:26.0 2:17.6 3:3.3 4:16.7 5:1.9 6:458.3 7:2.4 8:31.1 9:3.2 10:59.5 11:4.5 | byte-identical (36) |

The latest commit gives the measured state of §3-§4.2. Suites at this
commit: §1.3 (all green).

## 5. Iterations: the last reached run and the hand-off

| Project | Last run | End | Run 1 | Slowest later run |
| --- | ---: | --- | ---: | --- |
| OWASP | 7 | NO_DEMAND_EDGE | 112-118 s | run 2, 30-36 s; runs 4-7 together 2-4 s |
| Conductor | 6 | TIMEOUT in backward run 6 | 26-28 s | run 4, 360-373 s |
| ThingsBoard | 1 | OOM in run 1 | 286 s (to the guard) | — |
| Stirling-PDF | 11 | RUN_LIMIT | 25-26 s | run 6, 446-465 s |

Hand-off rows kept at each barrier (`BIDI_HANDOFF_COMPACTION`; barrier N
hands off the results of run N):

| Barrier | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| OWASP new | 14,455 | 482 | 790 | 18 | 31 | **0** | | | | |
| OWASP parent | 18,967 | 303 | 516 | 53 | 109 | 63 | 90 | 63 | 90 | 63 |
| Conductor new | 77,918 | 63,875 | 94,365 | 165,239 | | | | | | |
| Conductor parent | 477,919 | 17,209 | 29,154 | 19,995 | 83,378 | 43,174 | | | | |
| Stirling-PDF new (launch 1) | 36,349 | 1,925 | 5,514 | 1,416 | 1,724 | 1,985 | 1,974 | 2,756 | 3,784 | 3,946 |
| Stirling-PDF parent (launch 1) | 265,844 | 1,498 | 4,587 | 970 | 855 | 759 | 684 | 769 | 666 | 959 |

- **Barrier 2 is 24-86% smaller** (method keys: Conductor 2,686 against
  9,409; Stirling-PDF 657 against 4,200). The first backward run hands
  off much less. INFERENCE: NF1 (no FLOW form under a concrete entry)
  and the pair kinds give fewer pairs.
- **The later barriers are larger** in Conductor (3-8 times) and
  Stirling-PDF (1.3-4 times). OWASP shrinks to 0.
- Stirling-PDF launches 1-3 have the same rows within 1%.

## 6. Run 1 and the transition to run 2

Source: `analysis/perf/hotspots.md` T1, F1-F3.

| Measure | Conductor | OWASP | Stirling-PDF 1 |
| --- | ---: | ---: | ---: |
| Run 1 wall s (campaign) | 29.7 (20.1) | 115.3 (81.1) | 26.6 (21.2) |
| Run 1 wall s (paired control) | 26.3 (29.2) | 111.6-117.9 (109.2-110.0) | 25.0-25.5 (25.6-25.8) |
| Run 1 demand edges | 130,767 (127,044) | 111,438 (67,953) | 68,495 (66,170) |
| Form building, % of run 1 | 59.2 (61.5) | 47.0 (49.1) | 76.1 (78.7) |
| Barrier 1 wall s | 3.23 (1.79) | 4.07 (2.36) | 1.17 (0.81) |
| Run 2 wall s (campaign) | 43.8 (38.8) | 34.2 (22.6) | 17.2 (13.0) |
| Run 2 GC pauses / s | 97 / 2.52 (309 / 5.78) | 23 / 1.20 (24 / 0.97) | 24 / 1.18 (29 / 1.26) |
| Heap after GC, max in run 2, MB | 6,412 (7,373) | 6,313 (6,631) | 3,898 (4,417) |
| Barrier 2 wall s; compaction s / rows | 2.32; 1.00 / 77,918 (4.92; 3.31 / 477,919) | 1.40; 0.45 / 14,455 (0.88; 0.20 / 18,967) | 2.57; 0.87 / 36,349 (2.44; 1.41 / 265,844) |

- **Run 1 does the parent work.** Analysed methods, method keys and
  target demand are equal. Form building is the largest area (47-79%);
  `IntDisjointSets.allElements` stays the top deepest frame. The kind
  code has 1-6 samples in run 1 (ThingsBoard 78, 0.19%).
- **OWASP run 1 makes 64% more demand edges** (111,438 against 67,953)
  with the same methods; Java worker CPU +28%. INFERENCE: trees of
  different kinds at one position do not merge (E0, DV-K), so more D
  edges stay. The paired run-1 time is +3-7%.
- **Barrier 1** takes 1.4-1.8 times the parent wall time in the campaign
  (load). The roots-list scan (`ReportBuilder.prepare`) is still its
  largest item (E1 of the parent proposal).
- **Run 2 to barrier 2.** Conductor: the memory guard no longer fires in
  run 2 or barrier 2 (the parent had a failed evacuation at 8.1 GB
  during the compaction of 478 K rows). The compaction costs more per
  row (12.8-30.9 ms per 1,000 rows against 5.0-10.6): INFERENCE, a fixed
  part does not shrink with the rows.

## 7. Hot spots

Source: `analysis/perf/hotspots.md` T2-T4, F4-F6 (continuous JFR cut by
the run windows; shares of analyzer samples).

### 7.1 Cost of the kind code

| Launch | Inclusive share | Main frames |
| --- | ---: | --- |
| Conductor | 3.44% (runs 3-6: 3.5-5.9%) | `ea1` and `aboveImage` (2,162 of 2,674 samples; 88% end in `fitsBudget`), `FlowGroup.kindJoin` |
| Stirling-PDF 1-3 | 1.08-1.21% (runs 8, 10: 13-15%) | `FlowGroup.kindJoin` |
| OWASP | 0.08% | — |
| ThingsBoard | 0.11% | `kindOf` |

- `ea1` repeats the guards of `emit` (`validDemand`,
  `normalizeDemandFieldExclusion`, `markSub`, `fitsBudget` twice), and
  the primary path runs them again. `canStoreInitial` calls
  `aboveImage` each time its first clause fails.
- `FlowGroup.kindJoin` calls `minusNode` twice for each ordered pair of
  ANY trees that are not both `rw`, also when the trees have no common
  leaf. It is 13-15 of the 22-23 points of growth of `FlowGroup.addAll`
  in Stirling-PDF runs 8 and 10.

### 7.2 Engine areas per run (exclusive, % of analyzer samples)

| Project, run | wall s | Largest areas |
| --- | ---: | --- |
| Conductor r1 | 29.7 | form building 59.2 (61.5) |
| Conductor r2 | 43.8 | restricted initials 30.5 (29.9), call-site flow 19.1 (24.4) |
| Conductor r4 | 360.3 (89.2) | loop output restriction 57.4; one worker from 70 s to 360 s |
| Conductor r5 | 274.1 (8.6) | restriction 28.2, call summary application 21.6; `CallerMarkRelations.root` 5.5 (0.8) |
| Conductor r6 | > 269.9 (286.7) | restriction 72.2, `replaySaved` 69.7 inclusive (the parent run-8 profile) |
| OWASP r1 / r2 | 115.3 / 34.2 | the parent profile within 3.2 points |
| Stirling-PDF r6 | 446-465 (2.2-3.5) | call-site flow 79.5; `TaintGroup.addAll` 94 inclusive, `TrieOps.subtract` 90; one worker |
| Stirling-PDF r4, r8, r10 | 17-66 | call-site flow 75-91 (52-82); `FlowGroup.addAll` 56-58 in r8, r10 (33-36) |
| ThingsBoard r1 (OOM) | 286.2 | every area within 3.2 points of the parent |

Non-Java CPU (GC and VM) is 40-55% of the process CPU in Conductor runs
3-6.

### 7.3 The slow restricted runs

**Stirling-PDF bisect** (one launch per build, under the campaign load;
`bisect/`):

| Build | End | Slow run (engine s) | Engine s |
| --- | --- | --- | ---: |
| parent `a8ddb2222` (paired control) | run limit 11 | none; r6 2.9, r7 1.1 | 87.6 |
| `006a18bac` step 1 (3 launches) | timeout in run 9 (2), run limit 11 (1) | r7 206.7-227.9 (forward); r9 > 738.9 and > 757.6, or 1.8 | 307.6-1,055.1 |
| `5f52cb2c2` step 2 | run limit 11 | r7 423.6 (forward) | 526.3 |
| `59a14efab` step 3 | run limit 11 | r7 194.4 (forward) | 292.1 |
| `a9c64bf35` cleaner and cut fixes | run limit 11 | r6 460.6 (backward); r4 17.1 | 573.3 |
| `40f248924` (5 launches) | run limit 11 | r6 446-465 (backward); r4 16.5-17.9 | 643-662 |

- Step 1 has no kind field. Three step-1 launches: run 7 takes
  206.7-227.9 s in each, and 2 of 3 stop at the time limit in run 9
  (gate G-1, spec item G1). The fixes of `a9c64bf35` move the slow run
  from forward run 7 to backward run 6.

**Rule ablation (K2, 8 Dec).** Stirling-PDF, one launch per arm, under
the campaign load (data `k2abl/`, branches `proto/k2-<arm>-20261208`).
"Stopped" = the launch was stopped when a run ≥ 4 had run 120 s (the
longest such parent run is 7.4 s), so it gives no results. Results are
against the parent (34).

| Base | Arm: rules on | Slow run | Engine s | Results |
| --- | --- | --- | ---: | --- |
| step 1 `006a18bac` | all (gate G-1, 3 launches) | r7 206.7-227.9 | 307.6-1,055.1 | 36 / 33 / 33 |
| step 1 | **none** (all 8 in the parent form) | none: r6 3.8, r7 0.7 | 90.4 | **34, equal** |
| step 1 | NF1 only | none | 102.1 | 30: −4 (below) |
| step 1 | CP1 only / EE1 only / SC1 only / CL10 only | none | 87.0 / 121.7 / 114.0 / 122.4 | 34, equal |
| step 1 | NF1 + CP1 / NF1 + SC1 | none | 66.1 / 113.4 | 30: −4 / 34, equal |
| step 1 | **all but EA1, IA1, IA3** | none: r7 0.9 | 74.6 | **34, equal** |
| step 1 | **EA1, IA1, IA3 only** | **r7 (stopped)** | — | — |
| head `74d6b63a0` | all (5 launches) | r6 446-465 | 640-662 | 36 |
| head | all but SC1 / CP1 / EE1 / CL10 | r6 461.9 / 487.6 / 591.3 / 440.2 | 653.8 / time limit r10 / 795.6 / 631.4 | 31 / 33 / 36 / 36 |
| head | all but EA1, IA1, IA3 | r6 448.8 | 627.5 | 35: +`AdminLicenseController:337` |
| head | all but NF1 (the FLOW form back) | r6, time limit | — | 33 |
| head | none of step 1 (kinds on, ES1-ES3 kept) / NF1 only | r6 (stopped) / r6 (stopped) | — | — |
| head | `a9c64bf35` reverted: cleaner part / cut part / view part / all 3 | r6 7.8, **r7 (stopped)** / r6 (stopped) / r6 19.9, r7 (stopped) / r6 7.6, r7 (stopped) | — | — |
| head | **all but EA1, IA1, IA3, and the cleaner part reverted** | **none**: r6 2.8, r7 1.1 | **91.3** | **34, equal** |
| head | all but EA1, IA1, IA3, and `a9c64bf35` reverted | none | 94.4 | 34, equal |
| head | all; cleaner part reverted; **A1 (meet exit, `69ef2fd37`) on** | r7 67.5 | 190.4 | 36: +2 (both) |

- **Two sources, each enough for a slow run, both planned rules:**
  1. **EA1 with IA1 and IA3** (step 1, spec §4.4, §5.2): the forward
     run-7 slow run. On step 1, it alone gives the slow run, and each
     arm without it is fast. At the head it comes back when the second
     source is reverted. A1 (the meet exit of proposal A1) cuts this run
     to 67.5 s, not to the parent 1.1 s.
  2. **The cleaner kinds** (CL2: the kept tree keeps its kind; LF9: a
     selected-mark cleaner keeps its tail and kind; spec §3.3, the
     `Clean.kt` part of `a9c64bf35`, found by T-TRANSPORT): the backward
     run-6 slow run at the head, with or without the step-1 rules. The
     record-view role (the `Summary.kt` part, SAVED_OPPOSITE) is needed
     too: with only it reverted, run 6 takes 19.9 s. INFERENCE (the lane
     is not measured under the revert): before the fix the cleaners gave
     `rw`, so the kept `ro` facts merged into `rw` trees that cover more
     packets.
- **NF1, CP1, SC1, EE1 and CL10 do not make the slow run.** Spec item G1
  linked the storm to the FLOW form (NF1); the data puts it on EA1 + IA.
  NF1 without SC1 loses 4 parent results
  (`AuthController:135`, `InviteLinkController:391`,
  `UserController:753`, `:768`); with SC1 it loses none (the round-26
  reason for SC1).
- **Without both sources the head is at the parent:** 91.3 s against
  87.6 s, the 34 parent results exactly. So the rest of the landing (the
  kinds, the store law, the readers, NF1, CP1, SC1, EE1, CL10) costs
  about 4% on Stirling-PDF.
- Both rules are implemented as the spec gives them (T-TRANSPORT,
  T-ORACLE and T-COVER pass). A fix changes a rule or the cost of the
  lane, so it is a design item (proposal K6, K7, K1, A1), not a defect
  fix.
- An earlier "none of step 1" head arm (`8487b3585`) also dropped ES1-ES3
  by mistake; it is not used.
- Each slow run has the same frames: `TaintGroup.addAll` →
  `canonicalize` → `TrieOps.subtract`, top self frame
  `Intrinsics.areEqual` (47-49% at the head, 33% at step 2). Near the
  step-1 time limit, G1 concurrent marking is 30% of the samples (a
  full heap).

**Stirling-PDF run 6 at the head** (diagnostic branch
`proto/run6-diag-20261207`: counters around `TaintGroup.addAll` and
dumps of large trees; not in the main code):

- Run 6 makes 7.66 M `TaintGroup.addAll` calls, 433 s in total. **One
  method has 6.15 M calls and 410 s (95%):**
  `SettingsController#updateConnectionsSettings(Map)`. Next:
  `updateGeneralSettings(Map)` 0.30 M calls, 12.6 s;
  `updateSecuritySettings(Map)` 0.05 M calls, 1.2 s.
- 1.88 M of the 6.15 M calls change the lane; 4.27 M calls give no new
  part.
- The lane is the method entry, base `arg(0)`, DEMAND layer, tail
  `[any]`: an `ro` tree (1,143 nodes; 30 shared nodes) and an `rw` tree
  (19,048 nodes; 313 shared nodes), depth 5 (the field limit of run 6).
  Each packet is one path of 6 nodes.
- The paths are chains of container accessors: `Map#MapValue`,
  `Get#MapValue`, `Put#MapValue`, `Bindings#entries`,
  `HttpHeaders#headerValue(s)`, `LRUMap#entries`, `Iterable#Element`.
  The method reads nested maps (`settings.get("oauth2")`, then
  `oauth2.get("enabled")`). The tree holds the combinations of these
  accessors to depth 5.
- **Cost per call.** `TaintGroup.addAll` (`ap/Groups.kt`) merges the
  packet into the tree of its header. If that tree changes, it runs
  `canonicalize` on the whole lane: it compacts each `rw` tree with
  `subtract(tree, tree)`, and subtracts each tree from each other tree
  (`subtractSubsumed`), until no tree changes. Then `minusNode` gives
  the new part. So each call walks the whole lane (about 67 µs); the
  cost grows with the lane size times the number of packets.
- INFERENCE (not measured):
  1. Most of the 4.27 M calls without a new part are packets that the
     tree of the other kind covers: the merge changes the tree of the
     packet kind, and `canonicalize` removes the packet again (C1T: an
     `rw` tree covers other positions).
  2. The step-1 rules send many more different packets to this lane
     than the parent sends (the parent run 6 takes 2.9 s in total).
     Which rule does it is not known: it needs the diagnostic on the
     parent and an ablation per step-1 rule.

**Conductor runs 3-6** (`analysis/perf/hotspots.md` F6; no bisect per
step):

- The hand-offs at barriers 3-5 are 3-8 times larger (§5).
- Run 4: one worker from 70 s to 360 s, in the loop output restriction
  (70.8%) and block links (18.4%). Run 6: restriction 72.2%,
  `replaySaved` 69.7% inclusive, `PreparedOutputPrograms.intersect`
  13.5% (97.4% of it from the loop consumer observation). This is the
  profile of the parent run 8.
- Run 5: new deepest frame `CallerMarkRelations.root` 5.47% (0.80%),
  95.9% of it from `CallerInputValues.snapshot` ←
  `CalleeSubscriptions.candidates` ← `SubscriptionManager.onDelivery`.
- **Rule ablation on Conductor** (K2, 8 Dec; one full launch per arm,
  `k2abl/cond-*`):

  | Build | Runs 3 / 4 / 5 / 6 (s) | Rows b3 / b4 / b5 | Results |
  | --- | --- | --- | --- |
  | parent (paired control) | 11.7 / 136.9 / 12.7 / 426.4 (time limit in run 8) | 17,207 / 29,148 / 19,993 | 7 |
  | head (paired control) | 46.6 / 372.8 / 247.4 / > 286.0 | 63,905 / 94,644 / 172,268 | 7 |
  | head, EA1 + IA off | 10.9 / 163.2 / 18.2 / > 785.1 | 17,293 / 34,176 / 25,954 | 7, equal |
  | head, EA1 + IA off, cleaner part reverted | 11.2 / 164.4 / 25.2 / > 774.5 | 17,265 / 33,033 / 30,787 | 7, equal |

- **The larger Conductor hand-offs and the slow runs 3-5 come from EA1 +
  IA.** Without them, barriers 3-4 and runs 3-5 are near the parent. The
  cleaner kinds do not matter on Conductor.
- **Run 6 is still slower than the parent:** it stops at the time limit
  after 774-785 s, against 426.4 s in the parent, with a barrier 5 of
  26-31 K rows (20 K). Near the time limit, 68-70% of the samples are G1
  concurrent marking (heap after GC 7.3 GB of 8 GB), and the loop output
  restriction is 8-20%. This rest has no measured source (proposal K3).

## 8. ThingsBoard OOM: the source of memory consumption

Source: `analysis/heap/heap-thingsboard.md` (census of the guard
snapshot with the parent scripts and units; the hprof is deleted).

| Measure | New | Parent |
| --- | ---: | ---: |
| Events at the heap-dump GC | 4.363 M | 4.317 M |
| Live after that GC | 11,068 MiB | 11,061 MiB |
| Engine time to the snapshot | 246.0 s | 167.6 s |
| Reachable heap | 11.393 GB | 11.388 GB |
| Engine state | 6.278 GB | 6.295 GB |
| Growth from the first Full GC to the dump | 1,252 B/event | 1,271 B/event |

- **The same wall at the same event count.** The run is slower per event
  (303 against 213 µs CPU per event at 1-2 M events) because of the
  machine load: a launch of the no-kinds build `ba69bbb72` under load
  25-30 had the same rate (307 µs per event).
- **The kinds cost at most about 43 MB at the guard:** the `GroupKey`
  field (40 → 48 B, 34.1 MB), the kept diagonal marks (at most 7.1 MB),
  DV-K FLOW rows (1.0 MB), E0 splits (0.5 MB). Kind census: `FlowTree`
  RO 264,632, WO 7,862, RW 1,519,931; `TaintTree` WO 1,180, RW 1,526,351;
  only 7 positions hold two kinds.
- **Root cause: the parent cause holds.** Run 1 keeps the working state
  of every actor until the run-1 barrier, at a fixed cost per stored row.
  Complete actors hold only 0.75-0.79 GB of it; most bytes belong to open
  work (964 of 1,276 loop actors are active).
- Ranked candidates (bytes at this guard): one store set per loop method
  1.0-1.3 GB; release of complete subgoals 0.75-0.79 GB; each published
  summary stored once up to 0.33 GB; caller-family compaction about
  0.76 GB; small-key interning about 0.46 GB (`GroupKey` alone 0.20 GB;
  or pack the kind into a byte: 34 MB). Candidates 1 and 2 together move
  the wall by about 1.4-1.7 M events: not enough alone.

## 9. The EA1 demand cycle in recursive code

Source: `ea1-cycle/design.md` (prototype branches
`proto/ea1-{diag,meet,carrier,drop,noea1}-20261207`).

- **Mechanism.** In a backward run, the added fact `x.q.*` at a
  recursive call is above the callee entry `x.p.[any]`, so EA1 gives
  the start `x.q.*/∅`. IA4 hands off the pair of its D row with the exit
  `x.q.*/∅`: wider than the old entry. The next forward run cuts at
  `depth(q) + 1` (NZ5c budget) and gives the old entry again. The demand
  store repeats (period 4 or 6 runs at `40f248924`). This breaks
  "restriction = intersection" (F70: a premise must lie inside its
  entry; Lean `emitM_inside`, `restrictI_someM`). Spec item B29
  predicted the wide exit.
- **Second layer.** Without the cycle, the demand in these fixtures
  grows by one field per B/F pair of runs (`L = run − 1`), because the
  fixtures build values of unbounded depth. The parent ended them at
  run 5 only through the EAE1 recall gap: the callee fact got no start,
  and the true EAE1 pairs were lost (the control branch without EA1
  shows it).
- **Candidates.** A, "IA4-meet": the exit of an EA1 row becomes the
  meet `x.p.*` of the start and the entry. It removes the cycle, keeps
  EAE1-EAE3 and changes no emission test; the four tests still do not
  end naturally (the second layer). C, "carrier", gives the same results
  with one more start. D, "drop", loses EAE1 (negative control).
- **Project effect:** OWASP, Conductor and ThingsBoard have no such
  recursion in the hand-off (§5); INFERENCE, not measured per rule.

Decisions for the user:

1. The two mutual-recursion tests and the writer test pinned a natural
   run-5 end that rested on the EAE1 gap. They are now pinned to the
   EA1 behaviour (`426d75ce7`, §1.3; G-1 permits a change traced to
   EA1): accept these pins, or another rule?
2. Under A, C and D the two "long shared-word" tests find the true route
   of their fixture (`expected = true`) at run 15; the tests pin 0.
   Accept the recall gain, or review it first ("no unverified precision
   gains")?
3. Land A (IA4-meet) in the next iteration? It needs spec rows (IA4,
   DV-A, B29), a Lean model of the meet exit and a project gate.
4. The growth in recursive code (the second layer) has no rule that ends
   it under the current constraints (no stop on a repeated store or on
   reports, no scope switch).

## 10. Answers per project

### OWASP

- **False negatives:** none (2,633 of 2,633).
- **Performance: better end, the same time.** For the first time the
  analysis ends by empty demand (run 7). Paired: 168-181 s against
  177-185 s. The hand-off shrinks to 0 rows at barrier 7; the parent
  cycle of 5 servlets (63/90 rows) is gone.
- **Run 1:** 112-118 s paired, about 65% of the analysis; 64% more
  demand edges than the parent (§6); form building 47%.
- **Transition:** barrier 1 is 4.1 s in the campaign (the roots-list
  scan is half of it); run 2 is 30-36 s, 79% form building in its first
  10 s.
- **Hot spots:** form building in runs 1-3; the kind code 0.08%.
- **Memory:** no OOM; peak heap after GC 6.9 GB of 8 GB.

### Conductor

- **False negatives:** none (7 of 7).
- **Performance: worse.** Paired: runs 3, 4, 5 take 46.6, 372.8,
  247.4 s (11.7, 136.9, 12.7 s); the timeout comes in run 6 (parent
  run 8). The hand-offs at barriers 3-5 are 3-8 times larger (§5).
- **Cause** (rule ablation, §7.3): EA1 + IA give the larger hand-offs
  and the slow runs 3-5. Without them, run 6 still takes more than 774 s
  (parent 426 s), with G1 marking near a full heap; its source is not
  measured.
- **Run 1:** 26-28 s, form building 59%.
- **Transition:** barrier 2 hands off 84% fewer rows, and the memory
  guard no longer fires in run 2 or barrier 2.
- **Hot spots:** the loop output restriction (57-72% of runs 4 and 6);
  `fitsBudget` is the top deepest frame of runs 2-6 (5.8-11.0%), and the
  EA1 guards add to it; GC is 40-55% of the process CPU in runs 3-6.
- **Memory:** no OOM (heap after GC 7.4 GB of 8 GB).

### ThingsBoard

- **False negatives:** 15 of 15. Cause: run 1 stops at the memory guard
  at 4.36 M events, so no report is written (pre-existing; the same wall
  as the parent).
- **Performance:** no change of the code path; the slower rate is load
  (§8).
- **OOM source:** the run-1 working state of every actor until the
  run-1 barrier; the kinds add at most about 43 MB (§8).

### Stirling-PDF

- **False negatives:** none (the 8 location twins are pre-existing).
  2 extra results (§3.3).
- **Performance: 7.4 times slower.** Paired 644-653 s against 88 s; the
  backward run 6 takes 449-465 s (3 s), runs 4, 8 and 10 take 3-10 times
  the parent time. The end does not change (run limit 11).
- **Run 1:** 25-26 s, form building 76-79% (the parent).
- **Transition:** barrier 2 hands off 86% fewer rows; run 2 17-18 s.
- **Cause of the slow runs** (rule ablation, §7.3): two planned rules,
  each enough for a slow run: EA1 with IA1 and IA3 (forward run 7; step
  1) and the cleaner kinds CL2/LF9 with the record-view role (backward
  run 6; `a9c64bf35`). Without both, 91.3 s and the parent results
  exactly. The same two rules give the 2 extra results. 95% of
  run 6 is one DEMAND lane of
  `SettingsController#updateConnectionsSettings(Map)`: 6.15 M packets,
  each followed by a canonicalization of the whole lane (§7.3).
- **Hot spots:** trie subtraction in `TaintGroup.addAll` (run 6);
  `FlowGroup.kindJoin` 13-15% of runs 8 and 10 (§7).

## 11. Blind spots

- The paired control has 2 + 2 launches for OWASP and Stirling-PDF and
  1 + 1 for Conductor; the time gains and losses above are much larger
  than the spread of the pairs, except the OWASP total (−3 to −9%).
- The cause of the 64% more OWASP run-1 demand edges is INFERENCE (E0,
  DV-K); no per-rule count was made (no counters in main code).
- The four recursive termination tests are re-pinned to the EA1
  behaviour; the user can still choose A1 or another rule (§9).
- The gates per step have one launch per step and project (Stirling-PDF
  step 1: three), under load. The `addAll` diagnostic ran only at the
  head, so the parent lane of `updateConnectionsSettings` is not known.
- The rule ablation (§7.3) has one launch per arm. A fast arm can miss
  a storm that comes in some launches only (spec G1 had 3 of 13 on the
  4 Dec proto); a slow arm is decisive. The ablation arms are proto
  changes without their own test runs.
- `IA2` and `IA4` are CURRENT code and are not ablated apart from EA1;
  EA1 without IA1 stores no row (spec EAD4), so the arms take EA1, IA1
  and IA3 as one group.
- T-RW: the run-1 event difference (≤ 0.02%) has no found cause (§1.4).
  The G-2 delivery difference is closed leaf by leaf (§1.5).
