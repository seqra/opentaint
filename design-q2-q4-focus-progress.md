# Design progress: Q2 and Q4, focused canonicalization (design round)

Session start: 18 December 2026. Base: `saloed/bidirectional` at `662942df0` (engine = `e0d20fe02`).
User request (18 Dec): "Ok, let's design Q2 and Q4. Follow the spec/design-guide.md".
Spec round (proofs, semantic scope): [spec/next-iteration-q1-q2-q4.md](spec/next-iteration-q1-q2-q4.md) §3, §4
(rev 2; progress of that round: [design-next-iteration-q1-q2-q4-progress.md](design-next-iteration-q1-q2-q4-progress.md)).

Working defaults for the open spec decisions (the recommended options; each one can change):
D-Q2a = (a) N5 (FULL focus on a lane that `restoreCurrent` wrote); D-Q24 = (a) one generic `subtractFocused`;
D-Q4b = census before the build decision; D-Q4a (NP, I1) = measured as separate switches, decided by the data.

## Places

| What | Where |
| --- | --- |
| Data dir `Q` | `/drive-testcomp/opentaint-go-rules/q2q4-focus-20261218` |
| Proto branch (measurement tree `Q/wt`) | `proto/q2q4-focus-20261218` |
| Proto branch (Q4 development, `Q/wt-dev`) | `proto/q2q4-focus-dev-20261218` |
| Scripts | `Q/scripts/bench.sh` (one launch, `FOCUS_JVM_ARGS`), `queueA.sh`, `suite-shadow.sh` |
| Switches (proto only) | `-Dorg.opentaint.bidi.q2Focus`, `q4Focus` = `off`/`on`/`shadow`; `q4Np`, `q4I1`, `focusCensus` = `true`; env `Q2_FOCUS`, `Q4_FOCUS`, `Q4_NP`, `Q4_I1`, `FOCUS_CENSUS`, `FOCUS_OUT` |
| Per-run line | `FOCUS run=N q2Mode=… q4Mode=… q2={…} q4={…}` after `BIDI_RUN_END` |

## Checklist (design-guide)

| Item | Q2 | Q4 |
| --- | --- | --- |
| Failure class and real trace | Stirling B6 lane `SettingsController#updateConnectionsSettings(Map)`: 6.13 M calls, lanes to 25,210 nodes, 5.9 packet nodes per call (`C/ki1/README.md` §4) | Stirling B10 `FlowGroup.addAll` 62.6 % (worker `LicenseKeyChecker#resyncLicense()`), B8 56.3 % (`C/analysis/perf/hotspots.md`) |
| Ablation on the real case | s-on vs s-shadow (old prototype): B6 lane 521.4 → 50.3 s | pending (census + on arm) |
| Native prototype | c40359a12 (port of d8b5a48d4 + N5 + full-list shadow) | in progress (wt-dev) |
| Shadow exactness | suites: running; Stirling: queue A | pending |
| Cost volume per site | from the FOCUS lines | census |
| Paired launches | queue A: Stirling, Conductor, OWASP off/q2 | queue B |
| Trivial alternative, reviewer attack | pending | pending |
| WI | pending | pending |

## Log

- 18 Dec: branch `proto/q2q4-focus-20261218` from 662942df0; commit c40359a12 = Q2 prototype (generic
  `TrieOps.subtractFocused` with a focus object and `focusChild`; `TaintGroup.canonicalize(list, focus)`; N2
  widening; N5 per lane; shadow compares whole lists by `TaintTree.equals` and order, plus the form without N5
  (`g1Checks`/`g1Diffs`); `FOCUS_JVM_ARGS` launcher hook). Compiles.
- 18 Dec: Q2 shadow suites started (dataflow + jvm, `Q2_FOCUS=shadow`). Queue A started (Stirling q2-shadow,
  Stirling/Conductor/OWASP off and q2). Q4 prototype delegated (dev worktree).

- 18 Dec: Q2 shadow, dataflow suite (c40359a12): 3,005 tests, 0 failures (137 skipped = Part V disabled);
  `q2={calls=1170113 checks=1170113 diffs=0 widened=2391 restoredFull=9539 g1Checks=9539 g1Diffs=0}`.
  The N5 path runs 9,539 times in the suite; G1 never shows (the form without N5 also equals FULL there).
- 18 Dec: Q4 prototype 8cd134662 (dev agent; report `Q/q4-proto-report.md`): focus by the `insert` return value
  (checked: exactly the positions the list got, under the final header); `groupKey` = header, so NP is built;
  FULL `compactFocused` = `compactPacket` (code argument checked). Tests: 258 targeted tests pass in OFF, ON (+NP,
  I1), SHADOW; `checks=293722 diffs=0`; proto test E1-E6 + E5b + 2,000 random seeds: 8/8 in every mode. Risk: on
  the small suite lists (1.4 rows, 1.9 nodes per call) the focused canonicalize is slower (518 vs 386 ms).
- 18 Dec: `wt` fast-forwarded to 8cd134662 after the Stirling q2-shadow launch started (that launch is c40359a12;
  every later launch is 8cd134662, so the off / q2 / q2q4 arms share one build). Queue B queued after queue A:
  shadow suites of both rules (+NP, I1, census), Stirling q4-shadow + census, Stirling q2q4 and q2q4+NP+I1,
  Conductor and OWASP q2q4, the rule suite with both rules on.

- 18 Dec: Q2 shadow, jvm suite: 460 tests, 0 failures; 31 checks, 0 diffs.
- 18 Dec: Stirling q2-shadow launch (c40359a12; stored lanes = CURRENT, so it behaves as the base): F7 TIMEOUT
  (KI1 stall, as in 5 of 6 base launches), engine B6 642.8 s (both forms). Q2 checks runs 1-7: 4,851,862 checks,
  0 diffs (whole-list `TaintTree.equals`); N5 path 11,013 calls, `g1Diffs` 0; widened 1,255 calls.

- 18 Dec: Stirling off-1 vs q2-1 (8cd134662, `Q/scripts/focus_table.py`): both F7 TIMEOUT (KI1), SARIF 33 = 33.
  B4 19.3 → 8.3 s; B6 513.7 → 88.6 s (lane 443.6 → 34.0 s for 2.76 M storing calls). F7 (stall) lane 173.7 s for
  1.69 M calls → 24.1 s for 5.91 M calls: Q2 makes the stall steps cheaper (3.5x more lane calls in the same time)
  but does not end it, as the spec round expected. Q4 needs B8/B10, which only a launch without the F7 stall
  reaches: the shadow census gives CURRENT and focused times on the same calls, so one completing launch is enough
  for the gain estimate.

- 18 Dec: queue A done. SARIF of every arm = the final bundle (OWASP 2,633; Conductor 7; Stirling 33 when F7
  stalls, as off-1). OWASP off/q2: end NO_DEMAND_EDGE run 7, 208 → 187 s (B4 8.3 → 1.8 s; F1 132.3 → 120.4 s is
  load: its lane time is 4.3 vs 4.2 s). Conductor off/q2: both B6 TIMEOUT; run-1 control 28.2 vs 35.7 s (q2 ran
  under about 27 % more load), so the wall times are not comparable; lane time is small in Conductor (B4 17.9 s of
  285.5 s) and per lane call it is lower with q2 (B4 4.35 → 3.77 µs, B6 5.0 → 4.0 µs). The proposal's "Conductor B4
  −10 %" is not supported: the lane is about 6 % of B4.

- 18 Dec: shadow suites of both rules (8cd134662, Q2 shadow + Q4 shadow + NP + I1 + census): dataflow 3,013
  tests, jvm 460, 0 failures. Q2 1,142,532 checks, 0 diffs. Q4 8,317,587 checks, 0 diffs; canonicalize time
  CURRENT 68.3 s vs focused 21.6 s over the suites (the dev agent's 258-test subset was the other way round:
  tiny lists).
- 18 Dec: Stirling q4-shadow + census (q2 on): no F7 stall; RUN_LIMIT run 11, SARIF 36 = final. Q4 checks runs
  1-11: 21.8 M, 0 diffs. Census per run (CURRENT vs focused canonicalize, same calls): B8 10.5 → 4.2 s, B10 19.9 →
  8.0 s. B10: 2.97 M calls past P3 + 6.09 M P3 early returns; 1.86 rows per call; 700 row nodes vs 7.1 fresh
  nodes per call; `kindJoin` steps 1,174 (rare); insert 8.1 s (+ 7.2 s in the early returns), newPart 8.2 s.
  INFERENCE: Q4 core saves about 12 s of B10 and 6 s of B8 (B10 about 93 → 81 s), not 40-60 s; NP acts on the
  8.2 s of newPart; I1 acts on the 15.3 s of insert, also in the P3 early returns.
- 18 Dec: Stirling q2q4-1: F7 stall (TIMEOUT), no B8/B10; machine load reached 53 at its end (other users).
  Queue C queued: Stirling q2 / q2q4 / q2q4+NP+I1 interleaved ×2 more, then off-2.

- 18 Dec 15:40-16:40: another job of this account (riscv-exp: genmc, clang, xsql) raised the load to 100-136 on
  20 cores. stirling-q2q4all-1 (F1 72.2 s control vs 25 s) reached F11 but HARD_TIMEOUT in the SARIF step;
  conductor-q2q4-1 (F1 101.7 s) HARD_TIMEOUT in B4; owasp-q2q4-1 ran under the same load. All three are invalid for
  time; owasp-q2q4-1 is kept only for its SARIF. `bench.sh` now waits (up to 8 h) for load < 16. Queue D queued
  after C: conductor-off-2, conductor-q2q4-2, owasp-q2q4-2.
- 18 Dec: reviewer attack (design-guide rule 10) on the prototype code started (own worktree, no launches).

- 18 Dec: queue B done. Rule suite (bidi, Q2 + Q4 on, prepared dir of the final bundle): exit 0,
  `test-result.json` identical to the final bundle. owasp-q2q4-1 (load 110+): NO_DEMAND_EDGE run 7, SARIF 2,633 =
  final (results and flows). Queue C waits for the load (still about 112 at 17:15).

- 18 Dec: reviewer attack done (`job tmp/q2q4-proto-attack.md`): no BREAKS EXACTNESS. Randomized SHADOW test
  over 1.29 M `addAll` calls (kindJoin, MUST merges, promotions, T2 changes, protected splits, re-offered rows):
  0 diffs. Without N5, 2,376 of 19,502 restored-lane calls differ: G1 is real, N5 closes it. RISK: exactness
  rests on F by convention (land N5 as an explicit path + the test-only assertion); the focus restates the cover
  rules (derive both from one predicate). COST: frames for off-focus children; FULL regions with a new memo; Q4
  `mergeMustOverlap` and `promotion` stay full and untimed; Q2 widens below any marks of STAR/RO/WO packets (not
  needed); census node counts are path counts (`TrieNode.size`). Trivial alternatives: a better memo hash ~0;
  per-tree dirtiness for `TaintGroup` small (the receiving tree is the big one); claim (a) alone ~0 (1.86 rows per
  call); only I1 and NP pay without the node focus.
- 18 Dec: v2 = e2ee4047b (dev, then `wt` fast-forwarded before queue C started): `subtractFocused` gives no frame
  and no memo entry to a child off the focus; FULL regions stay in the loop and share its memo; census times the
  MUST merge and the promotion; `Q2Q4AttackTest` (env `Q2Q4_ATTACK=true`) on the branch. v2 attack run: Q2 527,684
  calls 0 diffs (without N5 2,376 / 19,502 differ), Q4 511,373 checks 0 diffs (NP + I1 on). Proto tests OFF/ON
  pass. Not taken into v2 (each changes the focus definition or CURRENT too; listed for the design doc): Q2
  widening only for RW `[any]`/`[any-taint]` packets; ending the loop after the rule check; a focused MUST merge;
  a promotion pre-check. Queue C now builds v2; queue E (after D) = v2 shadow suites + Stirling q4-shadow v2.

- 18 Dec 21:10: user: "Run experiments under the load". `bench.sh` no longer waits for a quiet machine (it logs
  the load); `FOCUS_OUTER_TIMEOUT=2400` raises only the hard kill (da86337ad), so the SARIF step is not cut under
  load; the analysis timeout stays 1080 s (OWASP 1000 s). The waiting stirling-q2-2 was cancelled and queued again;
  queue C started at 21:35 with stirling-q2q4-2 (load 98). Under load the run-1 engine time is the control; arms
  are compared only to launches with a similar control.
- 18 Dec 21:55: v2 shadow suites (e2ee4047b, run early at load 100+, no lock; `suites/q2q4-shadow-v2-early`):
  Q2 663,878 checks 0 diffs; Q4 3,941,905 checks 0 diffs (NP + I1 on); jvm 460/460; dataflow 3,018 tests, 2
  failures = `PjRecursionFieldEnumerationTest` R1 deep route / no route, wall TIMEOUT at 30 s (earlier shadow
  suites: 3.4-8.6 s). Rerun of the class alone (cleanTest, load 13-16): off 5.9/7.7-7.9 s, on 5.0-5.3/6.5-7.0 s,
  shadow 5.9-6.3/9.2-9.7 s, all pass. The failures were load, not v2. (Gradle caches the test task across
  env-only changes: use cleanTest.) The load fell to about 15 at 21:50. Queue E replaced by E2 (only Stirling
  census v2 with NP + I1 on in the focused form, to compare `insertNs`/`newPartNs` with the v1 census).
- 18 Dec 22:30: stirling-q2q4-2 (v2 da86337ad, F1 31.1 s, start load 98 falling to 12) and stirling-q2-2 (v2, F1
  25.3 s, load 12): both F7 COMPLETE after 500.6 / 544.8 s (a partial stall: 2.96 M / 3.54 M lane calls), B8 96.0 /
  110.6 s, F9 TIMEOUT. SARIF written (outer kill 2400 s; q2q4-2 wall 1,923 s). Per call (FOCUS lines, same arms
  differ only in Q4): B8 `FlowGroup` canonicalize OFF 15.6 s / 4.07 M calls (3.8 µs) vs ON 5.9 s / 3.99 M calls
  (1.5 µs). v2 vs v1, Q2 lane time in B6 (2.76 M calls in both): 34.0 s (q2-1, v1) → 14.8 s (q2-2, v2); B6
  engine 88.6 → 62.9 s. B8/B10 walls are not comparable across launches: the F7 history sets the B8 volume (census
  launch: F7 6.8 s, B8 1.58 M calls; these: B8 about 4 M calls). Compare per call.
- 19 Dec 00:40: queues C and D done (load 10-13; F1 25.0-25.4 s except q2q4-2 31.1 s).
  - Stirling: q2-3, q2q4-3 full F7 stall (926 s); q2q4all-2/-3 partial (F7 474/476 s, B8 88.4/85.0 s, F9
    TIMEOUT); off-2 COMPLETE RUN_LIMIT 711.0 s (B6 469.3, B8 44.3, B10 89.7; B10 canonicalize 22.1 s / 3.32 M =
    6.7 µs). v2 B6 engine 62.3-64.8 s in 5 launches (81.9 s under load). B8 per M `FlowGroup` calls: q2 27.2 s,
    q2q4 24.1 s, q2q4all 22.7 / 21.0 s. SARIF: every complete launch = final (36, flows equal), every stalled or
    partial launch = off-1 (33, flows equal).
  - KI1 frequency (not a claim): Q2-on launches F7 complete 1/9 (q4shadow), partial 4/9, full stall 4/9; off 1/2
    complete; final bundle 5/6 stall. Partial = Q2 makes stall steps cheaper, so F7 sometimes ends in time
    (q2-2: 3.54 M lane calls in 545 s vs off-1 1.69 M in 462 s until the timeout).
  - Conductor off-2 / q2q4-2: B4 255.5 / 254.7 s, B5 52.8 / 65.4 s, B6 TIMEOUT both; per call Q2 lane B6 4.7 →
    3.3 µs (35.4 s / 7.49 M vs 23.3 s / 7.13 M), Q4 B4 8.9 → 6.2 s, B6 9.4 → 5.3 s. No visible run change. SARIF 7
    = final (q2q4-2 byte-identical).
  - OWASP q2q4-2 176.2 s (F1 116.4). CORRECTION: the lane is about 4.2 s of run 1 and 0.1-0.4 s of B4 in every
    arm; the final bundle has B4 1.9 s; off-1's B4 8.3 s was an outlier. OWASP: no measurable Q2/Q4 effect; the
    208/187/176 s totals are run-1 variation (F1 132/120/116 s). SARIF 2,633 = final in all arms.
- 19 Dec 00:45: stirling-q4shadow-v2 (v2, Q2 on, Q4 shadow, NP + I1 on, census; F1 25.9 s): COMPLETE RUN_LIMIT
  run 11, engine 375.7 s, SARIF byte-identical to final; Q4 24,110,703 checks 0 diffs. Census v2 vs v1 (per call):
  `canonicalize` B10 CURRENT 6.0 → focused 1.9 µs (v1 6.7 → 2.7), B8 6.3 → 2.0 µs; NP `newPart` B10 2.78 → 1.86 µs,
  B8 2.36 → 1.75 µs; I1 `insert` per `addAll` call (past P3 + early) B10 1.69 → 1.66 µs (past P3 2.74 → 3.22,
  early 1.18 → 0.90): no gain; MUST merge 0.07 s + promotion 0.10 s of B10 (R5 not needed).
- Memory (gc_per_run, Young/Full): Stirling runs 6-11 2.75-3.20 GB in every arm; runs 1-2 3.3-6.0 GB in every arm
  incl. off. Not worse.
- WI: Q2 yes, Q4 core yes, NP yes (small, D-1), I1 no. Design doc rewritten with all data (`docs/design/
  bidirectional-q2-q4-focus-design-20261218.md`); spec §0/§4.8 got MEASURED notes. Conductor F5 outlier of
  q2q4-2 (65.4 s vs 51.0-56.2 s, unexplained by the counters) → conductor-q2q4-3 (v2) launched (rule 6: number
  not representative).
- 19 Dec 01:05-02:10: Conductor F5 check.
  - conductor-q2q4-3 (v2): F5 62.9 s again (B4 252.1); conductor-q2v2-1 (Q2 only): F5 53.7, B4 242.2;
    conductor-q4v2-1 (Q4 only): F5 48.0, B4 248.9. Earlier no-rule launches: 50.7-56.2 s (6). All SARIF 7 = final.
  - F5 event counts equal (24,859 vs 24,663); the slow part is the tail (2-6 in flight).
  - JFR (`continuous.jfr`, ExecutionSample in the F5 window; scripts in job tmp/jfr): growth outside the rule code,
    in `LoopConsumerObservation.observe` → `LoopObservedRecord.forEachReversedAt` (saved opposite-direction record
    replay): 150 / 179 samples in the two Q2 + Q4 launches vs 21-37 in off-2, Q2 only, Q4 only. FlowGroup
    compaction equal (356 → 379), TaintGroup lower. INFERENCE: an order effect of B4's saved records (identity-hash
    / allocation order differs with the build state). D-5 in the design doc.
  - Q4 per call by run (FOCUS lines): Q4 is slower where CURRENT is cheap (runs 1-3 both projects, Conductor F5:
    +0.1-0.9 µs per call) and faster where CURRENT is expensive (B4/B6/B8/B10). Net Conductor about −5 s, Stirling
    about −22 s per launch. Landing item L-1 (small-call path), D-6.
- Design doc complete (no PENDING). Decisions D-1..D-6 for the user.

## Implementation proposal (19 Dec)

- User (19 Dec): "Write an implementation proposal for Q2 and Q4. Don't include NP / Follow
  spec/impl-proposal-guide.md".
- JFR of Conductor runs 1-3 (job tmp/jfr): the Q4 cheap-call cost is the focused compaction (compact 14 → 54
  samples, compactFocused 50; mapChildren 21 → 49); subtractSubsumed equal (53 / 53). So L-1 = `compactOn`
  (compactPacket on the visible leaf positions) + a focus key without cursor objects, not a size threshold (D-6).
- Lean `spec/lean/ApSpec/FocusImpl.lean` (IP1 compactGuard_eq / belowOk_eq; IP2 subOn_full / subOn_eq /
  sub_keep / subOn_eq_of_noLoss; IP3 compactOn_eq / compactOn_full; IP4 runN5_eq / e4_flag_eq): lake build 232
  jobs, audit 54,045 declarations, 0 failures.
- Proposal `spec/focused-canonicalization-implementation.md` rev 0: commit 1 Q2 (subtractOn + TaintGroup N1-N5,
  N5 as an Int bit mask in restoreCurrent), commit 2 Q4 (Focus parameter, compactOn, kindJoin on fresh,
  intersectFlowOn, coversBelow D-3). Gate G1-G8 (G5 shadow on a proto branch, G7 L-1 per call, G8 Conductor F5).
- Independent review against the code (19 Dec): no exactness defect, no compile defect; 2 gaps, 9 nits. Rev 1:
  G-1 (T4 asserted "past P3 with no NEW position", impossible under F: insert returns null only after T2
  removals of rows that S already covered) fixed; G-2 (link vis_sound → compactOn_eq) PROVED in FocusImpl
  (`dom_eq_coveredIn`, `compactOn_eq_of_dom`). Lean: 232 jobs, audit 54,052 declarations, 0 failures.

## Decisions

- 18 Dec (user): run the remaining experiments under the machine load.
- 19 Dec (user): D-1 = (b), NP is not included.
- 19 Dec (user): the implementation proposal is a proposal for a possible next iteration. It is submitted for
  approval; no implementation is planned before approval. Proposal rev 2 says "proposed" for each change, step and
  check.
- 19 Dec (user): D-2 and D-3 as recommended (Q2 then Q4 as two commits; one predicate coversBelow); D-4 (a)
  (N5 at the writer, CURRENT copies T1-T4 in the test sources, gate G5; no check in main); D-5 (a) (order
  effect, checked in G8); D-6 (a) (compactOn + OnKey walk; G7). Proposal rev 3 pins them and removes the
  declined options (D-4 (b) example, the size threshold, the section of excluded parts). No decision is open.
