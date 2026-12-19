# Design: focused canonicalization of TAINT lanes (Q2) and FLOW lists (Q4)

Status: DESIGN ROUND, 18-19 December 2026, branch `saloed/bidirectional`. No engine code on this branch is
changed. Method: [spec/design-guide.md](../../spec/design-guide.md). Proofs and semantic scope:
[spec/next-iteration-q1-q2-q4.md](../../spec/next-iteration-q1-q2-q4.md) §3 (Q2), §4 (Q4). Progress record:
[design-q2-q4-focus-progress.md](../../design-q2-q4-focus-progress.md).

| Item | Value |
| --- | --- |
| Base | `662942df0` (engine `e0d20fe02`, the final commit of the summary application landing) |
| Prototype | `proto/q2q4-focus-20261218`: c40359a12 (Q2), 8cd134662 (Q4 = v1), e2ee4047b (v2), da86337ad (harness) |
| Switches (proto only) | `-Dorg.opentaint.bidi.q2Focus`, `q4Focus` = `off` / `on` / `shadow`; `q4Np`, `q4I1`, `focusCensus` = `true` |
| Data `Q` | `/drive-testcomp/opentaint-go-rules/q2q4-focus-20261218` (`launches/`, `suites/`, `rule-suite/`, `scripts/`) |
| Data `C` | `/drive-testcomp/opentaint-go-rules/sapp-landing-20261217` (the landing and final bundles) |

## 0. Summary

| Rule | What it does | Exact? | Measured effect | Verdict |
| --- | --- | --- | --- | --- |
| Q2 | `TaintGroup.addAll`: the compaction and the subsumption visit only the packet paths (FULL below a packet atom with an any mark, FULL after a rule step, FULL on a lane that `restoreCurrent` wrote = N5) | yes: 0 differences in 8.4 M shadow checks (suites, Stirling, randomized) + the reviewer's 1.29 M randomized calls; Lean `run_eq` | Stirling B6 469-514 s → 62-65 s (lane 406-444 s → 15-17 s, v2); complete Stirling launch with Q2: engine 711-714 s → 372-376 s (Q4 in shadow); Conductor lane −30 % per call, no visible run change; OWASP no effect | **WI** |
| Q4 | `FlowGroup.addAll`: the pass and `kindJoin` visit only the new positions of the call (`fresh`), FULL below a new leaf of a widening row (`wide`) | yes: 0 differences in 58.7 M shadow checks (suites, Stirling, randomized) + the reviewer's calls; Lean `runFoc_eq` | same calls (census v2): `canonicalize` B8 12.1 → 3.8 s, B10 20.5 → 6.4 s; ON vs OFF launches: B8 3.8 → 1.3-1.6 µs per call; Conductor Q4 time B4 8.9 → 5.7-6.2 s, B6 5.9 → 3.0-3.2 µs per call. Cost: +0.1-0.9 µs per call where CURRENT is cheap (runs 1-3, Conductor F5); net Stirling about −22 s, Conductor about −5 s per launch (§4.6) | **WI**, with a small-call path to build (L-1) |
| NP | Q4 part: the new parts read only `fresh` | yes (shadow, randomized); Lean `deltaFoc_eq` | `newPart` per call B10 2.78 → 1.86 µs, B8 2.36 → 1.75 µs; about 4 s per complete Stirling launch | **WI**, small (D-1) |
| I1 | Q4 part: T1 of `insert` removes the row's own positions before the cover scan | yes (shadow, randomized); Lean `insertFirst_eq` | B10 `insert` per `addAll` call 1.69 → 1.66 µs (calls past P3 slower 2.74 → 3.22 µs, P3 early returns faster 1.18 → 0.90 µs) | **not WI** (no gain) |

Neither rule ends KI1 (the Stirling F7 stall). Q2 makes each stall step cheaper, so some stalls now end inside the
time limit (§4.3); the stall stays order-dependent. Every launch has results equal to its reference: complete
launches = the final bundle, stalled launches = the stalled off launch.

Corrections to the proposal (`bidirectional-next-iteration-sapp-20261218.md`, table rows Q2 and Q4): "Conductor B4
−10 %" is not supported (B4 255.5 → 254.7 s; the lane is a few percent of B4); "B10 about 40-60 s" is not reached
(B10 89.7 s off, about 17 s saved by Q4 + NP; spec §4 bound "at least about 63 s" holds). "Stirling-PDF B6 about 7
times faster" holds (7-8 times with the v2 walk).

## 1. Failure class and real trace (rule 1)

| Rule | Project, run, owner | Count | Source |
| --- | --- | --- | --- |
| Q2 | Stirling-PDF B6, lane of `SettingsController#updateConnectionsSettings(Map)` | 2.76 M lane-changing `TaintGroup.addAll` calls in B6 (6.13 M in all); lanes up to 25,210 paths; 5.9 packet paths per call; lane time 443.6 s of B6 513.7 s (off-1), 406.1 s of 469.3 s (off-2) | `C/ki1/README.md` §4; `Q/launches/stirling-off-{1,2}` |
| Q4 | Stirling-PDF B8 and B10, worker `LicenseKeyChecker#resyncLicense()` | final launch: B8 47.7 s, B10 92.2 s (parent 34.1 / 64.9 s); `FlowGroup.addAll` 56.3 % / 60.6-62.6 % of the samples; off-2 B10: 3.32 M calls past the P3 early return, `canonicalize` 22.1 s (6.7 µs per call); 1.86 rows and 700 row paths per call; 7.1 new positions per call | `C/analysis/perf/hotspots.md` §A4; `Q/launches/stirling-off-2`; census `Q/launches/stirling-q4shadow` |

## 2. The rules as built

Q2 and Q4 are the rules of the spec (§3.2 N1-N5, §4.4 F1-F5). One generic helper (D-Q24 = one walk):
`TrieOps.subtractFocused(n, s, above, focus, focusChild, …)`. `focus` = `FocusFull` (plain `subtract`), null (the
node unchanged) or a caller object; `focusChild` gives the focus of a child. Q2 passes the packet trie and widens
below a node whose leaf has an any mark. Q4 passes `FocusCursor(fresh, wide)` and widens strictly below a `wide`
leaf.

| Item | As built | Spec |
| --- | --- | --- |
| Q2 focus | the packet root before the merge; FULL after a rule step for the rest of the call | N1, N2 |
| N5 | a per-lane flag set by `restoreCurrent`, cleared after the next storing call, which runs FULL | N5 (D-Q2a (a)) |
| Q4 focus | every non-null `insert` return value of the call (from `addAll`, `mergeMustOverlap`, the `kindJoin` caller, `promotion`): `fresh ∪= d`, `wide ∪= d` for a widening header | F1, claim (c) |
| Q4 `kindJoin` | skips a pair of two row objects of S (`before`); the common leaves by one walk of `fresh`, `a`, `b` | F3, claims (a), (b) |
| Q4 compaction | `subtractFocused(row, row, NONE, cursor, …, at = NONE, below = id, admits = E)` | F2 |
| NP, I1 | separate switches | F5 (D-Q4a) |
| v2 (e2ee4047b) | a child off the focus gets no frame and no memo entry; FULL regions stay in the loop and share its memo; a null top focus returns the node | cost only (reviewer R4, §6) |

Facts checked in the code (dev agent and reviewer): the `insert` return value is exactly the positions that the
list got, under the final header (`Groups.kt` T1 :30-36, T2 :52-69); `groupKey` (`Conclusions.kt:99`) is the header
that NEW uses, so NP is exact; a FULL `compactFocused` equals `compactPacket` (an `[any]` FLOW row has E = Empty,
`Conclusions.kt:41`; `[any-taint]` reads E only at the first step below a covering leaf, `Groups.kt:205`,
`TrieOps.kt:450-463`).

## 3. Ablation and shadow exactness (rules 3, 4)

Ablation: the `on` arm removes the suspected cause (whole-lane and whole-row walks) and keeps everything else. The
`shadow` arm runs both forms on each call, stores the CURRENT result and compares (Q2: the whole lane list by
`TaintTree.equals` and order; Q4: the rows and the new parts by value and order).

| Check | Q2 checks / diffs | Q4 checks / diffs | Notes |
| --- | --- | --- | --- |
| dataflow + jvm suites, c40359a12 | 1,170,144 / 0 | — | 3,005 + 460 tests pass; N5 path 9,539 calls, `g1Diffs` 0 |
| dataflow + jvm suites, 8cd134662 (NP, I1 on) | 1,142,532 / 0 | 8,317,587 / 0 | |
| dataflow + jvm suites, e2ee4047b (NP, I1 on) | 663,878 / 0 | 3,941,905 / 0 | ran at load 100+: 2 wall timeouts of `PjRecursionFieldEnumerationTest` (30 s limit); alone at load 13-16 the class passes in every mode (off 5.9 / 7.8 s, on 5.1 / 6.8 s, shadow 6.1 / 9.5 s) |
| Stirling runs 1-7, c40359a12 (`stirling-q2shadow`) | 4,851,862 / 0 | — | N5 path 11,013 calls, `g1Diffs` 0 |
| Stirling runs 1-11, 8cd134662 (`stirling-q4shadow`, Q2 on) | — | 21,773,380 / 0 | |
| Stirling runs 1-11, da86337ad (`stirling-q4shadow-v2`, Q2 on, NP + I1 on) | — | 24,110,703 / 0 | SARIF byte-identical to the final bundle |
| randomized shadow test, 8cd134662 (reviewer) | 1.29 M calls (both rules) / 0 | (incl.) | without N5: 2,376 of 19,502 restored-lane calls differ |
| randomized shadow test, e2ee4047b (`Q2Q4AttackTest`) | 527,684 / 0 | 511,373 / 0 | NP + I1 on; without N5 again 2,376 / 19,502 differ |
| rule suite (bidirectional, Q2 + Q4 on, the prepared dir of the final bundle) | — | — | exit 0, `test-result.json` identical to the final bundle |

G1 (spec §3.4) never shows in production code paths (suites, Stirling), but it is real: the randomized test builds
restored lanes that are not fixpoints. N5 is required.

## 4. Native prototype results (rules 3, 6)

One launch per arm and project, plus replications on Stirling (KI1 makes its launches order-dependent) and three
extra Conductor launches (§4.4: a repeat and the attribution launches Q2 only, Q4 only). Config memory and timeout of `benchmark_bidi_projects.py`. Load control = the run-1
engine time (quiet: Stirling 24-26 s, Conductor 27-28 s, OWASP 116-132 s). From 21:10 on 18 Dec the launches ran
without a quiet wait (user); the load fell to 10-13 at 21:50, and every later launch has a quiet control.

### 4.1 Stirling-PDF

| Launch | Build | F1 | B4 | B6 (Q2 lane s / M calls) | F7 | B8 | B10 | End | SARIF |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| final (`C`) | base | 25.0 | 17.4 | 468.6 | 6.4 | 47.7 | 92.2 | COMPLETE 714.2 s | 36 |
| off-1 | v1 tree, off | 25.0 | 19.3 | 513.7 (443.6 / 2.76) | 462.1 | — | — | F7 TIMEOUT | 33 |
| off-2 | v2 tree, off | 25.4 | 16.8 | 469.3 (406.1 / 2.76) | 6.7 | 44.3 | 89.7 | COMPLETE 711.0 s | 36 = final |
| q2-1 | v1 | 25.4 | 8.3 | 88.6 (34.0 / 2.77) | 896.9 | — | — | F7 TIMEOUT | 33 |
| q2q4-1 | v1 | 25.0 | 7.6 | 90.3 (37.1 / 2.76) | 899.7 | — | — | F7 TIMEOUT | 33 |
| q4shadow | v1, Q4 shadow | 25.2 | 9.6 | 81.0 (32.8 / 2.75) | 6.8 | 61.8 | 122.2 | COMPLETE 372.1 s | 36 = final |
| q2-2 | v2 | 25.3 | 7.7 | 62.9 (14.8 / 2.76) | 544.8 | 110.6 | — | F9 TIMEOUT | 33 |
| q2q4-2 | v2 | 31.1 (load) | 10.3 | 81.9 (20.8 / 2.77) | 500.6 | 96.0 | — | F9 TIMEOUT | 33 |
| q2q4all-2 | v2, NP + I1 | 25.0 | 7.5 | 64.0 (16.3 / 2.76) | 473.9 | 88.4 | — | F9 TIMEOUT | 33 |
| q2-3 | v2 | 25.3 | 7.3 | 62.3 (14.9 / 2.77) | 926.6 | — | — | F7 TIMEOUT | 33 |
| q2q4-3 | v2 | 25.4 | 7.9 | 63.4 (16.2 / 2.77) | 926.1 | — | — | F7 TIMEOUT | 33 |
| q2q4all-3 | v2, NP + I1 | 25.4 | 7.1 | 64.8 (16.5 / 2.77) | 475.6 | 85.0 | — | F9 TIMEOUT | 33 |
| q4shadow-v2 | v2, Q4 shadow, NP + I1 | 25.9 | 8.7 | 64.4 (16.3 / 2.77) | 4.3 | 74.3 | 132.3 | COMPLETE 375.7 s | 36 = final (byte-identical) |

SARIF: every complete launch equals the final bundle (36 results, flows equal); every stalled launch (F7 or F9
TIMEOUT) equals off-1 (33 results, flows equal). Excluded as invalid: stirling-q2q4all-1 (F1 72.2 s, load 100+,
HARD_TIMEOUT).

Q2 removes the B6 lane cost: B6 469-514 s → 62-65 s with v2 (81-90 s with v1); B4 17-19 s → 7-9 s. The complete
launches with Q2 (both with Q4 in shadow, which runs both FLOW forms and the census) take 372-376 s against 711-714 s.
INFERENCE: with Q4 on instead of shadow about 340 s (minus the CURRENT `canonicalize` of B6-B10, 35 s).

### 4.2 Q4 on the same calls (census)

Shadow launches with `focusCensus`: CURRENT and focused `canonicalize` on the same calls; `insert` and `newPart`
timed on the focused call (v1: NP and I1 off, so these are the CURRENT algorithms; v2: NP and I1 on). Per call =
time / calls past the P3 early return (early returns: their own `insert` time).

| Run | Build | Calls past P3 | Early returns | `canonicalize` CURRENT → focused | per call | `insert` (past P3 + early) per `addAll` call | `newPart` per call | MUST merge + promotion |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B8 | v1 | 1.58 M | 3.24 M | 10.5 → 4.2 s | 6.7 → 2.7 µs | (3.9 + 3.4 s) / 4.82 M = 1.52 µs | 2.36 µs | not timed |
| B8 | v2 | 1.92 M | 3.87 M | 12.1 → 3.8 s | 6.3 → 2.0 µs | (5.9 + 3.4 s) / 5.78 M = 1.61 µs | 1.75 µs (NP) | 0.04 + 0.06 s |
| B10 | v1 | 2.97 M | 6.09 M | 19.9 → 8.0 s | 6.7 → 2.7 µs | (8.1 + 7.2 s) / 9.06 M = 1.69 µs | 2.78 µs | not timed |
| B10 | v2 | 3.43 M | 7.08 M | 20.5 → 6.4 s | 6.0 → 1.9 µs | (11.1 + 6.4 s) / 10.51 M = 1.66 µs | 1.86 µs (NP) | 0.07 + 0.10 s |

ON against OFF launches (different calls, no census): B8 `canonicalize` per call OFF 3.8 µs (q2-2: 15.6 s / 4.07 M)
against ON 1.5 µs (q2q4-2), 1.6 µs (q2q4all-2), 1.3 µs (q2q4all-3). The ratio (0.35-0.42) is close to the census
ratio (0.31-0.40); the shadow order (CURRENT first, the focused call on warm data) does not explain the gain.

Q4 saves (v2 census, same calls) 8.3 s of B8 and 14.1 s of B10; NP saves 1.2 s and 3.2 s more; I1 saves nothing.
B8 engine per M `FlowGroup` calls in the partial-stall launches: q2 27.2 s, q2q4 24.1 s, q2q4all 22.7 / 21.0 s.

### 4.3 KI1 frequency (observation, not a claim)

| Arm | F7 complete (≤ 7 s) | partial (F7 474-545 s, then B8) | full F7 stall |
| --- | --- | --- | --- |
| off (this round) | 1 / 2 | 0 | 1 / 2 |
| final bundle launches (`C`) | 1 / 6 | — | 5 / 6 |
| Q2 on (v1 + v2) | 2 / 10 (both Q4 shadow) | 4 / 10 | 4 / 10 |

A partial stall is a stall that ends inside the time limit: q2-2 made 3.54 M lane calls in 545 s of F7, off-1
1.69 M in 462 s until the timeout. The F9 timeout then cuts the launch, so its SARIF is still 33. The counts are
too small for a frequency claim.

### 4.4 Conductor and OWASP

| Launch | F1 | B2 | F3 | B4 | F5 | B6 | End | SARIF |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| final (`C`) | 27.2 | 35.7 | 25.6 | 256.9 | 53.8 | 623.3 | B6 TIMEOUT | 7 |
| conductor-off-1 | 28.2 | 36.2 | 26.5 | 285.5 | 56.2 | 592.7 | B6 TIMEOUT | 7 = final |
| conductor-q2-1 (v1) | 35.7 (load) | 48.5 | 32.5 | 303.3 | 51.0 | 538.0 | B6 TIMEOUT | 7 = final |
| conductor-off-2 | 27.7 | 36.3 | 25.4 | 255.5 | 52.8 | 628.9 | B6 TIMEOUT | 7 = final |
| conductor-q2q4-2 (v2) | 28.1 | 37.5 | 26.4 | 254.7 | 65.4 | 614.4 | B6 TIMEOUT | 7 = final (byte-identical) |
| conductor-q2q4-3 (v2) | 27.9 | 36.3 | 26.1 | 252.1 | 62.9 | 619.9 | B6 TIMEOUT | 7 = final |
| conductor-q2v2-1 (v2, Q2 only) | 27.3 | 37.3 | 25.6 | 242.2 | 53.7 | 641.2 | B6 TIMEOUT | 7 = final |
| conductor-q4v2-1 (v2, Q4 only) | 27.1 | 36.6 | 26.5 | 248.9 | 48.0 | 639.4 | B6 TIMEOUT | 7 = final |

| Conductor counters (off-2 → q2q4-2) | B4 | F5 | B6 (to the timeout) |
| --- | --- | --- | --- |
| Q2 lane | 16.5 s / 4.23 M → 13.5 s / 4.39 M | 13.8 s / 2.69 M → 10.4 s / 2.92 M | 35.4 s / 7.49 M (4.7 µs) → 23.3 s / 7.13 M (3.3 µs) |
| Q4 `canonicalize` | 8.9 s / 2.71 M → 6.2 s / 2.71 M | 8.3 s / 2.07 M → 9.9 s / 2.05 M | 9.4 s / 1.61 M → 5.3 s / 1.71 M |

Conductor B4: 242-255 s with Q2 and/or Q4, 255-286 s without (final 256.9 s); the lanes are a few percent of B4,
so the difference is inside the spread.

Conductor F5 with Q2 + Q4 (observation, weak): 65.4 and 62.9 s in both launches, against 50.7-56.2 s in six
launches without the rules (this round, `C/final`, `C/step5/c5`, `C/ki1/c-on`) and 53.7 s (Q2 only) and 48.0 s
(Q4 only). Facts: the F5 event counts are equal (24,859 off-2, 24,663 q2q4-3); the slow part is the tail with 2-6
units in flight; the Q2 + Q4 counters in F5 are 1.8 s lower than off. JFR samples of F5 (`continuous.jfr`): the
growth is outside the Q2/Q4 code, in the replay of saved opposite-direction records in the loop observation
(`LoopConsumerObservation.observe` → `LoopObservedRecord.forEachReversedAt`: 150 and 179 samples in the Q2 + Q4
launches against 21-37 in off-2, Q2 only, Q4 only); FlowGroup compaction itself is equal (356 → 379 samples) and
TaintGroup lower. INFERENCE: an order effect. The F5 replay reads the records saved by B4, whose order follows the
identity-hash and allocation sequence of the build and switches (as in the Stirling order notes,
`stirling-split-h1-wi`); the stored lists are equal by value on each call, the call order is not. Not shown: which
records differ. Decision D-5.

| Launch | F1 | B2 | F3 | B4 | Engine | End | SARIF |
| --- | --- | --- | --- | --- | --- | --- | --- |
| final (`C`) | 121.5 | 39.6 | 13.7 | 1.9 | 191.0 s | NO_DEMAND_EDGE run 7 | 2,633 |
| owasp-off-1 | 132.3 | 38.9 | 16.3 | 8.3 | 207.8 s | NO_DEMAND_EDGE run 7 | 2,633 = final (byte-identical) |
| owasp-q2-1 (v1) | 120.4 | 38.2 | 14.7 | 1.8 | 187.1 s | NO_DEMAND_EDGE run 7 | 2,633 = final |
| owasp-q2q4-2 (v2) | 116.4 | 33.5 | 12.4 | 1.7 | 176.2 s | NO_DEMAND_EDGE run 7 | 2,633 = final |

OWASP: no measurable effect. The Q2 lane is about 4.2 s of run 1 and 0.1-0.4 s of B4 in every arm; off-1's B4
8.3 s is an outlier (the final bundle has 1.9 s without Q2). The engine totals follow the run-1 time.

### 4.5 Q4 per call by run

`FlowGroup.addAll` `canonicalize` per call past the P3 early return (FOCUS run lines, µs):

| Launch | run 1 | run 2 | run 3 | run 4 | run 5 | run 6 |
| --- | --- | --- | --- | --- | --- | --- |
| conductor-off-2 (Q4 off) | 0.79 | 1.02 | 0.72 | 3.29 | 4.01 | 5.87 |
| conductor-q2v2-1 (Q4 off) | 0.86 | 1.23 | 0.80 | 3.11 | 3.74 | 5.49 |
| conductor-q4v2-1 | 1.14 | 2.04 | 1.33 | 2.14 | 4.29 | 3.03 |
| conductor-q2q4-2 | 1.21 | 1.74 | 1.17 | 2.29 | 4.83 | 3.10 |
| conductor-q2q4-3 | 1.29 | 1.62 | 1.33 | 2.26 | 4.64 | 3.17 |
| stirling-off-2 (Q4 off) | 0.47 | 0.75 | 0.46 | 2.96 | 1.15 | 2.94 |
| stirling-q2-3 (Q4 off) | 0.59 | 0.81 | 0.44 | 2.50 | 1.18 | 2.86 |
| stirling-q2q4-3 | 0.74 | 1.02 | 0.60 | 1.76 | 1.55 | 1.66 |
| stirling-q2q4all-3 | 0.84 | 0.87 | 0.54 | 1.62 | 1.34 | 1.63 |

Q4 costs more where CURRENT is cheap (runs 1-3 and the forward runs F5: +0.1-0.9 µs per call, the call-local
`fresh`/`wide` tries, the cursor objects, the memo) and saves where CURRENT is expensive (B4, B6, B8, B10, ≥ 2.5 µs).
Net per launch: Conductor runs 1-3 + F5 +3.0 to +3.8 s, B4 + B6 −6.8 to −8.2 s; Stirling runs 1-3 +0.1 to +0.5 s,
B4 + B6 −1.2 s, B8 + B10 −22 s (census). Landing item L-1: a small-call path (the CURRENT walk when the call is
small), chosen by a measured size, exact because both forms are equal.

### 4.6 Memory

Heap after GC (Young and Full pauses only), per run, Stirling: runs 6-11 2.75-3.20 GB in every arm, off included;
runs 1-2 3.3-6.0 GB in every arm (off-1 4.1 GB, off-2 5.6 GB, final 5.4 GB, Q2/Q4 arms 4.3-6.0 GB). Launch maximum
(launch summary): Stirling off 5.8-6.6 GB vs Q2/Q4 5.98-6.90 GB; Conductor 7.29-7.30 vs 7.34-7.35 GB; OWASP 7.19 vs
6.75-7.20 GB; RSS 9.7-10.2 GB everywhere. The rules hold only call-local tries (`fresh`, `wide`) and a per-lane
boolean: no memory change beyond the run-1/2 spread.

## 5. Cost with volume (rule 5)

| Rule | Execution site | Volume on the largest case | New work | Saving |
| --- | --- | --- | --- | --- |
| Q2 | each lane-changing `TaintGroup.addAll` call | Stirling B6 2.76 M calls; OWASP run 1 3.55 M; Conductor B6 7.1-7.5 M (to the timeout) | none beyond the focused walk; a per-lane boolean (N5) | Stirling B6 lane 406-444 s → 15-17 s; Conductor 4.7 → 3.3 µs per call |
| Q4 | each `FlowGroup.addAll` call past the P3 early return | Stirling B10 3.3-3.4 M calls; Conductor run 1 1.95 M | two call-local tries (`fresh`, `wide`), one union per `insert` return, a cursor per pass: +0.1-0.9 µs per call where CURRENT is cheap (§4.5) | B10 `canonicalize` 20.5 → 6.4 s, B8 12.1 → 3.8 s (v2 census); Conductor B4 + B6 −7 to −8 s |
| NP | each new part | Stirling B10 3.4 M calls | none | B10 `newPart` 2.78 → 1.86 µs per call (3.2 s), B8 1.2 s |
| I1 | each T1 `insert` | Stirling B10 3.4 M + 7.1 M early returns | one `minusNode` against the own row | none (1.69 → 1.66 µs per `addAll` call) |

## 6. Trivial alternatives and the reviewer attack (rule 10)

A reviewer read the prototype against the code, wrote a randomized shadow test (now `Q2Q4AttackTest` on the
branch, env `Q2Q4_ATTACK=true`) and compared cheaper changes.

| Alternative | Verdict | Evidence |
| --- | --- | --- |
| A better memo hash | no gain | node visits are the cost; tree-bin lookups are 2 % of the F7 stall samples (`C/ki1/README.md` §6.1) |
| Per-tree (P3-style) dirtiness for `TaintGroup` | small | the receiving tree is the big one; its compaction stays a whole walk |
| Claim (a) alone for `kindJoin` (skip pairs of two stored rows) | no gain | 1.86 rows per call: such pairs are rare; claim (b) removes the walks |
| I1 alone, NP alone | NP small, I1 none | §4.2 |
| The node focus | the only way to the gain | B6 lane 406-444 s → 15-17 s; B10 `canonicalize` 20.5 → 6.4 s |

| # | Reviewer finding | Status |
| --- | --- | --- |
| R1 | No input breaks either rule (1.29 M randomized calls, 0 diffs) | confirmed again on v2 (1.04 M calls) |
| R2 | Exactness rests on F by convention; a new `restoreCurrent` caller breaks it silently | landing: N5 stays an explicit path; the test-only assertion (D-4) |
| R3 | The focus rules restate the cover rules (Q4 `widens`, the Q2 any-mark widening) | landing: derive both from one predicate of the cover code (D-3) |
| R4 | `subtractFocused` made frames for off-focus children; FULL regions started a new memo | fixed in v2: Q2 lane time 32.8-37.1 s → 14.8-16.5 s per B6 |
| R5 | Q4 `mergeMustOverlap` and `promotion` stay full walks, untimed | measured in v2: 0.07 + 0.10 s of B10; no change needed |
| R6 | Q2 widens below any marks of STAR/RO/WO packets, which cover nothing below | not built: the Q2 lane is now 15-17 s of B6 62-65 s; `widened` 922 calls of 2.77 M in B6 |
| R7 | The second pass after a changing pass is a no-op (CURRENT too) | not in scope (changes CURRENT) |
| R8 | Census node counts are path counts (`TrieNode.size`) | noted: "paths" in this document |

## 7. Semantic scope and proof scope

Semantic scope (spec §3.6, §4.7): no major semantic change. Changed: the work of one `addAll` call. Unchanged: the
stored lists, the fresh / new parts, every rule, data-class equality and hashing, the interner calls.

Proofs (spec §3, §4; `spec/lean/ApSpec/FocusedTaintGroup.lean`, `FocusedFlowGroup.lean`; constructive, no `sorry`):
Q2 `run_eq` (with N5 as the FULL focus of a restored lane; `e4_gap` shows the gap without it); Q4 `runFoc_eq` with
`callFoc_eq` / `loopFoc_eq`; NP `deltaFoc_eq`; I1 `insertFirst_eq`. The counterexamples `focus_must_widen_cover`,
`focus_must_widen_compact`, `claimA_p3_clean_refuted`, `claimB_both_new_refuted`, `claimB_last_iteration_refuted`,
`claimC_anyTaint_widens` fix the corrections the spec made to the proposal.

Differences between the models and production (spec §3.9, §4.10), each covered by the shadow runs and the
randomized test: the atom form of the trie walks (the models have path sets, not DAGs with a memo; v2 changes only
the memo and the frames); the transcription of the cover rules; `compactFocused` FULL = `compactPacket` (code
argument); object identity of rows and nodes (P3 `cleanRows`); termination (fuel in the model); concurrency (one
writer per group).

## 8. Withdrawal conditions

- Any difference in the landing shadow assertion (Q2: a test-only canonicalize-fixpoint check; Q4: the reference
  test), or any changed confirmed or provisional result on OWASP, Conductor, Stirling-PDF or the acyclic baselines:
  withdraw the rule.
- Q2: if Stirling B6 with Q2 is not below 100 s in the landing launch: the rule is not what was measured; stop.
- Q4: if B8 + B10 `canonicalize` on the landing build is not below half of the CURRENT form on a census launch:
  withdraw Q4. NP: if `newPart` per call is not lower: drop NP. L-1: if the small-call path does not bring runs
  1-3 to the CURRENT cost per call, keep it out.
- Q2 + Q4: if Conductor F5 on the landing build is above 60 s in two launches, find the differing records before
  landing the second rule (D-5).

## 9. WI classification (rule 12)

| Rule | WI | Reason |
| --- | --- | --- |
| Q2 (v2 walk, N5) | **yes** | exact; Stirling B6 7-8 times faster, the complete Stirling launch about half the engine time; no loss elsewhere; memory equal |
| Q4 core (v2 walk) | **yes** | exact; B8 + B10 `canonicalize` 32.6 → 10.2 s on the same calls; Conductor B4 + B6 Q4 time −7 to −8 s; about 22 s of a 340-376 s complete Stirling launch with Q2; costs +0.1-0.9 µs per call in cheap runs (net still a saving) |
| L-1 small-call path for Q4 | **landing item** | removes the cheap-run cost (Conductor about 3-4 s per launch); size to be chosen by measurement |
| NP | **yes, small** (D-1) | exact; 4.4 s per complete Stirling launch; simple code |
| I1 | no | no gain |
| R6 (Q2 widening only for RW packets) | no | not built; at most a part of 15-17 s |
| Focused MUST merge, promotion pre-check | no | 0.17 s of B10 |

## 10. Decisions for the user

| # | Decision | Options | Recommendation |
| --- | --- | --- | --- |
| D-1 | NP | (a) land with Q4; (b) leave out | (a): exact, one function, about 4 s per complete Stirling launch |
| D-2 | Landing order | (a) Q2, then Q4 (+ NP) as a second commit; (b) one commit | (a): each rule gated alone (rule 6) |
| D-3 | Landing form of the focus rules (R3) | (a) derive the Q2/Q4 widening from the cover code predicates; (b) keep the prototype copies | (a) |
| D-4 | N5 guard (R2, D-Q2b) | (a) explicit N5 path + a test-only fixpoint assertion; (b) N5 path only | (a) |
| D-5 | Conductor F5 +10 s with Q2 + Q4 (2/2 launches; neither rule alone; outside the rule code) | (a) accept as an order effect, recheck in the landing gate (withdrawal condition §8); (b) find the differing B4 records before landing (a census of the reversed saved-record replay per run on a proto branch) | (a): results are equal and the launch ends at the B6 timeout in every arm; (b) if the landing gate repeats it |
| D-6 | L-1 small-call path for Q4 | (a) build it with Q4 and gate it as part of Q4; (b) land Q4 without it | (a) |

## 11. Not measured, weak verdicts (rule 11)

- KI1 makes Stirling launches order-dependent: B8/B10 walls exist only in launches without a full F7 stall, and
  their volume depends on the F7 history (B8 1.6-1.9 M calls after a short F7, about 4 M after a partial stall). The
  Q4 verdict rests on per-call figures and the census, not on B8/B10 walls.
- No complete Stirling launch with Q4 on (not shadow): the complete-launch figure with Q2 + Q4 on is an INFERENCE
  (about 340 s).
- KI1 frequency with Q2 (§4.3): too few launches for a claim.
- ThingsBoard (run-1 OOM) was not launched; the rules change only call-local work, so its run-1 memory is expected
  unchanged (INFERENCE).
- The acyclic baselines were not launched in this round (landing-gate item).
- Conductor: per-call savings are inside the run spread. The F5 slowdown with Q2 + Q4 rests on 2 launches; its
  cause (an order effect in the saved-record replay) is an INFERENCE from JFR samples, not shown on records.
- The census timers add cost to both forms; the end-to-end launches have no census.
- Launches before 21:50 on 18 Dec ran under load 100-130 where marked (q2q4-2 start; the invalid launches).
