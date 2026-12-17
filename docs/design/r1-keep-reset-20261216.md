# R1 KEEP: reset to a trusted base

Status: WAITING FOR THE USER (§24), 17 Dec 2026. Process: `spec/design-guide.md`. Handoff state: `docs/reports/r1-keep-handoff-20261216.md`
(snapshot `d98a2d7dd`). Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/reset/`.

## 1. Why a reset

The KEEP prototype of 11-16 Dec was made with a model whose implementation we cannot trust. Its tip (`14d5ebe21`) adds
14,652 lines in 144 main files to the landing arm. Its status lists about 75 component steps; the cost gates fail;
Conductor rejects in B4 and Stirling-PDF in F5. The rule count grew while the real failure stayed: design guide rule
7 says stop and go back to rule 1.

What we keep from it: the user decision and the direction (below), and the base facts that we re-measure in §3. We do
not reuse its engine code.

## 2. The decision and the direction (user)

* Runs 1-3: native PJ, PR, K8; the native hand-off replaces the demand.
* From B4: no PJ and no PR; keep the demand edges; do not fall back to PJ or EA1; keep the other C2 cells, N, field
  cuts, targets and reports.
* Direction (`demand-idea.md`): the engine already applies an opposite N summary with deeper field chains (a view read
  from above). A similar mechanism is needed for the demand edges: keep the demand edges (transitively for all
  callees) and do not analyze the code again to keep them.

## 3. The trusted base

Branch `proto/keep-reset-20261216` (`4e4ef608c`): the landing arm (PJ + PR + K8, `b9b525623`) + the R1 test + the
gap-search tests and re-pins (`proto/r1-20261210`) + ONE switch: `OPENTAINT_R1_LATE_NO_PJ=true` makes `pjApplies`
false from run 4 (3 lines, `RestrictedInitialPolicy.kt`, taken from `011b51c00`).

Facts to re-measure on it (claims of the handoff):

| # | Claim | Re-measured |
| --- | --- | --- |
| B1 | late no-PJ keeps every report of the reduced sets (110 ES-S5 programs, 26 acyclic variants), with earlier ends | PARTLY (R0): the reduced sets keep every report (110/110, 26/26; 11 acyclic ends earlier); the full ES-S5 set does not: 6 of 1,746 (family S) lose `sink nonmoved` |
| B2 | late no-PJ cuts the deep-route R1 growth (1,184 → 52 pairs); the no-route growth (1,734, CURRENT) stays | CONFIRMED (R2): 1,184 → 49; no route 1,828 → 1,734 |
| B3 | late no-PJ loses the confirmed finding of g4 and g10 (`WordChunkGapSearchTest`) | CONFIRMED (R1 trace): only g4, g10; the other 9 confirm in both arms |
| B4 | late no-PJ on Stirling-PDF reaches F11 with all 36 findings (707.95 s) | CONFIRMED (R0): F11, 33 C + 3 P, equal fingerprints; 680.83 s on this base |

## 4. Plan

| Step | Content | Rule |
| --- | --- | --- |
| R0 | re-measure B1-B4; the full dataflow suite with the switch | 1, 6 |
| R1 | trace g4 and g10: which demand edge goes at B4+, which earlier demand edge (run, direction, method, rows) would keep it, and how a caller fact reads it (position, role) | 1, 3.1 |
| R2 | the smallest rule in the user direction, test first (g4, g10 are the tests); a native prototype that a reviewer can read in full | 2, 3 |
| R3 | gates: the battery, the suites, OWASP, Stirling-PDF, Conductor; acyclic convergence | 4-6 |
| R4 | review against the code; the trivial alternative | 10 |
| R5 | decision (WI), spec text, Lean | 11-13 |

## 5. R1 result: the trace of g4 and g10

Data: `r1/reset/trace/README.md` (prints on `proto/keep-reset-trace-20261216`, e8b0bddf6, env `R1_RESET_TRACE=1`).

* Runs 1-3 are equal in the two arms. B4 differs only at the PJ visits and in the pairs they keep.
* g10: B4, call `W(a)` in W2, caller `W2@ret.3.2.*`, STAR leaf `ret.2.*` strictly above the W input pair entry
  `ret.2.3.[any]`. OFF: the PJ start W `ret.2.3.*`; its only row is `ret.2.3.* -> a0.[ro-any]` D; the B4 hand-off
  keeps the W pair `(a0.[any] <- ret.2.3.*)`. ON: no start, the pair goes; F5 C5 drops the W record
  `a0.* -> ret.2.3.1.*`; the B6 view that makes the route does not occur.
* g4: the same at B4 for W2 entry `ret.2.2.[any]` (the W2 pair is necessary). A second caller
  `W@ret.2.2.2.*` reads that row by PR and keeps the W pair `(a0.[any] <- ret.2.2.2.*)` (need not measured).
* The row of each PJ-only start in runs >= 4 (g4, g10) is the callee's own input pair, reversed:
  `entry.* -> exit.[ro-any]` D. That is the callee's D row of run r-1 (opposite direction), and it still holds in run r
  (the same C5 restriction, the same budget). PJ in runs >= 4 only keeps the demand edge. It finds nothing new.

Rule KD (candidate for R2), at the visits where `pjApplies` holds in a run r >= 4:

1. Keep (callee): the callee gets the D row `entry.* -> exit.[ro-any]` of its input pair as its own row of run r; the
   hand-off keeps the pair (kind RO). No start, no callee body.
2. Read (caller): the caller leaf reads this row in the MAY form, as PR reads a PJ start row today.

Paper check on the OFF traces of the 11 g-tests: KD gives every pair and every row that only PJ or PR gave, and no
pair that OFF does not keep, in 10 tests. g7 differs (PJ-only starts there make 704 N rows; KD keeps 1,329 pairs that
OFF does not); g7 confirms in both arms.

## 6. R2 result: KD prototype (not a WI candidate)

Data: `r1/reset/kd/README.md`; branch `proto/kd-20261216` (`3ce506ece`, 74 added main lines in 7 files). Arms: OFF
(landing arm), ON (late no-PJ), KEEP (KD part 1), KEEPREAD (KD parts 1 + 2).

| Quantity | OFF | ON | KEEP | KEEPREAD |
| --- | --- | --- | --- | --- |
| g4, g10 confirmed | yes | no | yes | yes |
| R1 deep route, pairs at run 14 | 1,184 | 49 | 532 | 1,184 |
| R1 no route, pairs at run 14 | 1,828 | 1,734 | 1,734 | 1,734 |
| acyclic ends later than OFF | - | 0 | 0 | 4 (nv4 +4, nv5 +2, nv12 +2, gen131t +2) |
| ES-S5 reports different from OFF (of 1,746) | - | 6 | 6 | 6 |

Measured causes:

1. R1: in OFF, all 1,552 PJ start keys of runs >= 4 are also real start keys. There PJ makes no start; its only late
   effect is the PR read, and that read makes the deep-route growth. The KD read copies it.
2. nv4, g7: a KD row at a key that has a real start; the body's NORMAL row answers the input pair (HZ), so OFF keeps
   no pair; the KD row is outside the store and adds one.
3. ES-S5 family S (6 programs, `sink nonmoved`; claim B1 is REFUTED): the B4 PJ-only start w `ret.g.q.$` runs its body
   and finds the NORMAL row `ret.g.q.* -> a0.k.q.* N`; F5 reads it as a view. ON and KD run no body, so they lose it.
   "PJ in runs >= 4 finds nothing new" (§5) is false in general.

Consequence: a late PJ-only start (no real start at that key) is the "exact family refinement" the decision of §2
names: its body supplies service that nothing else supplies. The late growth of R1 is the PR read, not the start.
Next arm, NOPR: from run 4, PJ starts stay, the PR read goes (§9). It conflicts with the letter of §2 ("from B4 no
PJ"), so it is a measurement for the user decision, not a rule choice.

## 7. R0 result: the test battery (late no-PJ)

Data: `r1/reset/battery/README.md` (branch `proto/keep-reset-battery-20261216`, 346c4e03d). Two samples for the
dataflow classes, one for the root suite.

* ON loses 8 confirmed findings: g4, g10, and the 6 family S programs. ON gains none and ends later nowhere.
* ON ends earlier with equal reports: 11 of 26 acyclic programs, `nestedSavedReplay` 19 -> 13, g1/g2/g5/g7 and two
  more recursion tests (run limit or wall -> no demand), the WordChunk long shared-word tests.
* Full dataflow suite (3,185 tests): OFF 12 failures, ON 28. The 21 ON-only failures: 5 recall losses (g4, g10, 3
  family S tests), 14 pinned end runs (equal reports), 2 Lean oracle tests (they expect the run-4 PJ start). The 5
  OFF-only failures: the R1 deep route and 4 WordChunk tests that stop at the 30 s wall in OFF.
* Root suite (835 tests): equal (20 pre-existing failures); it has no PJ start at run >= 4 even in OFF.

## 8. R0 result: the projects (late no-PJ)

Data: `r1/reset/projects/README.md` (branch `proto/keep-reset-proj-20261216`). One launch per arm, inputs equal to
the control bundles; the switch checked in the JVM environment.

| Project | End | Findings vs both controls | Driver s / peak GiB: ON | OFF paired | PJ/PR/K8 | CURRENT |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| OWASP | F7, no demand | equal (2,633 C) | 175.99 / 9.61 | 202.47 / 9.58 | 173.66 / 9.57 | 172.28 / 9.52 |
| Stirling-PDF | F11, run limit | equal (33 C, 3 P) | 680.83 / 9.71 | - | 748.12 / 9.64 | 732.13 / 9.78 |
| Conductor | B6, timeout | equal (7 C) | 1,032.48 / 9.76 | 1,032.92 / 10.05 | 1,039.72 / 10.10 | 1,039.74 / 10.03 |

* OWASP: no visible effect (equal demand counts in every run).
* Stirling-PDF: fewer late demand edges (F11 2,968 vs 6,743); the gain is in B6-F11.
* Conductor: B4 217.77 s vs 327.61 s, F5 36.76 vs 45.01 s; B6 still does not end (the deadline).
* The 3 projects do not show the family S, g4 or g10 loss: no fingerprint changes.

## 9. R2 result: NOPR (late PJ starts, no PR read)

Data: `r1/reset/nopr/README.md`; branch `proto/nopr-20261216` (`8d25852cd`; the rule is 3 lines in
`RunMethodCallServices.enterCallees`: from run 4 C2 records no PJ link, so A6 makes no PR read).

| Quantity | OFF | ON | NOPR |
| --- | --- | --- | --- |
| g4, g10 confirmed | yes | no | yes |
| family S `sink nonmoved` (6 programs) | yes | no | no |
| R1 deep route, pairs at run 14 | 1,184 | 49 | 174 |
| R1 no route, pairs at run 14 | 1,828 | 1,734 | 1,734 |
| acyclic ends later than OFF | - | 0 | 0 (ends = ON) |

1. g4, g10: the late PJ-only start keeps the callee pair (as in OFF). The PR read is not necessary.
2. Family S needs the PR read: B4, the PJ-only start w `ret.g.q.$` finds `ret.g.q.* -> a0.k.q.* N`; only the PR read by
   the caller `m@ret.f.g.*` (leaf `ret.g.*`, above the premise) turns it into `ret.f.g.* -> a0.k.q.[ro-any] D`, which
   gives the B4 pairs m `(a0.h.k.q.[any] <- ret.f.g.*)` and k `(a0.h.k.q.[any] <- ret.f.f.g.*)`; F5 starts k at
   `a0.h.k.q.$` and confirms the sink.
3. R1: in OFF the 1,552 late PJ keys are real starts only because PR reads made them. Without PR they are PJ-only
   starts at words over {2, 3} (B6 8, B8 30, B10 27, B12 63, B14 132), and each one keeps its own pair.

Next arm, NPRN: late PJ starts + PR reads of callee N rows only (hypothesis H-N: an N-row PR read carries a found
refinement up as a caller demand edge; a D-row PR read only copies coarse demand up and makes the growth): §10.

## 10. R2 result: NPRN (late PJ starts, PR reads of N rows only)

Data: `r1/reset/nprn/README.md`; branch `proto/nprn-20261216` (`e2c5d10d0`; on top of NOPR, 3 code lines: from run 4,
`applyProjected` returns when the row conclusion is not NORMAL, and `applyTarget` makes no PR target binding; OFF makes
0 PR target bindings in all 177 tests).

| Quantity | OFF | ON | NOPR | NPRN |
| --- | --- | --- | --- | --- |
| reports different from OFF (g-tests, ES-S5 1,746, acyclic, K1) | - | 8 | 6 | 0 |
| acyclic ends later than OFF | - | 0 | 0 | 0 (4 earlier: nv3, nv8, nv11, nv14) |
| R1 deep route, pairs at run 14 | 1,184 | 49 | 174 | 174 |
| R1 deep route, distinct starts, runs 4-15 | 2,948 | 300 | 561 | 561 |
| R1 no route, pairs at run 14 | 1,828 | 1,734 | 1,734 | 1,781 |
| other 120 tests: failures | 10 | 11 | 8 | 6 (all 6 fail in every arm) |

1. H-N holds for recall: from run 4, the N-row PR read is necessary and sufficient for family S (the only programs
   where NOPR loses a report that NPRN keeps). The D-row PR read is needed by no measured report.
2. H-N does not hold for growth: the R1 deep route has no N-row PR read; its remaining growth is the late PJ-only
   starts at words over {2, 3} (NOPR §9 item 3). The N-row PR read adds about half of the late no-route growth over ON
   (run 14: +47 pairs; OFF adds +47 more by D-row reads).
3. The late OFF end of 7 acyclic variants comes from N-row PR reads (each round reads a callee N row at a deeper key and
   gives a deeper exact caller demand: nv7 B8 `ret.f.* -> a0.f^5.[ro-any]` D, then `f^7`, `f^8`). NPRN ends there at
   the OFF run.
4. No local feature separates the needed late reads or starts from the others (twin key or PJ-only key, result shape).
   The g10 PJ-only start and the R1 PJ-only starts have the same form: a coarse backward leaf above the forward
   frontier entries of the callee; R1 has two entries below each leaf, g10 one.


## 11. R3 result: NPRN on the projects and the full dataflow suite

Data: `r1/reset/projects/nprn/README.md`. Only `OPENTAINT_R1_LATE_PR_N_ONLY=true` in each NPRN JVM (checked).

| Project | NPRN | ON | OFF paired (16 Dec) | PJ/PR/K8 (11 Dec) |
| --- | --- | --- | --- | --- |
| OWASP | F7 no demand, 185.26 s, 2,633 C | 175.99 s | 202.47 s | 173.66 s |
| Stirling-PDF | F7 TIMEOUT 2 of 2 (1,050.71 s; 1,051.66 s), 33 C | F11, 680.83 s, 33 C + 3 P | F7 TIMEOUT 2 of 2 (1,056.06 s; 1,053.45 s), 33 C | F11, 748.12 s, 33 C + 3 P |
| Conductor | B6 TIMEOUT, 1,039.24 s, 7 C | 1,032.48 s | 1,032.92 s | 1,039.72 s |

1. NPRN = OFF on all three projects: equal findings, equal demand edges up to B6 on Stirling-PDF, the same F7 stall.
2. The F7 stall is KI1 (spec §6: 5 of 6 PJ launches stalled before): 99.6 % of the samples in
   `MethodBlockRuntime.replaySavedCounted`, 51-72 % of them in `TaintGroup.canonicalize` -> `TrieOpsKt.subtract`. Today
   it occurs in 4 of 4 launches with late PJ (2 OFF, 2 NPRN). ON completed F7 today and on 15 Dec. The 3 provisional
   findings go only because a TIMEOUT end keeps no provisional result.
3. Full dataflow suite on the NPRN tree (3,181 tests): 12 failures, none only in NPRN: 7 common to all arms, the R1
   deep route (also in OFF), 4 `PjAcyclicEndVariantsTest` pinned end runs (earlier end, equal reports; also in ON).
   NPRN keeps the 5 ON recall losses, and passes the 4 OFF wall tests.


## 12. R2 result: NPRN-ALL (the NPRN rule in every run) loses recall

Data: `r1/reset/nprn-all/README.md`; branch `proto/nprn-all-20261216` (`3a5853d19`).

* 141 of 1,746 ES-S5 programs lose report entries (134 family S `sink nonmoved`; G, Gx `sink g`; gen83, gen83t,
  gen83td `sink f`, `sink fh`; gen152n; gen265 prov), and 3 K1 programs (G2, G2w `sink v`; H1m `sink c` prov). None
  gains. g1-g11, acyclic, TermProbe and the other 120 tests: equal to NPRN. R1 deep: 141 pairs at run 14, 434 starts.
* Cause in all 11 traced programs: a D-row PR read in run 2 or 3 at a PJ-only key (12 reads). Example gen83:
  `k@ret.f.*>m row=ret.h.* -> a0.f.[wo-any] D => ret.f.* -> a0.f.[rw-any] D`. Without it the caller has no D row at its
  premise, its pair goes (or its kind goes from RW to RO), and the next run does not start the caller at the source
  path.
* So the D-row PR read is necessary in runs 2-3 (at PJ-only keys) and is needed by no measured report from run 4 (NPRN).
  The NPRN run index is the measured boundary, not a free choice.

## 13. R3 result: which late part makes the Stirling-PDF F7 stall

Data: `r1/reset/projects/nprn/README.md` §15. NOPR (late PJ starts, no PR read) stalls in F7 like OFF and NPRN (the
same hot frames, 99.6 % under `replaySavedCounted`). The second ON launch reaches F11 with all 36 findings in
665.07 s (first: 680.83 s).

| Late PJ starts | Launches on 16 Dec | F7 |
| --- | --- | --- |
| yes (OFF 2, NPRN 2, NOPR 1) | 5 | stall, TIMEOUT at the deadline, 3 provisional findings go |
| no (ON 2; also the 15 Dec late no-PJ launch) | 3 | completes in about 6 s, F11 reached |

So KI1 needs the late PJ start; the PR read is not necessary for it. (One 11 Dec PJ/PR/K8 launch completed F7: KI1 is
order dependent.)

## 14. Summary and the decision

| Arm (from run 4) | Test reports vs OFF | R1 deep pairs / starts | Stirling-PDF | Conductor, OWASP |
| --- | --- | --- | --- | --- |
| OFF = landing arm (PJ + PR) | - | 1,184 / 2,948 | KI1 stall 2 of 2 | reference |
| ON = 11 Dec decision (no PJ, no PR) | 8 lost (g4, g10, 6 family S) | 49 / 300 | F11, 2 of 2, 665-681 s | equal; Conductor B4 218 s vs 328 s |
| KD keep (no PJ; keep the callee pair, no analysis) | 6 lost (family S) | 532 / - | not launched | not launched |
| NOPR (PJ starts, no PR) | 6 lost (family S) | 174 / 561 | KI1 stall 1 of 1 | not launched |
| NPRN (PJ starts, PR of N rows only) | 0 lost | 174 / 561 | KI1 stall 2 of 2 | equal to OFF |

What each needed late part does (measured):

* g4, g10: the late PJ-only start keeps the callee's input pair for one more run. KD keep (no analysis) also does it.
* Family S: the late PJ-only start's body finds a new NORMAL row, and the PR read of that N row gives the caller the
  exact source path as a demand edge. No analysis-free rule gives it.
* The D-row PR read from run 4 is needed by no measured report; it makes most of the R1 late growth (and the later
  ends of nv3, nv8, nv11, nv14). In runs 2-3 it is necessary (§12).
* The late PJ start makes the rest of the R1 growth (k^d PJ-only starts, k = 2) and the KI1 stall. No local feature
  separates the needed late starts (g10: one entry below the leaf) from the others (R1: two).

Options:

1. Land NPRN as the next increment on the landing arm: no report change in any measured test, no later end, R1 deep
   1,184 -> 174 pairs, projects equal to the landing arm (KI1 stays, as the landing spec accepts it). It keeps late PJ
   starts, so it does not follow the letter of the 11 Dec decision.
2. Land ON (the 11 Dec decision): bounded R1, no KI1 stall in 3 launches, faster Conductor B4; loses 8 confirmed test
   findings, which the recall gate does not accept without a user decision.
3. Continue the design: a late rule that serves g4, g10 and family S without a late PJ start. The measurements say
   that family S needs late analysis at the projected entry, so this rule must start something there; the open
   question is how to bound it (the same question as KI1).

## 15. Next round (user, 17 Dec)

User: NPRN is a good result, but (1) we must prove that "PR reads N rows only from run 4" is sound, or find a
counterexample; (2) a late PJ start is still a hack: without enough information to make progress, it analyzes code
again only to keep the demand edges for the next runs.

| Step | Question | Method |
| --- | --- | --- |
| S1 | Is NPRN sound against OFF? The run index 4 is not a semantic boundary: the needed D-row PR read of runs 2-3 (§12) can occur later | counterexamples first (design guide rule 2): delayed variants of the §12 programs; a twin-key variant (another caller makes the real start); a generator; then a proof only if no counterexample |
| S2 | Does family S need the late analysis, or only a correctly kept demand edge? | trace family S under KD KEEPREAD from F5; inject the needed pairs by hand (ablation) |
| S3 | Real volume: how much late work do PJ starts do, and how much of it is progress (a new N row, a pair nothing else keeps)? Which late start leads to the KI1 stall? | census launches of the landing arm with counters (Stirling-PDF, Conductor, OWASP) |

## 16. S2 result: family S needs no late analysis (rule KDX)

Data: `r1/reset/s2/README.md`; branch `proto/s2-family-s-20261217` (`bdf010538`).

1. Where KD lost family S: in F5, not in B4. KD kept the reversed pair with the constant kind RO. Below an RO entry,
   C2 cell ES1f gives only the start `a0.h.k.$`, which drops the field `q`. The reversal of an RO pair
   `(ret.g.q <- a0.k.*)` does not claim that all of `a0.k` flows to `ret.g.q`; its true kind is WO.
2. Ablation by hand, no late analysis: coarse pairs with a non-RO kind (k RW, m RW, w WO) give the sink in F5; `w`
   starts at `x.k.q.*` and its forward body finds `x.k.q.* -> ret.g.q.* N` itself. With RO on any one of k, m, w, the
   sink is lost.
3. Rule KDX (no late PJ start; switches `OPENTAINT_R1_LATE_NO_PJ=true OPENTAINT_R1_KD=keepread
   OPENTAINT_S2_KD_KIND=dual OPENTAINT_S2_KDT=1`), at a late visit where the PJ condition holds:
   * keep: the callee keeps each input pair `(E <- X)` below the leaf as the D row `E.* -> X.[dual(K)-any]`, with
     dual(RO) = WO, dual(WO) = RO, dual(RW) = RW;
   * read: the caller reads the kept row once in the MAY form (its own D row and pair);
   * KD-T: the hand-off drops a kept row whose premise is a start key of the callee in the run (order free).

| Quantity | OFF | ON | NPRN | KDX |
| --- | --- | --- | --- | --- |
| late analysis at PJ visits | PJ start | none | PJ start | none |
| reports vs OFF (g1-g11, ES-S5 1,746, family S) | - | 8 lost | 0 lost | 0 lost |
| acyclic ends (14 programs) vs OFF | - | earlier | earlier or equal | earlier or equal |
| R1 deep pairs at run 14 | 1,184 | 49 | 174 | 1,184 |

4. Without KD-T, a non-RO kept kind does not converge in 7 of 14 acyclic programs (the next run gets STAR starts, the
   PJ condition occurs again, the pair is kept again). KD-T drains it.
5. Open: the R1 deep growth of KDX is the caller read at twin keys. Family S `_T` also needs a caller read at a twin key
   (its real start comes later in the same run). Measured: no order-free rule separates them.

Running: KDX project launches and its full suite (`r1/reset/projects/kdx/`).

## 17. S1 result: NPRN is not sound (counterexample); ON loses more

Data: `r1/reset/s1/README.md`; test class `S1NprnCexTest` on `proto/s1-nprn-cex-20261217` (`ea19dddd2`).

Minimal counterexample CEX1 (`M0_hgk_f_B_exact`):

```
m(x) { ret = new; ret.h.g.k = x }
k(x) { r = m(x); c = new; c.f = r; ret = c }
root { x1 = k(v) }          source v (EXACT or MUST), sink x1
```

OFF confirms `sink x1` (end 7). NPRN: no report (end 5, no demand). Runs 1-3 are equal. B4: k starts at `ret.f.h.*`;
its STAR leaf `ret.h.*` is above the entry of m, so C2 makes the PJ-only start m `ret.h.g.*`, with the row
`ret.h.g.* -> a0.[ro-any] D`. OFF reads it by PR: k `ret.f.h.* -> a0.[ro-any] D`, the only read of k at m in B4. NPRN
skips it: k has no row and no pair, the root loses `Target <- Zero`, F5 starts nothing. A view cannot replace the read
in B4 (F3 cut the write to `ret.h.g.[wo-any]`, so m has no N record before F5).

* H-delay holds: with a deeper wrap (`c.f.q.g = r`) the only needed read is in B6.
* H-twin holds: CEX3 adds a second caller `k2(x) { r = m(x); s = r.h.g; ret = s }` on its own source; the key
  `m: ret.h.g.*` is a real start; NPRN loses `x1`. Family MT: 24 of 28 lost with all D-row reads at twin keys.
* Volume, 3,916 generated programs: programs that lose an entry: NPRN 1,434, NPRN-ALL 2,215, ON 1,620, NOPR 1,548. No
  arm gains an entry or ends later than OFF. 992 of 1,002 traced NPRN losses first differ at the B4 hand-off.
* The earlier test sets were too shallow (no NPRN loss with a sink of 3 or fewer fields).

Consequences:

1. The caller's MAY-form read of a callee D row below its leaf is necessary in general, from any run, at PJ-only and at
   twin keys. NPRN, NOPR, ON and "D rows only at PJ-only keys" are not sound against OFF.
2. ON (the 11 Dec decision, PJ and PR off from run 4) loses 1,620 of 3,916 programs.
3. So the R1 growth that comes from this read is a cost of the current demand representation, not a removable extra.


## 18. KDX on the S1 corpus: not transitive enough

Data: `r1/reset/s1/kdx.md`; branch `proto/s1-kdx-20261217` (`2a7817f7b`). OFF and ON re-run on that tree: equal to S1.

| KDX vs OFF (3,916 programs) | lost an entry | gained | end earlier | end later | run limit |
| --- | --- | --- | --- | --- | --- |
| count | 725 (D 660, R 62, gen 3) | 0 | 221 | 35 (+2 runs, equal report) | 0 |

* CEX1-CEX3 and families M, T, MT, Z: equal to OFF. Every KDX loss is also an ON loss.
* First difference of all 725 losses: the B4 hand-off. Class P (605): the late OFF body at the PJ key starts methods
  below the callee and gives them hand-off pairs; KD keeps only the callee's own pair (smallest case
  `D0_f_k_gqh_fh_o0`: w loses `(a0.k.[any] <- ret.g.q.*)`; in F5 only k and m start). Class N (120): the late OFF body
  writes an N record of the callee that F5 reads as a view; KDX has none, and w never starts.
* R1: KDX starts = OFF starts in every run (deep 2,948 over runs 4-15); every kept row is dropped by KD-T (all KD keys
  are start keys).
* Side observation (all arms, run 1, not a late-run effect): `m(x) { ret = x }`, `root { x1 = m(v); x2 = v }`, source
  v, sink x2: no report in OFF, ON or KDX. Not investigated.

The user's direction says "keep demand edges, transitively for all callees". Class P is that gap. Next: an ablation
(keep the input pairs of every method below the callee, over-approximate) and a paper check of the precise form (a
hand-off pair carries the pairs of the callee rows that made its D row; the keep follows them).

## 19. Transitive keep: KDX-TC restores every loss; the lineage form fits

Data: `r1/reset/s1/kdx-tc.md`; branch `proto/s1-kdx-tc-20261217` (`1ac0135c3`; ablation switch `OPENTAINT_S1_KD_TC=1`:
at each KD keep, also keep every input pair of each method reachable from the callee in the call graph).

| Arm vs OFF (3,916 programs) | lost | gained | end later (+2 runs, equal report) | run limit |
| --- | --- | --- | --- | --- |
| KDX | 725 | 0 | 35 | 50 |
| KDX-TC | 0 | 0 | 53 | 51 (= OFF) |

* CEX1-3, ES-S5 (1,759 programs, 0 differences from OFF), WordChunkGapSearchTest: as OFF. Acyclic: 2-4 runs earlier
  than OFF. R1: the start sets equal OFF in every run (KD-T drops every kept row there).
* Class N comes back by another path: the kept pair of the method below lets its F5 forward body run again (OFF reads
  the B4 record as a view instead).
* Later ends (53): the kept row takes its exit from the F3 pair (2 fields); OFF's PJ row has the B4 exit (3 fields).
* Lineage (paper check with the read prints, all 725 programs): each of the 967 needed pairs of a method below the
  callee has a chain `callee pair <- callee F3 D row <- ROW or PR read of the method's D row at a call <- method pair`
  to a pair that KD kept (up to 2 reads deep; no VIEW link). All 1,311 KD-TC rows that survive KD-T have such a chain.
  So the precise form is: a hand-off pair carries the pairs of the rows that contributed to its D row; KD keep follows
  them transitively. The engine does not record contributors today; this check is necessary evidence, not a proof.

The call-graph closure of KDX-TC is an ablation only (on a project it keeps far too much). The candidate rule is
KDL = KDX + contributor lineage (not built).

## 20. KDL (start-level lineage) and the first KDX project launch

KDL (`r1/reset/s1/kdl.md`; branch `proto/s1-kdl-20261217`, `fdd91d8c4`, +74/-15 main lines): each start records the
callee starts whose D rows it read (ROW or PR); the links of run r go to run r+1; a KD keep follows them transitively.

* KDL loses 12 of 3,916 programs (KDX-TC 0). Cause, one in all 12: a pair that came from a kept row has no start in the
  run that made it, so that run records no links for it, and the next keep stops there (example
  `D0_f_kqh_gq_fh_o2_exact`: F5 keeps k `(a0.k.q.[any] <- ret.f.h.*)`; B4 had no start (k, `ret.f.h`)).
* Everything else equals KDX-TC (R1, ES-S5, g-tests, acyclic). Link memory: at most 706 starts / 1,986 links (R1 no
  route, run 14).
* KDL-C (links also on kept rows, start level) restores the 12 and equals KDX-TC everywhere, but its links grow (R1:
  590,786 at run 14): start-level links on kept rows are a cross product.

Stirling-PDF, KDX (`r1/reset/projects/kdx/`): F11 RUN_LIMIT, 33 C + 3 P (all 36), F7 5.21 s (no KI1 stall), driver
779.25 s at a mean load of 15.0 (ON: 665-681 s at 11.6-12.6; PJ/PR/K8: 748.12 s), B6 542 s.

Design guide rule 7 check: the KD line now has KD keep, the dual kind, KD-T, the transitive keep, and the lineage. Each
step restored measured recall; none repaired an earlier repair's defect except KDL-C. Before more lineage machinery,
rule 10 asks for the trivial alternative: KDX-TC (call-graph closure, no lineage) on the projects. If its cost is
acceptable there, no lineage is needed.

## 21. KDX on the projects and the full dataflow suite

Data: `r1/reset/projects/kdx/README.md` (tree `proto/kdx-proj-20261217`, `cff8435e8`; the four KDX switches checked in
each JVM). One launch per project.

| Project | KDX | ON | OFF / PJ/PR/K8 |
| --- | --- | --- | --- |
| OWASP | F7 no demand, 2,633 C, 189.05 s; B4 8.37 s | 175.99 s; B4 2.44 s | 173.66-202.47 s; B4 2.31-2.72 s |
| Stirling-PDF | F11, 33 C + 3 P, 779.25 s (mean load 15.0); B6 542 s | F11, 665-681 s (load 11.6-12.6); B6 466 s | OFF F7 TIMEOUT (16 Dec); PJ/PR/K8 F11 748.12 s (11 Dec) |
| Conductor | B6 TIMEOUT, 7 C, B4 242.08 s | B4 217.77 s | OFF B4 327.61 s |

* Findings equal on all three projects. No KI1 stall. Memory: no difference above launch noise.
* OWASP B4: the frontier is equal in all arms, but KDX B4 takes 3x longer (the keep and read cost; no frontier change).
* Late demand edges on Stirling-PDF: F11 3,616 (ON 2,975, PJ/PR/K8 6,743).
* Full dataflow suite (3,182 tests): 21 failures, none only in KDX; the 5 ON recall losses pass; R1 deep as OFF;
  PjAcyclicEndVariants: 8 end pins fail, every one an earlier end with an equal report.

## 22. S3 result: the real volume of late PJ starts

Data: `r1/reset/s3/README.md`; census branch `proto/s3-pj-census-20261217`. Six census launches of OFF (OWASP 1,
Stirling-PDF 3, Conductor 2); ends and SARIF equal to the OFF control, except one Stirling-PDF launch that did not stall.

* OWASP: no PJ visit in runs 4-7.
* Most late PJ keys are twins (a non-PJ cell makes the same start; PJ adds no work): Stirling-PDF 885 of 927,
  Conductor 701-716 of 949-964.
* PJ-only starts at method level, runs >= 4: Stirling-PDF 17 and 42 (with an N row 7 and 10), Conductor 248 (with an
  N row 33, only D rows 90, no row 125).
* Their share of late work: 0.08-1.0 % of the steps at method level; with PJ-only loop starts 6.3 % (Stirling-PDF) and
  1.6 % (Conductor); with the work they cause 1.8-7.4 % (one run 12.8 %). Hand-off pairs only from PJ-only origins:
  2.2-2.5 % (Stirling-PDF), 5.1 % (Conductor). Conductor B6 at the deadline: 27.6-36.7 % of the nodes exist only
  because of late PJ (21.7-27.0 % of the loop replay time).
* KI1: the stalling starts are real (no PJ start on their path; `decodeMimeHeader` loop 2:80 from the ZERO start of
  `EmlToPdf#convertEmlToHtml`); 83 % of the stalled replay's record reads (98 % of its read time) come from records
  that do not depend on late PJ. One launch with late PJ did not stall. Count so far: with late PJ 7 of 8 launches
  stall; without late PJ (ON 2, KDX 1, 15 Dec 1) 0 of 4. The association is strong; the mechanism is not shown.

So on the reference projects, late PJ-only analysis is a small part of the late work (except Conductor B6), but it is
associated with KI1.

## 23. KDX-TC on the projects: the call-graph closure keeps too much

Data: `r1/reset/projects/kdxtc/README.md` (tree `proto/kdxtc-proj-20261217`, `2a729ad16`). One measurement launch and
one trace launch per project.

* Stirling-PDF: the measurement launch stalls in F7 (TIMEOUT, 33 C; KI1 signature); the trace launch completes (F11,
  all 36, 692.76 s). The closure brings back the F7 start keys `AuthController#buildUserResponse(User)` and
  `TeamController#addUserToTeam(Long, Long)`: they are in all 6 stalled launches of all arms and in none of the 3 ON/KDX
  launches (2 launches with them complete). Correlation only.
* Conductor: B4 KD keeps 220 rows, the closure 20,019 (7,471 survive KD-T, in 131 methods); F5 16,668 (4,059 survive).
  Demand keys after F5: 286 (KDX 196, ON 192, OFF 219). F5 takes 86.07 s (other arms 36.76-48.75 s).
* OWASP: KD keeps no row (no PJ visit after run 3). The earlier KDX OWASP B4 time (8.37 s) is not KD work; KDX-TC B4
  takes 3.45 s; cause unknown.

The trivial alternative fails its cost gate on Conductor. A transitive keep must follow real derivation links.

## 24. Where the round stands (17 Dec)

1. NPRN is not sound (§17, CEX1). The caller's MAY-form read of a callee D row below its leaf is necessary in general,
   in any run and at any key. ON, NOPR, NPRN lose 1,548-1,620 of 3,916 corpus programs.
2. Late PJ-only analysis is a small part of the late work on the projects (§22: 0.08-7.4 % of late steps; most late PJ
   keys are twins; OWASP none), but it is associated with KI1 (with late PJ 7 of 8 Stirling launches stall, without 0
   of 4; KDX-TC 1 of 2).
3. An analysis-free replacement works for recall: keep the callee's input pair with the dual kind, the caller reads it
   once, KD-T drains at the hand-off (KDX), and the keep is transitive (KDX-TC: 0 of 3,916 lost). The transitive part
   needs derivation links: the call-graph closure keeps too much (§23); start-level read links (KDL) miss kept pairs
   (12 lost); carrying start-level links to kept rows (KDL-C) is exact on the tests but stores a cross product.
4. The R1 deep growth is not a late-PJ effect: every recall-safe arm (OFF, KDX, KDX-TC, KDL) has 1,184 pairs at run 14.
   It comes from the necessary caller read (item 1). Bounding it needs another demand representation.
5. Design guide rule 7: the KD line has grown (keep, dual kind, KD-T, transitive keep, lineage, carry). The next fix
   (KDL-C with origin pointers instead of stored cross-product links) would be a repair of a repair. Stop and decide.
