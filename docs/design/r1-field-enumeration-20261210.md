# R1: field enumeration of the PJ demand in recursion (campaign)

Status: RUNNING, 10 Dec 2026. Branch of the campaign: `proto/r1-20261210` (from the landing arm `proto/pj-y1r-20261210`).
Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/`. Process: `spec/design-guide.md`.

## 1. Problem

Spec `spec/summary-application.md` §6.1. In a recursive method whose sink side reads k branch fields (`f`, `g`), the
demand entries are the words over `{f, g}`: `ret.f.g.f`, `ret.g.g.f`, ... PJ gives one start for each entry below an
added fact (cell PJ8), and each start hands off its own pairs. So the pair count is about k^d at depth d.

| Measured (synthetic, k = 2) | Head (EA1 + IA) | Landing arm (PJ + PR + K8) |
| --- | --- | --- |
| demand pairs at runs 6, 10, 14, 18 | 9-28, a period-4 cycle, depth at most 3 | 72, 440, 1,930, 8,230 |
| deep true routes (recursion gap search) | 7 of 11 confirmed | 11 of 11 confirmed |

The head is small only because its IA4 cycle cuts the depth back, and that cycle loses deep true routes. Data:
`sapp-20261208/dtests/wordchunk/README.md` §7, §8.

## 2. The key observation (user, 10 Dec)

The only goal of PJ is to keep the demand edge for the later runs, where the demand can be refined. A PJ start does
not need to analyze each entry separately. It must keep what the next run needs from the call (N1 a callee pair, N2 a
callee record, N3 a caller pair; `spec/pj-pr.md` §1) so that a later run can refine it.

## 3. Properties to keep (design guide rule 8)

| # | Property |
| --- | --- |
| P1 | reports (confirmed and provisional) equal to the landing arm: suites, recall tests (M1-M7s, E2V1), the T1 battery, SappGen, the gap-search sets (`PjAcyclicEndVariantsTest`, `WordChunkGapSearchTest`, `DtestEss5Test`, `DtestK1FixedTest`), OWASP, Conductor; Stirling-PDF under KI1 |
| P2 | the R1 test: the demand pairs per run grow at most linearly in the run |
| P3 | the deep routes that PJ gains stay confirmed (WordChunk long shared-word, g2, g3, g4, g8) |
| P4 | the memory rules: no new flag or guard bit; no scope switch ("in recursion turn X off"); keep the FL+1 caps; no cover beyond SA; serve every source/sink pair |

## 4. Hypotheses

| # | Hypothesis | Test |
| --- | --- | --- |
| H1 | PJ8 creates the multiplication: one start for each entry, and each start hands off pairs with its own exit, so the next run gets the children of every entry | count per run: entries, PJ starts per added fact, pairs per start |
| H2 | the entry set is a word set also without PJ; the head's IA4 cycle only hid it | the head with IA off; the head with EA1 and IA off; the R1 test on each |
| H3 | the growth is in the hand-off exits, not in the starts: an exit that keeps the old entry keeps the demand edge and stops the multiplication | ablation of the PJ hand-off exit |
| H4 | the same class occurs on the projects (a real trace) | census of the landing arm on OWASP, Stirling-PDF, Conductor |

## 5. Plan

| Step | Content | Design guide |
| --- | --- | --- |
| S0 | the R1 test (`PjRecursionFieldEnumerationTest`): pairs bounded linearly, the deep route confirmed; it fails now on the landing arm | — |
| S1 | real trace: census of the PJ fan-out and the demand growth per method and run on the projects | rule 1, 5 |
| S2 | mechanism: trace the R1 test; ablations for H1-H3 | rule 3.1 |
| S3 | design from the key observation; one native prototype per option; measure P1-P3 | rules 3-6 |
| S4 | review against the code; the trivial alternative (a constant cap on PJ starts per added fact; EA1 back) | rule 10 |
| S5 | decision (WI), spec text, Lean | rules 11-13 |

## 6. Directions to test (not decided)

| # | Direction | Idea |
| --- | --- | --- |
| C1 | one demand-keeping start per added fact and callee | the join of the projections of the entries below the added fact |
| C2 | one start per first field below the added fact | at most k starts per added fact, not k^d |
| C3 | the PJ hand-off keeps the old demand edge | a D row of a PJ start hands off the old entry as its exit, so PJ keeps the pair and does not refine it; refinement comes only from other starts |
| C0 | trivial alternative | a constant cap on PJ starts per added fact; EA1 back |

## 7. Results

### 7.1 S0: the R1 test (DONE)

`PjRecursionFieldEnumerationTest`, `proto/r1-20261210` `28b2661b0` (a known-failing reproduction). Data:
`sapp-20261208/r1/test/README.md`.

```
main()    { x = source(); y = writer(x); z = reader(y); sink(z) }
writer(a) { ret.1 = a } | { n = writer(a); ret.2 = n } | { n = writer(a); ret.3 = n }
reader(a) { ret = a.B } | { ret = reader(a.2) } | { ret = reader(a.3) }
```

"R1 no route": `B = 2`. "R1 deep route": `B = 2.2.2.2.2.2.1` (one true route of depth 7). Run limit 15, no adapter.
Asserts: (a) pairs(r) <= 30 + 6r (3 methods, at most one new pair per branch field per run, plus a constant of the
head size); (b) the deep route is confirmed, the no-route test has 0 confirmed; (c) no wall timeout.

| Test | Arm | r6 | r8 | r10 | r12 | r14 | (a) | (b) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| no route | landing | 86 | 159 | 419 | 717 | 1,828 | FAIL | PASS |
| deep route | landing | 60 | 88 | 272 | 400 | 1,184 | FAIL | PASS (F run 11) |
| no route | head | 9 | 21 | 9 | 21 | 9 | PASS | PASS |
| deep route | head | 9 | 19 | 9 | 19 | 9 | PASS | FAIL |
| bound | | 66 | 78 | 90 | 102 | 114 | | |

The campaign branch also carries the gap-search tests and re-pins of the test-change study (`06eb17e86`).

### 7.2 S1-S2 (RUNNING)

S1 census on the projects; S2 mechanism trace (`r1/mech`) and ablations H1-H3, C0 (`r1/abl`).
