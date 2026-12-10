# The dataflow test changes of the landing set (PJ + PR + K8)

Status: DONE, 10 Dec 2026. No unexpected gap: every change is expected (E) or a sound gain (G); no probe lost a
confirmed finding. Open for the user: risk R1 (§4) and the landing gate (§8). Spec: `spec/summary-application.md` (§7 listed five PJ test
changes as OPEN). Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/dtests/` (one README per topic).

Question (user, 10 Dec): explain each dataflow test change, so that the design has no unexpected gap.

## 1. The landing arm and its suites

The earlier suites ran on PJ + PR alone, or with an older K8 form (a MAY-form read at calls only, no exclusion check).
The landing arm is now built: `proto/pj-y1r-20261210` (`b9b525623`) = PJ + PR + the role-form K8 of the spec at the
three record read sites; the pending lane keeps `CURRENT`; the SA cover replays keep `SAVED_DIRECT` (`dtests/pjy1r`).

| Suite | Landing arm | Head | PJ + PR | K8 alone (`Y1R`) |
| --- | --- | --- | --- | --- |
| dataflow | 3,069 tests, 8 failures | 3,055, 0 | 3,068, 5 | 3,090, 3 |
| jvm | 474, 0 | 474, 0 | 474, 0 | 474, 0 |
| root | 835, 20 (the 20 of the clean head; the 2 T1 broad tests pass) | 824, 22 | 835, 22 | 824, 20 |
| rule suite | OK 786, FP 0, FN 0; SARIF equal to PJ | OK 786 | OK 786 | OK 786 |

The 8 failures are the 5 PJ changes (§2) and the 3 K8 re-pins of the spec (2 `OrdinaryAlignmentSoundnessTest`: the
old missed witness is found; 1 `NestedSavedReplayCycleComponentsTest`: a record is read from above in the loop
observation, the result is D). Each has the same message and assert line as in its reference arm. No new failure. The
printed output of the passing tests is equal, except two wall-clock tests whose run at the 30 s wall moves with the
host load (an A/B on one build gives the same range with K8 off and on).

## 2. The five PJ changes

| Test | Head | Landing arm | Mechanism | Verdict |
| --- | --- | --- | --- | --- |
| `AcyclicTerminationBaselineTest.nestedSavedReplay` | RUN_LIMIT run 101; 16 D edges per F run from run 6; 1 confirmed | NO_DEMAND_EDGE run 19; 1 confirmed, 0 provisional | the head cycles in ACYCLIC code: IA1/IA3 keep a shallow STAR start under the pair of a deeper entry, the NZ5c budget of the shallow exit cuts the result back, and IA4 gives the shallow pair again. EA1 alone and IA alone each keep the cycle; with both off the test ends at run 13. PJ moves the demand one field deeper per B/F pair and ends after the deepest path `f^7.g`. Every head N row is a PJ N row | **E**, and a fix of the acyclic requirement |
| `RepeatedDemandHiddenRenameTest` | helper D edges at runs 3 and 5: 3 and 3 (4 and 7 with the rename) | 2 and 3 (3 and 3 with the rename) | the dropped edge is `helper: arg.* → ret.bytes.[wo-any]` D in F run 3, an IA1 row (the start `arg.*` under the deeper entry `arg.bytes`); EA1 never fires here. Neither sink reads `ret.bytes`; the U sink comes at run 11 in both | **E** |
| `AnyKindKeyRuleProgramTest` K1 | K1 fires | no row of `m` at `ret`, no K1 | the seeded run-3 demand gives `m(x) { ret = x.g; }` only the entry `x.f`. Only the EA1 start `x.*` read `x.g`, outside the entry. A whole driver run never makes this entry: backward run 2 gives the N record `ret.* → x.g.*` and the entry `a.g` of the caller, and the sink is confirmed in run 3 on every arm (25 whole-run variants, reports equal) | **E**: a defect of the test program |
| WordChunk "long shared-word ... unaffected by the certificate" | wall, 0 confirmed | NO_DEMAND_EDGE run 15, 1 confirmed | the route `x.$(T)` → `writer` (3 recursions) → `y.2.2.2.2.2.2.1` → `reader` → `z` → sink is true (`expected = true`). It becomes N in F run 11; each step is a real program step; no PR or K8 read is in the N chain (both give only D). The head misses it through the IA4 cycle: the EA1 exit `ret.*` gives the budget 1, and the writer depth never passes 4 (the route needs 6). The end at run 15 is the test adapter (it removes the pair of the confirmed sink), not the engine | **G** (a sound recall gain), **E** for the end |
| WordChunk "long shared-word ... same pre-existing diagnostic" | RUN_LIMIT 101, 0 confirmed | RUN_LIMIT 101, 1 confirmed | the same route, no adapter: no natural end; the depth grows to 52 at run 100 with 5-6 pairs | **G** |

Gap search (test first; no variant may lose a confirmed finding):

| Topic | Variants | Result |
| --- | --- | --- |
| nested replay, rename | 14 + 6 (with and without the cut) | confirmed equal. Two head provisional entries go (nv2, nv14): the head has them only because it stops at the run limit, and neither program has a route to the sink |
| K1 and EA1/PJ cells | 25 whole driver runs (EA1 or PJ acts in 16) | reports equal on head, PJ, PJ + old K8 |
| recursion | 11 (`WordChunkGapSearchTest`) | the head confirms 7, PJ 11 (g2, g3, g4, g8 are deeper true routes); PJ ends naturally in g10, g11 |

## 3. Other changed behavior (tests pass)

| Test | Head | Landing arm | Verdict |
| --- | --- | --- | --- |
| WordChunk "two sided recursive writer diagnostic" | RUN_LIMIT 101, 0 | 30 s wall near run 55-67, 0 | E: the PJ entry grows one field per B/F pair (no repeat) |
| RecursiveWrapper "mutual recursion ... without the adapter" | RUN_LIMIT 101, 1 | the same; the entry depth = run / 2 | E (the name "repeats demand" is now wrong) |
| five WordChunk baselines | RUN_LIMIT 101 | 30 s wall at run 18 or 22, the head confirmed counts | E, with the cost risk R1 (§4) |

## 4. Risk R1: demand growth in recursion with several branch fields

* Mechanism: in a recursive method whose sink side reads k different branch fields, the demand entries are the words
  over those fields. PJ gives one start for each entry (PJ8), and each start hands off its own pairs, so the pair
  count is about k^d at depth d. The head gave one EA1 start for each added fact, and its IA4 cycle cut the depth back
  (at most 28 pairs in these tests; it also lost the deeper routes).
* Measured (synthetic, k = 2): 72, 440, 1,930, 8,230 pairs at runs 6, 10, 14, 18; a B run 10-18 s at runs 18-22;
  test JVM heap up to 820 MB against 330 MB.
* Bound: the field-limit schedule only. In production the run limit keeps d near 5, so about k^5 pairs per recursive
  chain.
* Not seen on the projects: OWASP and Conductor equal, Conductor runs 3-5 faster. No census of PJ starts in recursive
  methods with several branch fields was made.
* This is not a recall or precision change. It is the same class as KI1 (an enumeration of deep entries), at calls in
  recursion and not at a loop boundary.

## 5. ES-S5 under PJ: no loss

At an `[ro-any]` entry `x.f.[ro-any]` below the added fact `x.*`, the head gave the EA1 STAR start `x.*/∅`; PJ gives the
`$` start `x.f.$`. ES-S5 (any-kinds.md §4.1, GAP B23) is a known gap of a `$` start at an `ro` entry: a consumer flow
below `x` that no producer leaf has. Probe `dtests/ess5`, `proto/dtest-ess5-20261210` `e345bc715` (`DtestEss5Test`).

* 1,746 generated whole-driver programs (FLOW and TAINT, B and F, exclusions off the route, deeper entries, two
  callees, may passes, deep sources): the same report on the head, PJ and the landing arm (4,571 confirmed, 542
  provisional entries; 634 programs with no finding). PJ changes the starts in 301 programs, and gives a `$` start that
  the head does not give in 156 of them. The landing arm gives the same starts and reports as PJ.
* Two programs end earlier with the same report (gen199: run 7 → 5; gen364: run 5 → 3).
* B23 part (1) is answered by code read: the ESE5 producer does not occur. A record read as a row is always `wo` or
  `rw` (a must-record view is `wo`, `Reference.kt:95-117`; every other view `rw`, `Reference.kt:12`; `callKind` gives a
  `wo` row only `wo` or `rw`, `EdgeApplication.kt:268-276`; `moveKind` gives `ro` only for moved derivations). So no
  producer `ro` leaf misses a derivation.
* What serves the flow under PJ: a flow that is not moved has its own leaf at its read address, and the `$` start there
  runs the read with the exact fact; the moved part above the entry is an N row, not an entry; at field limits 1 and 2
  the cut leaves are `rw`, and an `rw` entry keeps a STAR start; PR lets the STAR caller fact read the rows of the PJ
  start.
* The probe found that the call helper of the K1 whole-run families G and H does not touch the callee formal in
  BIND_IN, so in B the callee results of `x` appear as the caller's own `x`. The re-pinned K1 test (a seeded F run) is
  not affected. The G and H families are re-run with the fixed helper (§5.1).

### 5.1 K1 families with the fixed helper

`DtestK1FixedTest` (`proto/dtest-ess5-20261210` `c7ea20af3`): 19 cases (G1-G5, H1-H3k), with the fixed helper and with
the old helper.

* The confirmed and provisional entries and the end run are equal on the head, PJ and the landing arm.
* In every H case `m` gets the B entry `ret.*/∅ → x.g.[wo-any]` D in run 2. With a may pass, `x` or `k`, it also gets
  the N record `ret.*/∅ → x.g.q.*/∅` (run 4 on PJ and the landing arm, run 6 on the head). Every F start and link of
  `m` is at `x`, `x.g` or `x.k`, never at `x.f`. A whole run never makes the seeded-only entry of the old K1 test.
* The old helper gave the head a false row and start in H1x; with the fixed helper the head confirms sink `v` in run
  5 and PJ in run 3 (the same report).

## 6. Re-pins

| Test | New values | Branch |
| --- | --- | --- |
| `nestedSavedReplay` | `endsAt = 19`, target demand 0, 1 confirmed | `proto/dtest-term-20261210` `ddc6f55f0` |
| `RepeatedDemandHiddenRenameTest` | helper D edges 2 (3 with the rename) at run 3, 3 at run 5; the run-4 and run-6 guide pairs listed; the cut removes 2 helper origins; end NO_DEMAND_EDGE run 11. The name claims more than the test now shows (user decision) | the same |
| `AnyKindKeyRuleProgramTest` K1 | a new program `w(a) { b.f = a; r = m(b); }`, `m(x) { ret = x.f.g; }`, entry `x.[any]`: the starts of `m` are `{x.f.*/∅, x.$}`, the row `x.f.*/∅ → ret.[ro-any]` D, the must premise gets `r.[any-taint]/∅` N. Passes on head and PJ; fails with the key rule off | `proto/dtest-k1-20261210` `3ba2bf2d8` |
| WordChunk long shared-word (2 tests) | 1 confirmed; test 1 NO_DEMAND_EDGE run 15 with one adapter rewrite; test 2 RUN_LIMIT 101 | `proto/dtest-word-20261210` (`dtests/wordchunk` §9) |
| WordChunk writer diagnostic, 2 RecursiveWrapper names and comments | the values stay; the comments say growth, not a repeating store | the same |
| new tests | `PjAcyclicEndVariantsTest`, `WordChunkGapSearchTest` | the same branches |

## 7. Verdict

| Change | Verdict |
| --- | --- |
| `nestedSavedReplay` | E: the head cycle in acyclic code (EA1 + IA) goes; the acyclic requirement now holds here |
| `RepeatedDemandHiddenRenameTest` | E: one IA1 row goes; the report is equal |
| K1 | E: the test seeded an entry that a whole run never makes; re-pinned with a valid K1 program |
| WordChunk long shared-word (2) | G: a true route that the head loses in its IA4 cycle; the N chain has only real steps |
| recursion growth (passing tests) | E, with the cost risk R1 |
| K8 re-pins (3) | as the spec says |
| ES-S5 under PJ | no loss (1,746 programs); the ESE5 producer does not occur |

## 8. Open items (user decisions)

* R1: accept it as a known risk of the landing (like KI1), or measure it first (a census of PJ starts in recursive
  methods with several branch fields on the projects).
* `RepeatedDemandHiddenRenameTest`: its name says the guide repeats; with PJ it does not. Rename it, or change the
  program so that the guide repeats again.
* The landing gate of the spec (§7) is still open: one launch per project of the landing arm
  `proto/pj-y1r-20261210`.

## 9. Blind spots

* All probes are small fixtures: no loops in the recursion probes, no statics, aliases or cleaners; the K8 loop sites
  are exercised only by the suites.
* No project launch of the landing arm (PJ + PR + role-form K8 together). The spec gate (§7) still needs it.
* R1 is synthetic only.
* Inferences, not traced: why the head with IA off still cycles in `nestedSavedReplay`; that the SA cover hides the
  deeper D rows at the head in recursion; that the reader step of the new WordChunk route is a view read.
