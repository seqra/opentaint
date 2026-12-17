# Design progress: summary application (PJ, PR, K8)

Design guide rule 14. This file tracks the ideas, measurements, prototypes and decisions of the design session
"summary application" (8-17 Dec 2026, branch `saloed/bidirectional`). Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/`.

## Current state (17 Dec 2026)

| Item | State |
| --- | --- |
| Spec | [spec/summary-application.md](spec/summary-application.md) rev 3: PJ + PR + K8 in every restricted run, in the RR1 form (no read role) |
| Implementation proposal | [spec/summary-application-implementation.md](spec/summary-application-implementation.md) rev 3: L1-L8 (L8 = RR1), D1-D8 removal, tests T1-T17, steps 1-7, gate C1-C7; Part V: the removal plan R1-R7 of the code that the analysis never runs (a separate series after the landing) |
| Lean | `spec/lean/ApSpec/{PjPr,PjPrOps,SappExamples,SappImpl}.lean` (SappImpl IP1-IP6); `lake build` passes, `propext`/`Quot.sound` only |
| Open for the user | none |
| Next | the landing commit, on the user's go (steps 1-7 of the proposal); then the removal series R1-R8 |
| Separate issues | KI1 (Stirling-PDF regex loop stall, a core gap); R1 (demand growth in recursion, needs a demand-representation round) |

## Decisions

| Date | Decision | By |
| --- | --- | --- |
| 10 Dec | land PJ + PR + K8 (K8 in the role form Y1R) | user |
| 11 Dec | stop PJ and PR from run 4 (arm ON) | user; REVERSED 17 Dec |
| 16 Dec | the KEEP work of 11-16 Dec is untrusted; reset to the landing arm | user |
| 17 Dec | option B: keep PJ and PR in every run; KI1 and R1 are separate | user |
| 17 Dec | K8 as the constant role `SAVED_OPPOSITE` at the three record read sites | spec rev 2; PROVED (IP1) |
| 17 Dec | D-1 (a): keep the run-2 static completion links of the arm (links only for the visited pairs) | user |
| 17 Dec | D-2, D-3: rename `RepeatedDemandHiddenRenameTest` and three `OrdinaryAlignmentSoundnessTest` tests | user |
| 17 Dec | include RR1 in the landing (L8): one form of the read from above, `SummaryReadRole` removed | user |
| 17 Dec | plan the removal of the code that is never used, in the implementation proposal (Part V) | user |
| 17 Dec | D-4 (a): remove the diagnostics except `BIDI_RUN_START`, `BIDI_RUN_END`, the progress line (and the rule warnings); D-5 (a): remove GROUP, RUN_INDEX, `disableRun1Statics` (GROUP after a test triage); D-6 (a): move the test oracles and fixtures to `testFixtures` | user |

## Measurements (key results)

| What | Result | Data |
| --- | --- | --- |
| K8 alone (arm Y1R) | equal findings on OWASP, Conductor, Stirling-PDF; T1 recovered | `gate/README.md` |
| landing arm `b9b525623` | suites: only the planned re-pins; OWASP F7 2,633; Conductor 7, B6 starts at 434-485 s (head 774 s); Stirling-PDF KI1 stall in 4 of 6 launches | `dtests/pjy1r/`, `r1/reset/projects/` |
| late-run arms ON, NOPR, NPRN, NPRN-ALL, KDX | lose 725-2,215 of 3,916 generated programs | `r1/reset/s1/README.md` |
| KDX-TC, KDL-C | 0 lost, but 20,019 kept rows (Conductor B4) or 590,786 links | `r1/reset/s1/kdx-tc.md`, `kdl.md` |
| CEX1-CEX3 | the D-row PR read is needed in B4, at PJ-only and twin keys | `r1/reset/s1/` |

## Prototypes (none pushed)

| Branch | Content |
| --- | --- |
| `proto/pj-y1r-20261210` (`b9b525623`) | the landing arm: PJ + PR + K8 with diagnostics |
| `proto/keep-reset-20261216` | the trusted base after the reset: landing arm + R1 tests + one switch |
| `proto/{nopr,nprn,nprn-all}-20261216`, `proto/s1-*-20261217`, `proto/s2-family-s-20261217`, `proto/s3-pj-census-20261217` | the late-run arms, the counterexample tests, the census |
| `proto/dtest-{term,word,ess5,k1}-20261210` | the test branches that the landing ports |

## Ideas under review

| Idea | State |
| --- | --- |
| RR1: remove `SummaryReadRole`; every read from above is the read of the MAY form (`ApOps.mayInputs`): records (K8) at 3 sites, views at every site, PR on PJ links; SA3/SA4 cover records and saved targets do not read from above | INCLUDED (user, 17 Dec) as L8: spec rev 3, proposal rev 3 Part IV/C7, Lean IP6 (`readRecord_rr1`, `readView_rr1_code`). Per leaf PROVED; on a tree ASSUMED, check C7 (differential test on the role-form commit, S1 corpus step 4 vs 5, suites) |
| FT1: remove the dead `[any]` witness and cursor part of `FrozenDemandTrie` | in Part V as R2 (T1-T12) |
| Dead-code audit (17 Dec): ~5,000 of ~29,600 bidi main lines never run in production: ~3,000 diagnostics (520 always on: the Go CLI logs at INFO), ~1,100 test oracles/wrappers in main, ~400 production-constant paths (end facts, conjunctive edges, unchanged static initial, non-flow-backed stores, ...), ~110 unused, ~370 switch-only (GROUP, RUN_INDEX, disableRun1Statics) | proposal Part V, R1-R8 after the landing; D-4, D-5, D-6 decided (a); raw tables in `sapp-20261208/dead-code-20261217/` |

## Ideas not taken

| Idea | Why not |
| --- | --- |
| NPRN (PR reads N rows only from run 4) | not sound: CEX1 |
| KD family (keep pairs without a late analysis) | loses reports (not transitive) or costs too much |
| LB1 (D EXACT loop start becomes STAR) | hides KI1, does not fix the core gap |
| complete PJ links in the run-2 static completion (D-1 (b)) | user chose (a), 17 Dec: not measured, no reference instance |

## Log

* 17 Dec: the user decided D-4, D-5, D-6 (a) as recommended.
* 17 Dec: the user included RR1 and asked for a dead-code removal plan: spec rev 3, proposal rev 3 (Part IV RR1, Part
  V R1-R7, D-4..D-6), Lean IP6.
* 17 Dec: user questions on the read roles, `FrozenDemandTrie` and new stores: ideas RR1, FT1; the only new store of
  the landing is the PJ link map (per caller, per run).
* 17 Dec: proposal rev 2: the user decided D-1 (a), D-2 and D-3 (rename).
* 17 Dec: implementation proposal rev 1; `SappImpl.lean` (IP1-IP5); spec §4, §10, §11 updated for C11 and the link
  key; gap D-1 found by a code read of `StaticEntryLookup.search`.
* 17 Dec: spec rev 2 and its review fixes (`ec11dc905`, `f723e17e9`).
* 16-17 Dec: the R1 reset round (`docs/design/r1-keep-reset-20261216.md`).
* 8-10 Dec: the strategy campaign and the landing arm (`docs/design/summary-application-strategy-20261208.md`).
