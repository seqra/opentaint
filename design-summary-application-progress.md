# Design progress: summary application (PJ, PR, K8)

Design guide rule 14. This file tracks the ideas, measurements, prototypes and decisions of the design session
"summary application" (8-17 Dec 2026, branch `saloed/bidirectional`). Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/`.

## Current state (17 Dec 2026)

| Item | State |
| --- | --- |
| Spec | [spec/summary-application.md](spec/summary-application.md) rev 2 (`f723e17e9`): PJ + PR + K8 in every restricted run |
| Implementation proposal | [spec/summary-application-implementation.md](spec/summary-application-implementation.md) rev 2: L1-L7, D1-D8 removal, tests T1-T15, steps, gate C1-C6 |
| Lean | `spec/lean/ApSpec/{PjPr,PjPrOps,SappExamples,SappImpl}.lean`; `lake build` passes, `propext`/`Quot.sound` only |
| Open for the user | whether to fold the read-role simplification (idea RR1 below) into the landing |
| Next | the landing commit, on the user's go (steps 1-6 of the proposal) |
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
| RR1: remove `SummaryReadRole`. Code read (17 Dec): no code tells CURRENT from SAVED_DIRECT; the only bit is "a STAR leaf may read a premise strictly below it" (SAVED_OPPOSITE). That read exists twice: the role form (views, K8 at 3 record sites) and the MAY form (PR, `projectedParts`); Lean `pr_eq_may_form` and `PrLawTest` say they are equal. RR1 keeps the MAY form only: one helper, one per-source predicate (records yes, except the pending lane and the SA3 cover; views yes; run rows and targets only on PJ links; saved targets no) | proposed to the user, 17 Dec; not built. Check: suites, a role-form vs MAY-form differential on the generated programs, the 3 projects (the engine has known order dependence) |
| FT1: remove the dead `[any]` witness and cursor part of `FrozenDemandTrie` (`witnesses`, `precisionCursors`, `AnyDemandCursor`, `EntryPrecisionView`, `LoopPrecisionCursor`): `LoopRestrictionSession` keeps `precision` and never calls it; `certifiedFirstBudget` returns null | found 17 Dec; outside this landing; no result change possible |

## Ideas not taken

| Idea | Why not |
| --- | --- |
| NPRN (PR reads N rows only from run 4) | not sound: CEX1 |
| KD family (keep pairs without a late analysis) | loses reports (not transitive) or costs too much |
| LB1 (D EXACT loop start becomes STAR) | hides KI1, does not fix the core gap |
| complete PJ links in the run-2 static completion (D-1 (b)) | user chose (a), 17 Dec: not measured, no reference instance |

## Log

* 17 Dec: user questions on the read roles, `FrozenDemandTrie` and new stores: ideas RR1, FT1; the only new store of
  the landing is the PJ link map (per caller, per run).
* 17 Dec: proposal rev 2: the user decided D-1 (a), D-2 and D-3 (rename).
* 17 Dec: implementation proposal rev 1; `SappImpl.lean` (IP1-IP5); spec §4, §10, §11 updated for C11 and the link
  key; gap D-1 found by a code read of `StaticEntryLookup.search`.
* 17 Dec: spec rev 2 and its review fixes (`ec11dc905`, `f723e17e9`).
* 16-17 Dec: the R1 reset round (`docs/design/r1-keep-reset-20261216.md`).
* 8-10 Dec: the strategy campaign and the landing arm (`docs/design/summary-application-strategy-20261208.md`).
