# Summary application: when does a caller fact need a summary edge?

8 December 2026. Branch `saloed/bidirectional`, head engine `74d6b63a0` ([any] kinds landed). Follow
[design-guide.md](../../spec/design-guide.md) and [proof-guide.md](../../spec/proof-guide.md). This note is the plan and
the record of the campaign. It is a new work on top of `spec/pj-pr.md` rev 4 (PJ + PR); it does not change
`spec/any-kinds.md`.

Status: DONE (9 Dec). The rule is §9 rev 2 = `spec/pj-pr.md` rev 5 §3.6: the head reads plus D3 (K8 in the role form;
PASS) and D6 with PJ (blocked by the PJ stall, §8.4). Every skip rule fails (D7, D8 by tests; D9 by memory or no gain).

## 1. The question

User (8 Dec): "When we have a fact (caller) and a callee summary (record/current/whatever), how we should decide, do we
need to apply this summary edge or not? We need some sound approach with the minimal redundant summary applications.
Let's design PJ + some new summary application strategy." And: "if you think that something is required for summary
application soundness, write a code example (test) first, which can't be soundly handled without this property."

So the work has two outputs:

1. A decision rule `apply(c, s)` for a caller leaf `c` at a call and a summary edge `s` of any source. The rule must be
   sound (it keeps every source/sink pair; memory rule "serve every route") and must make as few redundant
   applications as possible. An application is redundant when another application of the same leaf at the same call
   gives a result that covers its result: the same or a larger region, the same or a stronger layer (N is stronger
   than D).
2. For each property that the rule needs for soundness: a test (a Java sample) that the analysis cannot handle soundly
   without the property. The test comes first.

## 2. The head (CURRENT) and PJ + PR

The full algorithm is in `spec/pj-pr.md` §3.5. In short, for one caller leaf `c` at a call of `m` in a restricted run
(`RunMethodCallServices.enterCallees`, `:336-370`):

| # | Source | When | Read (`selects`, `Summary.kt:34-140`) | Code |
| --- | --- | --- | --- | --- |
| A1 | same-direction records of `m` | every offer | `SAVED_DIRECT`: applicable part; inside part at the path | `replayPersistedSummaries`, `PersistedSummaryReplay.kt:22-31` |
| A2 | views of the opposite records | every offer | `SAVED_OPPOSITE`: applicable part; inside part, also from above | `PersistedSummaryReplay.kt:32-44` |
| A3 | saved targets (F) | every offer | `SAVED_DIRECT` | `RunMethodCallServices.kt:359-362` |
| A4 | C2 | every offer | — | `emitRestrictedInitials`, `:364`; no start: no subscription |
| A5 | rows and target rows of `m` in this run | when A4 gives a start | CURRENT: applicable part for a `*`-mark or STAR premise; inside part at the path | `SubscriptionManager`, `PublicationIndex.candidateMembers` (`:80-112`), `applySummary` `:404` |
| A6 | PR (PJ only): rows of the PJ starts of `c` | when A4 gives a PJ start | the CURRENT read of `mayForm(c)` | `spec/pj-pr.md` §3.1 |

Run 1 has no A1-A4 and no A6: the leaf subscribes at every call and reads every row by the run-1 read (the applicable
part of every premise, and the inside part at the path).

Words: the *applicable part* reads a premise at or above the leaf path; the *inside part at the path* reads a premise
at the leaf path; the *inside part from above* reads a premise strictly below the leaf path (a STAR leaf only for
`SAVED_OPPOSITE`, `allowStarInside`, `Summary.kt:128`).

## 3. The application classes

Each application at a call is one (caller leaf `c`, summary edge `s` with premise `j`). The census (§6) counts the
classes below; the ablation arms (§5) remove one class each.

| Dimension | Values |
| --- | --- |
| source | RUN (a row of this run), TGT (a target row of this run), REC (a same-direction record), SREC (a saved target), VIEW (an opposite record view) |
| position of `j` against `c` | ABOVE (`j` at a strict prefix of the leaf path: the applicable part), AT (the same path), BELOW (`j` strictly below the leaf: from above) |
| own | OWN: the key of `j` (after NZ1) is the key of a start that C2 gives `c` at this call; NONOWN: other; NOSTART: C2 gives `c` no start at this call |
| result | NEW: the result is not covered by a result of an OWN application of the same leaf at the same call; COVERED; SAME (equal) |

## 4. The candidate principle and its hypotheses

Candidate principle (OWN-FIRST, a hypothesis, not a decision):

* In the run, a leaf reads the rows of its own starts only: the starts that C2 gives it at this call (the leaf itself,
  a PJ start, a static carry), with the read of their position (ABOVE: applicable; AT; BELOW: PR). Reason: every start
  of a restricted run lies under an entry; an entry on the chain of `c` gives `c` its own start between `c` and the
  premise; that start covers the region of the deeper premise (the chain argument).
* Saved summaries (records, views) serve the parts of `c` that no own start of this run serves, at every position
  (also from above: this closes the 17 Nov prefix-return loss, rule R34 of the termination work, option (b) of D-E2).

Hypotheses and the known risks against them (each is a question for §5 and §6):

| # | Hypothesis | Risk against it |
| --- | --- | --- |
| H1 | RUN NONOWN BELOW (other starts below a STAR leaf) is redundant | none known; the head does not read it except by PR |
| H2 | RUN NONOWN AT (an exclusion or mark variant at the leaf path) is redundant when an own start is at the path | the variant can be the only row after a store cover |
| H3 | RUN NONOWN ABOVE (a broader start above the leaf) is redundant or only imprecise | LJ5 (`removeAlignedFlowCovered`) removes an own row when the specialized row of a provider at a prefix path gives it: then the provider row above is the only carrier (pj-pr.md B12). A broader row can also add an imprecise result: removing it is a precision change (memory rule "no unverified precision gains") |
| H4 | REC on a chain with an own start is redundant | a restricted start can be D (DS1) where the record is N: the record gives the N result (a confirmed finding) |
| H5 | VIEW on a chain with an own start is redundant | as H4 |
| H6 | REC BELOW a STAR leaf with no start is required (R7) | the 17 Nov trace is on a reference model; not re-run at the head |
| H7 | VIEW BELOW (from above) is required | no test shows it yet |
| H8 | PR (A6) is required with PJ | M1 (`spec/pj-pr.md` §5.1) |
| H9 | SREC BELOW a STAR leaf with no start is required | no example known |

## 5. Ablation arms and the soundness tests (test first)

Branch `proto/sapp-ablation-20261208` from `74d6b63a0`. Each arm is one system property `-Dopentaint.sapp.<arm>=true`
(proto only; the landed rule will have no flag). Each arm removes or adds one class. For each arm: the dataflow and jvm
suites (all included builds), and the list of failed tests with the reason of each failure.

| Arm | Change | Question |
| --- | --- | --- |
| X1 | skip RUN/TGT NONOWN (all positions) | OWN-FIRST in the run: which tests need a NONOWN row? |
| X1a | skip RUN/TGT NONOWN AT | H2 |
| X1b | skip RUN/TGT NONOWN ABOVE | H3 |
| X2 | skip REC/SREC when C2 gives the leaf a start at this call | H4 |
| X3 | skip VIEW when C2 gives the leaf a start at this call | H5 |
| X4 | no VIEW BELOW (`allowStarInside` off for `SAVED_OPPOSITE`) | H7 |
| Y1 | add REC BELOW for a STAR leaf: the CURRENT read of `mayForm(c)`, D | H6 (R34, D-E2 (b)) |

A failed test of an X arm is a test that the analysis cannot handle without that class: it is the evidence that the
class is required. When an X arm fails no test, the class is a candidate for removal: the census (§6) gives its volume
and its NEW results, and a new test must try to break the removal (design guide rule 10).

New tests (Java samples, `runBidiAcceptance`): T1 the prefix-return trace of
`docs/reports/bidirectional-prefix-return-soundness-gap-20261117.md` (H6); one test for each X arm that fails no
existing test, written to break the removal if a break exists.

## 6. The census (shadow mode)

Branch `proto/sapp-census-20261208` from `74d6b63a0`. Counters only, no change of results (design guide rule 4). Per
run and per project: the number of applications and of results in each class of §3; for each X arm, the applications
that the arm would skip and the results among them that are NEW. Projects: OWASP, Stirling-PDF, Conductor (one launch
each, under the projects lock; Conductor to its run limit or a time limit). This gives the trigger count of each class
(design guide rule 1) and the volume of each site (rule 5).

## 7. Plan

1. This note (PLAN).
2. In parallel: the ablation arms and the tests (§5); the census (§6); the PJ + PR prototype
   (`proto/ea1-pj-20261208`, `spec/pj-pr.md` §8 and §10).
3. The decision rule from the results of step 2: which classes are required (failed tests), which are redundant (no
   failed test, census NEW = 0 or only covered), which are imprecise (NEW results that a removal would drop).
4. The rule on top of the PJ prototype: shadow first, then active; the gates of the design guide rule 6 (confirmed
   findings equal to the baseline; time and memory not worse; one launch per project).
5. A reviewer attacks the rule against the code (rule 10); compare with the trivial alternative.
6. WI classification; then the spec text and the Lean proofs for each WI rule.

Campaign data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/`. Projects lock:
`/drive-testcomp/opentaint-go-rules/termination-next-20261119/.projects.lock` (one project launch at a time).

## 8. Results

### 8.2 The ablation suites and the tests (MEASURED)

Branch `proto/sapp-ablation-20261208` (`16b2024ac` arms, `675c9e8d6` T1, `75779cd73` tests, `cba9a47dd`, `1e3ba76b1`,
`08a9ee066`); data `sapp-20261208/ablation/README.md`. Baseline: dataflow 3,055/0, jvm 474/0, root JVM analysis tests
417 with 22 failures (20 fail at the clean head too; 2 are the T1 broad tests). New failures per arm; (B) = a behavior
change (a lost finding or N result), (P) = a pin of an internal mechanism.

| Arm | dataflow | jvm | root | (B) | (B) tests | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| X1 | +30 | 0 | 0 | 1 | K1 (`AnyKindKeyRuleProgramTest`): the must leaf loses `r.[any-taint]` N; it reads the row `x.* → ret.[ro-any]` D of another start at its own path | AT not OWN is required (H2 fails) |
| X1a | +24 | 0 | 0 | 1 | K1 | as X1 |
| X1b | 0 | 0 | 0 | 0 | — (fires twice on the hand-made programs) | no loss seen; census: imprecise results |
| X2 | +15 | 0 | 0 | 4 | `HistoricalFixedResidual` (a ZERO leaf), `LoopBlockDeepNoLeave`, `LoopMarkOrigin` nested (2) | records are required (H4 fails) |
| X3 | +7 | 0 | +1 | 6 | root `elementFlow`; `LoopBlockExitBoundaryFinding`; `LoopBlocksIntegration`; `StaticGroupProtocolHandoff` 2 → 1; `WordChunkWriteRead` (TIMEOUT at run 2,818; a confirmed finding becomes provisional) | views are required (H5 fails) |
| X4 | +10 | 0 | 0 | 1 | `OrdinaryAlignment` old case 165 (named observation) 1 → 0; new tests `x4Twice`, `x4TwiceAt`, 14 generated programs: `wrapG(wrapG(y))`, the inner callee has no demand, the view read from above is the only route | the view read from above is required (H7) |
| Y1 | +2 | 0 | −2 | 0 | T1 (4 tests) 0 → 1 confirmed; `OrdinaryAlignment` 165 broad (2 tests, they pin the old loss) 0 → 1 | the record read from above is required (H6) |

X1c (added after the first round: skip only RUN/TGT rows strictly BELOW the leaf that the leaf does not own; `3b5e5673a`,
attempts `e67007cd4`): dataflow +6, jvm 0, root 0; no (B) failure in the suites (5 program runs that end earlier or
give 2 more D results with the same report; 1 harness pin). Y1 + X1c = the sum of the two arms. **But the test-first
attempts break it** (`SappX1cBreakTest`, 4 of 14 engine tests, one forward restricted run each): a must leaf
`x.[any-taint]` reads the N STAR row of another start `x.a.*` strictly below it and gets the N fact `r1.a.[any-taint]`;
its own start gives only D. X1c keeps the D fact and loses the N fact. The aligned cover (LJ5) is not needed for the
break. The same shape at the leaf path is the K1 failure of X1a. An `[any]` leaf is not broken (a1-a4, c1): its read
from above gives D anyway. So the chain argument holds for the region but not for the layer: a start of another form
below the leaf can carry an N claim that the own start does not carry. A full iteration that loses a finding by this
shape is not shown; the projects show 0 uncovered BELOW results (the census counts a lost N with a D cover as
uncovered).

T1 (test first, `SummaryApplicationSoundnessTest`, the 17 Nov prefix-return program): at the head the broad
observation gets no confirmed finding (run 5, NO_DEMAND_EDGE), the named control gets 1. With Y1: 1 confirmed at
run 5. The one read: in B run 4 the STAR leaf `ret.*` of `keepF` reads the record `ret.f.* → arg0.f.*` (B run 2) in
its MAY form.

Break attempts: 25 hand-made tests and 386 generated programs (`SappGenTest`). Only X4 breaks. X2 and X3 fire in 246
generated programs with no change: their (B) failures come from the suites (ZERO leaves and loop blocks).

### 8.3 The PJ + PR prototype (MEASURED)

Branch `proto/ea1-pj-20261208` (`d443e881c` K1, K3-K6, K8 behind `OPENTAINT_PJ_K8`, counters; `88f9a46e3` M7;
`a159b57a3` tests); data `sapp-20261208/pj/README.md`.

* Recall: M1-M7s and E2V1 give the head end, run and confirmed count; the traces show the NEW columns of
  `spec/pj-pr.md` §5 and §6 (PR reads `a.h.[ro-any]` D in M1; the callee does not run again in run 3).
* Suites: dataflow 3,068 tests, 5 failures that the spec does not explain (`nestedSavedReplay` ends at run 19 in
  place of the run limit; K1 relies on the EA1 start reading outside the entry; `RepeatedDemandHiddenRename` one D
  edge fewer; two WordChunk pins: one more confirmed finding on a true route, one natural end); jvm 474/0; rule suite
  786 OK.
* Projects (one launch each, paired with the head): OWASP natural end run 7, the same 2,633 results and flows.
  Conductor: runs 3-5 24.9, 251.2, 51.1 s against 48.9, 393.6, 242.1 s at the head; time limit in run 6 as the head;
  7 results byte-identical. **Stirling-PDF: the gate fails**: forward run 7 stops making events after 10 s and hits
  the time limit (head run 7: 6.2 s); 33 results (`AdminLicenseController:337` goes; `UserController:753`, `:768`
  come after run 7 at the head). The profile is in the saved-record replay at loop boundaries
  (`MethodBlockRuntime.replaySaved` → `LocalRelationApplication.applyMatchedRecord`), not in the PR read. A diagnostic
  arm without PJ starts at loop boundaries gives the same stall. Diagnosis running (§8.4).
* Counters: P-6 (the K8 / Y1 case) only on Conductor run 5 (10 offers, 5 leaves, all P-6a: a PJ-start record).

### 8.4 The Stirling-PDF stall of PJ and the repeat census (MEASURED)

Data `sapp-20261208/pj/stall.md`; PJ branch `abf115ab5`..`bad1da45e`, head census branch
`proto/head-repeat-census-20261209`.

* The stall is one loop: `EmlProcessingUtils#decodeMimeHeader(String)`, the `while (matcher.find())` loop (block B2).
  PJ stalls in 5 of 6 launches. In run 7 the loop gets 82-85k `replaySaved` calls (head: 320) and 1.1M record and
  0.8M view applications in 4 min (head: about 2k each). Each offer is a delta (one leaf, 96% new on the link): no
  work repeats. The loop enumerates new EXACT `T91` leaves along the regex-model fields (`input`, `group`, `pattern`,
  `regex`, `bytes`, `content`) up to the field limit 6: 20-28k distinct leaves per link, still growing.
* The chain (runs 4-7): a PJ start `ret.content.*(T91)` in `generateEnhancedEmailHtml` (run 4) → a caller leaf
  `arg(0).content.*(T91)` → rows of `appendAttachmentsSection` with EXACT conclusions where the head has `[rw-any]` →
  EXACT demand entries (run 5) → EXACT starts that reach `decodeMimeHeader` → in run 7 three plain EXACT C2 starts
  `arg(0).$(T91)`, `arg(0).input.$(T91)`, `arg(0).group.$(T91)` (head: `[any-taint]` starts only). So PJ is more
  precise than EA1 (EA1 analyzed the whole region and widened to `[rw-any]`), and the precise EXACT paths feed an EXACT
  enumeration in a loop. This is not a summary application redundancy. No rule is proposed here (§10, open item).
* Repeats: an application repeats when the same (site, caller ref or link, record or view, selected packet) was
  applied earlier in the same run. Calls: A1 9-41%, A2 7-38%, A3 0% (Stirling-PDF and Conductor); every A1/A2 repeat
  is a part of a repeated call offer with the same packet. Loop boundaries: records 0-23%, views 8-54%.

### 8.5 The review of rev 1 (design guide rule 10)

Data `sapp-20261208/review/README.md`; branch `proto/sapp-review-20261209` (`194b010f7`: arms R0, R0E, Y1R; tests
`r1`, `r1b`, `r2`, `r3` in `SappX1cBreakTest`). Single test classes only.

* F1 (test): D9 with the census key loses findings at loop boundaries. `replaySaved` sends a view to the exit of its
  record; two records can give the same view with different exits. Arm R0: `LoopBlockBreakFindingTest` (break sink
  lost), `LoopBlocksIntegrationTest`, 2 `LoopMarkOriginServiceTest`. Arm R0E (key + exit port): 0 of 83 fail. The
  census rates for loop views count these cases.
* F2 (test): D8 is unsafe at the head. An EA1 start lies above its entry, and IA keeps its rows from outside the
  entry region. `r1`/`r1b`: the head gives `r1.[any](T)` D; X1c gives nothing, in both orders; `r2` (no other
  caller) gives nothing at the head too.
* F3 (policy test `r3`): in B run 2 at a TAINT STAR entry, the own start of an `[any]` leaf is `x.p.$(T)`, another
  caller gets `x.p.*(T)/{h}`. PJ does not change this cell.
* F4 (code): the Y1 MAY form drops the protection mask of the leaf; a role read keeps it (`retainProtection`).
* F5 (code): records are not complete: each is an N row of a restricted run, merged by LJ5; D rows are not saved.
* F6 (code): Y1 is not in the loop consumer observation; a D3 result in an SA cover would be promoted to N, a cover
  beyond SA.
* F7, F8, F9: other starts not under an entry give no new break; saved targets below a leaf need a row; the rest of
  the offer is idempotent (`emitAfter` dedup, `KaryJoin`, SA `reEmitted`).
* The cheapest form of D3 is Y1R: read same-direction records in the role `SAVED_OPPOSITE`. The role only changes the
  reads from above (`allowStarInside`, the ABOVE clauses `EdgeApplication.kt:323`, `:360`). T1 class: head 23/25,
  Y1 25/25, Y1R 25/25; the 83-test record set: Y1 and Y1R flip the same 2 pinned old-loss tests.

### 8.6 The gate of rev 2 (MEASURED)

Data `sapp-20261208/gate/README.md`; branch `proto/sapp-gate-20261209` (`61e15ef2e` for every Y1R and R0 run). One
launch per project; load 10.9-15.6; run-1 engine time within 1.2 s of the heads (load control). Head baseline:
dataflow 3,090/0 (with the 35 break tests), jvm 474/0, root 22 failures (20 at the clean head + the 2 T1 broad
tests), rule suite OK 786.

| Rule | Arm | Suites | OWASP | Stirling-PDF | Conductor | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| D3 | Y1R | dataflow 3 pins (2 `OrdinaryAlignment` old-loss pins, 1 `NestedSavedReplayCycleComponents` pin "a same-direction record is not read from above"; its Y1R result is D, equal to the opposite view result there), 0 behavior; root 20 (T1 broad recovered); jvm 0; rules OK 786 | 2,633 equal, time equal, 0 Y1R reads | 36 equal; time between the two heads; 605 call + 1,511 loop reads | 7 equal; runs 1-5 731 s (heads 770, 757); heap in the head range; 13,634 call + 8,599 loop reads | **PASS** |
| D9 | R0 (call memo + loop memo with the exit port) | 1 pin (`SelectedCallPolicyTest` counts saved replays), 0 behavior | equal, time equal | equal; RSS +300 MB | equal; runs 1-5 847 s (in the launch noise); heap after GC +0.7 to +1.16 GB in runs 4-6 | **FAIL** (memory) |
| D9 | R0C (call memo only) | 1 pin, 0 behavior | equal; time, memory in range | equal; RSS +90 MB | equal; runs 1-5 704 s (heads 770, 757, 744); memo about 45 MB | **PASS, no gain** (0.32 % CPU) |
| D8 | X1CM | 0 behavior before the review tests; `r1`, `r1b` (and the gate's `d2a`, `d2b`, `d4a`) break | - | - | - | **FAIL** |

* Y1R adds no project result: the gain shows only in the tests (T1, `OrdinaryAlignment` 165 broad).
* SA covers: the cover replay keeps `SAVED_DIRECT` and `CURRENT`, so the cover sets are the head's. A shadow that
  also computes each cover in the Y1R role finds 0 changed sets of 5 (root suite) and 0 of 230 (Stirling-PDF).
* R0 memo: up to 5.28 million entries in one run (Conductor run 6), 4.8 million of them at loop boundaries, with
  0.4-4 % loop repeats; about 200-350 B per entry by the heap. The time loss first seen (+10-12 % on Conductor runs
  1-5) is within the launch noise (a later head launch and the shadow arm R0CT: up to 17 % between launches); the
  memory loss stands (GC pauses 36 s against 23-24 s).
* R0C (call memo only, `e3356765e`): suites as R0 (1 pin); OWASP, Stirling-PDF and Conductor equal, time and memory in
  the head range; memo 0.34-0.73 million entries per run (about 45 MB); 8-41 % of the Conductor call offers skipped.
  The shadow arm R0CT times the repeated A1-A3 work: 14.4 s of 4,489 CPU s on Conductor (0.32 %). All A1-A3 work is
  1.7 % of the CPU on Conductor, 4.4 % on Stirling-PDF, 0.2 % on OWASP. PASS by rule 6, no gain.

### 8.1 The census (shadow mode, MEASURED)

Branch `proto/sapp-census-20261208` (`1200b0719`, `635a512b8`, `c2f7c2703`); data and the full tables:
`sapp-20261208/census/README.md`. One launch per project. The SARIF result sets are equal to the head on the three
projects (OWASP 2,633, Stirling-PDF 36, Conductor 7). The census adds 3-8% engine time in the restricted runs (one
launch each, at a higher load than the head launches).

Words: a result of a skipped application is *uncovered* when no kept application of the same leaf at the same site
gives it or a covering result (computed at the run end, 1 site in 16). This is an upper bound of the loss at the site;
it is not a route loss.

| Arm (what it would skip) | Uncovered results at calls / at loop boundaries: OWASP; Stirling-PDF; Conductor | Verdict |
| --- | --- | --- |
| X1 BELOW part: RUN rows strictly below the leaf that are not OWN | 0; 0; 0 (Conductor: 141k sampled leaf applications at calls) | H1 holds: redundant |
| X1a: RUN rows at the leaf path that are not OWN | 0/0; 0/0; 55/0 (21 differ only by the layer) | H2 almost holds |
| X1b: RUN rows above the leaf that are not OWN | 1/0; 12/0; 25k/338 | H3 fails: the only source of these results. In the examples the results are D facts on sibling fields of the leaf (the broader start above the leaf gives its whole region): imprecise, not redundant |
| X2: records when C2 gives the leaf a start | 1,119/932; 266/3,047; 7,437/1,179 | H4 fails. The run rows of the own start do not give what the records give: in the examples the record gives an unchanged-argument identity (N) that C5 does not admit for the own start |
| X3: views when C2 gives the leaf a start | 0/79; 376/351; 8,754/554 (7,881 differ only by the layer: the view gives N, the run gives D) | H5 fails |
| X4: views from above | 0/98; 99/0; 927/1 | H7 holds: required |
| Y1 / R7 trigger: a STAR leaf with no start and a same-direction record strictly below it, no record read at or above | 0; 0; 6 leaves in runs 4 and 6 (12 results each) | rare, real (design guide rule 1) |

What follows for the decision rule:

* The need of the caller is set by the demand of the caller after the call, not by the entries of the callee. C2 and
  C5 restrict the rows of the own start to the callee demand; records and views carry complete N rows (identities,
  N where the run gives D). So "OWN-FIRST" for saved summaries (H4, H5) is refuted.
* In the run, the rows of other starts below the leaf give nothing new (H1). The rows of other starts above the leaf
  give imprecise results on sibling fields (H3): their removal is a precision change, not a redundancy removal.

## 9. The decision rule (DRAFT rev 2, after the review)

The answer to the question of §1, per source and position. Words: a *saved summary* is a same-direction record, a
view of an opposite record, or a saved target; a *run row* is a row or a target row of this run.

Rev 2 changes rev 1 by the review (§8.5): D3 is now a read in the `SAVED_OPPOSITE` role (F4, F6); D4a is new (F8);
D8 is withdrawn (F2, F3); D9 keys the destination (F1); the principle has new words (F5, F7).

| # | Source | Premise `j` against the leaf `c` | Apply? | Label | Evidence |
| --- | --- | --- | --- | --- | --- |
| D1 | saved summary | ABOVE or AT (the region of `j` holds `c`, or `c` at `j`) | yes | CURRENT | X2, X3 (B) failures; census uncovered |
| D2 | view | BELOW (from above) | yes | CURRENT | X4 (B): `OrdinaryAlignment` 165, `x4Twice`, 14 generated programs |
| D3 | same-direction record | BELOW a STAR leaf | yes, read in the role `SAVED_OPPOSITE` (as a view; Y1R). Sites: calls, loop replay, loop observation. Not in the SA3/SA4 cover replays (those stay `SAVED_DIRECT`) | NEW | T1 (test first): the head loses the finding, Y1 and Y1R keep it (25/25); `OrdinaryAlignment` 165 broad; Conductor R7: 6 leaves |
| D4 | same-direction record | BELOW an `[any]` or must leaf | yes | CURRENT | (the head reads it) |
| D4a | saved target | BELOW the leaf | must leaf: yes (binds N); `[any]` leaf: yes (binds D, a `NormalTarget` does not bind); STAR leaf: no (H9) | CURRENT | review F8 |
| D5 | run row | ABOVE or AT | yes | CURRENT | X1a (B): K1; X1b: imprecise results on sibling fields (no change without a verified precision gain) |
| D6 | run row | BELOW a STAR leaf | only on its PJ link, by the MAY form (PR) | NEW with PJ | M1 (`spec/pj-pr.md` §5.1); B12 open (`spec/pj-pr.md` §3.4.3) |
| D7 | run row | BELOW a must leaf | yes | CURRENT | X1c break (`SappX1cBreakTest` a5, a6, c2, c3): a deeper start of another form carries the N claim |
| D8 | run row | BELOW an `[any]` leaf, not the leaf's own start | **yes** (rev 1 candidate "no" is withdrawn) | CURRENT | review F2 (`r1`, `r1b`): at the head an EA1 start lies above its entry, and its row is the only carrier of `r1.[any](T)` D; F3 (`r3`): in B run 2 the own start of an `[any]` leaf at a STAR entry is `x.p.$`, narrower than the EE1 start `x.p.*/{h}` of another caller; no measured gain |
| D9 | saved summary | the same (site, caller ref or link, offered packet, destination) was offered earlier in the run | **yes** (no memo; rev 1 candidate "skip" is withdrawn) | CURRENT | F1: without the destination (the exit port at a loop boundary) the skip loses findings (`LoopBlockBreakFindingTest`); with it the loop memo fails on memory (§8.6); the call-only memo R0C passes but the skipped work is 0.32 % of the Conductor CPU |

Why (the principle):

* Saved summaries are the N rows of earlier runs, each restricted to the demand of its run (F5: C5, LJ5 merge, D rows
  not saved, block records restricted by the boundary demand). They serve the demand of the caller after the call:
  the run of this call gives D where they give N, and they hold identities that the run does not (census X2, X3). So
  a leaf reads a saved summary at every position where the premise region meets the leaf region. Below a STAR leaf
  it reads in the role `SAVED_OPPOSITE`: the leaf claims no identity below its path (`cover_above`), so the read gives
  D. A saved summary is complete only for the exits that an earlier run asked for; D3 closes the 17 Nov loss (R34)
  only for those exits.
* Run rows are restricted to the callee demand of this run. A start of another caller can lie above its entry (EA1
  at the head) or be wider than the own start (EE1 in B run 2), and a deeper start of another form can carry an N
  claim that the own start does not carry (X1c break, K1). So no position-only rule can skip a run row below the
  leaf, except the STAR leaf: it claims nothing below its path, and with PJ it reads its own link (D6).
* A repeated offer with the same destination gives nothing new (D9, candidate; F9).

Gate (§8.6): D3 in the Y1R form PASSES. D9 with the loop memo FAILS on memory (Conductor heap +0.7-1.16 GB); the
call-only form R0C passes with no gain (0.32 % of the CPU). D8 FAILS (withdrawn). So the rule is the head plus D3 (and
D6 with PJ).

Spec: `spec/pj-pr.md` rev 5 (`09a92cdb1`) §3.6 states this rule (D7, D8, D9 as CURRENT reads with their break
tests); K8 there is D3 in the role form, with the Lean model `readRecordR`, `applyAtCallR` and the theorems
`direct_star_above_none`, `readRecordR_below`, `readRecordR_excluded`, `applyAtCallR_mem`, `applyAtCallR_not_star`.

Open: the PJ stall (§8.4) blocks PJ, so D6 is not gated. The Lean model `applyAtCallB` (`spec/lean/ApSpec/PjPrOps.lean`)
reads a record below a STAR leaf by the MAY form without the exclusion check (`call_excl_role` shows the gap); the
role form `applyAtCallR` has the check (`readRecordR_excluded`).

## 10. Blind spots

| # | Item | Status |
| --- | --- | --- |
| BS1 | One launch per project per arm, on a shared machine (load 9-15); Conductor time varies by up to 17 % between launches of one build | MEASURED noise; a time effect below it is not visible |
| BS2 | D3 adds no project result: its need is shown by tests only (T1, `OrdinaryAlignment` 165) | MEASURED |
| BS3 | D7, D8: the losses without the run rows below a leaf are in single engine runs (a lost N or D fact); a lost source/sink pair over a full iteration is not shown | MEASURED (tests); the census found 0 such results on three projects |
| BS4 | D8 under PJ: the EE1 cell of B run 2 (`r3`) is a policy test; the engine effect is not built | INFERENCE |
| BS5 | D6 (PR) is not gated: PJ fails on Stirling-PDF (§8.4, an EXACT enumeration in one loop fed by more precise PJ conclusions) | OPEN: needs a rule for the loop enumeration, or the PJ conclusions, before a PJ gate |
| BS6 | The census, ablation and gate ran on the head (`74d6b63a0`), not on PJ; under PJ, EA1 starts are gone, so the class of D8 (an EA1 start above its entry) shrinks, but EE1 stays | INFERENCE |
| BS7 | The R0C timing covers the A1-A3 block only; work downstream of a repeat is deduplicated later and is not timed | MEASURED (block), INFERENCE (downstream) |
| BS8 | The Lean model of K8 is one leaf and one record at a call; the loop sites and the protection mask are not modeled | PROVED (model); the gate covers the loop sites |

## 11. Decisions for the user

| # | Question | Options (recommendation first) |
| --- | --- | --- |
| D-E2 (`spec/pj-pr.md` §11) | How wide is PR / K8? | (b) in the role form: every same-direction record strictly below a STAR leaf read as a view (D3). The test T1 needs it at the head, it passes the gate, and it does not need PJ; (a) PJ links only: keeps the T1 loss |
| D-S1 | Land D3 alone on the head before PJ? | (a) yes: it is independent of PJ (T1 is a head loss) and passed the gate; an implementation proposal first; (b) wait for PJ |
| D-S2 | The PJ stall (BS5) | (a) a design round on the loop enumeration of EXACT leaves (`decodeMimeHeader`), before PJ lands; (b) drop PJ and keep EA1 + IA |

