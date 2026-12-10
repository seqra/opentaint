# PJ: keep the demand, end the Stirling-PDF stall

Status: OPEN (O1 refuted, §6.1; the stall is class (iii), §6.2; LB1 passes the gate (§8) but the review shows it does not bound the loop (§9); the N EXACT loop enumeration is known issue KI1, planned for the iteration after the next one, §10), 10 Dec 2026, branch `saloed/bidirectional`. Follows `spec/design-guide.md`. Inputs:
`spec/pj-pr.md` rev 5, `docs/design/ea1-alternative-caller-side-20261208.md` (rev 2),
`docs/design/summary-application-strategy-20261208.md` §8.3, §8.4, data `sapp-20261208/pj/{README,stall}.md`.

## 1. The question (user, 9 Dec)

"PJ was needed to preserve the demand for the future iterations. We can't simply drop the PJ rule. We need to either
prove that we may not lose the demand, or provide a PJ alternative (or keep it as is)."

The problem is the PJ proto on Stirling-PDF: forward run 7 stalls in 5 of 6 launches (33 results against 36). OWASP
and Conductor give the head results.

## 2. What is known

| # | Fact | Status | Source |
| --- | --- | --- | --- |
| K1 | Without a callee start for the part of a STAR added fact inside a demand entry (the no-EA1 arm), M1-M4 and E2V1 plain and wrapped lose their finding at run 3: no callee pair (N1), no callee record (N2), no caller pair (N3) | MEASURED | EA1 alternative note §0, §5.2 |
| K2 | A live route through the entry needs an analysis of the callee from `region(x.p)` in the direction of the run, in some run; a lazy rule (PA + K1-K3) only moves it to a later run and needs a store over barriers and a new end rule | INFERENCE (M1-M4, E2V1) | EA1 alternative note §10.4, §10.5 |
| K3 | The stall is one loop: `EmlProcessingUtils#decodeMimeHeader`, `while (matcher.find())`. In run 7 its block-boundary C2 admits EXACT starts along the regex-model fields (`input`, `group`, `pattern`, `regex`, `bytes`, `content`) at every depth up to the field limit 6: 285k distinct block-scope starts in 4 min (run 6: 41k; head: about 300 applications in all of run 7) | MEASURED | `stall.md` §2 |
| K4 | The input of the loop is three plain C2 starts `arg(0).$(T91)`, `arg(0).input.$(T91)`, `arg(0).group.$(T91)` for the plain caller leaf `arg(0).[any-taint](T91)`. They are not PJ starts and not PR results. The head gets `[any-taint]` starts there | MEASURED | `stall.md` §4 |
| K5 | The chain (runs 4-7): a PJ start `ret.content.*(T91)` → a caller leaf `arg(0).content.*(T91)` → rows of `appendAttachmentsSection` with EXACT conclusions `arg(1).attachments.Element.filename.$(T91)` D (head: `[rw-any]`) → EXACT demand entries → an EXACT start reaches `decodeMimeHeader` in run 5 → its forward records of premise `arg(0).$(T91)` → in run 6 rows that conclude `arg(0).$`, `arg(0).input.$`, `arg(0).group.$` D → the EXACT entries of run 7. Steps 2, 3 and 6 are not traced fact by fact | MEASURED (names), INFERENCE (steps 2, 3, 6) | `stall.md` §5 |
| K6 | The chain is order-dependent: 1 of 6 PJ launches does not stall | MEASURED | `stall.md` §5 |

## 3. The options

| # | Option | What must be shown | First evidence |
| --- | --- | --- | --- |
| O1 | No PJ start: prove that the demand is not lost | a proof, or a counterexample program that loses a route without the start | K1, K2 are counterexamples without the read D3 of the decision rule; D3 is new, so check again with D3 |
| O2 | A PJ alternative: the same demand (N1, N2, N3) with no stall | the alternative keeps M1-M7, E2V1 and the T1 battery, and Stirling-PDF ends | depends on the cause (§4) |
| O3 | Keep PJ as it is; end the stall where it occurs | the stall is a gap of the core (the same loop enumerates at the head when an EXACT start reaches it), so the fix is a core rule for the loop, not a PJ change | K4: the loop input is plain C2 starts |

## 4. Hypotheses

* H1 (O3): the enumeration is a gap of the core. An EXACT tainted String that reaches the regex loop with EXACT demand
  entries enumerates the exact field paths at the head too. Test: a JVM program, reduced from the Stirling-PDF
  instance, that gives the loop an EXACT start at the head (no PJ, no EA1 change).
* H2 (O2): the EXACT conclusion of step 3 comes from the PJ cell. EA1 analyzed `ret.*` and gave `[rw-any]`; the PJ
  start `ret.content.*` gives `$`. Test: the fact-by-fact trace of steps 2, 3, 6, and an ablation of the PJ cell.
* H3 (O1): no read of the decision rule (D3 included) gives the lost N1, N2 or N3 of K1. Test: M1-M4, E2V1 with no
  EA1, no PJ, with D3.

## 5. Plan

1. Agent S (stall cause): the trace of steps 2, 3, 6; the reduction of the Stirling-PDF instance to a JVM test; H1 at
   the head; ablations on the PJ build that end the stall, one at a time. Output: the cause, its class (PJ cell or
   core), and the candidate fix sites with their volumes (design guide rule 5).
2. Agent N (demand without PJ, test first): H3; for each lost route, which of N1, N2, N3 is missing.
3. Then: the option (O1, O2 or O3) with its evidence; the prototype of the one rule; the gate (rule 6); the review
   (rule 10); the spec text and Lean.

## 6. Results

### 6.1 O1: no PJ start, with D3 (Agent N, MEASURED)

Data `sapp-20261208/demand/README.md`; branches `proto/pj-demand-20261209` (`df114e2f3`, `5bd71b027`, `40d5ec384`: the
arm `OPENTAINT_NO_EA1=true`, the barrier dump, the examples) and `proto/pj-demand-pj-20261209` (`4e46ab91d`).

Confirmed findings (end run); every launch ends with `NO_DEMAND_EDGE`:

| Example | head | no EA1 | no EA1 + D3 | PJ | PJ + K8 |
| --- | --- | --- | --- | --- | --- |
| M1, M2, M3, M4 | 1 (5) | **0 (3)** | **0 (3)** | 1 (5) | 1 (5) |
| M5 | 0 (3) | 0 (3) | 0 (3) | 0 (3) | 0 (3) |
| M6 | 1 (3) | 1 (3) | 1 (3) | 1 (3) | 1 (3) |
| M7 | 1 (5) | 1 (3), the `a.h.q` route lost | 1 (3), the same | 1 (5) | 1 (5) |
| M7s | 1 (5) | 1 (5) | 1 (5) | 1 (5) | 1 (5) |
| E2V1 direct | 1 (3) | 1 (3) | 1 (3) | 1 (3) | 1 (3) |
| E2V1 plain, wrapped | 1 (5) | **0 (3)** | **0 (3)** | 1 (5) | 1 (5) |
| battery `m1`, `m4` | 1 (3) | **0 (3)** | **0 (3)** | 1 (3) | 1 (3) |
| battery `c1x1`, `h3x2` | 2 (3) | **1 (3)** | **1 (3)** | 2 (3) | 2 (3) |
| battery T1 broad (2) | 0 (5) | 0 (5) | 1 (5) | 0 (5) | 1 (5) |
| battery failures (of 25) | 2 | 6 | 4 | 2 | **0** |

**H3 holds; O1 is refuted** by `AltEa1ExamplesTest.m1`-`m4`, `Ea1RecallE2V1Test.plain`, `wrapped` and
`SummaryApplicationSoundnessTest.m1`, `m4`, `c1x1`, `h3x2`. D3 fires in none of them. What is missing:

* M1-M4, E2V1 plain, battery `m1`, `m4`: in B run 2 the STAR fact `ret.*` reaches the call above the entry and gets
  no start. N1, N2 and N3 are missing. Nothing exists to read: run 2 is the first B run (no B record for A1 or D3);
  the F records are identities (no view for A2); the flow `y.h → ret.f` is only a run-1 D row, and D rows are not
  saved; no saved target; run rows need a subscription, which needs a start.
* E2V1 wrapped: the FLOW N1-N3 are missing; the route stops in F run 3, where the fact `a.h.q.$(T)` lies below a TAINT
  `[ro-any]` entry that gives no start below it (ES2f).
* `c1x1`, `h3x2` (new): N2 exists, because a second caller starts `m` inside the entry and its N row becomes a
  record. But the row is of the same run, and the leaf has no subscription; D3 could read the record only in a later
  B run, which this route never gets. So a saved record alone does not close the gap: the leaf needs the row in the
  run where it reaches the call.

So a callee start for the part of the added fact inside the entry, in the run where the fact reaches the call, is
needed (the lower bound of K2, now with tests). PJ + K8 is the only arm with 0 battery failures.

### 6.2 The stall cause (Agent S, MEASURED)

Data `sapp-20261208/stall2/README.md`; branches `proto/pj-stall-20261209` (`4c2267494`..`0a01f6e90`, switch
`-Dorg.opentaint.bidi.stallAbl=<letters>`) and `proto/head-stall-20261209` (`d30729873`, `32e68b52d`, `e225cebe5`).

* The cost: the `while (matcher.find())` loop of `decodeMimeHeader` enumerates concrete EXACT leaves (T91) in one run:
  146,242 offers, 133,601 distinct leaves (131,829 `T.EXACT`) in 7m51s, under 177-181 block-scope starts. The head
  run 7: 319 offers, 308 leaves (`[any]`, `[any-taint]`), 7.4 s.
* The input: the run-7 starts `arg(0).$(T91)`, `arg(0).input.$(T91)`, `arg(0).group.$(T91)` of `decodeMimeHeader`,
  admitted by CURRENT C2 from EXACT demand entries. These come from run-6 D rows `[ret.*(T91)] → arg(0).$(T91)`, made
  by a CURRENT view read under the STAR leaf `ret.*(T91)` at a loop block, and the B path through the loop. Steps 3-7 of
  the chain are CURRENT rules; step 2 is the call-site PJ start. The run-6 base rows depend on the order (S4b, not
  traced).
* H1 holds: `StallRegexLoopTest.jAnyReal` (`org.opentaint.jvm.sast.dataflow`) grows `T.EXACT` block starts 13, 32,
  118, 312 in runs 3, 5, 7, 9 at the head with no PJ (leaves 507 → 12,572; the 60 s test budget ends in run 10); the
  control `jBaseReal` completes. In the test the start set grows each run; on Stirling-PDF the leaves grow in one run.
* Ablations (one Stirling-PDF launch each, PJ build; run 7):

  | Arm | Change | Run 7 | Results |
  | --- | --- | --- | --- |
  | n | counts only | stall | - |
  | a | a PJ EXACT start becomes STAR (a PJ cell change) | stall | - |
  | b, b2 | at a block boundary every EXACT start becomes STAR (static base kept; diagnostic) | **8.0 s, 7.4 s** | 36 = head |
  | c | no run-4 PJ start for `generateEnhancedEmailHtml` | stall in 2 of 3 | 36 in the 1 that ends |
  | c6 | no run-6 PJ for `decodeMimeHeader`, `safeMimeDecode` | stall | - |
  | e | no PJ at all | **6.9 s** | 35 (loses `InviteLinkController:285`) |
  | f | no PJ at block boundaries | stall | - |
  | g, g2 | no PJ at call sites | **8.7 s, 3.0 s** | 35 (the same loss) |
  | d | EXACT from a non-EXACT leaf at a call becomes STAR | run 6 hit the time limit (load 30-35): no verdict | - |

* Class (iii): the call-site PJ cell supplies the input (e, g end the stall but lose a result, as §6.1 predicts); a
  CURRENT core gap turns it into the stall (H1 at the head; b ends the stall with PJ on and the head results).

## 7. The decision (DRAFT)

* O1 is refuted (§6.1). O2 in the simple form (a PJ cell change, arm a) does not end the stall. O3 holds: keep PJ as it
  is, and close the core gap at the loop boundary, which the head also has (H1).
* The candidate rule LB1 comes from arm b: the block-boundary C2 (S6, `DemandStore.initials` with a block scope, from
  `MethodBlockRuntime.offerChild`) admits a STAR start where it admits a concrete EXACT start now. A STAR start holds the
  rows of the EXACT start (its region contains the value at the path), so LB1 loses no flow; it can add flows of the
  fields of the path, so the gate must show equal results. Its exact form (every EXACT start, the concrete marks only,
  the static base) is for the prototype.
* Next (design guide rules 3-7, 10): a shadow count of LB1 on three projects; the native prototype on the head (the
  core gap alone) and on PJ; suites, the recall set (M1-M7, E2V1, the battery), `jAnyReal`; one launch per project;
  then the review, the spec text and Lean.

## 8. LB1: shadow, prototype, gate (MEASURED, 9-10 Dec)

Data `sapp-20261208/lb1/README.md`; branches `proto/lb1-head-20261209` (`379879311`, `e00a6b552`, `668365cc0`, from
74d6b63a0) and `proto/lb1-pj-20261209` (`8a8b71bfb`, `b407ecf76`, `a87b1c82d`, from `4e46ab91d`); switches
`OPENTAINT_LB1=shadow|true`, `OPENTAINT_LB1_FORM=all|taint|taintD`. Other jobs held the host load at 20-40 for the whole
gate; times compare only with base launches of the same trees 1-3 h later (load 16-33), with run 1 (no LB1 action) as
the control.

| Form | What it changes at a block boundary | Verdict | Evidence |
| --- | --- | --- | --- |
| (i) `all` | every non-static EXACT start → STAR | not run | it makes the N → D change of (ii) on the same starts |
| (ii) `taint` | concrete EXACT starts → STAR D | **FAIL** | suites: 18 behavior failures (11 lose a loop finding or route, 4 time out, 1 never ends, 2 end in another run): an N EXACT start becomes a D STAR start, so its loop route ends in a `DemandTarget`, not a confirmed finding. OWASP no longer ends (run 11 RUN_LIMIT, head run 7). Project results equal; it ends the Stirling-PDF stall |
| (iii) `taintD` | concrete EXACT starts that C2 admits as D → STAR, still D; N, FLOW, static and ZERO starts keep EXACT | **PASS** on results, ends, suites, memory; time not worse within the load noise, with the costs below | results equal in all 7 launches (OWASP 2,633 × 2; Stirling-PDF 36 × 3, the head set; Conductor 7 × 2); ends equal the head; PJ + (iii) Stirling-PDF ends (run 11 RUN_LIMIT, run 7 in 5.6 s and 6.8 s; PJ alone stalls in run 7 in 2 of 2). Suites equal the base on both trees (dataflow head 0, PJ the same 5; jvm 474/0; root the same 22; rules OK 786; 92 loop tests; recall M1-M7s, E2V1 and the battery unchanged). Peak RSS 9.7-10.1 GB (base 9.7-9.9 GB) |

The PJ expectations (`spec/pj-pr.md` §10, D-E5) with (iii): Stirling-PDF ends; `InviteLinkController:285` stays;
`AdminLicenseController:337`, `UserController:753`, `:768` stay (they were missing only because PJ stopped in run 7);
Conductor runs 3-5 sum to 721 s (PJ + (iii)) against 1,332 s (head + (iii)); OWASP 2,633.

Costs of (iii) (after division by the run-1 ratio): Conductor F run 3 1.24-1.57×, F run 5 1.05-1.20×, B run 4
0.55-0.86×; through run 5 the totals 1.11× (head) and 1.24× (PJ) against run-1 ratios 1.39× and 1.28×. Stirling-PDF
head 1.14× over all runs (run 1 1.05×). Max heap after GC: Stirling-PDF head 5,830 MB against 4,947 MB; PJ 4,222 and
6,601 MB against 5,414 MB. Volume: the largest site is Conductor run 5, 134,051 (PJ) and 376,895 (head) changed
offers; constant cost per offer.

Why (iii) is sound: a STAR start covers the region of the EXACT start and the block transfer is monotone, so its rows
cover the old rows; the leaf that made the EXACT start reads them; the block C5 clause stores them. (iii) touches only
D starts, so no confirmed route becomes provisional; that layer change is why (ii) fails. On paper; no Lean model yet.

Why (iii) ends the stall: in run 7 the `decodeMimeHeader` block boundaries get no `T.EXACT` leaf (648-722 offers of
`[any]` D and `[any-taint]` N), where the stalled shadow had 42,238 distinct `T.EXACT` N leaves. (iii) changes 13
distinct D starts in run 6 and 2 in run 7 there; which one ends the stall is not traced.

Open:

* H1 is not closed. `jAnyReal` grows under (iii) too (2× faster); `jBaseReal` B runs 8 and 10 are 2-3× slower. The
  growth of N EXACT starts in a loop over runs stays a core gap (memory rule: the core must stop the fact explosion).
* No quiet-host launch of (iii); the time verdict rests on the load controls.
* The SARIF files have no code flows; "traced" means "present".

## 9. The review of LB1 (iii) (design guide rule 10)

Data `sapp-20261208/lb1-review/README.md`; branch `proto/lb1-review-20261210` (`f8170cf84`: probes, the forms B-only and
F-only, `Lb1.actsIn`).

* F1 (data): **(iii) does not bound the loop.** The leaves that stall run 7 are N (42,238 `T.EXACT/N` leaves in 180 s),
  and (iii) never changes an N start. The stall ends because (iii) changes the D chain of runs 4-6, so run 7 never gets
  the N EXACT start `arg(0).$(T91)`. (iii) in the B runs only, or in the F runs only, also ends it: any change of that D
  chain is enough on Stirling-PDF. §8 "why (iii) ends the stall" is wrong in its reason; the core gap stays open.
* F2 (reading, test): four code sources of the cost: STAR exits in the hand-off widen the next C5; STAR premises go
  through the flow-backed store; a field read under a STAR start is promoted to `[ro-any]` D; HS2 trims less (the N and
  D starts sit on different premises). `jBaseReal` B runs 6, 8, 10: 18.6, 65.9, 68.2 s against 20.9, 25.3, 24.3 s.
* F3 (reading): (iii) adds only D facts; it can add provisional entries at a run-limit end or move the run of a
  finding. Not seen in any gate or probe.
* F4 (reading): the block C5 clause stores any concrete STAR `/∅` block start whose EXACT form is an image, also one
  that LB1 did not make (D rows only).
* F5: no loss. Every soundness suspect is refuted (the read, kinds, ES1/ES2/NZ1, C5, the hand-off, NZ5c, SA, HS2, LJ5,
  the loop restriction, must leaves, static, ZERO, B); 12 loop probes give identical reports in all forms. Weak: the
  probes reach few D block starts.
* The cheaper forms (one Stirling-PDF launch each, 36 = head; no suites, no Conductor, no OWASP):

  | Form | `jBaseReal` | `jAnyReal` | Stirling-PDF changed offers |
  | --- | --- | --- | --- |
  | base | 91.5 s | 135.5 s | stalls (3 of 3) |
  | (iii) | 170.7 s | 74.1 s | 27,071 |
  | B only | 73.7 s | 123.7 s | 184 |
  | F only | 65.5 s | 66.3 s | 29,369 |

* H1: the same loop mechanism in the N layer. The `T.EXACT/N` block starts of `jAnyReal` are equal in all four forms
  (12, 31, 116, 445, 1,471). An N STAR start cannot close it without the loss of (ii) (a field read under a STAR fact is
  promoted to D); a bound on the block entries does not avoid it. The reviewer's direction: a STAR premise that refines
  on a read (`x.p.f.*` next to `x.p.*/{f}`), so an N leaf reads a row at its own path and stays N. That changes DS1 and
  the read rule: a design round, not a form of LB1.

## 10. Decision (DRAFT rev 3)

* PJ stays (O1 refuted, §6.1). O2 in the simple form does not help (§6.2, arm a).
* LB1 is not the fix of the stall. It changes the D input of one route on Stirling-PDF and so hides the stall there;
  the real failure, the enumeration of N EXACT leaves in a loop (Stirling-PDF in one run, `jAnyReal` over runs), stays
  in the core at the head and with PJ (design guide rule 7: the rule count grows while the real failure stays, so go
  back to rule 1). So LB1 is not proposed for landing.
* User decision (10 Dec): the Stirling-PDF loop is the known issue KI1 of `spec/summary-application.md`; the design
  round below is planned for the iteration after the next one, after that spec lands.
* The planned round: a design round on the N EXACT loop enumeration (H1), from the real trace (`decodeMimeHeader`,
  run 7, 42,238 `T.EXACT/N` leaves) and the reduction `jAnyReal`; the reviewer's direction is one candidate.
