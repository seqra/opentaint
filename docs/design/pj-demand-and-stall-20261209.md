# PJ: keep the demand, end the Stirling-PDF stall

Status: RUNNING (O1 refuted, §6.1; the stall is class (iii), §6.2; O3 with the loop rule LB1 is the draft, §7), 9 Dec 2026, branch `saloed/bidirectional`. Follows `spec/design-guide.md`. Inputs:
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

