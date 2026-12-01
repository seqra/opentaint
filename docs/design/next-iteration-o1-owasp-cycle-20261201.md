<!-- Detailed design record of item O1 (next iteration, 1 Dec 2026). Integrated design: spec/next-iteration-l1-f1-o1.md. Relative evidence paths (`o1/...`, `tools/`, `runs/`, ...) are under /drive-testcomp/opentaint-go-rules/next-l1f1o1-20261201/o1/ (not in the repository). -->

# O1. The OWASP demand cycle: root cause and design

> Section for `spec/next-iteration-l1-f1-o1.md`. Item O1 of
> `docs/design/bidirectional-next-iteration-mustcover-20261130.md`. Base `e3f1d7d59`
> (`saloed/bidirectional`). Prototype branch `proto/o1-20261201`. Raw evidence: this directory.
> **Revision 2 (1 Dec 2026).** After the review of the first draft (6 findings and rule W) and F1 part 2 (the block
> batch RB6-RB8). §1-§5 are the root-cause sections of the first draft; they stay VERIFIED. §6 gives the one root
> cause for O1 and F1. §7-§16 replace the first-draft design (SA-P); the first draft is `design-v1.md`.
> Language: ASD-STE100. Labels: CURRENT / CHANGED / NEW for rules; VERIFIED / PROVED / OBSERVED /
> INFERENCE / ASSUMED for claims.

## Notation

| Term | Meaning |
| --- | --- |
| run k | Odd k: forward run. Even k: backward run. Runs k ≥ 3 are restricted: the hand-off of run k−1 restricts them. |
| start | A fact that starts a method or a block scope in a run. Its pattern is the **premise** of the rows that it makes. |
| ZERO | The premise of the facts that a source rule makes (no input fact). It mixes sources. |
| `$`, `[any-taint]`, `*`, `[any]` | Tails: EXACT, MUST, STAR, MAY. `[any-taint]` is written `MUST` and `[any]` is written `MAY` in the traces. |
| N, D | The layers NORMAL and DEMAND. A D fact asks the next backward run to confirm it. |
| witness | A fact set at a sink statement. A D witness makes a `DemandTarget` row under its premise and a sink seed. An N witness makes `NormalTarget(sink)`. |
| target address | A `DemandTarget` row of a start is handed off in the MAY form of the start (`TARGET => var(7).MAY`). |
| reply | A result of a callee summary at an offer (a call site), before it resumes in the caller. |
| SA1, SA2, SA5 | Landed rules (`spec/must-cover-apply-implementation.md`): SA1 covers the current D replies of a method offer by the saved results of the same input leaf; SA2 does the same at a block link; SA5 keeps the CURRENT application under a non-ZERO premise. |
| HZ | Landed rule: at the forward hand-off, a non-ZERO D **summary row** is covered by the N rows of the same store and premise. HZ does not read target rows or seeds. |
| D2 | User decision of 30 Nov: "SA acts on the ZERO premise only; HZ handles the other premises at the hand-off." |
| SA-P | The proposed rule: SA1 and SA2 act under every premise (D2 reversed). |
| A1, A1m | Ablations: A1 = SA1 + SA2 under every premise (= SA-P); A1m = SA1 only under every premise. Prototype flag `OPENTAINT_O1_SA=all|methods` (proto only). |
| SA-P1, p1 | SA1 under ZERO and under every single (`InitialAp`) caller premise; proto mode `OPENTAINT_O1_SA=p1`. `methods` = SA1 under every premise (`PremiseSet` too). |
| W, W1 | Reviewer rule W: in a forward restricted run, a witness makes no DEMAND arm (no `DemandTarget`, no sink seed) when the saved `NormalTarget` of the same owner, scope, premise and sink exists. W1 = W for ZERO and single premises only. Proto modes `w`, `w1`. |
| RB6-RB8, block batch | F1 part 2 rule: one block replay of one offer is one batch; results in a lane arrive general-first at a scratch store; a result with no fresh part is removed (`f1/design.md` §F1.15). Proto flag `org.opentaint.bidi.protoBlockBatch`, branch `proto/f1-blockbatch-20261201` `699f07f60`. |
| covered finer result | A result `v.f….[any-taint]` (or a finer STAR result) of a replay whose value `v` also gets the coarser result `v.[any-taint]` in the same replay. The coarser result covers it. |
| T1 | F1 ablation: a canonical record-index order (premise text, `*` before `MUST`). |
| G-a, G-b, G-c | The three cover gaps of the O1 item: forward and backward FLOW D rows `[any]` next to STAR N rows in `Test#doSomething`; backward ZERO block rows `var(7).[any]` next to exact N rows. |

## 1. Root cause (summary)

1. **The cycle is made at one call.** In each of the 5 servlets, the start after the parameter loop is
   `var(7).[any-taint]` (N, a non-ZERO block premise). At `doSomething(request, param)` it gets the N reply
   `ret.[any-taint]` and, next to it, the D reply `ret.[any]` of the callee row `arg(1).String#bytes.*/FLOW →
   ret.[any]/FLOW` (D). (VERIFIED, trace.)
2. The callee row is a **real demand**, not a maker defect: a STAR premise hides its suffix, and the inside read
   (`String(byte[])`, `arg0.[*] → this`) drops it. Per premise instance, `p.*` does not cover `p.[any]` (PROVED,
   `O1FlowStar.star_not_cover_may`). So G-a and G-b cannot close in the cover relation N.6.
3. At the **caller**, under the MUST actual, the instantiated N reply `ret.[any-taint]` covers the D reply (PROVED,
   `O1FlowStar.must_actual_covers`, `caller_cover_sound`). This is the cover point of SA1. **SA1 does not act,
   because the premise is not ZERO (D2, SA5).** (VERIFIED: `sa=false` on each such reply; 0 SA cover events in the
   landed run.)
4. The D reply reaches the sink in the same run. It makes a **D witness**: a `DemandTarget` row of the start
   `var(7).[any-taint]` and a sink seed. The target address is the MAY form of the start, `var(7).[any]`, which is
   the block entry itself: no refinement step. HZ cannot remove it: HZ reads summary rows only. (VERIFIED.)
5. The backward run answers the entry with the ZERO D block row `var(7).[any]` (gap G-c). The next forward run is
   restricted by it and makes the same start again. Period 2 from run 7 to the run limit. (VERIFIED, hand-off
   classes per run.)
6. *(First draft. Revision 2, §6: the earlier rule in the chain is the block replay, not D2.)* **The defect is in the earlier rule** (design guide rule 2): D2 assumed that each D result under a non-ZERO
   premise ends as a summary row that HZ covers. A D result that reaches a sink ends as a target row and a seed.
   With SA1 under every premise, OWASP ends by empty demand (full OWASP: run 7; reduced projects: run 5; results
   and code flows equal). G-a, G-b and G-c are passengers: they go when the MUST-start witness goes. (VERIFIED,
   ablation.)

## 2. Real trace

### 2.1 Failure class and count

| Item | Value | Label |
| --- | --- | --- |
| Project, launch | OWASP, `mustcover-landing-20261130/diag/owasp2` (landed SA + HZ + H1S) | VERIFIED |
| End | `RUN_LIMIT` run 11, analysis 2m 1s, 2,633 results | VERIFIED |
| Steady state | period 2 from run 7: forward 93 origins (103 rows), backward 55 origins (154 rows) | VERIFIED |
| Owners | 5 servlets `BenchmarkTest00996`, `01000`, `01009`, `01446`, `01474` (one code shape) | VERIFIED |
| Reduced project `proj-5` (the 5 servlets + helpers, 43 classes) | `RUN_LIMIT` run 11; forward 93 (103), backward 55 (154) in each run 7-11: **the same numbers as full OWASP** | VERIFIED (`red/p5-landed`) |
| Reduced project `proj-1446` (one servlet, 31 classes) | `RUN_LIMIT` run 11; forward 16 (18), backward 12 (25) | VERIFIED (`red/p1446-landed`) |
| commons-codec 1.22.0 (OWASP) vs model 1.21.0 | The model applies: `SerializedTaintConfig.library` has no reader; `passThrough` rules match by function name. | VERIFIED (code) |

### 2.2 The chain (reduced project, landed build, owner trace)

Trace events (`trace-patch.py`, proto DIAG): OFFER, REPLY_CURRENT (with `sa` = the SA1 condition), REPLY_SAVED,
REPLY_VIEW, SA_COVER, WITNESS, START, PUB, TARGET. Data: `red/p5-landed/analyzer.log`, `red/p5-saall/analyzer.log`.

| Step | Run | Owner, scope | Fact or row | Label |
| --- | --- | --- | --- | --- |
| 1 | 3, 5, 7, 9, 11 | `BenchmarkTest01446#doPost`, block 6 (after the loop) | start `var(7).[any-taint]` (N) | VERIFIED |
| 2 | same | offer `Test#doSomething`, actual `arg(1).[any-taint]` (N) | current publication `arg(1).String#bytes.*/FLOW → {ret.[any]/FLOW}, D`, `sa=false`, result `{ret.[any]}, D` | VERIFIED |
| 3 | same | same offer | saved record `arg(1).[any-taint]/FLOW → ret.[any-taint]/FLOW` (N), result `{ret.[any-taint]}, N` | VERIFIED |
| 4 | same | block 6, sink `Runtime.exec` | D witnesses under `var(7).MUST` (4 per run in `01446`, 24 in the 5 servlets in run 9), next to N witnesses of the same premise and sink | VERIFIED |
| 5 | same | hand-off | `B:T:AP premise=var(7).MUST target=DemandTarget (TARGET=>var(7).MAY)`; root `M:T:ZERO`; method `M:T:AP premise=arg(0).<get-default>.MUST (TARGET=>arg(0).<get-default>.MAY)` | VERIFIED |
| 6 | 4, 6, 8, 10 | backward, block 6 | `B:S:ZERO:D (var(7).MAY => ZERO)` next to N rows `var(7).$`, `var(7).[].$`, `var(7).String#bytes.$`, … (G-c) | VERIFIED |
| 7 | 5, 7, 9, 11 | forward | the restriction `var(7).[any]` admits the same start `var(7).[any-taint]`: step 1 again | VERIFIED (equal hand-off counts) |

Steady-state forward hand-off, 5 servlets, run 9 (`red/p5-landed`, DIAG classes): 59 block target rows of
`doPost` under non-ZERO starts, 30 FLOW D summary rows of `Test#doSomething` (G-a), 7 method target rows of `doPost`
under non-ZERO premises, 7 ZERO target rows. Backward run 10: FLOW D rows of `doSomething` (G-b), 9 + 9 ZERO block
rows of `doPost` (D and N; the D ones are G-c), ZERO method rows.

### 2.3 Reduction to a test program

`core/samples/.../bidi/InsideCaseCycleSample#arrayLoopDoSome2` (28 Nov, plain Java, no library model) has the same
chain (VERIFIED, `fixture/trace-ds2.ot`, landed build):

| Step | Run 11 (landed) |
| --- | --- |
| start | block 3, `var(16).MUST` (N) |
| reply | `doSome2`: publication `arg(0).b.*/FLOW → {ret.[any]/FLOW}, D`, `sa=false`, result `{ret.[any]}, D`; saved record `arg(0).b.[any-taint] → ret.[any-taint]` (N) gives `ret.[any-taint]` |
| witness | `var(16).MUST => {arg(0).[any]}, D` (3) next to `var(16).MUST => {arg(0).[any-taint]}, N` |
| hand-off | `B:T:AP premise=var(16).MUST (TARGET=>var(16).MAY)`, root ZERO target, `doSome2` FLOW D rows |
| backward | `B:S:ZERO:D (var(16).MAY => ZERO)` |
| end | `POLICY` run 13 (period 2 from run 7) |

The single-servlet project `proj-1446` is the real-code reduction (one loop, one helper, one sink).

## 3. Why the demand never empties

| Question | Answer | Label |
| --- | --- | --- |
| Which rows are made again in each run pair? | Forward: the D witness of the MUST start → `TARGET => var(7).MAY` (block), its parent rows (method `arg(0).<get-default>.MAY`, root ZERO), the seed; the callee FLOW D rows of `doSomething` (G-a). Backward: `var(7).[any] => ZERO` (D, G-c), the callee FLOW D rows (G-b). | VERIFIED |
| By which maker? | The D reply `ret.[any]` resumes in the caller under the non-ZERO start, next to its covering N reply (step 2). SA1 is the rule that removes such a reply; SA5 (D2) excludes non-ZERO premises. | VERIFIED (code `saOffer`, trace `sa=false`) |
| Why no refinement? | The target address of a start is its MAY form. For the MUST start it is the entry (`var(7).[any]`); the backward answer is the same entry. For an exact start (`var(7).String#bytes.$`) the address is one field below the entry, so each pair of runs refines it, and it ends at the field limit. | VERIFIED (trace); PROVED for the vector (`O1SaAnyPremise.Vec.must_target_is_entry`, `exact_target_below`) |
| Is the `[any]` D next to a STAR N a maker defect? | No. It is the STAR abstraction: per instance of the hidden suffix, the STAR row does not hold the read location. It is the correct callee summary. | PROVED (`O1FlowStar.star_not_cover_may`, `no_per_instance_cover`) |
| Where is it covered? | At the caller, after instantiation under the MUST actual (the union over all instances). That is the SA1 point. | PROVED (`must_actual_covers`, `caller_cover_sound`) |
| Why did HZ not catch it? | HZ covers summary rows. The D reply reaches the sink in the same run, so its products are a target row and a seed. D2 assumed that HZ covers all non-ZERO D products. | VERIFIED (code `RunSummaries.demandEdges`; HZ2: "targets, seeds … do not change") |
| Are G-a, G-b, G-c causes? | No, passengers. With A1m (SA1 under every premise, no change to N.6, HZ or the backward run), the backward run 4 makes no `B:S:ZERO:D` row, and the run-5 forward hand-off is empty. | VERIFIED (`red/p5-methods`, DIAG classes runs 3-4) |

## 4. Soundness questions (design question (c))

| Question | Answer | Label |
| --- | --- | --- |
| Q1. N.6 FLOW law: can NORMAL `p.*` cover DEMAND `p.[any]` of the same premise (G-a, G-b)? | No. In a model that keeps the premise instance, a STAR conclusion holds `p ++ s` and a MAY conclusion any location below `p`; for `s = [a]` the location `p` (the read of `a`) is held by MAY and not by STAR. The location-set model of `MustCoverApply.Leaves` gives `p.*` and `p.[any-taint]` the same denotation, so it cannot show this: the instance link is the difference. Do not add the row. | PROVED (`ApSpec/O1FlowStar.lean`) |
| Q2. Can HZ act at the backward hand-off (G-b)? | Not as a cover. The backward hand-off is the **restriction** of the next forward run (`demandRows`, intersection, §II.1 of `must-cover-rules.md`); a backward N row of a non-ZERO premise is not in the hand-off. A removed backward D row removes forward facts under its premise, and no handed-off row restores them. A backward cover needs a separate proof of the restriction semantics. It is not needed for O1 (passenger). | INFERENCE (code); not prototyped |
| Q3. A ZERO cover at the hand-off for G-c? | Not needed and not sound per pair: ZERO rows mix sources (`MustCoverApply.Vec.zero_mixes`); HTP-Z and HTP data (30 Nov) show that a hand-off cover of targets cannot end OWASP without the provenance closure, which keeps the root ZERO rows. G-c is made only by the MUST-start witness; with SA-P it is not made. | PROVED (`zero_mixes`); VERIFIED (A1m run 4) |
| Q4. Is SA under a non-ZERO premise sound? | Per input leaf, the covers and the reply come from the same leaf of the same offer, so from the same premise and the same fact. Each (premise, source, location) triple stays; a removed D witness has an N witness of the same premise at the same location. No ZERO hypothesis is used in any SA theorem. | PROVED (`O1SaAnyPremise.saP_pairs`, `removed_normal_witness`, `removed_sink_normal`) |

## 5. Ablation and prototype results

### 5.1 Plain-Java fixture (`InsideCaseCycleDiagTest`, 45 entries)

| Arm | `arrayLoopDoSome2` | Other 44 entries | Reports |
| --- | --- | --- | --- |
| landed | `POLICY` run 13 (cycle) | `NO_DEMAND_EDGE` run 3 (33), 5 (2), 7 (2), 9 (7) | each `confirmed` |
| A1 (SA-P) | `NO_DEMAND_EDGE` run 11 | the same end runs | each `confirmed` (equal) |

The only difference in 45 entries is `arrayLoopDoSome2` (VERIFIED, `diff fixture/landed-all2.ends fixture/saall-all.ends`).

### 5.2 Reduced OWASP

| Arm | `proj-5` end | forward hand-off rows, runs 3/5/7/9/11 | SARIF (37 results, code flows) | Data |
| --- | --- | --- | --- | --- |
| landed | `RUN_LIMIT` run 11 | 42 / 61 / 103 / 103 / 103 | reference | `red/p5-landed` |
| A1 (SA1 + SA2 under every premise) | `NO_DEMAND_EDGE` run 5 | 37 / 0 | equal | `red/p5-saall` |
| A1m (SA1 only) | `NO_DEMAND_EDGE` run 5 | 37 / 0 | equal | `red/p5-methods` |

SA events in run 3 of A1 (`O1_CENSUS`, `SA_COVER`): 20 D applications under non-ZERO premises with SA, 15 scratch
cover sets, 10 replies removed (2 per servlet: `ret.[any]` under the MUST start, covered by the saved
`ret.[any-taint]`), 10 replies kept (under the exact starts `var(7).String#bytes.$`, `…<string-bytes>.$`; exact
covers do not cover `[any]`, per leaf). Landed: 0 SA cover events in every run.

| Arm | `proj-1446` end | SARIF (33 results, code flows) | SA events, run 3 | Data |
| --- | --- | --- | --- | --- |
| landed | `RUN_LIMIT` run 11 | reference | — | `red/p1446-landed` |
| A1 | `NO_DEMAND_EDGE` run 5 | equal | 4 applications under non-ZERO premises, 3 cover sets, 2 replies removed; SA2 condition 0 | `red/p1446-saall` |

SA2 (blocks) never acts on OWASP: `blockSaCond = 0` in each run of A1. The OWASP effect is SA1 only (A1m = A1).

### 5.3 The fixture under A1 (owner trace, `fixture/trace-ds2-saall.ot`)

| Run | D witnesses (forward) | Why |
| --- | --- | --- |
| 3 | `var(16).MUST => arg(0).[any]` (3), `var(16).b.$ => arg(0).[any]` (3) | The covering record `arg(0).[any-taint] → ret.[any-taint]` is made in run 3 (a current publication); SA covers only by saved records, so the MUST-start reply stays one more run pair (saved-record lag). |
| 5 | `var(16).b.$`, `var(16).b.*` starts only | The saved record of run 3 covers `ret.[any]` and `ret.a.[any]` under the MUST start (`SA_COVER … kept=null`). |
| 7 | `var(16).b.$`, `var(16).b.b.$` | Exact starts: each pair of runs refines the address one field (`b`, `b.b`). |
| 9 | `var(16).b.b.$` | — |
| 11 | none: `NO_DEMAND_EDGE` | The refinement passes the field limit. |

The landed exact-only arms of the fixture (`exactArray*LoopDoSome2`) end in run 9 by the same refinement.

## 6. One root cause for O1 and F1 (revision 2)

### 6.1 Observations that the root cause must explain

| # | Observation | Source | Label |
| --- | --- | --- | --- |
| A | The OWASP cycle: a D reply `ret.[any]` resumes next to the covering N reply `ret.[any-taint]` under the MUST start `var(7).[any-taint]` at `doSomething`; its D witness targets the entry; period 2 (§1, §2.2). | O1 §2 | VERIFIED |
| B | The D reply comes from the callee row of a **finer start**: `arg(1).String#bytes.*/FLOW → {ret.[any]/FLOW}, D` (premise = the deep STAR start of `doSomething`, not the MUST start). | O1 §2.2 step 2 | VERIFIED |
| C | The OWASP state split (53 / 79 / 82 / 108 at b5) is an identity-order effect at the block-1 replay of `doPost`: when R_d (deep MUST results `var(9).X.MUST`) replays before R_s (`var(9).*`), the deep results enter the monotone completion store and reach the loop, block 6 and the deep start `arg(1).String#bytes.*` of `doSomething`. 16 of 16 traced test-launch pairs agree. | `f1/design.md` §F1.14, `f1/evidence-owasp-order.txt` | VERIFIED (F1) |
| D | The block batch alone (RB6-RB8) ends OWASP by empty demand at run 7 in 2 of 2 launches (`bbonly-ow-1..2`), and RB1-RB8 in 3 of 3 launches with 3 different index orders; b5 = 18, b6 = 25; reports equal. | §F1.16 | VERIFIED (F1) |
| E | T1 (canonical index order, state 53) does not end OWASP: run limit 11 in 2 of 2 launches. | §F1.14, `f1/runs/idx-ow-*` | VERIFIED (F1) |
| F | SA-P (F1 port) and SA-P1 (this fork) also end OWASP at run 7, with the same b5 / b6 as the block batch. | §F1.17; §8.2 | VERIFIED |

### 6.2 Which rows each mechanism removes

Hand-off dumps `BIDI_DIAG_HANDOFF` of the F1 launches (`f1/runs/<launch>/OWASP/bidi/console.log`), run 5:

| Launch | Arm | `doSomething` D rows under the deep STAR premises `arg(1).String#bytes.*`, `arg(1).String#<string-bytes>.*` (G-a) | block-6 / `doPost` target rows of the 5 cycle servlets | End |
| --- | --- | --- | --- | --- |
| `otr-ow-1` | native, state 53 | 6 (`00996`, `01000`, `01009`, 2 each) | yes | run limit 11 |
| `idx-ow-1`, `idx-ow-2` | T1 | the same 6 | yes | run limit 11 |
| `bbonly-ow-1` | block batch only | **0** | **0** (the 18 rows are `00624`, `01033`, `01572`, `01988`: chains that end at run 7) | `NO_DEMAND_EDGE` 7 |
| `sap-ow-1` | SA-P (F1 port) | 0 | 0 (the same 18 rows) | `NO_DEMAND_EDGE` 7 |

| Row or fact | Block batch (RB6-RB8) | SA-P1 | Label |
| --- | --- | --- | --- |
| covered finer block results `var(9).X.MUST`, `var(27).X.MUST` | removed at the block replay (96,071 removed block results per OWASP launch) | kept | VERIFIED (F1 counters) |
| finer starts `var(7).String#bytes.*` (block 6), `arg(1).String#bytes.*` (`doSomething`) and their FLOW D rows (G-a, G-b) | not made in restricted runs (no finer actual) | made in run 3, then not demanded again | VERIFIED (b5 rows); INFERENCE (run-3 detail: SA-P b3/b4 294/428 against 302/438) |
| the D reply `ret.[any]` at the MUST offer, its D witness, `TARGET => var(7).MAY`, the G-c backward rows | not made (no finer-start row to apply) | the reply is removed by the saved N cover; the rest is not made | VERIFIED (hand-off); INFERENCE for "not made" under the block batch (no owner trace in the F1 launches) |
| the MUST start `var(7).[any-taint]` | still made (the kept general result `var(9).MUST` makes it) | still made | INFERENCE (code path; not traced under the block batch) |

From b5 on, the two arms hand off the same rows (F1 census: 0 differing owners in 7 launches).

### 6.3 Why T1 (state 53) still cycles and the block batch ends it

T1 orders the **record index** (premise groups). It puts R_s before R_d for the block-1 pairs of `01117`, `01446`,
`01474` and `01985`, so these four lose their deep rows (state 53). The servlets `00996`, `01000` and `01009` keep
their deep rows in every native state and under T1: their covered finer results (block 3/4, `var(27)`) reach the
completion store first in every index order. The block batch orders the **results** of one replay (general first,
per lane) and drops a result with no fresh part, so it removes them too. VERIFIED: the T1 hand-offs at b5 hold the
`doSomething` deep-premise rows of exactly these three servlets (§6.2). INFERENCE (not traced): in these servlets the
covering and the covered result come from records of one premise group, or from one record, so the group order of T1
does not change their arrival order.

### 6.4 The fixture and a second-call-site variant

The plain-Java reduction runs on the F1 build (`699f07f60` + the fixture files of this branch; worktree `wt-o1f`):

| Entry | Native (block batch off) | Block batch on | SA-P1 (p1) | W1 | Data |
| --- | --- | --- | --- | --- | --- |
| `arrayLoopDoSome2` | `POLICY` 13 (cycle) | **`NO_DEMAND_EDGE` 9**; `doSome2` demand rows 0 from run 7 | `NO_DEMAND_EDGE` 11 | `NO_DEMAND_EDGE` 11 | `fixture/bb-{false,true}.xml`, `fixture/rev-all.xml` |
| other 44 entries | equal to landed (45 of 45) | equal to native | equal | equal | same |
| `crossCaller` (NEW: `arrayLoopDoSome2` + a second call `doSome2(w)` with the finer actual `w.b = source`) | `POLICY` 13 | **`NO_DEMAND_EDGE` 9** | `NO_DEMAND_EDGE` 11 | `NO_DEMAND_EDGE` 11 | `fixture/cross-*.xml` |

All reports equal (each `confirmed`). The second call site makes a finer start of `doSome2` in a ZERO context, but
that start is not renewed by demand, so it does not keep the cycle alive; the block batch still ends it.

### 6.5 The root cause (one statement)

> **A covered finer result makes a finer start next to the coarse MUST start of the same value.** In a restricted
> run, a replay of saved block records sends a finer MUST result (`var(9).X.[any-taint]`) of a value that also gets
> the coarser result (`var(9).[any-taint]`). The monotone completion store keeps the first arrival, so the finer
> result goes on when it arrives first (record-index order: F1; result order: `00996`, `01000`, `01009`). Downstream
> it makes a finer STAR start of the helper (`doSomething: arg(1).String#bytes.*`). That start has a FLOW D row
> (inside read; real demand per instance, §4 Q1). The row also applies to the coarse MUST offer of the same helper,
> where it resumes as a D reply next to the N reply that covers it (§1 steps 1-3). Its D witness targets the entry
> (MUST start: target = entry), and the backward answer renews the same start: period 2. When the finer result
> arrives second, the store drops it and there is no cycle (state 53 servlets, fixture with the block batch).

So the maker of O1 is the same as the maker of F1: the order-dependent pass of a covered finer result at a replay
into a monotone store. O1 is the steady-state consequence at the coarse MUST offer; F1 is the launch-to-launch
difference of the same pass. The first draft (§1 item 6: "the defect is D2") named a later point of the same chain:
SA1 under every premise removes the product (the D reply), not the maker.

## 7. The review findings

| # | Finding (reviewer) | Check | Result | Verdict |
| --- | --- | --- | --- | --- |
| 1 | The Conductor run-7 cost is SA-P1, not SA-P2. | Paired launches on one build (coordinator): flag off run 7 = 25.5 s, b7 rows 42,994; `methods` run 7 = 29.9 s, b7 46,005. Earlier pair: landed 23.6 s / 43,150; `methods` 33.9 s / 43,873. `methods` run-7 census: 12,278 scratch cover sets, 89,943 per-leaf applications, 30,779 replies removed, 317 reduced, SA2 = 0. | SA-P1 costs +17 % to +43 % in run 7 and +2 % to +7 % b7 rows, in both pairs. The first-draft inference (cost = SA2) was wrong. | **CONFIRMED** |
| 2 | Cleaners break A-MONO: a RemoveAll cleaner one field below a MUST node makes N `r.[any-taint]/{f}`; the MAY D `r.[any]` keeps no exclusion; after SA removes D `r.[any]`, `sink(r.f)` has no D witness. Applies to landed SA too. | Fixture entries `cleanZero*` (ZERO premise, landed SA acts) and `cleanLoop*` (block premise), cleaners `arg0.b` (RemoveMark, EXACT), `arg0.b.[any]` (RemoveMark, BELOW), `arg0.b` RemoveAll (AT_AND_BELOW), 6 modes each (`none`, `off`, `methods`, `p1`, `w`, `w1`). | Code path CONFIRMED (`Clean.kt:190-202`; landed SA removes the D reply in run 3: `replyRemoved = 1` in 3 of the 4 `cleanZero*` entries). Reports and ends equal in all 6 modes, also against `none` (no SA). The RemoveAll entries have no report in any mode: natively the D witness at `sink(r.b)` is refuted by the backward run 2 (the cleaner removes every mark at `r.b` in every run), so it cannot become a confirmed result. A difference is possible only for a **provisional** entry of an unresolved D witness at the run limit. EXACT and BELOW cleaners keep `r.b` (`EXACT` does not clean a MUST leaf; BELOW keeps `r.b`), so the N witness exists. | **CONFIRMED in code; no lost confirmed sink** (fixture + argument). Landed SA has the same exposure (user question U3). W has none (W reads the saved N target at the sink). |
| 3 | Dropping `isZero` brings `PremiseSet` caller premises into SA1; an orphan ND N target never confirms, so a removed D witness can lose a target or seed. | Census `saSetApps` (SA1 applications under a `PremiseSet` caller premise); `MustCoverNdTargetAttackTest` ported with all modes; a deep variant (field chain of 6, limits 1,1,2,…,12) so that the N target `{a,b}` is saved before the D route confirms. | `saSetApps = 0` on OWASP and Stirling-PDF (all runs). ND attack, shallow: confirmed in all 6 modes (the D arm confirms in run 3, before W can read a saved target). **Deep: rule W loses the confirmed sink** (end `NO_DEMAND_EDGE` 5, no entry; native: confirmed, run 7); W1, `methods`, `p1`: confirmed, run 7. | **CONFIRMED for W** (unsound under `PremiseSet` premises). For SA-P: not exercised (no `PremiseSet` caller premise on OWASP and Stirling-PDF); **SA-P1 is scoped to ZERO and single premises (`p1`; no `PremiseSet`, as HZ)**, so the ND orphan cannot occur by construction (`O1Witness.Nd`). |
| 4 | SA7 re-emission under every premise passes `[].must` through ALIASES where native passes `[f].may`: new N alias facts. | `MustCoverApply.Vec.sa7_more` (decide). | True. "SA-P adds no fact" holds at the resume point only. The landed SA has the same property under ZERO. | **CONFIRMED** (claim corrected in `O1SaAnyPremise.lean` item 4) |
| 5 | Escaped finer D leaves become new D-layer callee starts with no N rows under their premise; HZ cannot cover them. | Census `dInitials` / `nInitials` at offers of forward restricted runs. | `dInitials = 0` in every launch: restricted offers admit starts only from the hand-off demand (`emitRestrictedInitials` → `config.demand.initials`), so a finer D leaf does not make a new start; it links (D link) to a demanded start. The volume symptom is measured instead: SA-P1 adds +2 % to +7 % b7 rows on Conductor (finding 1). | **PLAUSIBLE as a cost; not as new starts** (census site counts admitted starts, not D links: blind spot B5) |
| 6 | `saP` ignores its premise, so the "no ZERO hypothesis" theorems say nothing about target propagation. | New model `ApSpec/O1Witness.lean`: premises as member lists, sites bind members with a layer (`applyTarget`, `KaryJoin`, `emitTargetBinding`). | True for the first draft. Now PROVED: a NORMAL join is a DEMAND join; with the N arm only, the join sites are the N sites; a site is lost exactly when it joins in D and not in N; an ANCHOR (some N join) keeps the sink reached upward. Vectors `Nd` (loses every join), `Single` (keeps c1), `SingleOrphan` (loses: no anchor). | **CONFIRMED and closed in the model** |

## 8. Candidate rules and measurements

### 8.1 Candidates

| Id | Label | Rule | Site |
| --- | --- | --- | --- |
| RB6-RB8 | NEW (F1 part 2, `f1/design.md` §F1.15) | One block replay of one offer is one batch; lane = (exit, original premise, loop gate); results arrive general-first at a scratch `ConclusionGroup`; a result with no fresh part is removed. | per block replay (offer), restricted runs |
| SA-P1 (`p1`) | CHANGED (SA1, SA5; reverses D2 for methods) | SA1 acts under ZERO and under every single (`InitialAp`) caller premise. `PremiseSet` caller premises keep the CURRENT application (the HZ domain). SA2 stays ZERO-only. | per DEMAND `InitialAp` publication applied at an offer |
| W (reviewer) | NEW | A witness in a forward restricted run makes no DEMAND arm when the saved `NormalTarget` of the same owner, scope, premise and sink exists. | per witness with a D arm |
| W1 | NEW | W for ZERO and single premises only. | same |

### 8.2 Projects (single launch per arm, `scripts/benchmark_bidi_projects.py --sides bidi`)

| Project | Arm | Build | End | Engine | Heap after GC | Forward hand-off rows b3 / b5 / b7 / b9 / b11 | Results | Data |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| OWASP | landed | O1 `b7b8576d2` | `RUN_LIMIT` 11 | 123.9 s | 7,236 MB | 303 / 82 / 117 / 117 / 117 | 2,633 | `projects/landed-OWASP` |
| OWASP | SA-P1 (`p1`) | O1 rev 2 | **`NO_DEMAND_EDGE` 7** | 118.8 s | 6,686 MB | 295 / 18 / 0 | 2,633, flows equal | `projects/p1-OWASP` |
| OWASP | W1 | O1 rev 2 | `NO_DEMAND_EDGE` 9 | 118.7 s | 6,831 MB | 286 / 49 / 53 / 0 | 2,633, flows equal | `projects/w1-OWASP` |
| OWASP | block batch only | F1 `699f07f60` | **`NO_DEMAND_EDGE` 7** (2 of 2) | — | — | b5 18, b6 25 | equal | `f1/runs/bbonly-ow-*` |
| OWASP | RB1-RB8 | F1 | **`NO_DEMAND_EDGE` 7** (3 of 3, 3 index orders) | — | — | b5 18, b6 25 | equal | `f1/runs/rbb-ow-*` |
| Stirling-PDF | landed | O1 `b7b8576d2` | `RUN_LIMIT` 11, slow form | 89.7 s | 6,592 MB | 1,500 / 980 / 769 / 779 / 969 | 34 | `projects/landed-Stirling-PDF` |
| Stirling-PDF | SA-P1 (`p1`) | O1 rev 2 | `RUN_LIMIT` 11, fast form | 63.2 s | 6,931 MB | 1,489 / 889 / 662 / 576 / 617 | byte-identical | `projects/p1-Stirling-PDF` |
| Stirling-PDF | W1 | O1 rev 2 | `RUN_LIMIT` 11, slow form | 89.5 s | 5,783 MB | 1,498 / 970 / 744 / 767 / 957 | byte-identical | `projects/w1-Stirling-PDF` |
| Stirling-PDF | RB1-RB8 | F1 | `RUN_LIMIT` 11, fast form (2 of 2, launch-identical from b4) | 52.8-53.4 s | — | b5 892, b7 662 | byte-identical | `f1/runs/rbb-st-*` |
| conductor | flag off / `methods` (paired, one build) | O1 `b7b8576d2` | `TIMEOUT` run 8 | run 6: 301.4 / 307.9 s; run 7: 25.5 / **29.9 s** | — | b7 42,994 / **46,005** | 7, equal | `projects/pair-{off,methods}-conductor` |
| conductor | landed / `methods` (earlier pair) | same | `TIMEOUT` run 8 | run 7: 23.6 / **33.9 s** | — | b7 43,150 / 43,873 | 7, equal | `projects/{landed,methods}-conductor` |
| conductor | RB1-RB8 | F1 | `TIMEOUT` run 8 | run 6 **247.6 s**, run 7 **17.4 s**; block batch cost 120 s (102 s in run 8) | — | b7 **33,167** | 7, byte-identical | `f1/runs/rbb-cond-1` |
| conductor | W1 | — | not launched: W1 failed the suite gate first (§8.3, rule 7) | | | | | |

ThingsBoard: not needed for this choice. All three candidates act in restricted runs only (run ≥ 2); ThingsBoard
runs out of memory in run 1 in every arm of the landing gate. (INFERENCE from code + landing data.)

Reduced OWASP: `proj-5` and `proj-1446` end at run 5 under SA-P1 (A1m = `methods`; `saSetApps = 0`, so `p1` =
`methods` there) and at run 9 under W1 (`red/p5-w1`, `red/p1446-w1`); SARIF equal (37, 33 results).

### 8.3 Suites, fixtures, rule suite

| Gate | SA-P1 | W1 | Block batch (F1) |
| --- | --- | --- | --- |
| dataflow suite | A1 (SA-P1 + SA-P2): 2 failures, the D2 pins T6, T14 of `MustCoverApplyTest` (first draft §7.2). `p1` is a subset of A1. | **18 failures** of 2,838: 3 `AcyclicTerminationBaselineTest` pins end earlier (`NO_DEMAND_EDGE` instead of `RUN_LIMIT`), and **route-service pins**: `DistinctMarkOriginServiceTest` "native baseline refines the second marking route at run 5" (ends 3), `RecursiveWrapperTerminationTest` "both recursive marking origins are served before natural run 9" (ends 7), `UniformCoverageOriginAuditTest` "retains a later exact track from the second source", `G6DropFormFixtureTest` (5), `MustCoverApplyPairTest` T22 native routes, 3 run-101 cycle pins (`unit/dataflow-w1`). | 1 failure: `rootMayRenewal` ends at run 7 instead of the pinned run 9, same report (§F1.16). |
| 6 acyclic baselines | unchanged (A1) | 3 of 6 pins changed (end earlier) | 1 of 6 pins changed (end earlier) |
| jvm suite | A1: 474 / 0 failures | not run (stopped after the dataflow gate) | — |
| rule suite | A1: 786 / FN 0 / FP 0 (equal) | not run | 786 / 0 / 0 (equal) |
| fixture (45 entries + 8 cleaner entries + `crossCaller`) | only `arrayLoopDoSome2` changes (`POLICY` 13 → 11); cleaner entries equal | the same | only `arrayLoopDoSome2` changes (→ 9) (45 entries) |
| ND attack, shallow / deep | confirmed / confirmed | confirmed / confirmed (W: deep **lost**) | not run |

W1 removes the D arm of a second route whenever the first route already saved an N target for the same owner,
premise and sink. Its key has no mark, location or route: under ZERO it joins all sources, and under one start it
joins all paths. The suite pins show exactly the user rule "serve every route" (a second route to a confirmed sink
stays served, even with identical reports). SA-P1 covers by the location-and-mark relation per input leaf, so it
keeps those routes (A1 passes these pins).

### 8.4 Execution site and volume

| Operation | Site | Volume (largest measured) | Cost |
| --- | --- | --- | --- |
| RB6-RB8 batch | per block replay of one offer, restricted runs | OWASP 135,026 batches, 509,528 results, 96,071 removed; Stirling 60,585 batches, 71,635 removed; conductor 22.9 M results in lanes of 2+, 4.6 M removed | OWASP 0.5-0.6 s, Stirling 1.1 s, **conductor 120 s** (4.5 µs per result; F1 U5: needs a cheaper path for large lanes) |
| SA-P1 condition + per-leaf + scratch cover | per DEMAND `InitialAp` publication at an offer | OWASP run 3: 119 applications, 94 cover sets, 23 removed; Stirling: 554 / 538 / 346 / 318 / 341 per-leaf (runs 3-11); conductor run 7: 89,943 per-leaf, 12,278 cover sets, 30,779 removed | conductor run 7 +4.4 s and +8.4 s against the paired / earlier control (+17 %, +43 %) |
| W1 lookup | per witness with a D arm, forward restricted runs | OWASP 681 / 112 / 39 lookups, 122 / 72 / 0 skips (runs 3 / 5 / 7); Stirling 239 / 180 / 124 / 54 / 81 lookups, 0 / 5 / 19 / 1 / 1 skips, `wSetMatch` 28 in runs 5 and 11 | negligible (one hash lookup) |

## 9. Choice by the design guide

| Guide rule | Block batch (F1 RB6-RB8) | SA-P1 | W1 |
| --- | --- | --- | --- |
| 1. Real trace | the O1 trace and the F1 trace are one chain (§6.5) | the O1 trace | the O1 trace |
| 2. Fix the earlier rule; no repair rule | fixes the maker (the pass of a covered finer result at the replay); one rule with RB1-RB5 for F1 | removes a product of the maker (the D reply); reverses D2 | removes a later product (the D arm); new rule, and W needed a premise-scope repair (W → W1) after the deep ND attack |
| 6. Gate | OWASP ends in 5 of 5 launches; Stirling fast and launch-identical; reports equal; conductor run 7 faster but **120 s batch cost** in run 8 | OWASP ends; Stirling fast (1 of 1; F1: 3 of 3); reports equal; **conductor run 7 +17-43 %** | **fails**: 18 dataflow failures, route-service pins |
| 7. One rule in | O1 adds no rule if F1's rule lands | one changed rule | withdrawn |
| 9. Outermost layer | per replay (normal form of one replay) | per reply | per witness (outer), but withdrawn |
| 10. Trivial alternative | the trivial alternative for O1 is "no O1 rule; land F1's replay normal form": it ends every observed instance (OWASP, fixture, `crossCaller`) | needed only if F1's rule does not land | — |

**Decision proposed: O1 has no rule of its own. O1 closes with F1's replay normal form (RB1-RB8: RB6-RB8 end the
OWASP cycle, RB1-RB5 end the Stirling-PDF split).** SA-P1 stays a measured fallback, for the case that RB6-RB8 cannot
get a cheap enough path on conductor (F1 U5). W and W1 are withdrawn.

What O1 adds to F1's gate: the fixture entries `arrayLoopDoSome2` and `crossCaller` must end (`NO_DEMAND_EDGE` 9
with the block batch), and OWASP must end by empty demand in each launch.

## 10. Semantic scope

| Change | CURRENT | NEW | Invariants |
| --- | --- | --- | --- |
| O1 (proposed) | — | none of its own; RB6-RB8 of F1 (`f1/design.md` §F1.19) | F1 proofs (`ReplayBatch.lean`: RB4 = CURRENT under one arrival order; order independence) |
| SA-P1 (fallback) | SA1 under ZERO only (D2); a D reply under a single non-ZERO caller premise resumes; its witness makes a target and a seed | SA1 under single non-ZERO premises too: the covered part of the reply does not resume | `saP_pairs`, `removed_sink_normal`, `O1Witness.nOnly_sites` + ANCHOR (the N arm of the same premise reaches the same sink; a single premise joins at every N-bound site); A-MONO is ASSUMED (cleaner exposure, finding 2); SA7 alias facts (finding 4) |
| W, W1 (withdrawn) | — | — | `O1Witness.Nd` (W loses every join), deep ND attack, suite pins |

Unchanged by the proposal: the cover relation N.6, HZ, H1S, the backward run, the hand-off format, SA1/SA2 under
ZERO (landed), run 1.

## 11. Proofs and model differences

| Claim | Theorem | File | Label |
| --- | --- | --- | --- |
| STAR does not cover MAY per instance; the caller cover under a MUST actual is sound | `star_not_cover_may`, `no_per_instance_cover`, `must_actual_covers`, `caller_cover_sound` | `spec/lean/ApSpec/O1FlowStar.lean` | PROVED |
| SA-P facts: landed = SA-P under ZERO; no new fact at the resume point; a removed D witness has an N witness of the same premise at the same location; pairs kept | `saLanded_zero`, `saLanded_nonzero`, `saP_sub`, `removed_normal_witness`, `removed_sink_normal`, `saP_pairs` | `spec/lean/ApSpec/O1SaAnyPremise.lean` | PROVED (relative to INV-R, A-LEAF) |
| Target joins after a removed D arm: N ⊆ D; N-only sites; lost sites; ANCHOR | `joinsN_joinsD`, `native_sites`, `nOnly_sites`, `lost_iff`, `anchor_keeps` | `spec/lean/ApSpec/O1Witness.lean` (NEW) | PROVED |
| W under a `PremiseSet` loses every join (ND attack); a single premise keeps its N sites; a single premise with no N site loses its join | `Nd.native`, `Nd.nOnly`, `Single.*`, `SingleOrphan.*` | same | PROVED (decide) |
| The OWASP vector | `Vec.*` | `O1SaAnyPremise.lean` | PROVED (decide) |

`#print axioms`: `propext`, `Quot.sound` or none; no `Classical.choice` (`lean-check2.log`). The replay normal
form (the proposed fix) is proved in F1 (`ReplayBatch.lean`), not here.

| Model vs production | Effect | Label |
| --- | --- | --- |
| `O1Witness` models one target row and its join sites in one run; production saves N targets across runs (`config.normalTargets`) | the ANCHOR of a saved N target can be a site of an earlier run (W's failure in the deep ND attack) | VERIFIED (deep ND attack) |
| A-MONO (a covered D fact gives only locations of its cover's image) | false under an AT_AND_BELOW cleaner one field below a MUST node; only provisional entries can differ (finding 2) | VERIFIED (code, fixture); INFERENCE (argument) |
| The finer-start chain (§6.5) is not in a Lean model | the proposal relies on F1's normal-form theorems and on measurements | ASSUMED |

## 12. WI verdict and withdrawal

| Rule | Gain | Negative consequence | Verdict |
| --- | --- | --- | --- |
| RB6-RB8 (F1) for O1 | ends the OWASP cycle (5 of 5 launches), the fixture cycle and `crossCaller`; removes the maker; launch-identical hand-offs | conductor batch cost 120 s (F1 U5); `rootMayRenewal` pin moves (earlier end) | **WI for O1 through F1**, if F1's cost item U5 is solved. Withdraw if a fixture entry or OWASP launch keeps a period-2 cycle, or if a report changes. |
| SA-P1 | ends OWASP (run 7) and the fixture cycle (run 11); Stirling fast form | conductor run 7 +17-43 %, b7 rows +2-7 % (two pairs); reverses D2; cleaner exposure widened to single non-ZERO premises; SA7 alias facts under more premises | **Not WI now** (a negative consequence on conductor). Fallback only if RB6-RB8 does not land. |
| W | ends OWASP (W1: run 9) | loses a confirmed sink (deep ND attack) | **Withdrawn** (unsound) |
| W1 | ends OWASP at run 9 | fails 18 dataflow tests: stops serving second routes (user rule "serve every route") | **Withdrawn** (rule 7) |

## 13. Blind spots

* B1. The claim "the D reply is not made under the block batch" rests on hand-off dumps and fixture frontiers, not on
  an owner trace of the offer (F1 launches have no O1 trace events). INFERENCE.
* B2. The "result order" explanation for `00996`, `01000`, `01009` under T1 is not traced (§6.3).
* B3. Only one shape outside the block replay was tried (`crossCaller`); it did not cycle on its own. A finer start
  that is renewed by demand from another source (not a covered result) would need SA-P1 or another rule. Not found.
* B4. The cleaner exposure of landed SA (finding 2) is argued for provisional entries; no project measured a
  provisional difference, and no fixture with an unresolved D witness at the run limit was built.
* B5. The finding-5 census counts admitted starts, not D links of finer leaves; the cost is measured as hand-off rows.
* B6. Single launches (guide rule 6); conductor run 7 has launch noise (load 5.8 in one `methods` launch, 10-15 in
  runs 1-3 of `pair-off`), but both pairs agree in sign.
* B7. W1 was not launched on conductor and its jvm suite / rule suite were stopped: W1 failed the dataflow gate first.
* B8. `saSetApps` (SA1 under `PremiseSet` premises) was measured on OWASP and Stirling-PDF only (0); conductor not.

## 14. Open questions for the user

1. **Close O1 with F1's replay normal form (RB1-RB8) and no O1 rule?** Recommended. It removes the maker of both
   items (§6.5). It depends on F1's cost item U5 (conductor batch cost).
2. **Keep D2.** The first draft asked to reverse D2 (SA-P). Revision 2 does not ask it: SA-P1 is a fallback only.
   If the user wants SA-P1 anyway (for shapes not yet seen, B3): scope it to ZERO and single premises (the HZ
   domain), methods only, and accept the conductor run-7 cost (+17-43 %).
3. **Landed SA and cleaners (finding 2).** Landed SA under ZERO can remove a D witness that a cleaner made spurious
   (A-MONO fails one field below a MUST node). The measured effect is none; the argued effect is limited to
   provisional entries of unresolved D witnesses at the run limit. Accept as is, or ask for a fixture that pins it?
4. **Rule W (reviewer).** Withdrawn: W loses a confirmed sink in the deep ND attack, and W1 stops serving second
   routes (18 dataflow pins). Confirm.
5. **Pins that move.** With RB6-RB8, `rootMayRenewal` ends at run 7 (pinned 9). Re-pin with F1 if F1 lands.

## 15. Checklist (design guide)

| Item | Where | Status |
| --- | --- | --- |
| Failure class and real trace | §2, §6.1 | done: OWASP 5 servlets, period 2; one chain with F1 (§6.5) |
| Ablation on the real case | §5, §6.2-§6.4 | done: SA-P1 / A1m; F1 natural orders, T1, block batch only; fixture with the block batch |
| Native prototype results | §8 | done: SA-P1, W1 (OWASP, Stirling-PDF; conductor pairs for SA-P1); block batch from F1 |
| Execution site and volume | §8.4 | done |
| Semantic scope | §10 | done |
| Proof scope and model differences | §11 | done |
| Withdrawal condition | §12 | done |
| WI classification | §12 | O1: no rule of its own; RB6-RB8 WI through F1; SA-P1 fallback, not WI; W, W1 withdrawn |
| Proofs | §11 | done, constructive |

## 16. Raw evidence (this directory)

| Path | Content |
| --- | --- |
| `design-v1.md` | the first draft (SA-P) |
| branches | `proto/o1-20261201` `6a9aa2c56` (rev 2: W/W1, `p1`, census, fixtures, ND attack, `O1Witness.lean`; first draft `b7b8576d2`); `proto/o1-bbfixture-20261201` `80885b0a2` (fixture on the F1 block-batch build `699f07f60`). Not pushed. |
| `proj-5/`, `proj-1446/`, `run-reduced.sh` | reduced OWASP projects and launcher |
| `red/p5-*`, `red/p1446-*` | reduced launches: landed, A1 (`saall`), A1m (`methods`), W1 (`w1`) |
| `fixture/landed-all2.*`, `fixture/saall-all.*`, `fixture/trace-ds2*` | first-draft fixture runs |
| `fixture/rev-all.xml`, `fixture/rev-clean.xml` | 51 entries × 6 modes; cleaner entries × 6 modes |
| `fixture/bb-{false,true}.xml`, `fixture/cross-*.xml` | fixture on the F1 build, block batch off/on; `crossCaller` in both builds |
| `unit/nd-attack*/` | ND attack (shallow, deep) × 6 modes |
| `unit/dataflow-w1/` | dataflow suite under W1 (18 failures) |
| `unit/{dataflow,jvm}-saall`, `rule-suite/bidi-saall` | first-draft suites under A1 |
| `projects/{landed,saall,p1,w1}-{OWASP,Stirling-PDF}`, `projects/{landed,saall,methods,pair-off,pair-methods}-conductor` | project launches (JFR files deleted) |
| `queue3*.sh`, `queue4.sh`, `fixture-*.sh` | scripts of revision 2 |
| `lean-check2.log` | Lean build and `#print axioms` of `O1FlowStar`, `O1SaAnyPremise`, `O1Witness` |
