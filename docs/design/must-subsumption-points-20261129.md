# Rule MS: MUST subsumption at the escape points of a DEMAND fact

Status: PROTOTYPE, gated 29 November 2026. Follows
[must-cover-reply-20261128.md](must-cover-reply-20261128.md) (rule MC).
Verdict (§11): **not WI yet.** The recommended form (HI, §3.3) ends
OWASP, makes Conductor run 7 about 2 times faster than native, and keeps
results, SARIF and routes equal. Open items: one dataflow test, two
reviewer attacks without fixtures, and the full gate of the final form.
Decisions: §13.

Questions of the user (29 November):

1. "I didn't get the Conductor problem. It seems that MUST also covers
   those demand edges."
2. "We should clarify the MUST subsumption rule application points.
   Always apply the subsumption to the captured inputs of rule
   conditions. Also apply the rule to the summary edges and during the
   hand-off. It seems that these application points are enough: the
   subsumed demand edge will not escape the iteration."
3. "The only remaining caveat is source rule handling: we will have 2
   conclusions, one at the normal layer and one at demand. Maybe we also
   need some subsumption rules for this situation."

Answers in short:

1. Yes. Under the start of the Conductor loop body, the NORMAL MUST
   fact covers the coarse DEMAND reply and the 34 finer DEMAND facts too
   (§2). MC acts only at the reply, so the finer facts went out. When the
   cover also acts at the summary edges or at the hand-off, the Conductor
   widening is gone, and run 7 is faster than native (§6.3).
2. The three points are not enough. On OWASP they cover 0 of the
   escaping DEMAND rows. The NORMAL MUST cover of those rows is a
   conclusion of a different premise (the MUST premise next to the STAR
   premise). It is valid only for the MUST actual, so only the offer can
   apply it (§4). And the cover at a sink (the rule-condition input) is
   not valid: it stops serving a second route (§5). The working set is:
   the hand-off (per premise) plus the offer (MC).
3. The cover relation of §1.2 handles the unprotected pair (a NORMAL
   EXACT or MUST conclusion covers the DEMAND conclusion at the same
   coordinates). Protected pairs need a lane rule (§7).

Follow-up (29 November): [must-subsumption-handoff-20261129.md](must-subsumption-handoff-20261129.md)
(rule MS-T: the cover at the hand-off only, on captured rule-condition
edges, with a provenance closure; proposed WI).

Design rules: [design-guide.md](../../spec/design-guide.md).

Branches (not pushed):

- `proto/must-subsumption-20261129` (`691decf97`, on the MCT branch
  `730b5af43`): rule MS at publication and the forward hand-off. Flag
  `-Dorg.opentaint.bidi.mustCoverSummary=on|shadow` (environment
  variable `OPENTAINT_BIDI_MUST_COVER_SUMMARY`).
- `proto/must-subsumption-refine-20261129` (`4e11bda1e`): mode
  `mustCoverSummary=handoff` (the hand-off only), and
  `-Dorg.opentaint.bidi.mustCoverNoIdentity=true` (§3.2).
- The flags of MC (`mustCoverReply`) and MCT (`mustCoverTarget`) are on
  both branches.

Data paths are relative to
`/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/`. Code paths
are relative to
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`.

Labels: **VERIFIED** means measured in a launch or read in the code.
**INFERENCE** means a conclusion from VERIFIED facts that no launch
tested directly.

## 0. Summary

| Item | Result |
| --- | --- |
| Question 1 | VERIFIED in the native store dump: under the premise `var(3).MUST/T` of the loop body of `ParametersUtils#replace`, the NORMAL row `var(3).MUST/T` covers every unprotected DEMAND row (§2). |
| Cover relation | CL: a NORMAL conclusion covers a DEMAND conclusion of the same owner, exit and premise when it holds all of its locations (§1.2). |
| Points tested | Publication of a summary edge (P), forward hand-off (H), sink witness (T, = MCT), offer reply (O, = MC) (§3). |
| OWASP | P, H and T cover nothing that matters: the run limit, run 11. With O: NO_DEMAND_EDGE in run 7, in every arm that has O (§6.2). |
| Conductor | P or H remove the MC widening. HI (H + O): run 7 35.5 s against 1m 6s native and 2m 59s MC; H7 44,975 against 85,526 and 187,480 (§6.3). |
| Stirling-PDF | UR (P + H + T + O), 3 launches: the slow form in all 3, as native in queue 57; results, SARIF, routes equal per launch; fewer hand-off rows (§6.4). |
| Suites | UR: jvm and rule suite equal. Dataflow: 6 new failures. 2 are the expected baseline end assertions (O), 3 come from T, 1 from P/H (§6.5). HI: jvm and rule suite equal; dataflow: the 2 baseline end assertions and the one P/H test (§6.6). |
| Rule-condition input (T) | Not valid: it fails `UniformCoverageOriginAuditTest`, which pins the second route to a sink (§5). Removed. |
| Reviewer attack | 9 attacks; 5 CONFIRMED in the code. Two are fixed in HI (identity covers, T). Two need fixtures (§9). |
| ZERO premise | The exclusion proposed in §4.3 is WITHDRAWN (user, 29 November: the cover CL is sound; no exclusions such as the ZERO premise; design the application points). |

## 1. Notation

The notation is the notation of the cycle document and of the MC
document §1: runs, HN, the fact text `base.path.TAIL/MARK,LAYER`, offer,
reply, NT / DT, CURRENT / NEW. In the store dumps a row prints as
`premise | conclusion`; `D,P` is a protected DEMAND row.

### 1.1 Escape points

A DEMAND fact of a forward run leaves its method through these points
(VERIFIED in the code):

| Point | Name | Where |
| --- | --- | --- |
| P | publication | a summary packet goes to the callers (`BlockRunState.kt`, `RunSummaryStore.addAdmittedAll`) |
| H | hand-off | the DEMAND summary rows go to the next backward run (`RunSummaryStore.demandEdges`, users `driver/HandOff.kt`, `driver/BlockHandOff.kt`) |
| T | rule input | a sink witness makes a `DemandTarget` and a backward seed (`RunMethodLocalServices.witness`) |
| O | offer | a callee reply goes into the caller at one call (`RunMethodCallServices.applySummary`, saved replay) |

### 1.2 Cross-layer cover CL

Let `d` be a DEMAND conclusion and `n` a NORMAL conclusion of the same
owner, scope, exit and premise, with the same base. `d` and `n` are not
protected (`nonSubsumable == null`). Then `n` covers these parts of `d`
(`store/CrossLayerCover.kt`):

| `n` at path `p` | covers in `d` |
| --- | --- |
| TAINT MUST `{E}` | at `p`: every EXACT mark; every any-tail mark (MAY, MUST, STAR) if `E ⊆ E(d)`. Below `p`, when `E` admits the first step: every mark. |
| TAINT EXACT | at `p`: every EXACT mark. |
| FLOW MUST `{E}`, mark exclusion `mx(n) ⊆ mx(d)` | at `p`: any tail if `E ⊆ E(d)`. Below `p` (first step admitted): every position. |
| FLOW EXACT or STAR, `mx(n) ⊆ mx(d)` | at `p`: the same tail, if `E ⊆ E(d)`. |

The part of `d` that is not covered stays (`withRoot`). REACH rows and
protected rows stay.

## 2. Question 1: the Conductor case

Native store dump, run 5, `ParametersUtils#replace(Map, …)`, block 2
(entry and exit port 40), premise `var(3).MUST/T`
(`mcdiag/conductor-native-d/store-run5.txt`). VERIFIED:

| Row | Layer | Covered by CL |
| --- | --- | --- |
| `T[ANY_TAINT]N{var(3).$, var(3).MUST, var(3).Iterable#Element.$, …}` | N | (the cover) |
| `T[ANY]D{var(3).MAY/T}` | D | yes, by `var(3).MUST/T` (E empty) |
| `T[ANY]D{var(9).MAY/T}` | D | yes, by `var(9).MUST/T` |
| `T[ANY_TAINT]N,P{var(3).Map#MapValue.MUST, …}` | N, protected | (a cover in the protected lane) |
| `T[ANY]D,P{var(3).MAY/T}` | D, protected | no: the protected NORMAL lane is at `Map#MapValue`, below `var(3)` |
| FLOW premise `var(3).MUST/FLOW`: `F[ANY M{xss,path}]D{var(3).MAY/FLOW}` | D | yes, by `F[ANY_TAINT M{}]N{var(3).MUST/FLOW}` (`{} ⊆ {xss,path}`) |

The MC arm of the same dump has the 34 finer DEMAND rows under this
premise (`var(3).$`, `var(3).Iterable#Element.$`,
`var(3).Map#MapValue.MAY`, …, MC document §7.1). Each one is at or
below `var(3)`, so `var(3).MUST/T` covers each one.

So the user is right: the cover that MC applies to the reply also
holds for the rows that the reply used to hold under it. MC applied it
at one point only, so the rows went out (MC document §7). §6.3 shows
that the cover at P or H removes this.

## 3. Prototype

### 3.1 Rows

| Row | Label | Rule |
| --- | --- | --- |
| R0 | CURRENT | Layers never subsume each other in a store (ap.md, store law T3). |
| R1 (P) | NEW | Forward restricted run: `addAdmittedAll` removes the CL-covered part of an offered DEMAND packet, against the NORMAL rows of the same premise in the same store at that moment. |
| R2 (H) | NEW | Forward restricted run: `demandEdges(FORWARD)` removes the CL-covered part of each DEMAND row, against the final NORMAL rows of the same premise. The store keeps the row. |
| R3 (T) | NEW, then removed | MCT (MC document §9.1): a DEMAND sink witness covered by a NORMAL MUST witness of the same start makes no `DemandTarget` and no seed. |
| R4 (O) | NEW | MC (MC document §3): drop a DEMAND MAY reply at a NORMAL offer when the saved NORMAL MUST results of the same offer cover it. |
| R5 | NEW (refinement) | With `mustCoverNoIdentity`, the identity part of a NORMAL call-summary row (the part equal to the start fact, §9 attack 1) is not a cover: in R1 and R2 for root stores, and in the saved covers of R4. Block stores keep all covers. |

### 3.2 Arms

| Arm | P | H | T | O | R5 |
| --- | --- | --- | --- | --- | --- |
| H | x | x | | | |
| U | x | x | x | | |
| UR | x | x | x | x | |
| R | x | x | | x | |
| RI | x | x | | x | x |
| **HI** (recommended) | | x | | x | x |

### 3.3 Why HI

H acts only on what crosses to the next backward run. It does not change
the current run, so it has none of the in-run attacks 1, 4 and 5 of §9.
On Conductor it gives the same effect as P + H (§6.3). P adds no
measured gain. O is necessary for OWASP (§4). T is not valid (§5).

## 4. Question 2: why the summary and hand-off points are not enough

### 4.1 OWASP: the cover of the escaping row is in another premise

Arm U, OWASP, run 7, owner `BenchmarkTest00996$Test#doSomething`
(`msgate/OWASP-U-d/store-run7.txt`). VERIFIED:

| Premise | Conclusions |
| --- | --- |
| `arg(1).String#bytes.*/FLOW` (STAR) | D `{ret.MAY/FLOW}`; N `{ret.*/FLOW, ret.String#<string-bytes>.*/FLOW, ret.String#bytes.*/FLOW}` |
| `arg(1).String#bytes.MUST/FLOW` | N `{ret.MUST/FLOW}` |
| `arg(1).String#bytes.[].*/FLOW` | D `{ret.String#<string-bytes>.MAY, ret.String#bytes.MAY}`; N `{ret.*/FLOW}` |
| `arg(1).String#bytes.[].MUST/FLOW` | N `{ret.CharSequence#content.MUST/FLOW}` |

The DEMAND row `ret.MAY` of the STAR premise is in the hand-off of every
forward run (H5, H7: 10 such rows per run in 5 owners). Its own premise
has only STAR NORMAL rows, and STAR does not cover MAY (a STAR row keeps
the premise suffix; MAY does not). The NORMAL MUST row `ret.MUST` that
covers it belongs to the MUST premise. Counts in arm U: P checks 10 to
50 DEMAND packets per forward run and covers 0; H checks 20 rows per
forward run and covers 0 (`gate-queue62.out`).

### 4.2 Why the cover is valid only at the offer

The STAR premise also matches actuals that the MUST premise does not
match, for example a NORMAL EXACT actual `arg(1).String#bytes.f.$`. For
such an actual the DEMAND row `ret.MAY` is the only answer about the
suffix of `ret`. So the row is not redundant for its premise. It is
redundant only for an offer whose actual matches both premises (a MUST
actual). Only the offer sees the actual and both premises together. That
is rule MC (O). INFERENCE from §4.1 and the premise matching.

### 4.3 The ZERO premise mixes routes

**Withdrawn as a rule proposal** (user, 29 November): CL is sound, and the
rule has no premise exclusions. The text below stays as the record of the
question. It is the same question as the sink point of §5.

For a non-zero premise `P`, every conclusion comes from `P`. The NORMAL
cover and the covered DEMAND row serve the same callers' actuals.
INFERENCE: a reversed saved NORMAL record of `P` (§9 attack 7) leads the
next backward run back to `P`, the same place where the DEMAND row leads.

Under the ZERO premise, the conclusions come from different sources
inside the method. A NORMAL MUST row from one source can cover a DEMAND
row from another source. The next backward run is restricted to the
handed-off DEMAND rows. The reversed NORMAL record ends at ZERO, at its
own source. So without the DEMAND row the backward run does not find
the second source. This is the mechanism of §5, inside a callee.
INFERENCE; no fixture. HI covers under the ZERO premise now; the next
form must not (§12).

## 5. The rule-condition input (T) is not valid

`UniformCoverageOriginAuditTest` (dataflow suite) has two sources that
reach one sink observer at `r`. The NORMAL MUST source gives
`r.MUST/T`. The second source gives a deep EXACT track. In run 3 it
reaches the sink only as the coarse DEMAND witness `r.MAY/T`. That
witness makes the demand that serves the EXACT track `r.f.$/T` in run 5.
The test has a second case that drops the coarse DEMAND witness when an
NORMAL witness covers it: the run then ends in run 3 and "loses the
second track".

Arm MCT (T only) fails the first case in the same way: `expected: <5>
but was: <3>` (`ms-fixture-20261129/attr-MCT`, VERIFIED). T also fails
`DifferentUniformReplyCycleTest` (the backward run in run 2 or 4 finds
only the source `var(0)`, not `var(1)`) and
`ProvisionalUniformReplayCycleTest` (ends in run 7 instead of the run
limit).

So a DEMAND witness at a sink is not redundant when a NORMAL witness
covers its locations. Several routes meet at the sink, and the DEMAND
witness carries the demand of the routes that are not yet NORMAL. This
is the rule "serve every route" (user, 24 November). The cover is valid
only where the DEMAND fact comes from the same input as the NORMAL fact:
per premise (H, except ZERO) and per offer (O).

Without T, every arm that has O still ends the fixture, OWASP and the
same two acyclic baselines (§6). T is not needed.

## 6. Gate

### 6.1 Fixture and acyclic baselines

VERIFIED (`ms-fixture-20261129/ot-ms-*.txt`, `ot-ms2-*.txt`, `attr-*`):

| Arm | `arrayLoopDoSome2` (native: POLICY, run 13) | 14 other fixture arms | Baselines ending (native: all 6 at the run limit) |
| --- | --- | --- | --- |
| H | POLICY, run 13 (H covers 1 to 4 rows per run) | unchanged | none |
| U | NO_DEMAND_EDGE, run 11 | unchanged | global cut run 7, root MAY run 7 |
| MC, MCi (MC with R5) | run 11 (MC document) | unchanged | global cut run 7, root MAY run 7 |
| R, RI, HI, UR | NO_DEMAND_EDGE, run 11 | unchanged | global cut **run 5**, root MAY run 7 |

All baselines keep their report (confirmed 1, provisional 0).

### 6.2 OWASP

VERIFIED (`gate-queue62.out`, `gate-queue63.out`, `gate-queue65.out`):

| Arm | End | H5 / H6 / H7 | Confirmed / provisional | SARIF | Routes (only native / uncovered) |
| --- | --- | --- | --- | --- | --- |
| native (queue 57) | RUN_LIMIT, run 11 | 82 / 172 / 117 | 2,633 / 0 | | |
| H | RUN_LIMIT, run 11 | 79 / 165 / 103 | 2,633 / 0 | equal | 30 / 0 |
| U | RUN_LIMIT, run 11 | 65 / 146 / 88 | 2,633 / 0 | equal | 10 / 0 |
| UR, R, RI, HI | NO_DEMAND_EDGE, run 7 | 18 / 31 / 0 | 2,633 / 0 | equal | 46 / 0 |

H covers 0 rows on OWASP, but its route union differs from native in runs
7 to 11 (only native 30, only H 16). The OWASP route sets of runs 7+
differ between launches (the h2 arm of 26 November has 37 extra; MCT has
22 fewer). INFERENCE: launch order. The arms with O have the same rows,
routes and end as MC alone.

### 6.3 Conductor

VERIFIED (`gate-queue57.out`, `gate-queue62.out` to `gate-queue65.out`):

| Arm | Run 7 | H5 | H6 | H7 | Results at run 7 |
| --- | ---: | ---: | ---: | ---: | --- |
| native (full launch, queue 57) | 1m 6s | 25,165 | 149,533 | 85,526 | 7 / 0 |
| MC (queue 57) | 2m 59s | 25,272 | 136,102 | 187,480 | 7 / 0 |
| U | 27 s | 21,029 | 90,581 | 46,214 | SARIF equal |
| UR | 33 s | 21,012 | 91,093 | 47,753 | SARIF equal |
| RI | 36 s | 21,529 | 89,194 | 47,631 | SARIF equal |
| **HI** | 35.5 s | 20,991 | 87,154 | 44,975 | SARIF equal |

Hand-off rows of `ParametersUtils#replace` (dump launches): native H7
77,332, MC 187,880, U 38,125.

Equal time, 3,000 s (UR only): run 8 out of memory after 35m 12s of
engine time, H7 45,449; native: run 8 out of memory after 35m 52s
(queue 60). The same end state.

So the cover at P or H removes the MC widening of the MC document §7: the
finer DEMAND rows that MC exposes are covered by the same NORMAL row,
and they do not cross. INFERENCE from the row counts and §2.

### 6.4 Stirling-PDF

UR, 3 launches (`gate-queue64.out`), against native 1 to 3 of queue 57.
VERIFIED:

| Launch | End | H5 / H6 / H7 | Results | Routes | SARIF |
| --- | --- | --- | --- | --- | --- |
| UR 1 | TIMEOUT, run 9 | 969 / 870 / 799 | 32 / 0 | equal (126) | equal |
| UR 2 | TIMEOUT, run 11 | 891 / 791 / 704 | 32 / 0 | equal | equal |
| UR 3 | TIMEOUT, run 11 | 969 / 865 / 777 | 32 / 0 | equal | equal |
| native 1 to 3 | TIMEOUT, runs 11, 9, 9 | 1,204 to 1,223 / 1,298 to 1,304 / 952 to 973 | 32 / 0 | | |

All 6 launches are in the slow form (cycle document §5). HI has no
Stirling-PDF launch yet.

### 6.5 Suites

UR against native of the same build (queue 64). VERIFIED:

| Suite | Result |
| --- | --- |
| jvm (474 tests) | equal |
| rule suite | SARIF and `test-result.json` byte-identical |
| dataflow (2,807 tests) | 6 new failures, attributed per point (`ms-fixture-20261129/ms2-attr.out`) |

| New failure | Point |
| --- | --- |
| `AcyclicTerminationBaselineTest.globalCutGrowth`, `.rootMayRenewal` (expect the run limit; now NO_DEMAND_EDGE with the same report) | O (as MC) |
| `UniformCoverageOriginAuditTest` (second route), `DifferentUniformReplyCycleTest`, `ProvisionalUniformReplayCycleTest` | T (§5) |
| `NaiveClosureFanoutTest` "delivery to seventeen may consumers …" | P and H (also in mode `handoff` alone) |

The last test compares the hand-off view (`selectedDemand`) of the
production schedule with a finite naive closure. With H the producer's
DEMAND EXACT cells of `y` (`y.$/U`, `y.$/V` under ZERO) differ from the
closure. Not analyzed yet (§12). Note: this is a ZERO-premise row (§4.3).

HI: queue 66 (fixtures, dataflow, jvm, rule suite) is the suite gate of
the recommended form; result in §6.6.

### 6.6 HI suites

Queue 66 (`gate-queue66.out`), against native of queue 64. VERIFIED:

| Suite | Result |
| --- | --- |
| cycle fixtures (38 tests, report entries) | 2 new failures: the two baseline end assertions (O) |
| dataflow (2,807 tests) | 3 new failures: the two baseline end assertions and `NaiveClosureFanoutTest` (H) |
| jvm (474 tests) | equal |
| rule suite | SARIF and `test-result.json` byte-identical |

## 7. Question 3: source rules with two conclusions

A conditional source rule applies its action to the input fact, and the
result layer follows the input (`interp/SourceRuleOccurrence.kt`,
`ap/ApOps.kt` `applyEdge`). With a NORMAL input and a DEMAND input of
the same premise, it makes two conclusions with the same target pattern,
one per layer.

- **Unprotected pair.** The target pattern is EXACT or MUST. CL covers
  the DEMAND conclusion with the NORMAL one at the same coordinates (§1.2:
  EXACT covers EXACT, MUST covers every tail). H removes the DEMAND row at
  the hand-off. No new rule.
- **Protected pair.** When the input mark equals the assigned mark, the
  result is protected (`nonSubsumable`), and subsumption works only
  between equal protection classes. The prototype keeps every protected
  DEMAND row. Counts of kept protected DEMAND rows at H: Conductor
  1,308 / 1,272 / 1,925 in forward runs 3 / 5 / 7 (HI); OWASP 27 in run 3.
  Proposed lane rule CL-P: a protected NORMAL conclusion covers a
  protected DEMAND conclusion of the same premise at the same coordinates.
  Not prototyped. It would not remove the Conductor row
  `var(3).MAY/T,D,P` of §2, whose protected NORMAL lane is lower.
- **The input of the condition.** Covering the DEMAND input at the
  condition (so that the DEMAND result is never made) is a cover at a
  rule input. §5 shows that this is not valid when routes merge at that
  point. INFERENCE: it is valid only for an input from the same premise
  as its NORMAL cover, which is what H already covers at the output.
- **Unconditional sources (GEN from ZERO)** make ZERO-premise rows. By
  §4.3, H must not cover them.

## 8. Execution site and volume

Conductor, forward runs 3 / 5 / 7. VERIFIED:

| Operation | Site | Arm | Volume |
| --- | --- | --- | --- |
| CL check at publication | each DEMAND packet in `addAdmittedAll` | RI | 42,920 / 81,272 / 271,455 |
| covered at publication | | RI | 391 / 17,036 / 59,815 (partial: 0 / 0 / 2) |
| CL check at the hand-off | each unprotected DEMAND row in `demandEdges` | HI | 3,679 / 3,499 / 5,311 (FLOW 2,475 / 1,883 / 2,932) |
| covered at the hand-off | | HI | 123 / 377 / 469 whole, 15 / 151 / 235 partial |
| protected DEMAND rows kept | | HI | 1,308 / 1,272 / 1,925 |
| MC drops | offers | HI | 135 / 6,686 / 10,511 |

OWASP: H checks 20 rows in run 3 and covers 0; MC drops 23 replies in
run 3. The checks are cheap: run 5 takes 8 to 9 s in all arms.

With R5, MC still drops 6,857 / 10,508 replies in runs 5 / 7 (RI; UR
without R5: 6,521 / 10,738). INFERENCE: most MC covers are not identity
parts.

## 9. Reviewer attack

A read-only reviewer got the code and the claim of §1.2 at P and H (not
this document) with the task to break it. Each verdict was checked again
in the code.

| # | Attack | Verdict | Response |
| --- | --- | --- | --- |
| 1 | The ALIASES stage forwards a DEMAND result always, but a NORMAL result only when it is not an identity part (`Guard.MemoryEffect`, `RunMethodCallServices.kt` `summaryParts`). A DEMAND row covered by an identity NORMAL row can reach an alias that the NORMAL row does not reach. | CONFIRMED (code) | R5 removes identity covers (root stores, MC). H does not change the current run, so in HI only the hand-off is affected. Block summaries do not go through `applyParts`. No fixture. |
| 2 | T: callers with a DEMAND link skip a `NormalTarget` (`applyTarget`), so a covered `DemandTarget` leaves them without a target. | CONFIRMED (code) | T removed (§5). |
| 3 | P depends on the order: a DEMAND packet published before its NORMAL cover goes on, and what it made in callers stays. | CONFIRMED (code) | HI has no P. H reads the final rows at the hand-off, so the hand-off of one owner does not depend on the order. O keeps attack A2 of the MC document. |
| 4 | A one-step cleaner narrows NORMAL `MUST{}` at `x` to `MUST{g}`, but keeps a DEMAND `MAY` at `x` whole (`ap/Clean.kt`). After P or O drops the MAY, `sink(x.g)` gets no DEMAND witness, which can change a provisional report at a run-limit end. | CONFIRMED (code) | Not in H (the current run is unchanged). Applies to O (MC). No fixture; results equal on all projects. |
| 5 | A NORMAL TAINT MUST conclusion applied to a DEMAND actual stays DEMAND MUST; inside the DEMAND layer MUST does not cover MAY. So a DEMAND caller gets a different shape after P. | CONFIRMED (code) | Not in H. O acts only at NORMAL offers. |
| 6 | An end with NO_DEMAND_EDGE adds no provisional entries (`driver/Report.kt` adds `latestReached` only at the run limit). | CONFIRMED (code) | Every arm that ends a project had 0 provisional entries in native too (OWASP, baselines). Stirling-PDF does not end. |
| 7 | The backward run needs the dropped row. | REFUTED (mostly) | Saved NORMAL records are reversed at the callee exit (`PersistedSummaryReplay.kt`). Exception: the ZERO premise (§4.3). |
| 8 | Static guidance, block hand-off and `borrow`. | REFUTED | Static guidance is run 1 only; `borrow` gives the same premise plus the diagonal. |
| 9 | The cover relation itself (EXACT under MUST, STAR across layers, FLOW mark exclusions, partial covers). | REFUTED | Both layers share the premise key; the cover is closed downward; `withRoot` resets the header. |

## 10. Blind spots

- HI has no Stirling-PDF launch and no 3,000 s Conductor launch.
- No fixture for attacks 1 and 4, and none for the ZERO premise (§4.3).
- `NaiveClosureFanoutTest` is not analyzed.
- One launch per arm on OWASP and Conductor.
- ThingsBoard: run 1 goes out of memory; the rule acts from run 3.

## 11. Withdrawal condition and classification

Withdrawal condition: withdraw MS if (1) a reference project changes a
confirmed or provisional result, (2) the route census loses an uncovered
NORMAL sink entry, (3) a suite changes a result for a reason other than
an end that the rule makes earlier, or (4) a reference project is slower
or uses more memory in equal time.

**Classification: not WI yet.** For HI (VERIFIED): OWASP ends in run 7;
the fixture and 2 acyclic baselines end; Conductor run 7 is about 2 times
faster than native with about half of H6 and H7; results, SARIF and
routes are equal where measured. Open: `NaiveClosureFanoutTest`, the ZERO
premise, fixtures for attacks 1 and 4, and the HI launches of §10.

## 12. Next form

Superseded (user, 29 November): no premise exclusions; the application
points are to be designed again. The former plan was: HIZ = HI plus: H
does not cover under the ZERO premise (§4.3). Then:
analyze `NaiveClosureFanoutTest` (a ZERO-premise row); a fixture for the
ZERO merge inside a callee (the callee form of
`UniformCoverageOriginAuditTest`); fixtures for attacks 1 and 4; the full
gate (fixtures, suites, OWASP, Conductor 3,000 s, Stirling-PDF 3
launches); then the spec and the Lean model of CL at the hand-off.

## 13. Decisions for the user

Status: D1 withdrawn by the user (no ZERO exclusion; CL is sound; design
the application points). D2 and D3 are open again in that redesign.

**D1 (withdrawn).** Continue with HIZ: the cover at the hand-off (per
non-zero premise) plus MC at the offer, without identity covers and
without the cover at sinks. Reason: these are the two points where the
DEMAND fact and its NORMAL cover come from the same input, and H does not
change the current run.

**D2.** Keep P (the cover at publication) too. It gives no measured gain
over H on Conductor and it has attacks 1, 3, 4 and 5 in the current run.
Not recommended.

**D3.** Accept that the cover at rule-condition inputs (sinks, source
conditions) is not part of the rule (§5, §7).

## 14. Checklist

```text
[x] Failure class and real trace                          §2, §4.1
[x] Ablation (per point)                                  §3.2, §6.5 attribution
[x] Native prototype: results, time, memory               §6 (Stirling-PDF 3 launches for UR only)
[x] Execution site and volume                             §8
[x] Semantic scope: changed / unchanged                   §3.1
[ ] Proof scope and model differences                     not WI
[x] Withdrawal condition, classification                  §11
[x] Shadow mode                                           fixture shadow arm (ms-fixture-20261129/ot-ms-S.txt)
[x] Reviewer attack                                       §9
[x] Trivial alternatives: each point alone                §6
[x] Equal-time gate (Conductor 3,000 s)                   §6.3 (UR only)
[x] Suites                                                §6.5 (UR), §6.6 (HI)
[ ] Fixtures for attacks 1, 4 and the ZERO premise        §12
```

## 15. Evidence paths

- `msgate/`: queues 62 to 66 (`scripts/gate-queue62.sh` to
  `gate-queue66.sh`, logs `gate-queue6N.out`). OWASP arms with `.routes`;
  `OWASP-U-d` with `handoff-run3..7.txt` and `store-run3..7.txt`;
  `conductor-U-d` with hand-off dumps; `conductor-{U,UR,RI,HI}-7`;
  `conductor-UR-long`; `Stirling-PDF-UR-{1,2,3}` with `.routes`; suites
  `fixtures-*`, `unit-dataflow-*`, `unit-jvm-*`, `rule-*` (UR, native,
  HI).
- `ms-fixture-20261129/`: fixture outputs `ot-ms-{U,UR,H,S}.txt`
  (`ms-fixture.out`: first round, TAINT rows only; `ms-fixture2.out`: with
  FLOW rows), `ot-ms2-{RI,HI,R}.txt`, baseline outputs `ms*-base-*.txt`;
  attribution `ms2-attr.out` and `attr-<arm>/` (test XML); the scripts.
  The U and UR lines of `ms-fixture.out` come from the TAINT-only build.
- Native references: `mcgate/` (queue 57: OWASP, Conductor, Stirling-PDF
  1 to 3; queue 60: `conductor-native-long`), `mcdiag/conductor-native-d`
  (dumps).
