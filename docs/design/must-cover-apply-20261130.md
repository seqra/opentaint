# Rule SA: MUST cover at summary application, with its companion HZ and the Stirling order fix H1S

Date: 30 Nov 2026. Branch `proto/must-cover-apply-20261130` (commits `6f8278df3` measured, `af275706c` adds the attack test; from `488a677f0`; worktree removed). This note answers
the user's request of 30 Nov:

1. Apply the MUST subsumption when a summary is applied: if an applicable NORMAL summary exists, subsume. A delay
   of two runs is acceptable.
2. `a.MUST` also subsumes `a.f.MAY`. Or investigate the Conductor regression of rule MC more deeply.
3. Apply the Stirling H1 subsumption ordering fix.

The work follows [design-guide.md](../../spec/design-guide.md). Labels: VERIFIED (code or test), OBSERVED (measured),
INFERENCE (reasoned, not measured).

## 0. Summary

| Question | Answer |
|---|---|
| 1. SA alone | OWASP ends at run 7 with `NO_DEMAND_EDGE` (native: run limit 11); source/sink pairs equal. Conductor run 7 takes 2m58 (native 1m08): SA alone **fails** the gate, like MC. Stirling: native slow form. Acyclic baselines: 2 of 6 end (run 7, run 9). |
| 2. `a.MUST` covers `a.f.MAY` | SA uses that cover (`crossLayerRemaining`: a MUST leaf covers all leaves below it). The Conductor regression does not come from a missing cover form. SA removes a coarse DEMAND reply that, in native, absorbed 19 finer DEMAND leaves of the same premise in-layer (§3). The NORMAL row of the same premise covers all of them, but only across layers, which the in-run engine does not apply. The companion HZ (cover a DEMAND row by the NORMAL rows of the same non-ZERO premise at the hand-off) removes them: Conductor run 7 28 s. |
| 3. H1S | Stirling fast form 3 of 3 (1m02-1m28); OWASP and Conductor equal reports. |
| Combined SADH = SA + HZ + H1S | OWASP ends at run 7; Conductor run 7 28 s (native 1m08); Stirling fast 3 of 3; reports equal (pairs equal on OWASP and Conductor; Stirling +2 provisional entries = the fast form, as H1S alone and HTP). Conductor long: OOM in run 8, as native. |

The performance of SADH on Conductor comes from HZ alone (run 7 27.8 s). SA gives the OWASP end. H1S gives the
Stirling fast form. None of the three ends Conductor; only HTP (which covers ZERO-premise rows) did.

## 1. Notation

| Word | Meaning |
|---|---|
| layer | NORMAL (N): derived from a real source. DEMAND (D): needs backward resolution. |
| offer | A call site applies a callee summary to an actual: (callee, caller reference ρ, actual). |
| reply | The callee conclusion applied to the actual, on the caller side. |
| saved record | A NORMAL summary of an earlier run, replayed at each offer before subscription. |
| cover | `crossLayerRemaining` (`store/CrossLayerCover.kt`): an N tree covers a D tree of the same base. A MUST leaf covers every leaf at and below its path (exclusion permitting); an EXACT leaf covers the same EXACT leaf. |
| in-layer law | `subtractSubsumed` (`ap/Groups.kt`): inside one layer a MAY leaf covers the leaves below it. A MUST leaf does not cover MAY or EXACT leaves below it. |
| hand-off | The rows that a run gives to the next run (demand rows of a forward run go to the backward run). |

## 2. Rule SA (NEW, prototype)

**Statement.** In a restricted forward run, at an offer whose subscription is not ZERO-only, when a DEMAND reply of
an `InitialAp` premise is applied: compute the cover set = the results of the callee's saved records on the same
actual (scratch replay, memo per (callee, ρ, actual)). Remove the part of each unprotected DEMAND TAINT reply that the
cover set covers (drop or reduce).

**Origin condition.** Mode `apply`: a cover counts only if the actual leaves that its saved record selected contain
all actual leaves that the reply's premise selects. Mode `apply-any`: no condition.

**Code.** `engine/RunMethodCallServices.kt` `applyMustCover`, `savedCoverTrees`; call site in `applySummary` (D
conclusion of an `InitialAp` premise). Mode `org.opentaint.bidi.mustCoverReply=apply|apply-any|apply-shadow`.

**Difference from MC (CHANGED).** MC dropped only replies whose every leaf is MAY. SA removes any covered part,
including EXACT leaves and partial reductions. The delay of two runs (saved records only, no current-run summaries)
is inside the user's tolerance.

## 3. Question 2: the Conductor regression of MC and SA

**Trace (VERIFIED, store dumps `mcdiag/conductor-{native,mc}-d/store-run5.txt`).** Owner
`ParametersUtils#replace(Map, DocumentContext, String)`, block 2, exit port 40, premise `var(3).MUST`:

| Arm | NORMAL row (both arms) | DEMAND rows |
|---|---|---|
| native | `T[ANY_TAINT]N{var(3).MUST, var(3).$, ... 45 leaves}` | `T[ANY]D{var(3).MAY}` (1 leaf) |
| MC | the same row | `T[ANY]D{var(3).Map#MapValue.MAY, var(3).Iterator#Element.MAY, ... 5 leaves}` and `T[ANY_TAINT]D{var(3).$, var(3).Iterable#Element.$, ... 14 leaves}` |

In native, the reply `var(3).MAY` (D) absorbs the 19 finer D leaves in-layer (MAY covers below). MC (and SA) drops
that reply because a saved MUST record covers it at its offer. The 19 finer leaves come from other statements of the
same method, not from the covered offer, so the reply-point rule does not see them. The N leaf `var(3).MUST` of the
same premise covers each of them, but only across layers. The in-run engine has no cross-layer cover, so the 19
leaves leave the method as D rows and hand off to the backward run.

**Counts (OBSERVED, Conductor run 7).** Hand-off rows H7: native 86,694; MC 181,483; SA 196,095; SA-any 196,755.
Run 7: native 1m08; MC 2m22; SA 2m58.

**Why the cover form of point 2 does not help.** SA already uses "MUST covers every leaf below". The missing piece is
the application point, not the cover relation.

**Companion HZ (CHANGED from the HTP-Z ablation, mode `mustCoverSummary=handoff` + `mustCoverZero=skip`).** At the
forward hand-off, remove the part of a D row that the N rows of the same premise cover, except for the ZERO premise.
Under the same non-ZERO premise the D row and its N cover come from the same input, so they have the same sources
(INFERENCE; a source rule generates under ZERO only). The ZERO premise is skipped because internal sources merge
there (doc `must-subsumption-points-20261129.md` §4.3). HZ alone, Conductor run 7: 27.8 s, H7 44,605.

## 4. Question 3: H1S (UNCHANGED from `owasp-cycle-stirling-split-20261126.md` §5)

The hand-off normalizes each TAINT lane (base, layer, protection) with the removal half of the in-layer law, in a
launch-independent order (`driver/ProtoHandoffSubsume.kt`, `org.opentaint.bidi.protoHandoffSubsume`). This removes
the order-dependent Stirling split.

## 5. Gate

Single launches unless stated. Native references: Conductor `mstgate/conductor-N-7`; OWASP and Stirling `mcgate`.
Peak RSS is 9.2-9.7 GB in every launch (fixed heap): not worse anywhere.

### 5.1 Conductor (to run 7; run-7 engine time; H7 hand-off rows; 7 confirmed findings in every arm)

| Arm | Run 7 | H7 | Pairs vs native |
|---|---|---|---|
| native | 1m08 | 86,694 | — |
| MC | 2m22 | 181,483 | equal |
| SA | 2m58 | 196,095 | equal |
| SA-any | 2m59 | 196,755 | equal |
| SA + H1S | 2m50 | 189,394 | equal |
| H1S | 55 s | 83,232 | equal |
| HZ | 27.8 s | 44,605 | equal |
| SA + HZ | 35 s | 47,067 | equal |
| SADH = SA + HZ + H1S | 28 s | 43,925 | equal |
| HTP (queue 68) | 4.2 s | 18,155 | equal |

Conductor long: SADH OOM in run 8 (backward) after 42m41; HZ alone OOM in run 8 after 38m27 (run 7 25 s); 7
confirmed and SARIF pairs equal to native long in both. Native long also OOMs in run 8 (46m52). HTP completes 11 runs
(25m25).

### 5.2 OWASP (route census; SARIF pairs = (rule, sink, trace source))

| Arm | End | Wall | Confirmed | Route leaves vs native (5,370) | SARIF pairs |
|---|---|---|---|---|---|
| native | run limit 11 | 219 s | 2,633 | — | — |
| SA | `NO_DEMAND_EDGE` run 7 | 177 s | 2,633 | 46 native-only, all covered by a MUST leaf of the same base and mark at the same sink | equal |
| SA + HZ | run 7 | 187 s | 2,633 | as SA | equal |
| SADH | run 7 | 177 s | 2,633 | as SA | equal |
| H1S | run limit 11 | 180 s | 2,633 | +16 candidate-only | equal |
| HZ | run limit 11 | 180 s | 2,633 | identical | equal |

The 46 native-only leaves first appear in native runs 5 (6) and 7 (40): they are finer tracks of sinks that SA
still reaches through a covering MUST leaf (the user's criterion 29 Nov: a reached sink stays reached).

### 5.3 Stirling-PDF (timeout 1,080 s; native: slow form, time-out, 32 confirmed)

| Arm | Launches | Result |
|---|---|---|
| SADH | 3 | fast form 3 of 3: run limit 11 in 1m28, 1m28, 1m02; 32 confirmed + 2 provisional |
| H1S | 1 | fast form 1m57; 32 + 2 |
| SA | 1 | slow form, time-out; 32 + 0 |
| SA + HZ | 1 | slow form, time-out; 32 + 0 |
| HZ | 1 | fast form 1m02; 32 + 2 (pairs = H1S) |

The 2 provisional entries (xss sinks `UserController:753`, `:768`) are the entries of the fast form; H1S alone and
HTP report the same 34 pairs. Route leaves equal to native in every arm. The form is order-dependent: HZ was fast
in its one launch, SA + HZ was slow in its one launch, and HTP-Z (HZ plus target cover) was slow 3 of 3. One fast
HZ launch is not evidence that HZ fixes the split; H1S is the rule for that.

### 5.4 Fixtures and acyclic baselines

| Arm | Acyclic baselines ended (of 6) | InsideCaseCycleDiagTest |
|---|---|---|
| native | 0 | `arrayLoopDoSome2` POLICY run 13 |
| SA | 2: global cut run 7, root MAY run 9 | `arrayLoopDoSome2` run 11; others equal |
| SA-any | 2: global cut run 7, root MAY run 7 | as SA |
| SA + HZ | 2: global cut run 5, root MAY run 9 | as SA |
| H1S | 0 | equal to native |
| HZ | 0 | equal to native (`arrayLoopDoSome2` POLICY run 13) |

The 4 remaining baselines do not end under SA: their D replies are coarser than the covers (VERIFIED, `nested saved
replay`, run 7: reply `ret.MAY` from the STAR premise `arg(0).f.*`; covers `ret.f.f.f.g.MUST`). A finer MUST cannot
cover a coarser MAY. Only a target cover (HTP's T part: the sink is already confirmed under the same premise) ends
them, and T under the ZERO premise can lose a pair (HTP-Z note).

### 5.5 Tests

`MustCoverApplyPairTest` (2 cases, pass) and `HtpReportDifferenceTest` (9 cases, pass). The pair control case: two
sources reach one call; in this engine they arrive as two offers (N `m.MUST`, D `m.f.f.MAY`), so SA has nothing to
drop and all arms are equal.

## 6. Execution site and volume (Conductor run 7 unless stated)

| Operation | Site | Volume |
|---|---|---|
| SA check | each D reply application at an offer of a restricted forward run | 126,477 checks; 95,764 with a cover; 35,319 dropped; 494 reduced; 38,431 covers rejected by the origin condition |
| SA saved replay | once per (callee, ρ, actual) | memo; scratch replay of saved records |
| HZ check | each non-ZERO D row at the forward hand-off | run 7: 5,329 checks, 468 covered, 234 reduced |
| H1S | each TAINT lane at each hand-off | run 2: 460k edges, 56 removed; run 7: 6,706 edges, 144 removed |
| SA on OWASP | run 3 only | 119 checks, 119 with cover, 23 dropped |

## 7. Reviewer attack (design-guide rule 10)

A reviewer read the diff against the code (notes: `cycle-stall-20261126/sagate/review-sa-notes.md`).

| # | Finding | Grade | Status |
|---|---|---|---|
| 1 | The origin condition is vacuous for copy and identity records: such a record selects every leaf of the (cumulative, narrowed) actual, so `containsAll` holds although the cover leaf may come from another source. A pair can be lost when two ZERO-premise sources merge in one actual. | code hole VERIFIED; pair loss NOT reproduced | The test `reviewer attack 1` builds the program: the s2 route is NORMAL from run 1 and no D reply reaches the call, so all arms are equal. The driver admits only the REPEAT_RUN1 limit schedule (`RunConfig.kt:29`), so the reviewer's fixed limit 1 in run 3 is not available. |
| 2 | Identity covers vs the alias guard: the guard blocks N identity facts at the ALIASES stage but passes D facts. | PLAUSIBLE | not tested |
| 3 | Relabeling a DEMAND saved result to NORMAL lets a D MUST cover D EXACT or MAY leaves below it, which the in-layer law keeps. | PLAUSIBLE, low impact | the covering D fact still reaches the sink |

Refuted by the reviewer: memo key, stale covers, demotion lanes, merged inputs, `Pattern` equality, sinks inside the
callee, convergence (SA adds no demand).

## 8. Trivial alternative

The cheapest change with the Conductor effect is HZ alone (no in-run change): run 7 27.8 s, OWASP routes identical,
pairs equal. SA adds only the OWASP end (run 7 instead of the run limit) and 2 baselines. H1S alone gives Stirling.

## 9. Blind spots

- The pair criterion is checked on SARIF (one trace per result: rule, sink, first trace location) and on the route
  census (sink, leaf). Neither lists every source of a sink. The 46 OWASP leaves that SA loses are covered at the
  same sink and mark; their source is not recorded.
- Finding 1 is a code hole without a reproducer. The origin condition is weaker than its statement.
- SA vs SA-any differ only in one baseline (root MAY run 9 vs 7); on the projects they are equal. So the origin
  condition costs two runs on that baseline and is not shown to protect anything.
- One launch per arm on OWASP and Conductor; Stirling SA and SA + HZ one launch each.
- The HTP-Z Conductor run 7 (59 s, H7 46,111) ran at load 11; HZ (27.8 s, H7 44,605) ran at load 3-4. The HTP-Z
  note's "all performance lost" for Conductor run 7 was confounded by load.

## 10. Verdicts and withdrawal conditions

| Rule | Verdict | Reason | Withdrawal condition |
|---|---|---|---|
| SA alone | not WI | Conductor run 7 2.6x slower than native (gate: wall not worse) | — |
| HZ | candidate WI | Conductor run 7 2.4x faster (27.8 s, long run 7 25 s), OWASP equal (routes identical), fixtures equal, pairs equal on all three projects; same premise = same sources. Ends no baseline and no project earlier. | a project where a non-ZERO D row covered at the hand-off was the only route of a pair |
| SA + HZ | candidate WI | OWASP end run 7 + Conductor gain; all reports equal | as HZ; or a reproducer of finding 1 |
| H1S | WI (earlier doc, confirmed) | Stirling fast 3 of 3, reports = fast form | an order-dependent result change |

No rule ends Conductor (run 8 OOM as native) or the 4 acyclic baselines. That remains the open problem: it needs a
target cover under the ZERO premise, which the pair criterion forbids in the form of HTP.

## 11. Decisions for the user

- D1. Land HZ (same-premise hand-off cover without ZERO), with H1S, as the first step?
- D2. Keep SA (with or without the origin condition) for the OWASP end, given finding 1?
- D3. The 4 baselines and Conductor run 8 need a cover under the ZERO premise. Is a per-source split of the ZERO
  premise (origin-tagged ZERO) acceptable as the next direction?

User answers, 30 Nov: D1 and D2 answered together: SA + HZ + H1S is selected. SA acts on the ZERO premise only
(HZ covers the other premises at the hand-off), per input leaf (a tree is a set of facts, so the origin condition
and finding 1 go away), with rule SA7 (the identity test counts each applicable summary before the subsumption).
D3 stays open. Final implementation proposal: [spec/must-cover-apply-implementation.md](../../spec/must-cover-apply-implementation.md)
(revision 4); this final form is not measured.

## 12. Checklist

```text
[x] Failure class and real trace (Conductor replace block 2, 19 escaping D leaves; OWASP, baselines)
[x] Ablation result on the real case (SA, SA-any, HZ, H1S, combinations)
[~] Native prototype result: Stirling SADH 3 launches; other projects 1 launch
[x] Execution site and measured volume of each new operation
[ ] Selected semantic scope (after D1/D2)
[ ] Proof scope (after D1/D2)
[x] Withdrawal condition
[x] WI classification (candidates; D1/D2 open)
[ ] Proofs
```

## 13. Evidence paths

All under `/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/`: `scripts/gate-queue72.sh`/`.out` (tests,
fixtures, Conductor run 7 for SA, SA-any, MC, SA + HZ, SADH, SA + H1S, H1S), `scripts/gate-queue73.sh`/`.out`
(Conductor HZ, OWASP, Stirling, Conductor long SADH), `scripts/gate-queue74.sh`/`.out` (HZ alone), data in `sagate/`,
store dumps in `mcdiag/`.
