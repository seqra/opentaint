# Subsumption invariant: the proof for `[any]` kinds

Status: PROOF RESULT, round 2, 7 Dec 2026, branch `saloed/bidirectional`. Round 1 (6 Dec, commit `4bcadab25`) is §1-§8;
round 2 (§R1-§R8) corrects and extends it after the user review of 7 Dec; §R9 checks the rules of spec round 41 (LF9,
DM1) that the user decided on O1 and O3. No engine change. The proof changes no spec rule; spec round 41 applies the
user decisions. The
task: `spec/subsumption-invariant.md`. The spec: `spec/any-kinds.md` (round 40) and the CURRENT engine rules that it
keeps. Lean: `spec/lean/ApSpec/SubsumptionInvariant.lean` (round 1) and `spec/lean/ApSpec/SubsumptionDelay.lean`
(round 2); `lake build ApSpec` passes; axioms: `propext` only. Counts: `spec/lean/investigations/
subsumption-invariant-20261206/` (round 1) and `spec/lean/investigations/subsumption-delay-20261207/` (round 2). The
witnesses, with their edges and code: `spec/subsumption-invariant-violations.md`.

Result of round 2: **no arrival order loses a finding** (in the bounded model of §R2).

* T5 `no_loss` (PROVED, general): if each store keeps the claims of the edges it drops, the precise composition is
  monotone in the claims, and one caller fact with the rows of its own starts covers its precise composition, then the
  final results of each arrival order cover every triple of the precise composition of every caller fact (§R4).
* The hypotheses of T5 hold on the bounded universe of the F, B and run-1 contexts, NEW and CURRENT: 0
  counterexamples (CHECKED by a compiled evaluation; four run-1 checks also PROVED in the kernel; §R6.2).
* The census of 907,660 call sites (§R6.3) has no LOSS. Where the arrival orders give different final sets, the
  difference is a JOIN-ONLY class or a termination delay: DELAY-KIND (the same claims with a weaker kind, layer or
  tail) or DELAY-COARSE (more claims: a coarser leaf).
* The round-1 witnesses at a call site (kernel, §R6.1): K1-K5, C4, C10 DELAY-KIND; C3, C6, C7 DELAY-COARSE; K9
  JOIN-ONLY (EQUAL with LF9 keep-ro); K6, K7, K8, C1, C2, C5, C8, C11, M1 EQUAL; C9 does not occur (run 1 has no
  exclusions).
* Spec round 41 (§R9, user decisions on O1 and O3): LF9 keeps the join, and DM1 lets a D must row drop the `[any]` D
  rows below it. The checks pass under round 41 (0 counterexamples), and the census has no LOSS. K9 and C10 become
  EQUAL. DM1 drops rows of every kind below: a DM1 for `[rw-any]` rows only gives an order-dependent store (open choice,
  spec §10.2).
* The kinds stay true in every order: a kind that holds on one derivation holds on every union with it (T1
  `holds_mono`), and the kind join holds per mark (T2 `join_per_mark`). So the `ro` of K1-K5 is sound, and LF9 could
  keep `ro` (T2 `lf9_keep_ro`; a spec change: OPEN, §R7).

Result of round 1 (§1-§8, corrected by §R1): the literal scheme `X' = Y'` does not hold for 20 realistic witnesses.
Round 1 read the `ro` of K1-K5 as refuted by the dropped derivation. That reading is wrong (§R1, E1): the witnesses
show an arrival-order dependence (a termination delay), not a loss.

## Notation

This document uses the Notation of `spec/any-kinds.md` and adds these names.

| Name | Meaning |
| --- | --- |
| edge | a premise and one conclusion leaf (`AnyKindsOps.Row`): a caller path edge `start → fact`, or a summary row `premise → conclusion` |
| leaf | the conclusion of an edge: base, path, tail, kind, mark, mark exclusion, field exclusion, layer (`AnyKindsOps.Fact`) |
| `A ⊒ B` | `A` subsumes `B`: one rule of §2 relates them (`dominates`) |
| `f(A)` | the summary application of the edge `A` with an `F` edge (`applyEdge`, §3) |
| `reduce(S)` | the subsumption rules applied to the set `S`: the join closure, then the edges that no other edge subsumes (`reduce`) |
| `Origin`, `F` | the two edge sets of the scheme (§1) |
| `X`, `X'`, `Y`, `Y'` | the sets of the scheme: `X = Origin ∘ F`, `X' = reduce(X)`, `Y = reduce(Origin) ∘ F`, `Y' = reduce(Y)` |
| related pair | two edges `A`, `B` of one set that one rule relates: `A` covers `B`, or `A` and `B` join into a new edge `J` |
| side | `caller`: `Origin` = caller path edges, `F` = summary rows. `summary`: `Origin` = summary rows, `F` = caller path edges. The results are caller path edges on both sides |
| arrival order | `A` first or `B` first at the store of `Origin`; the store re-delivers a dominating edge (§5.2) |
| `order`, `scheme-only` | the two arrival orders give different final sets / the scheme fails, but the two arrival orders give one final set |
| `reached`, `model` | the engine applies the rule to `A` and `B` before the application / only the model relation does |
| NEW, PRE | the CURRENT scheme holds on the `forget` edges (the kinds cause the violation) / the CURRENT scheme fails too |
| LOSS, GAIN (round 1) | an edge of `X'` that no edge of `Y'` subsumes / an edge of `Y'` that no edge of `X'` subsumes. An edge difference, not a finding loss (§R1, E2) |
| call site | (round 2) a caller calls one callee: the caller facts at the call (`Origin`), the callee code, the starts that other callers emit (`Site`) |
| flow | one data flow of the callee code from its parameter `x` to its result `ret` (`Flow`: `copy`, `pass`) |
| start | the premise of callee rows: a pattern that a caller fact emits at a callee entry (C2), or that run 1 gives (PO4-1) |
| emission | the starts that a delivered caller fact emits (`emitOf`) |
| rows of a start | the summary rows that the callee code gives for one start (`rowsOf`) |
| triple | (source, target, mark): the target location below `ret` can hold the mark from the source (`Item`) |
| claim | a triple that a leaf asserts (a MAY claim; `claimSrc`, `leafClaims`); the kind and the layer are not part of it |
| precise composition | the triples that the caller facts and the callee flows make (`truthItems`) |
| `X⁺'` | the results when each store delivers every edge of its join closure: the most that an arrival order can deliver |
| finding loss (LOSS, round 2) | an arrival order whose final results do not claim a triple of the precise composition |
| EQUAL, JOIN-ONLY, DELAY-KIND, DELAY-COARSE | the verdicts of a call site (§R3) |
| PROVED, CHECKED, MEASURED, ASSUMED | a kernel theorem / a compiled evaluation of the Lean definitions over the bounded universe with 0 counterexamples / a count from that evaluation / not proved |

## Round 2 (7 Dec 2026): termination delay, not loss

Blurb: the user review of round 1, the call-site model, the categories, the no-loss theorem, and the results.

### R1. What round 1 got wrong

Blurb: one row per error or modelling gap that the user review of 7 Dec found, with the round-2 change.

| # | Round 1 | Correction | Round 2 |
| --- | --- | --- | --- |
| E1 | K1-K5: the order `A first` keeps `ro` (or `wo`); "the edge that refutes `ro` is gone before the call reads it" | K.1 reads `conn` as the may union of the derivations of the run. A kind that holds on one derivation holds on every union with it (T1 `holds_mono`). So the `ro` of the reduced order is sound and precise. The other order joins the weaker kind of the dropped derivation and gives `rw`. No claim is lost; the store holds a weaker kind in one order: a termination delay | DELAY-KIND (§R6.1) |
| E2 | the class word LOSS | it names an edge of `X'` that no edge of `Y'` subsumes: an edge difference. Round 2 calls an arrival order that misses a triple of the precise composition a LOSS | §R3 |
| G1 | run-1 rows and facts with field exclusions (C8-C11) | run 1 has no exclusions (spec Y2; the run-1 cover DS4 drops each one at once). A run-1 kill gives a D row without an exclusion (TR3a) | C9 does not occur; C8, C11, M1 EQUAL; C10 DELAY-KIND |
| G2 | one arbitrary `F` row meets both `A` and `B` | summary-edge emission: callee rows exist per start. A fact that the caller store drops emits no start. A fact that the store keeps emits its own starts, and the callee gives them their own rows. One callee code gives the rows of every start. A fact reads every row whose premise it satisfies (`satisfyingPart`, spec §2) | C1, C2 EQUAL (the covered must fact emits the must start; the join emits it too) |
| G3 | B-run facts with must tails | a B run has no must start and no must fact (spec K13, EX5) | the B universe has no must edge |
| G4 | `xl` in the result reduce everywhere (M1) | the result store applies `xl` as SA (a ZERO premise, TAINT leaves) and as HZ1 (the `[any]` part of a non-ZERO D row under an N row of its premise) | K6, K7 EQUAL (the must start of K12 and SB1; SA, HZ1); K8 EQUAL with HZ1 |

### R2. The scheme at a call site

Blurb: the round-2 model: the callee as code, the rows of each start, the emission, and three result sets.

| Part | Model | Lean (`ApSpec.SubsumptionDelay`) |
| --- | --- | --- |
| callee code | flows from `x` to `ret`: `copy src dst kills clean` (`ret.dst·rest := x.src·rest` for each `rest` that `kills` admits; `clean` removes the mark A) and `pass src dst` (`CopyAllMarks(x.src → ret.dst.<any>)`) | `Flow`, `Callee` |
| rows of a start | per flow: a move at or below `x.src` keeps the tail, the layer and the exclusion, the kills join the exclusion at `dst` (TR6', TR8, TR9); a read below the start: none for a `$` start or an excluded accessor (TR2), the must leaf `ret.dst.[any-taint]/kills` for a must start, `ret.dst.[ro-any]` D for a STAR start (TR1, TR3, TR3c), `[rw-any]` after a kill (TR7) or from a run-1 D STAR start (TR3a'); `pass`: `ret.dst.[rw-any]` D (TR10, DS7). Then the run-1 cover (DS4), the call cut of the callee (`limitNew`, CT1-CT7), NZ1, NZ4, `normalize` | `flowLeaves`, `finishLeaf`, `publishRow`, `rowsOf` |
| emission | NEW: `emitNew` at the FLOW and TAINT `[rw-any]` entries of `x` (EA1, ES1-ES3, NF1, CP1); CURRENT: `c2CurCell`. Run 1: the FLOW policy start `x.*/∅` N for each input and the TAINT STAR start for a TAINT input (PO4-1) | `emitOf` |
| other callers | none, `x.*/∅` N, `x.[any-taint]/∅` N (F only), `x.*(T)/∅` D, `x.f.*/∅` N | `Site.ext`, `extsU` |
| the read | each fact meets each row; `applyNew` (`applyCur` on `forget` edges) reads with `selects` (`satisfyingPart`), so a fact gets results only from the rows whose premise it satisfies | `applyAll` |
| stores | caller store: cover, joins, SA (`xl` at a ZERO premise); summary store: cover, joins, `lj4`; result store: cover, joins, SA and HZ1 | `Store`, `domV`, `reduceV` |

The three result sets of a call site and its caller facts `Origin`:

```
X'  = reduce_result( Origin ∘ rows(starts(Origin)) )                                  -- no store rule before the call
X⁺' = reduce_result( close(Origin) ∘ close(rows(starts(close(Origin)))) )             -- every edge an order can deliver
Y'  = reduce_result( Origin' ∘ reduce_summary(rows(starts(Origin'))) ),  Origin' = reduce_caller(Origin)
```

An arrival order delivers each edge of `reduce(Origin)` (no edge of the closure drops it) and only edges of the join
closure. So the results of any order lie between `Y'` and `X⁺'`: each edge of `Y'` has an equal or dominating edge in
them, and each of their edges has one in `X⁺'` (argued from T3; not checked over all orders).

### R3. Claims and verdicts

Blurb: what a leaf claims, what the call makes, and the five verdicts of a call site.

A leaf claims triples (source, target, mark) for target paths below it and marks in its mark set (`claimSrc`):

| Leaf | Source of the target `path·rest` |
| --- | --- |
| `*/E` (identity) | the premise location `rest` (K.2), if `E` admits `rest`; a run-1 D STAR leaf: every source (K.2: it claims nothing specific) |
| `$` | the premise root, for `rest = []` |
| `[kind-any]`, `[any-taint]/E` | every source of the instance (`[any-taint]`: if `E` admits `rest`) |

The kind and the layer are not part of a claim: a claim is a MAY claim. The precise composition (`flowTruth`) maps the
claims of each caller fact through the flows: `copy` moves a triple of `x.src·rest` to `ret.dst·rest` if `kills`
admits `rest` and drops the mark A for `clean`; `pass` gives every claimed source and mark at every target below
`ret.dst`. Bound: targets of up to two fields, sources of up to three, the marks T, `m2`, A.

The verdict of a call site (`Site.verdict`):

| Verdict | Condition | Meaning |
| --- | --- | --- |
| EQUAL | `X' = Y'` | the scheme of §1 holds |
| JOIN-ONLY | `X' ≠ Y'`, `X⁺' = Y'` | a join gives more than its parts; each arrival order delivers the join, so each gives `Y'` |
| DELAY-KIND | `X⁺' ≠ Y'`, both claim the same triples | the orders differ in the kind, the layer or the tail (`ro`/`wo` vs `rw`, N vs D, must vs `[any]`); a termination delay |
| DELAY-COARSE | `X⁺' ≠ Y'`, `X⁺'` claims more triples | one order keeps a coarser leaf (a cut, an `[any]` shape, a wider must leaf); a termination delay with a precision difference |
| LOSS | `Y'` or `X⁺'` misses a triple of the precise composition | a finding loss |

### R4. The theorem: no arrival order loses a finding

Blurb: the general theorem, its hypotheses, and how each hypothesis is discharged.

The general theorems (PROVED, no `decide`):

| Theorem | Statement |
| --- | --- |
| T1 `holds_mono` | a kind that holds on a flow relation holds on every larger one (K.1: `conn` is the may union of the derivations); `holds_union_left` |
| T2 `join_per_mark` | per mark: the kind join holds on the union of two derivations for each mark of the joined mark set; a mark that one derivation lost has the flow of the other derivation only. `lf9_keep_ro`: `x.[ro-any]` and `x.[ro-any]∖{A}` give `ro` for every mark. `ro_union_regions`: two `ro` derivations on two regions give `ro` on the union (the must joins) |
| T3 `fold_keeps` | a store whose every step keeps (by a chain of its relation) each stored edge and the new edge keeps every offered edge, in every arrival order |
| T4 `Chain.claims` | a relation that keeps the claims keeps them along a chain |
| T5 `no_loss` | at a call site: if the caller store keeps the delivered facts (`kF`), the summary store keeps the rows of the starts of each delivered fact (`kW`), the result store keeps the results of each delivered fact and row (`kE`), the composition is monotone in the caller relation (`hF`), the summary relation keeps the application (`hW`), the result relation keeps the claims (`hE`), and one fact with the rows of its own starts covers its composition (`hSound`), then the final results claim every triple of the precise composition of every caller fact. The arrival order is not an input: the delivered sets of any order meet the hypotheses |

The instance (paper proof from the Lean definitions): `RF = RE = claimsGe` (one premise; each claim of the dominated
leaf is a claim of the dominating leaf), `RW = summaryGe` (`domV` of the summary store, `rowCovers`, `mergeEqual` at a
position), `truth c i = ∃ j ∈ truthItems [c], itemGe j i`, `cl = coversItem`, `rowsOf c` = the rows of `emitOf c`,
`app = applyEdge`. Then `hE` holds by the definition of `claimsGe`, and each other hypothesis is one check of §R6.2:

| Hypothesis | Check | What it checks |
| --- | --- | --- |
| `kF`, `kE` (with T3) | H1 `h1Fails` | the path-edge insert (`insertNew`, CURRENT `insertCur`) keeps each stored edge and the new edge by `claimsGe`; stores of up to two edges of one list |
| `kE` (SA, HZ1) | H2 `h2Fails` (result store) | each pair of the result-store relation keeps the claims |
| — | H2 `h2Fails` (caller store) | each pair of the caller-store relation (cover, joins, SA) keeps the claims (the reduce of `Y'`) |
| `kW` (with T3) | H6 `h6Fails` | the summary insert keeps each row by `summaryGe` |
| `hW` | H5 `h5Fails` | for each pair of `summaryGe` and each caller fact: the claims of the application of the dominated row are claims of the application of the dominating row |
| `hF` | hF `hFFails` | for each pair of `claimsGe` and each flow: the precise composition of the dominated fact is in that of the dominating fact |
| `hSound` | H3 `h3Fails` | for each caller fact and flow: the fact with the rows of its own starts (`emitOf`) covers its precise composition |

`kE` also needs the read to be order-free: each delivered fact meets each delivered row whose premise it satisfies,
whichever arrives first. The engine subscribes a caller fact per callee (`SubscriptionManager.subscribe`, `byCallee`),
and the replay and the delivery use one predicate (`matches` `SubscriptionManager.kt:10-16`: `satisfying` of the added
fact and the publication premise) (VERIFIED, code read).

A join that does not cover a part never drops it: the engine promotion inserts the promoted leaf and keeps the child
(`FlowGroup.promotion` `Groups.kt:105-129`); `joinPartsNotCovered` finds no join that `domV` lets drop an uncovered part.

### R5. Why a delay only delays termination

Blurb: the proof that DELAY-KIND and DELAY-COARSE never lose a finding, and what they cost.

A call site with a delay verdict has two arrival orders with different final sets. For each order:

1. No finding is lost. T5 holds for the delivered sets of every order; its hypotheses do not name the order. So the
   final results of every order claim every triple of the precise composition (§R4).
2. The kinds stay true. The kind of a delivered result holds on its own derivation (spec §1-§3, VERIFIED). By T1 it
   holds on the union of the derivations of the run, whatever the other order adds; a join holds per mark (T2). So the
   rules that read a kind after the call (ES1-ES3 at an `ro` or `wo` entry, the key rule, SB1) stay sound in every
   order. The `ro` of the reduced order in K1-K5 is this case.
3. The extra work is finite. Each order delivers only edges of the join closure of the caller facts and of the rows
   (§R2). The joins only shrink exclusions and raise kinds, so the closure is finite. The extra deliveries at one call
   site are at most the edges of `X⁺` that are not in `Y`.
4. The difference is a weaker or coarser edge. In DELAY-KIND, the order of `X⁺'` holds `rw` where `Y'` holds `ro` or
   `wo`, D where `Y'` holds N, or `[any]` where `Y'` holds a must leaf, on the same triples. In DELAY-COARSE, it holds a
   leaf that claims more triples (a cut leaf, an `[any]` shape). Each of these makes more demand and more starts in the
   later runs (a D or `rw` edge is handed off and refined): the termination delay.

Not proved here: that the later runs end (the acyclic convergence requirement), and the length of the delay in runs.
DELAY-COARSE can also add a finding that the other order does not have (a precision difference in one order).

### R6. Results

Blurb: the witnesses at a call site, the checks of the T5 hypotheses, and the census of call sites.

#### R6.1 The round-1 witnesses at a call site (PROVED)

Blurb: each round-1 witness with the callee code of its Java snippet (`spec/subsumption-invariant-violations.md`), its
verdict under four rule sets, and the user reading of 7 Dec.

The rule sets: NEW (round 40), LF9 keep-ro (`lf9ro`: the join of two kinds keeps the joined kind when a derivation
lost a mark), no `xl` (`noXl`: the result store without SA and HZ1), CURRENT (`forget` edges, `applyCur`,
`c2CurCell`). Theorems: `k1_k5_delay`, `k6_k7_equal`, `k8_equal`, `k9_lf9`, `c1_c2_equal`, `c3_c7`, `c8_c11_run1`
(`decide +kernel`). The other cells: `results/witnesses.txt` (MEASURED).

| ID | Callee code (other starts) | NEW | LF9 keep-ro | no `xl` | CURRENT | User reading, 7 Dec | Agrees |
| --- | --- | --- | --- | --- | --- | --- | --- |
| K1 | `ret = x.f` | DELAY-KIND | DELAY-KIND | DELAY-KIND | EQUAL | no loss, a termination delay | yes |
| K2 | `ret = x.g` | DELAY-KIND | DELAY-KIND | DELAY-KIND | EQUAL | as K1 | yes |
| K3 | `ret = x`; `ret = x` after `x.f = z` | DELAY-KIND | DELAY-KIND | DELAY-KIND | EQUAL | `ro` is sound and precise; `rw` delays termination | yes |
| K4 | as K3 (`x.*/∅` N) | DELAY-KIND | DELAY-KIND | DELAY-KIND | EQUAL | as K1 | yes |
| K5 | `ret.h = x` | DELAY-KIND | DELAY-KIND | DELAY-KIND | EQUAL | as K1 | yes |
| K6 | `ret.h = x.f`; `ret.h.g = x` at field limit 1 (`x.*/∅` N) | EQUAL | EQUAL | EQUAL | EQUAL | SA: the result `ret.h.[any-taint]` covers `ret.h.[rw-any]` | yes: the must start (K12) gives the N must result; SB1 and HZ1 |
| K7 | `ret = x.f`; `ret = pass(x)` (`x.*/∅` N) | EQUAL | EQUAL | EQUAL | EQUAL | SA | yes |
| K8 | `ret = x.f` (`x.*/∅` N) | EQUAL | EQUAL | DELAY-KIND | EQUAL | a termination delay | yes: EQUAL with HZ1, a delay without it |
| K9 | `ret = x` with `clean(A)` | JOIN-ONLY | EQUAL | JOIN-ONLY | EQUAL | LF9 can keep `ro` | yes (T2 `lf9_keep_ro`; OPEN O1) |
| C1 | `ret = x` (`x.[any-taint]/∅` N) | EQUAL | EQUAL | EQUAL | EQUAL | the emission: a must start only from a must fact | yes |
| C2 | `ret = x` (`x.[any-taint]/∅` N) | EQUAL | EQUAL | EQUAL | EQUAL | the emission: no merge, the parts emit their own starts | yes |
| C3 | `ret.h = x` | DELAY-COARSE | DELAY-COARSE | DELAY-COARSE | DELAY-COARSE | a termination delay | yes |
| C4 | `ret.h = x` | DELAY-KIND | DELAY-KIND | DELAY-KIND | DELAY-KIND | a termination delay | yes |
| C5 | `ret = x` | EQUAL | EQUAL | EQUAL | EQUAL | no loss | yes |
| C6 | `ret = x` after `x.f = z` | DELAY-COARSE | DELAY-COARSE | DELAY-COARSE | DELAY-COARSE | no loss | yes |
| C7 | `ret.h = x` | DELAY-COARSE | DELAY-COARSE | DELAY-COARSE | DELAY-COARSE | no loss | yes |
| C8 | `ret = x` after `x.g = z` (run 1) | EQUAL | EQUAL | EQUAL | EQUAL | run 1 has no exclusions | yes |
| C9 | (run 1) | — | — | — | — | as C8 | yes: its fact `x.[any-taint](T)/{f}` cannot occur in run 1 (G1) |
| C10 | `ret.h = x` after `x.g = z` (run 1) | DELAY-KIND | DELAY-KIND | DELAY-KIND | DELAY-KIND | as C8 | partly: without exclusions a delay stays (a D must leaf does not cover the cut `[rw-any]` D leaf below it; OPEN O3) |
| C11 | `ret = x` after `x.f = z`; `ret = x` after `x.g = z` (run 1) | EQUAL | EQUAL | EQUAL | EQUAL | as C8 | yes |
| M1 | `ret = x` after `x.f = z` (run 1) | EQUAL | EQUAL | EQUAL | EQUAL | — | the run-1 kill gives a D row without an exclusion |

#### R6.2 The checks of the T5 hypotheses

Blurb: the size of each universe and the counterexamples of each check of §R4.

The universes: the realistic caller edges of round 1 (§4.2) that can occur in the run (G1, G3), the 26 flows of
`flowsU` (`copy` from `x`, `x.f`, `x.g` to `ret`, `ret.h`, with no kill or a kill of `f`, with or without
`clean(A)`; `pass` from `x` and `x.f`), the starts that the facts and the other callers emit, and their rows.

| Run | Rule set | Caller facts | Callee rows | H1 | H2 caller | H2 result | H6 | H5 | hF | H3 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| restricted F | NEW | 508 | 157 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| restricted F | CURRENT | 420 | 151 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| restricted B | NEW | 292 | 87 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| restricted B | CURRENT | 220 | 81 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| run 1 | NEW | 188 | 20 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| run 1 | CURRENT | 132 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Status: CHECKED (`sd checks`, `results/checks.txt`, about 2 min). PROVED in the kernel (`decide +kernel`): H2 caller,
H2 result, H6 and H5 of run 1, NEW (`ApSpec.SubsumptionDelayChecks`, not imported by `ApSpec`: about 4 min and up to
19 GB; build it alone). The kernel does not finish the other checks on this machine: H1, hF and H3 of run 1 stop at the
default heartbeat limit, and one check of the F universe needs more than 14 GB after 6 min.

#### R6.3 The census of call sites (MEASURED)

Blurb: the verdicts over two families of call sites, per rule set.

Family I: each related pair of caller facts (one dominates the other in the caller store, or they join into a third
leaf) × each single-flow callee × each set of other starts. Family II: each caller fact × each two-flow callee × no
other start or `x.*/∅` N (run 1: none).

| Family, run | Sites | Rule set | EQUAL | JOIN-ONLY | DELAY-KIND | DELAY-COARSE | LOSS |
| --- | --- | --- | --- | --- | --- | --- | --- |
| I, F | 225,680 | NEW | 214,478 | 1,116 | 2,618 | 7,468 | 0 |
| | | LF9 keep-ro | 215,468 | 260 | 2,484 | 7,468 | 0 |
| | | no `xl` | 211,790 | 956 | 5,466 | 7,468 | 0 |
| | | CURRENT | 217,532 | 260 | 420 | 7,468 | 0 |
| I, B | 75,296 | NEW | 73,292 | 504 | 1,500 | 0 | 0 |
| | | LF9 keep-ro | 73,888 | 0 | 1,408 | 0 | 0 |
| | | CURRENT | 75,296 | 0 | 0 | 0 | 0 |
| I, run 1 | 25,584 | NEW | 25,176 | 76 | 332 | 0 | 0 |
| | | LF9 keep-ro | 25,280 | 0 | 304 | 0 | 0 |
| | | no `xl` | 25,128 | 76 | 380 | 0 | 0 |
| | | CURRENT | 25,280 | 0 | 304 | 0 | 0 |
| II, F | 330,200 | NEW | 329,024 | 216 | 960 | 0 | 0 |
| | | LF9 keep-ro | 329,672 | 0 | 528 | 0 | 0 |
| | | no `xl` | 328,928 | 312 | 960 | 0 | 0 |
| | | CURRENT | 330,200 | 0 | 0 | 0 | 0 |
| II, B | 189,800 | NEW | 188,854 | 184 | 762 | 0 | 0 |
| | | LF9 keep-ro | 189,368 | 0 | 432 | 0 | 0 |
| | | CURRENT | 189,800 | 0 | 0 | 0 | 0 |
| II, run 1 | 61,100 | NEW | 60,347 | 40 | 713 | 0 | 0 |
| | | LF9 keep-ro | 60,419 | 0 | 681 | 0 | 0 |
| | | CURRENT | 61,100 | 0 | 0 | 0 | 0 |

No `xl` changes no verdict of the B run (the rows are not repeated).

The classes behind the counts (the smallest site of each class: `results/family-*.txt`):

| Class | Count (I F / I B / I run 1 / II F / II B / II run 1) | Origin | Example | Mechanism |
| --- | --- | --- | --- | --- |
| kind of a STAR cover or join | 2,064 / 1,408 / — / 528 / 432 / 681 | NEW | K1: `x.*/∅` N, `x.*/{f}` N; `ret = x.f` | the cover gives `ro` (CA1), the other order joins `rw` (CA2); also the STAR cover of rows (K3) |
| kind of a lost mark (LF9) | 134 + 856 / 92 + 504 / 28 + 76 / 432 + 216 / 330 + 184 / 32 + 40 | NEW | K9 | the LF9 join gives `rw`; EQUAL with LF9 keep-ro (O1) |
| must leaf D over `[rw-any]` D below | 420 / — / 304 / — / — / — | PRE | C4, C10 | the D layer has no must-over-`[any]` cover (O3) |
| promotion before a cut | 260 / — / — / — / — / — | PRE | `x.f.[any-taint]/{g}`, `x.f.g.[any-taint]/∅`; `ret.h = x` | JOIN-ONLY: the join gives the must result, the parts give a cut `[rw-any]` D leaf |
| HZ1, SA | 2,688 / — / 48 / 96 / — / — | NEW | K8 | EQUAL with the cross-layer rule in the result store; a delay (or JOIN-ONLY) without it. The 160 FLOW sites of the promotion class are DELAY-KIND without it too |
| companion `$` row over a field write | 7,468 / — / — / — / — / — | PRE | `x.[any-taint]/∅` N, `x.f.[any-taint]/∅` N; `ret = x` after `x.f = z` | DELAY-COARSE: the covered fact `x.f.[any-taint]` emits the companion start `x.$` N (CP1); NZ1 publishes its row as `x.*/∅ → ret.*/∅` N, which does not see the write of `f`; the must fact reads it and gives `ret.[any-taint]/∅` N, where the order without it gives `ret.[any-taint]/{f}` N (O2) |

### R7. Open questions (for the user)

Blurb: decisions that the round-2 results suggest. The proof made none. The user answered them on 7 Dec (column
Answer); spec round 41 applies O1 and O3 (§R9).

| ID | Question | What round 2 shows | Answer (user, 7 Dec) |
| --- | --- | --- | --- |
| O1 | LF9: should the join keep the joined kind when a derivation lost a mark (`mergeEqual` without the `rw` of LF9)? | T2 `join_per_mark` and `lf9_keep_ro` prove it sound per mark. It turns K9 into EQUAL and removes the JOIN-ONLY and DELAY-KIND classes of a lost mark (§R6.3: e.g. I F 1,116 → 260 JOIN-ONLY). Spec rows: LF9, ST10, ST11 | DECIDED: "let's update the LF9". Spec round 41: LF9, ST10, ST11 (§R9) |
| O2 | The companion `$` row (NZ1 re-key) over a callee field write gives a wider must result in one order (DELAY-COARSE, PRE). Accept, or keep the NZ1 re-key from a companion start? | a precision difference in one order (a MUST claim on a written field), no loss; CURRENT has it | "not a question" |
| O3 | A D must leaf does not cover an `[rw-any]` D leaf below it (C4, C10). Add the case to the D-layer cover? | the two leaves claim the same triples (a D must leaf is a may leaf, K.2), so the cover keeps the claims (an H2 case); it turns the class into EQUAL. PRE | DECIDED: "we add a new subsumption rule for the D layer facts. We don't apply this rule to the N facts, since it may lose the source/sink pair". Spec round 41: DM1 (§R9). Correction: C10 is the case below; C4 has the two leaves at one path, where LJ3 decides (§R9) |
| O4 | The fix directions FX1-FX8 of round 1 | none is needed for soundness. FX1 and FX2 would lose `ro`/`wo` that T1 shows sound. FX5 and FX6 match round 2 (accept). FX7 and FX8 only shorten a delay | "not a question" |
| O5 | The arguments Z1 and Z2 of spec round 40 ("Why only `rw` drops a row") read K.4 per derivation | with T1, a kind needs to hold on the union only, so the `ro` that Z2 names is sound; Z1 and Z2 show an order dependence (a delay). The round-40 law stays sound; no change proposed | "not a question" |

### R8. Limits of round 2 (ASSUMED)

* One call, one callee level. The callee code is a set of flows without loops; its rows come from the spec rows that
  §R2 names (a model of the engine rows, not the engine). The parameter row `x → x` (the effect of the callee on the
  argument object, aliasing of `ret` and `x`) is not in the model.
* The entries are the FLOW and TAINT `[rw-any]` entries; ES1 and ES2 (the `ro` entries) are not in the universe. The
  read is `selects` of `AnyKindsOps`; the saved-record read is not modelled.
* The bound: target paths of up to two fields, source paths of up to three; the marks T, `m2`, A; the field limit 2
  (1 for K6); the universes of §R6.2.
* H1 and H6 check stores of up to two edges and one new edge. T3 needs the step property for every store; larger
  stores are not checked.
* A claim is a MAY claim. The census does not check the truth of a kind; §R5 point 2 uses T1, T2 and spec §1-§3.
* The arrival orders between `Y'` and `X⁺'` (§R2) are argued, not checked over each order.

### R9. Round 41: LF9 and DM1 (7 Dec 2026)

Blurb: the rules that the user decided on O1 and O3 (spec/any-kinds.md round 41), the round-2 checks and census under
them, and one open choice (the form of DM1).

| Rule | Round 41 (spec §6) | Lean |
| --- | --- | --- |
| LF9 | two rows at one position join into `kind1 ⊔ kind2`; a derivation that excludes a mark adds no flow for it, so no `rw` for a lost mark. ST10 gives `x.*/∅ → ret.[ro-any]` D; ST11 keeps the stored `ro` row | `AnyKindsOps.mergeEqual`; T2 `join_per_mark`, `lf9_keep_ro`; `st10_st11` |
| DM1 | D layer, TAINT: a must row `p.[any-taint](markT)/E` drops each `[any](markT)` row strictly below `p` through a first accessor that `E` admits, of every kind. Not in the N layer (user). Not at the same path (LJ3 decides there) | `AnyKindsOps.dMustCovers`, `dropsCovered`, `insertNew`; `st12`, `insertNew_order_taint_must`, `dm1_rw_only_order_vector` |

The form of DM1. O3 named `[rw-any]` rows below. With that form the store depends on the arrival order (Z1):
`ret.f.[ro-any](T)`, `ret.f.[rw-any](T)`, `ret.[any-taint](T)/∅` (all D) give one row, the must row (the join `ro ⊔ rw`
is `rw`, which the must row drops); the order `ret.[any-taint](T)/∅`, `ret.f.[rw-any](T)`, `ret.f.[ro-any](T)` gives two
rows (`dm1_rw_only_order_vector`). So the spec drops the rows of every kind below, as the round-40 law lets a row
without a kind drop what it covers (`insertNew_order_taint_must`: the same claims in every order). The cost: an `ro` or
`wo` row below a D must row loses its kind claim, never a triple. The census compares both forms (column R41-rw-only,
`spec41rw`). The choice is open for the user (spec §10.2).

Witnesses (`sd r41 witnesses`, `results/round41/witnesses.txt`; MEASURED): K9 and C10 become EQUAL; the other verdicts
do not change. Correction to O3: C4 is not the case below. Its two D leaves `ret.h.f.[rw-any](T)` and
`ret.h.f.[any-taint](T)/∅` are at one path, where LJ3 lets the `[rw-any]` leaf cover the must leaf; it stays
DELAY-KIND (the same triples, another tail).

The checks of the T5 hypotheses under round 41 (`sd r41 checks`, `results/round41/checks.txt`; CHECKED): H1 (the
round-41 insert), H2 caller and result (with DM1), the joins, hF, H3, H6 and H5 give 0 counterexamples in the
restricted F run (508 facts, 157 rows), the restricted B run (292, 87) and run 1 (188, 20). So T5 holds for round 41 on
the bounded universe: no arrival order loses a finding.

The census under round 41 (`sd r41 I`, `sd r41 II`; MEASURED). Family I takes the pairs that round 40, round 41 or the
`rw`-only form relates, so it has more sites than in §R6.3 (I F 235,040, I run 1 27,456); family II is the same:

| Family, run | Sites | Law | EQUAL | JOIN-ONLY | DELAY-KIND | DELAY-COARSE | LOSS |
| --- | --- | --- | --- | --- | --- | --- | --- |
| I, F | 235,040 | round 40 | 223,838 | 1,116 | 2,618 | 7,468 | 0 |
| | | round 41 | 222,884 | 260 | 2,916 | 8,980 | 0 |
| | | round 41, DM1 `rw` only | 224,300 | 260 | 2,508 | 7,972 | 0 |
| | | CURRENT | 226,892 | 260 | 420 | 7,468 | 0 |
| I, B | 75,296 | round 40 | 73,292 | 504 | 1,500 | 0 | 0 |
| | | round 41 (both forms) | 73,888 | 0 | 1,408 | 0 | 0 |
| I, run 1 | 27,456 | round 40 | 26,880 | 76 | 500 | 0 | 0 |
| | | round 41 | 27,200 | 0 | 256 | 0 | 0 |
| | | round 41, DM1 `rw` only | 27,076 | 0 | 380 | 0 | 0 |
| | | CURRENT | 27,152 | 0 | 304 | 0 | 0 |
| II, F | 330,200 | round 40 | 329,024 | 216 | 960 | 0 | 0 |
| | | round 41 (both forms) | 329,672 | 0 | 528 | 0 | 0 |
| II, B | 189,800 | round 40 | 188,854 | 184 | 762 | 0 | 0 |
| | | round 41 (both forms) | 189,368 | 0 | 432 | 0 | 0 |
| II, run 1 | 61,100 | round 40 | 60,347 | 40 | 713 | 0 | 0 |
| | | round 41 (both forms) | 60,419 | 0 | 681 | 0 | 0 |

CURRENT of I B and of family II: every site EQUAL. The census reads a store as a set (`reduceV`), so it does not count
the order dependence of the `rw`-only store.

The classes that round 41 changes (the smallest site of each: `results/round41/family-*.txt`):

| Class | Sites | Round 40 | Round 41 | `rw` only | Example (caller facts; callee) | Mechanism |
| --- | --- | --- | --- | --- | --- | --- |
| a lost mark | I F 134 + 856; I B 92 + 504; I run 1 28 + 76; II F 432 + 216; II B 330 + 184; II run 1 32 + 40 | DELAY-KIND, JOIN-ONLY | EQUAL | EQUAL | K9 | LF9 |
| a D must result over an `[any]` D result below | I F 180; I run 1 116 | DELAY-KIND (PRE) | EQUAL | EQUAL | C10 | DM1 in the result store |
| the same with `[ro-any]` below (run 1) | I run 1 156 + 4 | DELAY-KIND | EQUAL | DELAY-KIND | `x.[any-taint](T)/∅` D, `x.f.[ro-any](T)` D; `ret = x` | DM1 drops the result `ret.f.[ro-any](T)` D below `ret.[any-taint](T)/∅` D |
| DM1 in the caller store removes a coarse result | I F 504 (`[rw-any]`) + 1,008 (`[ro-any]`) | EQUAL | DELAY-COARSE | 504 DELAY-COARSE, 1,008 EQUAL | `x.[any-taint](T)/∅` D, `x.f.[ro-any](T)` D; `ret = x` after `x.f = z` | the `[any]` caller fact emits the companion start; its NZ1 row ignores the write of `f` (O2), so the must fact gives `ret.[any-taint](T)/∅`. The order with the DM1 drop gives the precise `ret.[any-taint](T)/{f}`. Round 40 gives the coarse result in every order |
| DM1 in the caller store, a result at the path of the must result | I F 204 + 408; I run 1 24 + 36 | EQUAL | DELAY-KIND | 204, 24 DELAY-KIND; 408, 36 EQUAL | `x.[any-taint](T)/∅` D, `x.f.[ro-any](T)` D; `ret = x.f` | the order that applies the `[any]` caller fact first also has `ret.[ro-any](T)` D (or `ret.[rw-any](T)` D) at the path of `ret.[any-taint](T)/∅` D; DM1 does not act at one path. For `[ro-any]`: an `ro` kind claim in one order only |
| unchanged | I F 240; I run 1 184 + 12 | DELAY-KIND | DELAY-KIND | DELAY-KIND | C4; run 1 `x.$(T)` D, `x.[any-taint](T)/∅` N | LJ3 at one path; a `$` leaf |

What round 41 gives:

* No loss (CHECKED as above). The verdict of no site is LOSS.
* LF9 removes every JOIN-ONLY and DELAY-KIND site of a lost mark (K9).
* DM1 removes the PRE class of a D must result over an `[any]` D result below (C10). In the caller store it also drops
  `[any]` caller facts below a must fact before the call. That gives new arrival-order differences, all of them delays:
  the order with the drop is more precise (DELAY-COARSE, 1,512 sites) or has the same claims with another tail or
  without an `ro` kind (DELAY-KIND, 612 + 60 sites). The `rw`-only form keeps the `ro` caller facts (1,416 + 36 of these
  sites EQUAL), loses 160 run-1 EQUAL sites, and makes the store depend on the order.

## Round 1 (6 Dec 2026): the literal scheme

Blurb: §1-§8 are the round-1 proof as committed in `4bcadab25`. §R1 lists what round 2 corrects in them.

## 1. The invariant and the scheme

Blurb: the task as written, and the Lean name of each step.

The task: "The subsumption must be distributive. If A subsumes B, then f(A) subsumes f(B). Consider the entire
subsumption rules set as single subsumption relation."

| Step | Task | Lean |
| --- | --- | --- |
| 1 | facts and edges, with layer, exclusions and all fields | `AnyKindsOps.Fact`, `AnyKindsOps.Row`; the store list of a leaf: `sameList` (premise, base, layer, family) |
| 2 | the subsumption rules as one relation | `coverLeaf`, `joinLeaf`, `promote`, `lj4Covers`, `crossLayerLeaf`; one relation `dominates`; `reduce` |
| 3 | the summary application | `applyEdge`: `AnyKindsOps.applyNew` (NEW, spec §2) or `applyCur` on `forget` edges (CURRENT); `composeAll` per side |
| 4 | the set `Origin` | `callerEdges`, `summaryEdges` (model universe); `callerEdgesR`, `summaryEdgesR` (realistic universe) |
| 5 | the set `F` | the same sets, the other side |
| 6 | `X = Origin ∘ F` | `composeAll` |
| 7 | `X' = reduce(X)` | `reduce (Side.caller.rules xl)` |
| 8 | `Origin' = reduce(Origin)` | `reduce (side.rules xl)` |
| 9 | `Y = Origin' ∘ F` | `composeAll` |
| 10 | `Y' = reduce(Y)` | `reduce (Side.caller.rules xl)` |
| 11 | `X' = Y'` | `scheme`, `sameSet` |

### 1.1 The scheme runs per related pair

Blurb: why `Origin = {A, B}` and `F = {F}`.

The task asks for a violation as "two edges from Origin and the F edge". The invariant of the task is per pair: if `A`
subsumes `B`, then `f(A)` subsumes `f(B)`. So the proof runs the scheme on each related pair of the universe and on
each `F` edge of the universe: `Origin = {A, B}`, `F = {F}`. A violation is the triple `(A, B, F)` with
`scheme [A, B] [F] = false` (`violations`).

One run on the whole universe gives one comparison only. A difference in one pair can then hide under a third edge
that subsumes both results (an `[rw-any]` edge at `x` covers every edge below `x` in its list). The pairwise runs do
not have this problem. They cover every pair of the whole-universe run.

Step 11 asks for equality. Equality is stronger than "`f(A)` subsumes `f(B)`" for a join: it also asks that the result
of the joined edge `J` is not more than the results of its parts (GAIN). §5.2 shows which of these failures also
change the engine result.

## 2. The rules: one relation

Blurb: every rule that drops or joins an edge in a store, with its source. One relation `dominates` holds them all.

`dominates rules s n` holds when `s` covers `n` (`cover`), when `s` is the join of `s` and `n` (`join`, `lj2`, `span`,
`promote`), or by `lj4` or `xl` where `rules` turns them on. `reduce` first closes the set under the joins, then keeps
the edges that no other edge dominates. `reduce` reads the set only, not the arrival order.

| Rule | Source (spec, code) | What | Kinds (round 40) |
| --- | --- | --- | --- |
| `join` | Q-A, LJ2 for `[any]`, LJ7, ST1-ST5, ST10, ST11; `FlowGroup.insert`, `TaintGroup.mergeHeader` | two leaves at one position (`posKey`) give one leaf (`mergeEqual`) | the kinds join (K.4); `rw` where a derivation loses a mark (LF9) |
| `lj2` | `FlowGroup.insert` `Groups.kt:37-49`, `mergeMustOverlap` `:142` (LJ2, LJ6) | FLOW `*`, `$`, `[any-taint]` leaves of one path and tail, one exclusion equal: the exclusions intersect | no kind |
| `span` | `TaintGroup.mergeSpanExclusions` `Groups.kt:323` (LJ6) | TAINT `*` or `[any-taint]` leaves of one path and mark: the field exclusions intersect | no kind |
| `promote` | `FlowGroup.promotion` `Groups.kt:105`, `TaintGroup.fillMustHole` `:344` (LJ6) | `p.[any-taint]/E` with `f ∈ E` and `p.f.[any-taint]/∅` give `p.[any-taint]/(E ∖ {f})` | no kind |
| `cover` | §6 `drops`, LJ1, LJ3, LJ8; `subtractSubsumed` `:183`, `:372`, `compactPacket` `:163`, `canonicalize` `:285`, `subsumeTaintLane` `:398` | a leaf covers a leaf of its list: `[any]` at or below; `*`, `$` at its path with a larger exclusion; `[any-taint]` at its path or below through an admitted accessor | only an `rw` leaf or a leaf without a kind covers another position (`opens`) |
| `lj4` | LJ4, LJ11; `removeFlowCovered` `FlowBackedCoverage.kt:39-55`, `DiagonalRelations.compact` `:235` | in a summary store: a FLOW row of the FLOW form of a TAINT premise covers TAINT `*` and `[any]` leaves of that premise | only an `opens` FLOW leaf |
| `xl` | LJ9, HS2 (HZ), SA1; `crossLayerRemaining` `CrossLayerCover.kt:22-61` | an N leaf covers a D leaf of the same premise | no kind |

Which store applies which rule (`reached`, VERIFIED in code in earlier rounds):

* The path-edge store (`MethodEdges`) and the summary store apply `cover` and the joins.
* Only a summary store applies `lj4` (`replaceCovered = true`).
* `xl` drops an edge only as SA: a D TAINT call reply under an N TAINT result at a ZERO caller premise
  (`RunMethodCallServices.kt:657-677`). HZ (`RunSummaries.demandEdges`) changes only the hand-off; the summary row
  stays and the engine applies it.

The results (`X`, `Y`) are caller path edges. `reduce` applies the path-edge rules to them: no `lj4`, and `xl`.

## 3. The summary application

Blurb: the application that the scheme composes, from the executable spec.

`applyEdge spec rc caller summary` gives the edges `start → result` for each result of the summary row at the call.
The start of the caller edge is the context start. NEW: `applyNew` (spec §2): `applyRaw`, then for an `[any]` result
the key rule (§2.3; it gives the produced fact `callerDst.[any-taint]/∅` N) or `callKind` and `moveKind` (§2.1), then
the call cut `limitNew` with the cut kinds (CT1-CT7). CURRENT: `applyCur` on the `forget` edges.

The model fixes (ASSUMED, §7): the identity call binding (the caller fact is in callee bases), the read role
`current` (no saved-record read), the mark catalog `Catalog.plain`, and the field limit 2. Three run contexts:
`rcF` (restricted F run), `rcB` (restricted B run), `rc1` (run 1, F).

## 4. The universes

Blurb: the edge sets of steps 4 and 5. The model universe takes every normal leaf under every start; the realistic
universe keeps the edges that the spec can make.

### 4.1 The model universe

| Set | Content | Size |
| --- | --- | --- |
| starts | FLOW `p.*/∅`, FLOW `p.*/{g}`, FLOW `p.$`, TAINT `p.$(T)`, TAINT `p.*(T)/∅` | 5 |
| caller path edges | a start and a normal leaf at `x` (`Fact.wf`, `normalize` keeps it): paths `[]`, `[f]`, `[g]`, `[f, g]`; tails `$`, `*`, `[ro-any]`, `[wo-any]`, `[rw-any]`, `[any-taint]`; marks `*`, `*∖{A}`, `T`; exclusions `∅`, `{f}`, `{g}`; layers N, D | 940 |
| summary premises | `x` on `[]`, `[f]`; tails `$`, `*`, `[any-taint]`; marks `*`, `T`; exclusions as above (`wfPremise`) | 28 |
| summary rows | a premise and a normal leaf at `ret` on `[]`, `[h]`; `Row.wf`; NZ1 and NZ4 change nothing (§5.1 of the spec) | 1,484 |
| related pairs | caller side / summary side | 5,770 / 8,426 |

The field `h` of a summary conclusion is not `f` and not `g`. So a result path never repeats a field (the engine
splices a repeated field out).

### 4.2 The realistic universe

The realistic universe adds two starts and keeps an edge only when the spec can make it (`realistic`):

| Start or premise | Leaves | Source |
| --- | --- | --- |
| FLOW `*`, `$`, `[any-taint]` (N) | FLOW leaves | DS2; the must start `p.[any-taint]/∅` (K12) is added |
| TAINT `*` or `$` (D) | D TAINT leaves of its mark | DS1, ES2 |
| TAINT `[any-taint]` | TAINT leaves of its mark | the TAINT must records (MD6) |
| ZERO (added) | TAINT `$`, `[any-taint]`, `[any]` leaves | DS9 (the source edges) |
| every start, restricted run | no FLOW STAR D leaf | NZ-R1, K.2 |

| Set | Restricted run | Run 1 |
| --- | --- | --- |
| caller path edges | 508 | 604 |
| summary rows | 784 | 928 |
| related pairs, caller side / summary side | 2,476 / 3,706 | 3,740 / 5,538 |

All witnesses of §5.1 except M1 are in the realistic universe of their run (`Witness.real`, in each theorem).

## 5. Results

### 5.1 The theorems (PROVED)

Blurb: one theorem per root cause. Each states that the scheme fails, whether CURRENT has the cause, whether the
arrival order changes the result, that the engine applies the rule, and that the edges are realistic.

Each theorem is `decide +kernel` on a `Witness` (side, run, `A`, `B`, `F`). The edges of each witness, its `X'`,
`Y'`, its two arrival orders and the code that makes it: `spec/subsumption-invariant-violations.md`.

| Theorem | ID | Rule | Cause | CURRENT | Order | Run, side |
| --- | --- | --- | --- | --- | --- | --- |
| `k1_star_cover_kind` | K1 | STAR cover | the call kind (CA1, CA2) | holds | changes | F, caller |
| `k2_lj2_kind` | K2 | LJ2 | the call kind | holds | changes | F, caller |
| `k3_summary_star_cover_kind` | K3 | STAR cover of rows | `moveKind` | holds | changes | F, summary |
| `k4_lj4_kind` | K4 | LJ4 | `moveKind` | holds | changes | F, summary |
| `k5_star_cover_cut` | K5 | STAR cover | the cut kind (CT1, CT2) | holds | changes | F, caller |
| `k6_join_key` | K6 | Q-A join `ro ⊔ wo` | the key rule (DV1) | holds | changes | F, summary |
| `k7_rw_cover_key` | K7 | `rw` over `ro` (ST3) | the key rule (DV1) | holds | changes | F, summary |
| `k8_promote_key` | K8 | promotion | the key rule | holds | no change | F, caller |
| `k9_lf9_join` | K9 | Q-A join, LF9 | the kind of the join | holds | no change | F, caller |
| `c1_any_over_must_read` | C1 | `[any]` over `[any-taint]` | the read of a must premise | fails | changes | F, caller |
| `c2_promote_read` | C2 | promotion | the read of a must premise | fails | no change | F, caller |
| `c3_must_cover_cut` | C3 | must cover | the call cut | fails | changes | F, caller |
| `c4_promote_cut` | C4 | promotion | the call cut | fails | changes | F, caller |
| `c5_sa_demote` | C5 | SA (`xl`) | a D row | fails | changes | F, caller |
| `c6_sa_shape` | C6 | SA (`xl`) | the `[any]` shape | fails | changes | F, caller |
| `c7_sa_cut` | C7 | SA (`xl`) | the call cut | fails | changes | F, caller |
| `c8_run1_cover_layer` | C8 | must cover | the run-1 cover (DS4) | fails | changes | run 1, caller |
| `c9_run1_promote_layer` | C9 | promotion | the run-1 cover (DS4) | fails | changes | run 1, caller |
| `c10_run1_cover_shape` | C10 | must cover | the run-1 cover and the call cut | fails | changes | run 1, caller |
| `c11_run1_lj2_layer` | C11 | LJ2 of rows | the run-1 cover (DS4) | fails | no change | run 1, summary |
| `m1_xl_flow` | M1 | `xl` on FLOW STAR | model only: the engine does not drop a caller edge by it | — | — | run 1, caller |
| `any_fragment_distributes` | — | all | no violation on the `[any]` fragment (§5.4) | — | — | F, caller |

### 5.2 The arrival order

Blurb: which failures of the scheme also change the final store of the engine.

The store re-delivers (the user answer to QZ of `spec/any-kinds-implementation.md`, not yet in the spec): a later edge that dominates a stored edge drops it and is
delivered; the results of the dropped edge stay. For `A ⊒ B` or a join of `A` and `B` into `J`:

```
A first: delivered {A} ∪ reduce{A, B}        B first: delivered {B} ∪ reduce{A, B}
arrivalSets = (reduce(f(delivered A first)), reduce(f(delivered B first)))       -- arrivalSets, arrivalFree
```

* A cover (`reduce{A, B} = {A}`): `A` first gives `Y'`, `B` first gives `X'`. A cover violation always changes the
  final store with the order.
* A join (`reduce{A, B} = {J}`): both orders deliver `J`. The final sets are `reduce(f(A) ∪ f(J))` and
  `reduce(f(B) ∪ f(J))`. The scheme fails when `f(J)` is more than `f(A) ⊔ f(B)` (GAIN), but the final set can be the
  same in both orders (`scheme-only`).

In the counts, every violation of a cover rule (`cover`, `lj4`, `xl`) is `order`, and every `scheme-only` violation is
a join. Some join violations are `order` too (K2, K6, C4, C9).

### 5.3 The counts (MEASURED)

Blurb: the number of violating triples per universe, side and run. The explorer runs the Lean definitions compiled to
native code (`investigations/subsumption-invariant-20261206`, `results/classes.tsv`).

Realistic universe:

| Side, run | All | NEW, reached, order | NEW, reached, scheme-only | NEW, model | PRE, reached, order | PRE, reached, scheme-only | PRE, model |
| --- | --- | --- | --- | --- | --- | --- | --- |
| caller, F | 44,606 | 3,016 | 2,808 | 0 | 5,374 | 13,824 | 19,584 |
| caller, B | 43,838 | 3,016 | 2,040 | 0 | 5,374 | 13,824 | 19,584 |
| caller, run 1 | 116,422 | 2,512 | 1,728 | 2,856 | 17,666 | 18,604 | 73,056 |
| summary, F | 31,802 | 5,696 | 2,136 | 0 | 0 | 0 | 23,970 |
| summary, B | 27,050 | 1,264 | 1,816 | 0 | 0 | 0 | 23,970 |
| summary, run 1 | 122,782 | 1,900 | 1,596 | 4,140 | 7,660 | 13,136 | 94,350 |

Model universe:

| Side, run | All | NEW, reached, order | NEW, reached, scheme-only | NEW, model | PRE, reached, order | PRE, reached, scheme-only | PRE, model |
| --- | --- | --- | --- | --- | --- | --- | --- |
| caller, F | 187,210 | 10,604 | 7,380 | 2,156 | 69,390 | 45,240 | 52,440 |
| caller, B | 186,010 | 10,604 | 6,180 | 2,156 | 69,390 | 45,240 | 52,440 |
| caller, run 1 | 267,847 | 5,252 | 3,288 | 3,552 | 122,795 | 41,640 | 91,320 |
| summary, F | 156,316 | 11,600 | 7,044 | 1,892 | 3,750 | 0 | 132,030 |
| summary, B | 148,396 | 4,320 | 6,404 | 1,892 | 3,750 | 0 | 132,030 |
| summary, run 1 | 255,634 | 3,446 | 4,136 | 7,632 | 15,630 | 25,560 | 199,230 |

The B run has no key rule (K6, K7, K8 are F only). The per-class counts of each witness:
`spec/subsumption-invariant-violations.md`.

### 5.4 The bounded positive result (PROVED)

`any_fragment_distributes`: for every related pair of the 24 caller edges `p.*/∅ → x·path.[kind-any]` D (paths `[]`,
`[f]`, `[g]`, `[f, g]`; kinds `ro`, `wo`, `rw`; marks `*` and `T`; 56 pairs) and every one of the 48 summary rows of
the premise `x.*/∅`, the scheme holds (F run). The compiled explorer gives the same for the 166 rows of the premises
`x.*/∅`, `x.*/{f}`, `x.*(T)/∅` in the F, B and run-1 contexts (MEASURED).

So the round-40 store law alone distributes: the Q-A join of kinds and the `rw` cover of `[any]` leaves. Each violation
of §5.1 has a leaf without a kind in `Origin` (STAR, `$`, `[any-taint]`), or the key rule, or the call cut, the
run-1 cover or SA.

## 6. Conclusion

Blurb: what the proof shows, and what it does not decide.

1. The subsumption relation of the spec and the CURRENT engine is not distributive over the summary application. The
   kernel checks 20 realistic witnesses (§5.1).
2. NEW (K1-K5): a leaf without a kind (STAR) covers or joins a leaf that the application reads with a weaker kind.
   Round 40 lets a leaf without a kind drop other positions; the kinds of the results of the two leaves differ. The
   first arrival order keeps `ro` or `wo` where the dropped derivation gives `rw`. CORRECTED in round 2 (§R1, E1):
   the `ro` or `wo` of the first order is sound (T1: a kind on one derivation holds on the union), so this is a
   termination delay, not a loss.
3. NEW (K6, K7): the key rule reads `ro` before the kind join. DV1 and SA7 of the spec already state this ("the
   produced fact of the first delivery stays"). The scheme marks it as a violation of the arrival-order requirement.
4. NEW (K8, K9) and PRE (C2, C11): a join gives a result that its parts do not give. The engine delivers the join in
   both orders, so the final store does not change with the order. Only the literal scheme fails.
5. PRE (C1, C3-C10): CURRENT rules that are not closed under the application. The application reads a must premise
   only from a must leaf (C1); the call cut, the `[any]` shape and the D layer of a row lose the exclusion or the
   layer that made the cover valid (C3-C7); the run-1 cover (DS4) demotes the result of the covering leaf, while the
   covered leaf keeps an N result (C8-C10).
6. The proof does not choose a fix. The violation report lists the fix directions per cause as OPEN questions.
7. Round 2 (§R1-§R8) puts each violation in a category at a call site: none is a finding loss.

## 7. Model limits (ASSUMED)

* One conclusion leaf per edge. A store tree is the set of its leaves. Protected TAINT trees (`nonSubsumable`) are not
  in the model.
* The mark catalog `Catalog.plain`; the identity call binding (`atCall` is not applied); the read role `current`.
* The field limit 2 in the call cut. A cut witness (K5, C3, C4, C7) needs a path one field deeper than the limit;
  with another limit, the same witness has a longer path.
* The universes of §4: two fields at the caller, one at the callee, three exclusion sets, three marks.
* `reached` is a table of engine facts (§2), not a model of the engine stores.
* The arrival-order model has one store and two edges. The results of a dropped edge stay; a join is delivered.

## 8. How to check

```
cd spec/lean && lake build ApSpec                 # round 1: 22 theorems, about 40 s; round 2: 14 theorems, about 15 s
cd spec/lean/investigations/subsumption-invariant-20261206 && lake build && ./.lake/build/bin/si witnesses
cd spec/lean/investigations/subsumption-delay-20261207 && lake build && ./.lake/build/bin/sd witnesses
./.lake/build/bin/sd checks                       # §R6.2, about 2 min
cd spec/lean && lake build ApSpec.SubsumptionDelayChecks   # §R6.2 kernel part, about 4 min, up to 19 GB: run it alone
./.lake/build/bin/sd I                            # §R6.3, family I, F (B, run1: add the argument); about 2 min
```

The explorer arguments and the output formats: the `README.md` of each explorer directory.
