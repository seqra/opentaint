# Subsumption invariant: the proof for `[any]` kinds

Status: PROOF RESULT, 6 Dec 2026, branch `saloed/bidirectional`. No engine change. No spec rule change. The task:
`spec/subsumption-invariant.md`. The spec: `spec/any-kinds.md` (round 40) and the CURRENT engine rules that it keeps.
Lean: `spec/lean/ApSpec/SubsumptionInvariant.lean` (namespace `ApSpec.SubsumptionInvariant`, on top of
`ApSpec.AnyKindsOps`; 22 theorems by `decide +kernel`); `lake build ApSpec` passes; axioms: `propext` only. Counts:
`spec/lean/investigations/subsumption-invariant-20261206/` (MEASURED). The violations, with their edges and code:
`spec/subsumption-invariant-violations.md`.

Result: **the invariant does not hold.** The proof gives 20 witnesses `(A, B, F)` from the realistic universe (§4.2)
and one model-only witness:

* 9 NEW causes (K1-K9). The kinds of round 40 cause them; the CURRENT scheme holds on the same edges with `forget`.
  7 of them make the final store depend on the arrival order (K1-K7).
* 11 PRE causes (C1-C11). CURRENT has them: the CURRENT scheme fails on the same edges. 8 of them make the final
  store depend on the arrival order.
* The invariant holds on one fragment (PROVED): the `[any]` caller edges with every summary row of the premise
  `x.*/∅` (`any_fragment_distributes`, §5.4). The round-40 store law (Q-A, the `rw` cover) is distributive there.
  Every violation needs a leaf without a kind (STAR, `$`, `[any-taint]`) in `Origin`, or the key rule.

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
| LOSS, GAIN | an edge of `X'` that no edge of `Y'` subsumes / an edge of `Y'` that no edge of `X'` subsumes |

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
   first arrival order keeps `ro` or `wo` where the dropped derivation gives `rw`. K.4 needs the stored kind to hold on
   each joined derivation; the dropped derivation is not joined.
3. NEW (K6, K7): the key rule reads `ro` before the kind join. DV1 and SA7 of the spec already state this ("the
   produced fact of the first delivery stays"). The scheme marks it as a violation of the arrival-order requirement.
4. NEW (K8, K9) and PRE (C2, C11): a join gives a result that its parts do not give. The engine delivers the join in
   both orders, so the final store does not change with the order. Only the literal scheme fails.
5. PRE (C1, C3-C10): CURRENT rules that are not closed under the application. The application reads a must premise
   only from a must leaf (C1); the call cut, the `[any]` shape and the D layer of a row lose the exclusion or the
   layer that made the cover valid (C3-C7); the run-1 cover (DS4) demotes the result of the covering leaf, while the
   covered leaf keeps an N result (C8-C10).
6. The proof does not choose a fix. The violation report lists the fix directions per cause as OPEN questions.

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
cd spec/lean && lake build ApSpec                 # the 22 theorems, about 40 s for this module
cd spec/lean/investigations/subsumption-invariant-20261206 && lake build && ./.lake/build/bin/si witnesses
```

The explorer arguments and the output format: `spec/lean/investigations/subsumption-invariant-20261206/README.md`.
