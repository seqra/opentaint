# Subsumption invariant: the proof guide

Status: GUIDE, rev 3, 7 Dec 2026, branch `saloed/bidirectional`. This guide is self-contained. It answers two
questions:

* Q1 (§3): how to prove a new subsumption rule;
* Q2 (§4): how to reuse the proof infrastructure for the proof.

The rule set that the model holds now is the variant `spec42` (§2). Under it, every check has 0 counterexamples and no
call site is LOSS (§4.6). Appendix A has the original task, word for word.

## Notation

Blurb: the words of this guide. A name in `code` is a Lean name in `spec/lean/ApSpec/`.

| Name | Meaning |
| --- | --- |
| path | a base and a list of field accessors. Bases: `x` (the callee parameter), `ret` (the callee result), `p` (the start of the caller), ZERO (the source of a taint). Fields: `f`, `g`, `h` |
| leaf (fact) | a claim at a path: base, path, tail, mark, field exclusion, layer, kind (`AnyKindsOps.Fact`) |
| tail | `$`: the value at the path. `*/E`: the identity: each location `path·rest` that `E` admits holds the value of the same location below the start. `[kind-any]`: each location below the path can hold a value from any location of the start instance. `[any-taint]/E` (must): as `[any]` for the locations that `E` admits; the strongest tail |
| field exclusion `E` | the first accessors below the path that the leaf does not claim: `/∅`, `/{f}` |
| mark | a TAINT mark (`T`, `A`, `m2`: one concrete mark) or a FLOW mark `*∖X` (every mark except the marks of `X`) |
| family | REACH (base ZERO), FLOW (a FLOW mark), TAINT (a TAINT mark) |
| layer | N (a fact of the analysis) or D (a demand fact: a fact that a later run refines) |
| kind | the claim of an `[any]` leaf on the flow of its derivations (`AnyKinds.Kind.Holds`). `ro`: each target location below the leaf takes its value from the start instance (`RoOn`). `wo`: each location of the start instance flows to a target location (`WoOn`). `rw`: no claim. Join: `ro ⊔ ro = ro`, `wo ⊔ wo = wo`, else `rw`. STAR, `$` and must leaves have no kind |
| edge (row) | a premise and one conclusion leaf (`AnyKindsOps.Row`). A caller fact: the edge `start → fact` of the caller. A summary row: `premise → leaf at ret` of the callee |
| start | a premise of callee rows. A caller fact that reaches a call emits starts in the callee (emission) |
| list | the edges of one store with one premise, base, layer and family (`sameList`). Most rules compare two edges of one list |
| position | the premise and the leaf without its kind; FLOW `[any]` leaves of one root and tail meet whatever their mark exclusions (`posKey`, `samePos`) |
| store | a set of edges that the engine keeps: the caller store (the path edges of the caller), the summary store (the rows of the callee), the result store (the results of a call) |
| rule | a relation `s ⊒ n` of two edges of one store: `s` subsumes `n`, so the store keeps `s` and drops `n` (a cover), or replaces both by their join |
| law | the insert of a store: what happens when a new edge arrives (`AnyKindsOps.insertNew`) |
| arrival order | the order in which the edges arrive at a store. Different orders can give different final sets |
| run | run 1 (the first run: no field exclusions, no must start), a restricted F run (forward), a restricted B run (backward: no must start and no must fact). The field limit cuts long paths |
| CURRENT | the rules without kinds (`Row.forget`, `insertCur`, `applyCur`): the baseline. A class that CURRENT has too is PRE; a class that only the kinds make is NEW |
| variant | one rule set of the round model (`SubsumptionDelay.Variant`): `spec40`, `spec42`, ... |
| pin | keep an old law or rule under a name with its version (`mergeEqual40`, `insertNew40`) |
| triple, claim | (source, target, mark): the target location can hold the mark from the source location. A leaf claims triples (§1.1) |
| precise composition | the triples that the caller facts and the callee code make (`truthItems`) |
| `X'`, `X⁺'`, `Y'` | the three result sets of a call site (§1.2) |
| verdict | EQUAL, JOIN-ONLY, DELAY-KIND, DELAY-COARSE, LOSS (§1.3) |
| check | one local check of a hypothesis of T5: H1, H2, H3, H5, H6, hF (§1.4) |
| census, family, class | the verdicts of all call sites of a family (§4.5); a class is the set of call sites with one verdict key, for example `R40 DELAY-KIND / R42 EQUAL / CURRENT EQUAL` |
| PROVED, CHECKED, MEASURED, ASSUMED | a kernel theorem / a compiled evaluation of the Lean definitions over the bounded universe with 0 counterexamples / a count from that evaluation / not proved |

## 1. The invariant

Blurb: what the rules must keep, how the model states it, and the theorem that proves it.

The original task (Appendix A): "If A subsumes B, then f(A) subsumes f(B)". The literal check `X' = Y'` fails when two
arrival orders give different edges with the same claims. Such a difference costs time, not findings. So the invariant
is:

**No arrival order loses a finding.** At each call site, the final results of each arrival order of the stores claim
every triple of the precise composition of the caller facts with the callee code.

### 1.1 Claims

Blurb: what a leaf asserts. A claim is a MAY claim: the kind and the layer are not part of it.

A leaf `path.tail` claims, for each target `path·rest` and each mark of its mark set (`claimSrc`):

| Tail | Source of the target `path·rest` |
| --- | --- |
| `*/E` | the start location `rest`, if `E` admits `rest`. A D STAR leaf of run 1: every source |
| `$` | the start root, for `rest = []` |
| `[kind-any]` | every source of the start instance |
| `[any-taint]/E` | every source of the start instance, if `E` admits `rest` |

The precise composition (`flowTruth`, `truthItems`) maps the claims of each caller fact through the callee code. The
callee code is a set of flows from `x` to `ret` (`Flow`):

* `copy src dst kills clean`: `ret.dst·rest := x.src·rest` for each `rest` that `kills` admits; `clean` removes the mark
  `A`.
* `pass src dst`: every source and mark of `x.src` and below goes to every location below `ret.dst` (a library model
  that copies all marks to the whole result).

### 1.2 The scheme at a call site

Blurb: the three result sets that bound every arrival order.

A call site (`Site`) has the caller facts at the call (`Origin`), the callee code, and the starts that other callers
emitted. Each caller fact emits its starts (`emitOf`); the callee gives each start its rows (`rowsOf`); each fact reads
the rows whose premise it satisfies (`applyEdge`). The three stores reduce their sets (`reduceV`: the join closure, then
the edges that no edge dominates):

```
X'  = reduce_result( Origin ∘ rows(starts(Origin)) )                                  -- no store rule before the call
X⁺' = reduce_result( close(Origin) ∘ close(rows(starts(close(Origin)))) )             -- every edge an order can deliver
Y'  = reduce_result( Origin' ∘ reduce_summary(rows(starts(Origin'))) ),  Origin' = reduce_caller(Origin)
```

`Y'` is the result of the order that delivers the least; `X⁺'` of the order that delivers the most (`Site.sets`). An
order delivers each edge of `reduce(Origin)` and only edges of the join closure, so its results lie between `Y'` and
`X⁺'` (ASSUMED: argued, not checked order by order).

### 1.3 The verdicts

Blurb: the five verdicts of a call site (`Site.verdict`). Only LOSS fails.

| Verdict | Condition | Meaning | Allowed |
| --- | --- | --- | --- |
| EQUAL | `X' = Y'` | the literal scheme holds | yes |
| JOIN-ONLY | `X' ≠ Y'`, `X⁺' = Y'` | a join gives more than its parts; each order delivers the join | yes |
| DELAY-KIND | `X⁺' ≠ Y'`, both claim the same triples | the orders differ in the kind, the layer or the tail (`ro` or `wo` vs `rw`, N vs D, must vs `[any]`) | yes: a termination delay |
| DELAY-COARSE | `X⁺' ≠ Y'`, `X⁺'` claims more triples | one order keeps a coarser leaf | yes: a termination delay and a precision difference in one order |
| LOSS | `Y'` or `X⁺'` misses a triple of the precise composition | a finding loss | no |

A delay is not a loss: T5 holds for every order (§1.4), and the kinds stay true in every order (T1, T2). The weaker or
coarser edge of one order makes more demand in the later runs, so that order needs more runs to end.

### 1.4 The theorem and its hypotheses

Blurb: the general theorem (fixed) and the local checks that discharge its hypotheses (per rule set).

The general theorems (`SubsumptionDelay` §7; PROVED without `decide`; they do not depend on the rules):

| Theorem | Statement |
| --- | --- |
| T1 `holds_mono` | a kind that holds on a flow relation holds on every larger one. The flow of a run is the may union of its derivations, so a kind of one derivation holds on every union with it |
| T2 `join_per_mark` | per mark: the kind join holds on the union of two derivations for each mark of the joined mark set; a mark that one derivation excludes has the flow of the other derivation only |
| T3 `fold_keeps` | a store whose every insert keeps (by a chain of its relation) each stored edge and the new edge keeps every offered edge, in every arrival order |
| T4 `Chain.claims` | a relation that keeps the claims keeps them along a chain |
| T5 `no_loss` | if the stores keep their edges (`kF`, `kW`, `kE`), the composition is monotone in the caller relation (`hF`), the summary relation keeps the application (`hW`), the result relation keeps the claims (`hE`), and one fact with the rows of its own starts covers its precise composition (`hSound`), then the final results claim every triple of the precise composition of every caller fact. The arrival order is not an input |

The checks (`SubsumptionDelay` §6) discharge the hypotheses for one variant on the bounded universe:

| Hypothesis | Check | What it checks |
| --- | --- | --- |
| `kF`, `kE` (with T3) | H1 `h1Fails` | the path-edge insert (`insertV`; CURRENT `insertCur`) keeps each stored edge and the new edge by `claimsGe`; stores of up to two edges and one new edge |
| `kE`, `hE` | H2 `h2Fails .result` | each pair of the result-store relation keeps the claims |
| `kF` | H2 `h2Fails .caller` | each pair of the caller-store relation keeps the claims |
| `kW` (with T3) | H6 `h6Fails` | the summary insert keeps each row by `summaryGe` |
| `hW` | H5 `h5Fails` | for each pair of `summaryGe` and each caller fact: the application of the dominated row claims nothing that the application of the dominating row does not claim |
| `hF` | hF `hFFails` | for each pair of `claimsGe` and each flow: the precise composition of the dominated fact is in that of the dominating fact |
| `hSound` | H3 `h3Fails` | for each caller fact and flow: the fact with the rows of its own starts covers its precise composition |
| — | `joinPartsNotCovered` (information) | a join that would drop a part that it does not cover (expected: 0; the engine keeps the parts of such a join) |

## 2. The rule set in the model

Blurb: the rules that the model holds now (variant `spec42`), the store that applies each rule, and its Lean name.

| Rule | Definition | Stores | Lean |
| --- | --- | --- | --- |
| cover | in one list. Only a leaf without a kind or with `rw` covers. FLOW (the mark exclusion of `s` is in that of `n`): an `[any]` leaf covers every leaf at or below; a `*` or `$` leaf covers a leaf of its tail at its path with a larger field exclusion; an `[any-taint]` leaf covers an `[any-taint]` leaf at its path with a larger exclusion, or below it through an admitted accessor. TAINT (one mark): an `[any]` leaf covers every leaf at or below; `*` covers `*` at its path with a larger exclusion; `[any-taint]` covers `[any-taint]` as FLOW; `$` covers `$` at its path | all | `SubsumptionInvariant.coverLeaf` |
| join at a position | two leaves at one position become one leaf: the kinds join; FLOW `[any]` mark exclusions intersect; a mark that one leaf excludes keeps the kind of the other leaf | all | `AnyKindsOps.mergeEqual`, `SubsumptionDelay.joinLeafV` |
| FLOW join | two FLOW leaves (not `[any]`) of one tail and path, with the same field exclusion or the same mark exclusion: both exclusions intersect | all | `SubsumptionInvariant.joinLeaf` (`lj2`) |
| span | two TAINT must or STAR leaves of one path and mark: the field exclusions intersect | all | `joinLeaf` (`span`) |
| promote | a parent `p.[any-taint]/E` with `f ∈ E` and a child `p.f.[any-taint]/∅` give `p.[any-taint]/(E ∖ {f})` | all | `SubsumptionInvariant.promote` |
| FLOW form cover | a FLOW row whose premise is the FLOW form of a TAINT premise covers the TAINT leaf of that premise with the premise mark (a STAR leaf at its path, an `[any]` leaf at or below); the FLOW row is N or the TAINT leaf is D; the FLOW leaf has no `ro` or `wo` | summary | `SubsumptionInvariant.lj4Covers` |
| cross-layer cover | an N leaf covers a D leaf of the same premise, base and family: a must leaf covers the leaves below it through an admitted accessor, and at its path the `$` leaf or a leaf with a larger exclusion; `$` covers `$`; FLOW `*` covers `*` at its path | see SA, HZ1 | `SubsumptionInvariant.crossLayerLeaf` |
| SA | the cross-layer cover at a ZERO premise, TAINT leaves | caller, result | `SubsumptionDelay.saPair` |
| HZ1 | the cross-layer cover at a non-ZERO premise, for a covered leaf with an `[any]` tail (the hand-off of the result) | result | `SubsumptionDelay.hzPair` |
| the law | an equal position joins (`mergeEqual`); where the join raises a row to `rw`, the row drops the rows that it covers. A new row that a stored row drops is dropped. Else the new row is stored and drops the rows that it covers. `drops(s, n)`: `s` covers `n` without kinds and `s` has no kind or `rw`. An `ro` or `wo` row drops nothing | caller, summary (the engine insert) | `AnyKindsOps.insertWith`, `dropsCovered`, `insertNew` |

The model relation of each store (`domV`): caller = cover, joins, SA; summary = cover, joins, FLOW form cover; result =
cover, joins, SA, HZ1. The law is the engine insert; H1 and H6 check it.

## 3. Q1: How to prove a new subsumption rule

Blurb: what to prove for a new rule, how to prove each part, and when the rule counts as proved.

### 3.1 The proof obligations

A new rule `R` changes one or more hypotheses of T5. Each obligation below discharges one of them. Do the obligations
that the "When" column selects; run all checks in each case, because a rule can break a check that it does not name.

| # | Obligation | When | How | Status |
| --- | --- | --- | --- | --- |
| P1 | `R` keeps the claims: for each pair `(s, n)` of `R`, every claim of `n` is a claim of `s` | each rule | H2 for each store that applies `R` | CHECKED; run 1 PROVED in the kernel (§4.4 step 7) |
| P2 | the insert keeps every edge: with `R`, each stored edge and the new edge stay, or an edge that keeps their claims stays | `R` is in the law or in a store insert | H1 (caller store), H6 (summary store) | CHECKED; H6 of run 1 PROVED |
| P3 | the law does not depend on the arrival order | `R` is in the law | `orderFree` over each order of three rows (§4.4 step 3) | PROVED (`decide`) |
| P4 | a dominated summary row adds no claim to an application | `R` acts in the summary store | H5 | CHECKED; run 1 PROVED |
| P5 | the composition is monotone, and one fact is sound | `R` changes the emission, the rows or the read | hF, H3 | CHECKED |
| P6 | a kind that `R` sets or joins is true | `R` makes or joins a kind | a general Lean theorem on `Kind.Holds` in the form of T2 (per mark, on the union of the derivations) | PROVED (no `decide`) |
| P7 | no call site is LOSS; every changed class is a named delay | each rule | the census of family I and family II in each run (§4.5) | MEASURED |
| P8 | `R` keeps every source/sink pair across runs | `R` drops an edge that a later run reads: a cover between layers (N and D), between a must leaf and an `[any]` leaf, or of an N edge | a separate argument: show that `R` is an instance of SA or HZ1, or show that the dropped edge makes no start, demand or hand-off that the kept edge does not make | ASSUMED until argued |

### 3.2 When the rule is proved

The rule is proved when P1-P7 pass (0 counterexamples, `orderFree` PROVED, 0 LOSS) and P8 has an argument where it
applies. Then T5 holds for the new rule set on the bounded universe: no arrival order loses a finding at a call site.

P1-P7 are not enough for a rule of P8. The model compares the triples of one call in one run. It reads a D must leaf
as a may claim and does not see the hand-off, the demand, or the later runs. Example: "a D must leaf
`p.[any-taint](T)/E` drops the `[any](T)` D leaves below `p`" passes P1-P7 (it turned two classes into EQUAL), but it
covers outside SA and can lose a source/sink pair. SA already covers must and `[any]` leaves where that is safe.

### 3.3 When an obligation fails

* Do not change the rule. Report the failure and an open question to the user: the question, what the round shows,
  the options with their cost. The user decides.
* For a check counterexample or a LOSS site: make a witness (§3.4).
* For an order-dependent law (P3 fails): give the smallest vector: two orders of the same rows and their two different
  final stores, as a `decide` theorem.
* For a changed class that is allowed (a new delay): report its count, verdicts, smallest site and mechanism. A class
  that grows is a finding, also when its verdict is allowed.

### 3.4 A witness

A witness shows one call site with a failure or a new class:

* the two caller facts `A` and `B` (`Origin`), the callee code (the flows), the starts of other callers, the rows that
  the callee gives, and `X'`, `X⁺'`, `Y'`;
* Java code that makes these edges: a caller method that makes `A` and `B` (for example a field write on one branch),
  and a callee method for the flows. Name in a comment, per line, the rule that makes the edge. Mark the code INFERENCE
  (it was not run on the engine);
* a `Wit` definition in `SubsumptionDelay` §8 (`sK1` is the pattern), a `decide +kernel` theorem of its verdicts, and
  an entry in `wits` of the explorer.

The witnesses `sK1`-`sK9`, `sC1`-`sC11`, `sM1` are a regression suite: each round prints their verdicts. A verdict that
changes needs a reason in the new rule.

## 4. Q2: How to reuse the proof infrastructure

Blurb: the parts of the infrastructure, what each part holds, what stays fixed, and the steps that add a rule.

### 4.1 The parts

| Part | Holds | Reuse |
| --- | --- | --- |
| `spec/lean/ApSpec/AnyKindsOps.lean` | facts, rows, normalization, the law (`mergeEqual`, `dropsCovered`, `insertWith`, `insertNew`), CURRENT (`insertCur`, `applyCur`), the emission (`Policy.emitNew`), the read (`selects`, `applyNew`), the field-limit cut (`limitNew`) | extend: a new law replaces `insertNew`; pin the old law first |
| `spec/lean/ApSpec/AnyKindsOpsExamples.lean` | `decide` examples of single rule steps; `orderFree` and the row sets `orderRowsTaint`, `orderRowsFlow` | extend: one theorem per new rule case; a row set for the order check |
| `spec/lean/ApSpec/SubsumptionInvariant.lean` | the round-1 model; the rule definitions `coverLeaf`, `joinLeaf`, `promote`, `lj4Covers`, `crossLayerLeaf`; the application `applyEdge`; the caller universe `callerEdgesR`, `tailsU` | fixed: the round model uses these definitions; do not edit them in place. A new rule is a new definition |
| `spec/lean/ApSpec/SubsumptionDelay.lean` §1 | `Variant`, `spec40`, `spec42`; the store relations `domV`, `joinLeafV`, `mergeEqualV`, `insertV`, `reduceV`, `saPair`, `hzPair` | extend: a variant field per new rule, a new `specNN` |
| `SubsumptionDelay.lean` §2-§5 | the callee (`Flow`, `flowLeaves`, `rowsOf`), the emission (`emitOf`), the sets (`Site.sets`), the claims (`claimSrc`, `flowTruth`), the verdict | fixed unless the rule changes the emission, the rows or the read (§4.2) |
| `SubsumptionDelay.lean` §6 | the universes (`factsR`, `flowsU`, `extsU`, `runReal`, `runsU`), the related pairs (`relatedV`), the checks (`h1Fails`, `h2Fails`, `h3Fails`, `h5Fails`, `h6Fails`, `hFFails`) | fixed; they take the variant as a parameter |
| `SubsumptionDelay.lean` §7 | T1-T5 | fixed: never change; add a kind theorem for P6 next to T2 |
| `SubsumptionDelay.lean` §8 | the witnesses and their kernel theorems | extend: new witnesses |
| `spec/lean/ApSpec/SubsumptionDelayChecks.lean` | the kernel proofs of H2 (caller, result), H6, H5 of run 1 for `spec40` (the first record) and for the last variant (`*_run1_r42`) | per round: replace the last-variant theorems |
| `spec/lean/investigations/subsumption-delay-20261207` (`sd`) | the compiled explorer: `Main.lean` (modes, census, families), `results/` (`spec40`), `results/round42/` (`spec42`) | per round: a mode `rNN`, a results directory |
| `spec/lean/investigations/subsumption-invariant-20261206` (`si`) | the round-1 explorer | record: do not change |

### 4.2 Where a new rule goes

| The new rule changes | Edit |
| --- | --- |
| the join at one position | `AnyKindsOps.mergeEqual` (pin the old one); `SubsumptionDelay.mergeEqualV` |
| which row drops which row in the insert | `AnyKindsOps.dropsCovered` or `insertWith` (pin); `insertV` |
| a cover or a join of one list | a new definition next to `coverLeaf` / `joinLeaf`; select it in `domV` and `joinLeafV` by a variant field |
| a cover across layers or premises | a new pair predicate (as `saPair`, `hzPair`); add it to `domV` for each store that applies it (P8 applies) |
| the starts of a caller fact | `emitOf` |
| the rows of a start | `flowLeaves`, `finishLeaf`, `publishRow`, `rowsOf` |
| the read of a row | `applyEdge` |
| a new tail, kind, mark form or layer | the universe: `tailsU`, `callerEdgesR`, `flowsU`, `extsU`, `runReal`; the bound `pathsUpTo`, `depthT`, `depthU`, `marksD`; the claims `claimSrc` |

`emitOf`, `flowLeaves`, `finishLeaf`, `publishRow`, `rowsOf` and `applyEdge` take `spec` (NEW or CURRENT), not a
variant. For a change there, pass the variant through `Site.starts`, `Site.rows`, `Site.sets`, `rowsU` and the checks,
and select the new definition by a variant field.

The universe is shared by all variants. A change of the universe changes the old records too: keep the old universe
under its own name, or run the old variant on the new universe as a new baseline and report both.

### 4.3 Keep the old results

* Pin before you change: copy the function to a name with its version (`mergeEqual40`), and point the old variants at
  the copy. An existing variant keeps its meaning.
* A variant literal gives every field. When you add a field, give each old literal the value that keeps its meaning.
* After the change, compare the old records (step 6). A difference means that an old variant changed: fix that first.

### 4.4 The steps of a proof round

`NN` is the version of the new rule set.

**Step 1. Read the rule.** Write the rule as a relation `s ⊒ n` (or as a change of the law). Name the stores that apply
it and the edges that it touches. Select the obligations of §3.1. Find the witnesses that it can touch.

**Step 2. Encode the rule.** Pin, then edit the definitions of §4.2. Write in each docstring what the rule does and why.

**Step 3. Prove the rule cases and the order.** In `AnyKindsOpsExamples.lean`: one `decide` theorem per rule case (the
rows before, the rows after). For a rule in the law: `orderFree (insertNew false) rows` for `orderRowsTaint`,
`orderRowsFlow`, and a new row set with the rows that the rule touches and the rows that join with them at one
position (P3). Then `#print axioms` for each new theorem.

**Step 4. Add the variant.** In `SubsumptionDelay.lean` §1: the field, `specNN`, the branch in `domV`, `joinLeafV`,
`mergeEqualV` or `insertV`. For P6: the kind theorem in §7. Update the module docstring. Build:

```
cd spec/lean && lake build ApSpec
lake build ApSpec 2>&1 | grep "depends on axioms" | sed 's/.*axioms: //' | sort | uniq -c    # propext, Quot.sound only
```

**Step 5. Add the round to the explorer.** In `Main.lean` (the functions `checks42`, `census42`, `familyI42` and the
mode `r42` are the pattern):

* `checksNN`: each check under `specNN` for each run of `runsU`;
* `censusNN`: the key `R<old> | R<NN> | CURRENT`; print the smallest site of each class that is not EQUAL in both;
* `familyINN`: `dedup (relatedV <old> facts ++ relatedV specNN facts)`: family I grows when the new rule relates more
  pairs;
* `main`: the mode `rNN` with `witnesses`, `checks`, `I`, `II`. Keep the old modes. Add the commands to the README.

**Step 6. Compare the old records.**

```
cd spec/lean/investigations/subsumption-delay-20261207 && lake build
./.lake/build/bin/sd witnesses > $TMP/w.txt && diff $TMP/w.txt results/witnesses.txt
./.lake/build/bin/sd r42 checks > $TMP/c42.txt && diff $TMP/c42.txt results/round42/checks.txt
./.lake/build/bin/sd I run1 > $TMP/i1.txt && diff <(grep -vE "^(real|user|sys)\b|^$" $TMP/i1.txt | sort) \
  <(grep -vE "^(real|user|sys)\b|^$" results/family-I-run1.txt | sort)
```

`$TMP` is a scratch directory. The census prints its classes in hash order: compare sorted. Some records end with the
output of `time`: the filter removes it.

**Step 7. Run the round.** One command after the other:

```
O=results/roundNN; mkdir -p $O
./.lake/build/bin/sd rNN witnesses > $O/witnesses.txt
./.lake/build/bin/sd rNN checks    > $O/checks.txt                  # about 2 min
for fam in I II; do
  ./.lake/build/bin/sd rNN $fam      > $O/family-$fam-F.txt
  ./.lake/build/bin/sd rNN $fam B    > $O/family-$fam-B.txt
  ./.lake/build/bin/sd rNN $fam run1 > $O/family-$fam-run1.txt
done
```

Then the kernel: in `SubsumptionDelayChecks.lean` replace the `*_run1_r42` theorems by `*_run1_rNN` for `specNN`, and
build the module alone: `cd spec/lean && lake build ApSpec.SubsumptionDelayChecks` (about 7 min, up to 19 GB).

**Step 8. Read the results.** Use §3.2 and §3.3. Compare each family and run with the old variant and with CURRENT:
the classes whose verdict changes, the new classes, NEW or PRE.

**Step 9. Make the witnesses** (§3.4).

**Step 10. Write the report.** The report of a round has: the rule (relation, stores, Lean names), the obligations of
§3.1 with their status, the witness verdicts, the checks table (counterexamples per check and run), the census table
(old variant, new variant, CURRENT per family and run), the class table (count, verdicts, smallest site, mechanism),
the open questions (question, what the round shows, an empty answer column), and the limits (§5). Commit; do not
push.

### 4.5 The universes and the families

Blurb: what the checks and the census run over.

| Universe | Content |
| --- | --- |
| caller facts (`factsR`) | the starts `p.*/∅`, `p.*/{g}`, `p.$` (FLOW), `p.$(T)`, `p.*(T)` (TAINT), `p.[any-taint]/∅` (FLOW), ZERO; leaves at `x` on the paths `[]`, `[f]`, `[g]`, `[f, g]` with each tail, the marks `*`, `*∖{A}`, `T`, the exclusions `∅`, `{f}`, `{g}`, the layers N and D; only the edges that the run can make (`realistic`, `runReal`: run 1 has no exclusions and no must start; a B run has no must edge) |
| callee code (`flowsU`, 26 flows) | `copy` from `x`, `x.f`, `x.g` to `ret`, `ret.h`, with no kill or a kill of `f`, with or without `clean`; `pass` from `x` and `x.f` to `ret` |
| other callers (`extsU`) | none, `x.*/∅` N, `x.*(T)` D, `x.f.*/∅` N, `x.[any-taint]/∅` N (F only); run 1: none, `x.*(T)` D |
| the bound | target paths of up to two fields, source paths of up to three, the marks `T`, `m2`, `A`, field limit 2 |

Family I: each related pair of caller facts (one dominates the other in the caller store, or they join into a third
leaf) × each one-flow callee × each set of other starts. Family II: each caller fact × each two-flow callee × no other
start or `x.*/∅` N (run 1: none).

### 4.6 The baseline: variant `spec42`

Blurb: the numbers that the next round compares with (MEASURED, `results/round42/`).

Checks: 0 counterexamples for each check in each run. Universe: restricted F 508 caller facts, 157 callee rows;
restricted B 292, 87; run 1 188, 20. Kernel (run 1): H2 caller, H2 result, H6, H5 PROVED.

| Family, run | Sites | EQUAL | JOIN-ONLY | DELAY-KIND | DELAY-COARSE | LOSS | CURRENT |
| --- | --- | --- | --- | --- | --- | --- | --- |
| I, F | 225,680 | 215,468 | 260 | 2,484 | 7,468 | 0 | 217,532 / 260 / 420 / 7,468 / 0 |
| I, B | 75,296 | 73,888 | 0 | 1,408 | 0 | 0 | all EQUAL |
| I, run 1 | 25,584 | 25,280 | 0 | 304 | 0 | 0 | 25,280 / 0 / 304 / 0 / 0 |
| II, F | 330,200 | 329,672 | 0 | 528 | 0 | 0 | all EQUAL |
| II, B | 189,800 | 189,368 | 0 | 432 | 0 | 0 | all EQUAL |
| II, run 1 | 61,100 | 60,419 | 0 | 681 | 0 | 0 | all EQUAL |

The classes that stay (all delays): the kind of a STAR cover or join (`ro` in one order, `rw` in the other: NEW); a
must D leaf over an `[rw-any]` D leaf (PRE); a promotion before a call cut (JOIN-ONLY, PRE); a companion `$` row over
a callee field write (DELAY-COARSE, PRE).

## 5. Limits of the model

Blurb: what no round checks (ASSUMED). A rule that depends on one of these needs its own argument (P8).

* One call and one callee level. The callee has no loops. Its rows are a model of the engine rows. The parameter row
  `x → x` (aliasing of `ret` and `x`) is not in the model.
* One run. The hand-off between runs, the demand, the restriction and the later runs are not in the model, so a loss
  of a source/sink pair across runs is not visible.
* A claim is a MAY claim. The kind and the layer are not part of a claim, and a must leaf claims what a may leaf
  claims. The truth of a kind comes from T1, T2 and the kind theorems (P6), not from the census.
* The bound of §4.5. Stores of up to two edges and one new edge (H1, H6). The order check takes three rows.
* The callee entries are the FLOW and TAINT `[rw-any]` entries; the `ro` and `wo` entries are not in the universe.
* The arrival orders between `Y'` and `X⁺'` are argued, not checked one by one.

## 6. Rules of work

Blurb: the constraints of each proof round.

1. A proof round reports. It changes no rule and no engine code. The user decides each fix.
2. Old results stay reproducible (§4.3).
3. Lean: axioms `propext` and `Quot.sound` only; no `native_decide`, no `sorry`. Name the status of each claim
   (PROVED, CHECKED, MEASURED, ASSUMED).
4. The machine is shared. Run one Lean process at a time. The kernel module needs about 3-4 min per variant and up to
   19 GB; two kernel builds in parallel nearly stopped the machine. Do not use `ulimit -v` (Lean stops with "out of
   memory").
5. Write the report in short sentences, with the Notation first and a blurb per section.

## Appendix A. The original task, word for word

```
The subsumption must be distributive. If A subsumes B, then f(A) subsumes f(B). 
Consider the entire subsumption rules set as single subsumption relation. 

Write a Lean Proof to ensure that the current subsumption rules are distributive.
The proof scheme:
1) Stay precise in fact/edges definitions (include layer, exclusion and everything we need to match the implementation)
2) Write a Lean definition for the subsumption rules
3) Write a Lean definition for the summary application
4) Generate a set of all possible edges Origin
5) Generate a set of all possible edges F
6) Compute pairwise composition (summary application) for edges from Origin and F, the result set is X
7) Apply subsumption rules to the X, resulting in X'
8) Apply subsumption rules to the Origin, resulting in Origin'
9) Compute pairwise composition (summary application) for edges from Origin' and F, the result set is Y
10) Apply subsumption rules to the Y, resulting in Y'
11) Compare X' and Y', the sets must be equal

To show the invariant violation, provide two edges from Origin and the F edge.
Then restore the code snippet, which produce such an edges wrt the current spec.
```

How this guide keeps the steps of the original task:

| Original step | This guide |
| --- | --- |
| 1 | the facts and edges of `AnyKindsOps` (layer, exclusions, kind, mark) |
| 2 | the rules of §2: the model relation of each store (`domV`) and the law (`insertNew`) |
| 3 | the application `applyEdge` with the read `selects` |
| 4, 5 | the universe of §4.5: the caller facts (`factsR`) and the callee code (`flowsU`). The rows of `F` come per start from the callee code, not as free edges: a fact that a store drops emits no start |
| 6, 7 | `X'` |
| 8, 9, 10 | `Y'`; and `X⁺'`, every edge that an order can deliver |
| 11 | the verdict (§1.3): `X' = Y'` is EQUAL; the delays are allowed; LOSS is not |
| the violation | the witness of §3.4: two `Origin` edges, the callee code (the `F` rows), Java code |
