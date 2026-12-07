# Subsumption invariant: the proof guide

Status: GUIDE, rev 2, 7 Dec 2026, branch `saloed/bidirectional`. Rev 1 (commit `0b19c1bbe`) was the task of round 1;
its text is in Appendix A, word for word. Rev 2 makes the proof a procedure: do one proof round each time the
subsumption rules change. The results of each round go to `spec/subsumption-invariant-proof.md` (the proof) and
`spec/subsumption-invariant-violations.md` (the witnesses with code). Last round: §R9 of the proof (spec round 42).

## Notation

This guide uses the Notation of `spec/any-kinds.md` and of `spec/subsumption-invariant-proof.md`. It adds these names.

| Name | Meaning |
| --- | --- |
| spec round `NN` | a round of `spec/any-kinds.md` that changes a rule (history: `spec/any-kinds-history.md`) |
| proof round | one run of this guide for one rule change; its section in the proof is `§R<k>` |
| law | the store insert of the spec (§6 `insertNEW`): the join at one position, and the cover that drops a row |
| model relation | the relation of one store in the round model (`domV`): cover, joins, LJ4, SA, HZ1 |
| variant | one rule set of the round model (`SubsumptionDelay.Variant`): `spec40`, `spec42`, ... |
| pin | keep the law of an earlier spec round under its own name (`insertNew40`, `mergeEqual40`) |
| check | one local check of a T5 hypothesis: H1, H2 (caller, result), H3, H5, H6, hF (proof §R4) |
| census | the verdicts of all call sites of family I and family II (proof §R6.3) |
| class | the call sites of a census with one verdict key, for example `R40 DELAY-KIND / R42 EQUAL / CURRENT EQUAL` |
| verdict | EQUAL, JOIN-ONLY, DELAY-KIND, DELAY-COARSE, LOSS (proof §R3) |

## 1. The invariant

Blurb: what the rules must keep, and what a proof round shows.

The user task (rev 1): "The subsumption must be distributive. If A subsumes B, then f(A) subsumes f(B). Consider the
entire subsumption rules set as single subsumption relation."

Round 1 ran this scheme literally: `X' = Y'` (Appendix A, steps 1-11). It failed on 20 witnesses, but none of them loses
a finding. The literal scheme compares edges; two arrival orders can give different edges with the same claims. So from
round 2 the invariant is:

**No arrival order loses a finding.** At each call site, the final results of each arrival order of the stores claim
every triple (source, target, mark) of the precise composition of the caller facts with the callee code.

A difference between two arrival orders is allowed only as one of these verdicts (proof §R3):

| Verdict | Meaning | Allowed |
| --- | --- | --- |
| EQUAL | `X' = Y'`: the scheme of rev 1 holds | yes |
| JOIN-ONLY | each order delivers the join, so each order gives `Y'` | yes |
| DELAY-KIND | the orders claim the same triples; one order has a weaker kind, layer or tail | yes: a termination delay (proof §R5) |
| DELAY-COARSE | one order claims more triples (a coarser leaf) | yes: a termination delay and a precision difference |
| LOSS | an order misses a triple of the precise composition | no |

The proof is T5 `no_loss` (PROVED, general; proof §R4) and the checks of its hypotheses on a bounded universe
(CHECKED). The census measures how many call sites have each verdict.

## 2. When to do a proof round

Blurb: the changes that need a new round.

Do a proof round when a spec round changes one of these:

| Change | Spec place | Lean place |
| --- | --- | --- |
| the law: the join at one position | §6 `insertNEW`, LF1-LF9, ST rows | `AnyKindsOps.mergeEqual` |
| the law: which row drops which row | §6 `drops`, ST rows, K.4 | `AnyKindsOps.dropsCovered`, `rowCovers` |
| a cover or a join of the stores | CA, LJ1-LJ11, SA, HZ1, H1S | `SubsumptionInvariant.coverLeaf`, `joinLeaf`, `lj4Covers`, `crossLayerLeaf`; `SubsumptionDelay.domV`, `saPair`, `hzPair` |
| the starts that a caller fact emits | C2, EA1, ES1-ES3, NF1, CP1, PO4-1 | `AnyKindsOps.Policy.emitNew`; `SubsumptionDelay.emitOf` |
| the rows of a start | TR1-TR10, CT1-CT7, DS4, DS7, NZ1, NZ4 | `SubsumptionDelay.flowLeaves`, `finishLeaf`, `publishRow`, `rowsOf`; `AnyKindsOps.limitNew`, `normalize` |
| the read of a row by a fact | `satisfyingPart`, §2 | `AnyKindsOps.selects`, `applyNew`; `SubsumptionInvariant.applyEdge` |
| a new tail, kind, mark form or layer | Notation, Kinds | the universe: `tailsU`, `callerEdgesR`, `flowsU`, `extsU`, `runReal` |

A change of engine code that implements a spec rule as written needs no proof round. A change that the spec does not
have needs a spec round first.

## 3. The rules of a proof round

Blurb: the constraints that each round keeps.

1. The proof changes no spec rule and no engine code. It reports. A fix is an OPEN question for the user (proof §R7
   form: question, what the round shows, answer). A user decision goes to the spec and its history as a new spec round.
2. The earlier rounds stay reproducible. Pin the old law before you change the law (§4 step 2). Do not change the
   meaning of an existing variant. The round-1 model (`SubsumptionInvariant`, explorer `si`) is a record: do not update
   it for new rules. The round model uses its definitions (`coverLeaf`, `joinLeaf`, `lj4Covers`, `crossLayerLeaf`,
   `applyEdge`): do not edit them in place; write the new rule as a new definition, selected by a variant field.
3. A store law must not depend on the arrival order of its rows (Z1 of spec round 40). Check every new law over each
   order of three rows (`orderFree`, §4 step 3). An order-dependent law is a finding: report the vector; do not apply
   the law.
4. A pass is necessary, not sufficient. The model compares the location triples of one call (§7). It does not see a
   loss of a source/sink pair across runs: the hand-off, the demand, a must fact that a later run needs. So a new cover
   between layers or tails (N and D, must and `[any]`) needs its own argument. SA (and HZ1, H1S) already covers must
   facts and `[any]` facts; a cover outside SA can lose a source/sink pair (user, spec round 42). Do not propose a new
   cover because the checks pass.
5. Lean: axioms `propext` and `Quot.sound` only. No `native_decide`, no `sorry`. A count from the explorer is MEASURED
   or CHECKED; a kernel theorem is PROVED. Name each status.
6. The machine is shared. Run one Lean process at a time. `ApSpec.SubsumptionDelayChecks` needs about 3-4 min per
   variant and up to 19 GB: build it alone. Two kernel builds in parallel nearly stopped the machine. Do not use
   `ulimit -v` (Lean stops with "out of memory").
7. Write the results in the style of the spec documents: Notation first, a blurb per section, short sentences, a status
   per claim.

## 4. The procedure

Blurb: the steps of one proof round. `NN` is the spec round of the change; `k` is the next proof section.

### Step 1. Read the change

* List the spec rows that the spec round changes (§6 ST, LF, LJ rows; CA; SA; TR; C2 ...), and the rows that it
  removes (history §10).
* Sort each change into one row of the §2 table: the law, the model relation, the emission, the rows, the read, the
  universe.
* Find the witnesses that the change can touch: the K, C, M sections of the violation report.

### Step 2. Pin the old law, then encode the new law

In `spec/lean/ApSpec/AnyKindsOps.lean`:

* Copy each function that the change replaces to a name with the old round (`mergeEqual40` is the pattern). Point the
  old users at the copy: `insertNew<old>` and the variants of the old rounds (`SubsumptionDelay.mergeEqualV`, `insertV`,
  `joinLeafV`). `SubsumptionInvariant.joinLeaf` stays on the round-40 law.
* Change `mergeEqual`, `dropsCovered` or `insertNew` to the new law. `insertWith merge drops` builds an insert from a
  join and a cover.
* Write the docstring: the spec rows, the user words, the reason.

### Step 3. Check the law by examples and by orders

In `spec/lean/ApSpec/AnyKindsOpsExamples.lean`:

* One `decide` theorem per changed spec row (`st10_st11` is the pattern). The theorem names go in the PROVED line of
  spec §6 and in spec §11.1.
* The order check: `orderFree (insertNew false) rows` for each row set (`orderRowsTaint`, `orderRowsFlow`). Add a row
  set with the rows that the new rule touches, and the rows that join with them at one position. If the check fails,
  find the smallest vector (two orders, two results; `dm1_rw_only_order_vector` of commit `259a8276d` is the pattern)
  and report it (§3 rule 3).
* `#print axioms` for each new theorem.

### Step 4. Add the variant to the round model

In `spec/lean/ApSpec/SubsumptionDelay.lean` (§1 of the file):

* Add a field to `Variant` for each new rule, and a definition `specNN`. Each variant literal gives every field: update
  the old literals so that they keep their meaning.
* Add the rule to the model relation of each store where the engine applies it: `domV` (caller, summary, result),
  `joinLeafV`, `mergeEqualV`, `insertV`. Name the engine code of each store in the docstring (proof §R2 table).
* For a change of the emission, the rows or the read: these functions (`emitOf`, `flowLeaves`, `finishLeaf`,
  `publishRow`, `rowsOf`, `applyEdge`) take `spec` (NEW or CURRENT), not a variant. Pass the variant through
  `Site.starts`, `Site.rows`, `Site.sets`, `rowsU` and the checks, and select the new definition by a variant field, so
  that the old variants keep the old rows.
* For a new tail, kind, mark form or layer: extend the universe (`tailsU`, `callerEdgesR`, `flowsU`, `extsU`) and the
  restrictions of each run (`runReal`: run 1 has no exclusions, G1; a B run has no must fact, G3). Check the bound of
  `pathsUpTo`, `depthT`, `depthU`, `marksD`. The universe is shared by every variant, so its change also changes the
  old records: step 6 then fails by design. Keep the old universe under its own name, or run the old variant on the new
  universe as the new baseline and report both (the record, and the old law on the new universe).
* Update the module docstring (a paragraph per spec round).

Build: `cd spec/lean && lake build ApSpec`. Count the axioms (§6).

### Step 5. Add the round to the explorer

In `spec/lean/investigations/subsumption-delay-20261207/Main.lean` (the round-42 functions are the pattern):

* `checksNN`: each check under `specNN` for each run of `runsU`.
* `censusNN`: the census key `R<old> | R<NN> | CURRENT`; print the smallest site of each class that is not EQUAL in
  both.
* `familyINN`: the related pairs of the old and the new variant (`dedup (relatedV old facts ++ relatedV specNN
  facts)`). Family I grows when the new law relates more pairs; family II does not change.
* `main`: a mode `rNN` with `witnesses`, `checks`, `I`, `II`. Keep the old modes.
* README: the new commands.

Use the same directory while the model is the same. A new model (other claims, other universe shape) gets a new dated
directory under `spec/lean/investigations/`; the old one must still build.

### Step 6. Reproduce the old records

Before you read new numbers, show that the old records do not change:

```
cd spec/lean/investigations/subsumption-delay-20261207 && lake build
./.lake/build/bin/sd witnesses > $TMP/w.txt && diff $TMP/w.txt results/witnesses.txt
./.lake/build/bin/sd r42 checks > $TMP/c42.txt && diff $TMP/c42.txt results/round42/checks.txt
./.lake/build/bin/sd I run1 > $TMP/i1.txt && diff <(grep -vE "^(real|user|sys)\b|^$" $TMP/i1.txt | sort) \
  <(grep -vE "^(real|user|sys)\b|^$" results/family-I-run1.txt | sort)
```

`$TMP` is a scratch directory. The census prints its classes in hash order: compare sorted. Some round-2 records end
with the output of `time` (the lines `real`, `user`, `sys`): the filter removes them. A difference means that step 2
or step 4 changed an old variant: fix that first.

### Step 7. Run the round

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

Run the commands one after the other (§3 rule 6). Then the kernel checks of run 1 (H2 caller, H2 result, H6, H5) in
`spec/lean/ApSpec/SubsumptionDelayChecks.lean`: keep the `spec40` theorems (the round-2 record), replace the theorems
of the previous round (`*_run1_r42`) by theorems for `specNN` (`*_run1_rNN`; the commit of the previous round keeps
them), and build the module alone: `cd spec/lean && lake build ApSpec.SubsumptionDelayChecks`.

### Step 8. Read the results

| Result | Pass | If it fails |
| --- | --- | --- |
| each check of `checks.txt` (H1, H2 caller, H2 result, hF, H3, H6, H5) in each run (restricted F, restricted B, run 1) | 0 counterexamples | a counterexample breaks a T5 hypothesis: the store (or the composition) drops a claim. Take the first counterexample, make it a witness (step 9) |
| `info: joins that would drop a part they do not cover` | 0 | a join that drops an uncovered part: compare with the engine promotion (`FlowGroup.promotion` keeps the child) |
| LOSS in each census | 0 sites | a finding loss: make the smallest site a witness |
| the order checks of step 3 | PROVED | an order-dependent law (§3 rule 3) |
| the witnesses K1-K9, C1-C11, M1 | the verdict of each witness is the verdict of the old round, or a change that the new rule explains | a changed verdict without a reason: a defect of step 2 or step 4 |

Then compare the classes with the old round:

* For each class whose verdict changes: the count per family and run, the old and the new verdict, the smallest site
  (the census prints it: the callee, the other starts, `Origin`, `X'`, `X⁺'`, `Y'`), and the mechanism (the spec rows
  that make the difference).
* For each class: NEW (CURRENT is EQUAL) or PRE (CURRENT has the same verdict).
* A new DELAY-COARSE class is a precision difference in one order: name the order that is more precise.
* A class that grows is a finding, also when its verdict is allowed. Report it.

### Step 9. Make the witnesses

For each LOSS, each check counterexample, and each new class that is not EQUAL (the rev-1 requirement, Appendix A):

* The two `Origin` edges `A` and `B` (the caller facts), the callee code (the flows), the starts of other callers, the
  `F` rows, and `X'`, `X⁺'`, `Y'`.
* Java code that makes these edges by the rows of `spec/any-kinds.md`. Mark it INFERENCE: name the spec row of each
  line in a comment.
* A `Wit` definition in `SubsumptionDelay` §8 (`sK1` is the pattern) and a `decide +kernel` theorem of its verdicts;
  add it to `wits` in the explorer.
* A section in the violation report: Part A (NEW) or Part B (PRE), with the verdict per round.

### Step 10. Write the round

* The proof (`spec/subsumption-invariant-proof.md`): a new section `§R<k>` before "Round 1": the rules table (spec
  rows, Lean names), the witnesses, the checks table, the census table (old round, new round, CURRENT), the class
  table (count, verdicts, example, mechanism), what the round gives, the limits. Update the status line and the
  summary at the top, and §8 "How to check" (the `sd rNN` commands).
* The violation report: the status line, the summary table, and a round-`NN` paragraph in each witness section whose
  verdict changes.
* OPEN questions: a table in the §R7 form. Leave the answer column empty for the user.
* The spec: no rule change (§3 rule 1). The spec status line may name the proof section.
* Commit (no push); the message lists the checks and the census result.

## 5. What a passed round shows

Blurb: the claim of a round, and its status.

A round passes when each check has 0 counterexamples, each census has 0 LOSS, and the order checks of the law are
PROVED. Then:

* T5 `no_loss` holds for the new rules on the bounded universe: no arrival order loses a triple at a call site
  (PROVED theorem, CHECKED hypotheses; run-1 H2, H5, H6 PROVED in the kernel).
* The kinds stay true in every order (T1 `holds_mono`, T2 `join_per_mark`; proof §R5).
* The census counts the delays: the cost of the rules in termination, not in findings.

It does not show the items of §7.

## 6. Files and commands

Blurb: where each part of a round lives.

| Part | Path |
| --- | --- |
| this guide | `spec/subsumption-invariant.md` |
| the proof (round 1 §1-§8; round 2 §R1-§R8; later rounds §R9 ...) | `spec/subsumption-invariant-proof.md` |
| the witnesses with Java code | `spec/subsumption-invariant-violations.md` |
| the rules (spec), their history | `spec/any-kinds.md` §6, `spec/any-kinds-history.md` |
| the executable law and its examples | `spec/lean/ApSpec/AnyKindsOps.lean`, `spec/lean/ApSpec/AnyKindsOpsExamples.lean` |
| the round-1 model (record) | `spec/lean/ApSpec/SubsumptionInvariant.lean`, explorer `spec/lean/investigations/subsumption-invariant-20261206` (`si`) |
| the round model: variants, stores, callee, emission, claims, verdicts, checks, T1-T5, witnesses | `spec/lean/ApSpec/SubsumptionDelay.lean` |
| the kernel checks of run 1 (not imported by `ApSpec`): round 2 (`spec40`) and the last round (`spec42`) | `spec/lean/ApSpec/SubsumptionDelayChecks.lean` |
| the explorer and its results | `spec/lean/investigations/subsumption-delay-20261207` (`sd`), `results/`, `results/round42/` |

```
cd spec/lean && lake build ApSpec                                    # all theorems; a few minutes
lake build ApSpec 2>&1 | grep "depends on axioms" | sed 's/.*axioms: //' | sort | uniq -c   # propext, Quot.sound only
cd spec/lean && lake build ApSpec.SubsumptionDelayChecks             # alone: about 7 min, up to 19 GB
cd spec/lean/investigations/subsumption-delay-20261207 && lake build && ./.lake/build/bin/sd r42 checks
```

## 7. Limits of the model

Blurb: what no round checks. Each limit is ASSUMED; a rule change that depends on one needs its own argument.

* One call and one callee level. The callee is a set of flows without loops. Its rows are a model of the spec rows,
  not the engine. The parameter row `x → x` (aliasing of `ret` and `x`) is not in the model.
* One run. The hand-off between runs, the demand, the restriction and the later runs are not in the model. So a loss
  of a source/sink pair across runs is not visible (§3 rule 4).
* A claim is a MAY claim of a location triple. The kind and the layer are not part of a claim: a D must fact claims
  what a may fact claims (K.2). The truth of a kind comes from T1, T2 and spec §1-§3, not from the census.
* The bound: target paths of up to two fields, source paths of up to three; the marks T, `m2`, A; the field limit 2
  (1 for K6); the universes of proof §R6.2. Stores of up to two edges and one new edge (H1, H6).
* The entries are the FLOW and TAINT `[rw-any]` entries; ES1 and ES2 (the `ro` entries) are not in the universe. The
  saved-record read is not in the model.
* The arrival orders between `Y'` and `X⁺'` are argued (proof §R2), not checked one by one.

## Appendix A. The task of rev 1 (round 1), word for word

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

Where rev 2 keeps the steps of rev 1:

| Rev 1 step | Rev 2 |
| --- | --- |
| 1 | the facts and edges of `AnyKindsOps` (layer, exclusions, kind, mark) |
| 2 | the law (`insertNew`) and the model relation of each store (`domV`): §4 steps 2-4 |
| 3 | the summary application `applyEdge` with the read `selects` |
| 4, 5 | the universe of caller facts (`factsR`) and the callee code (`flowsU`): the rows of `F` come per start from the callee code (G2), not as free edges |
| 6, 7 | `X'` (`Site.sets`) |
| 8, 9, 10 | `Y'`; and `X⁺'` (every edge that an order can deliver) |
| 11 | the verdict: `X' = Y'` is EQUAL; the other verdicts of §1 are allowed; LOSS is not |
| witness | §4 step 9: two `Origin` edges, the callee code (the `F` rows), Java code |
