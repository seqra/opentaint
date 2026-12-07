# Subsumption invariant, round 2: the explorer

This package runs the round-2 model of the subsumption invariant over its universes (the guide of a proof round,
with the steps that add a round to this explorer: `spec/subsumption-invariant.md` §4):
the scheme at a call site with the summary-edge emission, the location claims, and the categories EQUAL, JOIN-ONLY,
DELAY-KIND, DELAY-COARSE, LOSS. It runs the same Lean definitions as the kernel theorems
(`spec/lean/ApSpec/SubsumptionDelay.lean`), compiled to a native program. The counts are MEASURED (a compiled
evaluation over a bounded universe), not PROVED. The results are in `spec/subsumption-invariant-proof.md` (§R6) and
`spec/subsumption-invariant-violations.md`.

## Build and run

```
cd spec/lean/investigations/subsumption-delay-20261207
lake build                          # builds ApSpec from ../.. and the explorer, about 1.5 min
./.lake/build/bin/sd witnesses      # the witnesses K1-K9, C1-C11, M1 at a call site (results/witnesses.txt)
./.lake/build/bin/sd checks         # the local checks H1, H2, H6, H5, hF, H3 per run, about 2 min (results/checks.txt)
./.lake/build/bin/sd I              # family I census, restricted F run (results/family-I-F.txt)
./.lake/build/bin/sd I B            # family I, restricted B run
./.lake/build/bin/sd I run1         # family I, run 1
./.lake/build/bin/sd II             # family II census (one caller fact, two-flow callees), restricted F run
./.lake/build/bin/sd II B           # family II, restricted B run (II run1: run 1)
./.lake/build/bin/sd r42 witnesses  # spec round 42 (LF9 keeps the join; DM1 reverted): the witness verdicts
./.lake/build/bin/sd r42 checks     # round 42: the local checks under `spec42` (results/round42/)
./.lake/build/bin/sd r42 I          # round 42: family I (the pairs that round 40 or round 42 relates)
```

The round-2 commands (without `r42`) run the round-40 law (`spec40`, `insertNew40`) and reproduce `results/*.txt`. With
`r42` the census key is `R40 | R42 | CURRENT`. The DM1 rule of spec round 41 (reverted in round 42) and its census are
in commit `259a8276d` (`sd r41`, `results/round41/`).

## Output

`witnesses`: per witness the run, the callee flows, the starts of other callers, G1 (the facts can occur), the verdicts
(NEW round 40, NEW with LF9 keep-ro, NEW without the cross-layer rule in the result store, CURRENT), `Origin`,
`Origin'`, the starts of both, the rows, `X'`, `X⁺'`, `Y'`.

`checks`: per run and rule set (NEW, CURRENT) the number of counterexamples of each local check, and up to three of
them:

* H1: an engine store insert (`insertNew`, CURRENT `insertCur`) keeps every stored row and the new row (a row of the
  new store equals or dominates it); stores of up to two rows of one list.
* H2: a store relation (caller store, result store) and a join keep every claim of the dominated edge.
* hF: a caller-store domination keeps the precise composition with each flow.
* H3: one caller fact with the rows of its own starts covers its precise composition with each flow.
* H6: the summary-store insert keeps every stored row and the new row (`summaryGe`).
* H5: a summary-store domination keeps the claims of the application, for every caller fact.

The kernel proves H2 (both stores), H6 and H5 of run 1 (`cd spec/lean && lake build ApSpec.SubsumptionDelayChecks`,
about 4 min, up to 19 GB: run it alone). It does not finish the other checks on this machine: H1, hF and H3 of run 1
stop at the default heartbeat limit, and one check of the F universe needs more than 14 GB after 6 min (the proof,
§R6.2). For those checks the compiled evaluation is the gate.

`I`, `II`: the census of call sites: per class (the four verdicts) the count, and the smallest site with `X'`, `X⁺'`,
`Y'` for each class that is not EQUAL everywhere.
