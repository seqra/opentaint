# Subsumption invariant: the explorer

This package counts the violations of the subsumption invariant (`spec/subsumption-invariant.md`) over the edge
universes of `ApSpec.SubsumptionInvariant`. It runs the same Lean definitions as the kernel theorems, compiled to a
native program. The counts are MEASURED, not PROVED. The theorems are in `spec/lean/ApSpec/SubsumptionInvariant.lean`.
The results are in `spec/subsumption-invariant-proof.md` and `spec/subsumption-invariant-violations.md`.

## Build and run

```
cd spec/lean/investigations/subsumption-invariant-20261206
lake build                                    # builds ApSpec from ../.. and the explorer, about 1.5 min
./.lake/build/bin/si witnesses                # the witnesses of §7 of the module: A, B, F, X, Origin', X', Y', both arrival orders
./.lake/build/bin/si new xl caller            # model universe, F run, Origin = caller path edges
./.lake/build/bin/si new xl real summary B    # realistic universe, B run, Origin = summary rows
./.lake/build/bin/si new xl real caller run1  # realistic universe, run 1
```

Arguments: `new` (the NEW rules; without it the CURRENT rules on CURRENT universes), `xl` (the cross-layer rule is in
the relation), `real` (the realistic universe), `caller` or `summary` (the side of `Origin`), `B` or `run1` (the run;
default: restricted F). Each run takes 10-60 s.

## Output

The first line gives the number of violations `(A, B, F)`. Then one block per class: the count, the class, and the
smallest example with `X'` and `Y'`. The class has six words:

1. `NEW` (the CURRENT scheme holds on the `forget` edges) or `PRE` (the CURRENT scheme fails too);
2. `LOSS` (an edge of `X'` that no edge of `Y'` subsumes), `GAIN` (an edge of `Y'` that no edge of `X'` subsumes) or
   `BOTH`;
3. the rule that relates `A` and `B` (`relRule`);
4. the cause (`cause`: `read`, `key`, `cut`, `kind`, `demote`, `layer`, `shape`);
5. `reached` (the engine applies the rule to `A` and `B` before the application) or `model`;
6. `order` (the two arrival orders give different final sets, `arrivalFree`) or `scheme-only`.

## Files

| File | Content |
| --- | --- |
| `Main.lean` | the explorer |
| `results/witnesses.txt` | `si witnesses` |
| `results/{model,real}-{caller,summary}-{F,B,run1}.txt` | `si new xl [real] <side> [B|run1]` |
| `results/classes.tsv` | all classes of the twelve runs, one row per class and run |
