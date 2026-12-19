# Design progress: next iteration Q1, Q2, Q4 (spec round)

Session start: 18 December 2026. Base: `saloed/bidirectional` at `662942df0`.
Input: [docs/design/bidirectional-next-iteration-sapp-20261218.md](docs/design/bidirectional-next-iteration-sapp-20261218.md)
§Q1, §Q2, §Q4.

User request (18 Dec): write a spec for Q1, Q2 and Q4; follow spec/proof-guide.md. Q2 and Q4 are
accepted in principle. Q1 needs soundness first: define exactly what is proposed, list the negative
consequences, prove soundness.

## Work items

| Item | State | Output |
| --- | --- | --- |
| Q1 semantics study (code-grounded) | done | job tmp `q1-semantics.md` (summarized in the spec) |
| Q1 Lean model (CUR, K1-a literal, K1-a saved fixpoint, V2N, V2) | done | `spec/lean/ApSpec/LoopRepeatSignature.lean`: `T_CUR` (no S1), `T_V2` (needs S1), VECTORs CEX-1..CEX-5, KI1 shapes |
| Q1 adversarial review of V2 against the code | done | job tmp `q1-review.md`: F1-F3 break soundness, F4 no report id for suppression, F5 no effect on KI1 |
| Q2 spec section + Lean (focused `TaintGroup` canonicalization) | done | `spec/lean/ApSpec/FocusedTaintGroup.lean` (53 theorems, 19 examples); gap G1 (`restoreCurrent`), fix N5 |
| Q4 design + spec section + Lean (focused `FlowGroup.addAll`) | done | `spec/lean/ApSpec/FocusedFlowGroup.lean` (63 theorems); claims (a), (b), (c) hold only in corrected forms |
| Spec text | rev 2: review (29 defects, none against the verdict) applied | `spec/next-iteration-q1-q2-q4.md` |
| Lean integration (`ApSpec.lean` imports, `lake build`, `audit.lean`) | done | 231 jobs built; 53,692 declarations audited, 0 unexpected axioms |

## Findings so far

- Q1: K1-a as worded (compare only the enclosing results and the adjacent starts at the loop fixpoint)
  is unsound. CEX-1: a sink inside the loop body is reached in a later iteration, and x is dead after
  the loop; the baseline is empty, so the value is dropped and the pair is lost. The repeat family is
  the one-step stand-in for every in-loop effect (spec/loop-fragments-and-demand-collapse.md §8).
- Q1: a read-only fixpoint over the saved records cannot replace the repeat family (CEX-2): the
  records of the start that only the raw word admits do not exist at query time. The closure of the
  raw word under the saved records is also the KI1 enumeration itself (cost).
- Q1: candidate sound core V2: replace the repeat starts by the transitive external-exit signature of
  the frozen repeat-scope demand rows, keep layers, add the loop-scope saved NormalTargets. Cost: one
  pass over the rows per loop and run. Effect on KI1 in Stirling: unknown (the matcher words can reach
  `ret` in N).
- All observation inputs are frozen for the run (records view, demand snapshot, NormalTargets of the
  barrier). `observe` ignores its `exit` argument (`MethodBlockRuntime.kt:753`).
- Q1 review of V2: the in-loop sink pairs are control rows, not `rows` (F1); the INT closure misses STAR
  exits (F2); rows record admission, not effect (F3); ZERO exits carry no report id (F4). With all fixes,
  V2 is expected to keep the jBaseReal KI1 words as today (F5: the AL EXACT image is N for the raw word,
  D for the cut; jAnyReal STAR images and Stirling-PDF open), and it changes D words (F7, drift risk).
- Q2: gap G1. `restoreCurrent` (only caller `DiagonalRelations.addAll`) writes a lane without
  `canonicalize`; on a non-fixpoint lane the focused form stores other rows (E4). Fix: FULL focus there.
- Q4: (a) holds for stored-row objects, not for P3 `cleanRows`; (b) holds for NEW of the whole call by
  header; (c) needs widening below `[any-taint]` too; the Q2 widening test does not fit FLOW leaves.
  Expected gain: B10 at least ~63 s (about the parent), not 40-60 s.

- Q1 Lean: CUR is sound in the model with no completeness assumption (REPEAT is the C2 gate). V2 is
  proved sound under S1 (exit-complete rows, a sufficient condition); CEX-5 shows rows without the field-limit preimage break it.
  KI1 shape: V2 removes the growth only when every exit is a confirmed target, which the engine cannot
  use (ZERO exits carry no report id). Data exits and unconfirmed targets keep every N word.
- Q1 verdict: K1-a REFUTED; no Q1 rule selected; one open point (engine start layers, census D-Q1 (b)).

## Decisions

(none yet in this round; open: D-Q1, D-Q2a, D-Q2b, D-Q4a, D-Q4b, D-Q24 in spec §7)
