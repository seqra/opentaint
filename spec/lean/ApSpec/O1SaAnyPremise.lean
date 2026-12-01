import ApSpec.MustCoverApply
/-
  ApSpec.O1SaAnyPremise — the formal model of rule SA-P (spec/next-iteration-l1-f1-o1.md, O1 §5): rule SA (SA1 at
  method offers, SA2 at block links) acts under EVERY caller or link premise, not only under ZERO (decision D2 of
  must-cover-apply-implementation.md is reversed).

  Model. As `ApSpec.MustCoverApply`: a coordinate `α`, the cross-layer cover `xcov`, the denotation `mem`, and the
  only hypothesis DENOTATION SOUNDNESS (`hsound`; `Leaves.xcov_sound`, `Leaves.fxcov_sound`). An offer has a premise
  `p : P`. The landed rule `saLanded` acts when `zero p`; rule SA-P (`saP`) acts for each `p`.

  This file proves:
  1. NO PREMISE HYPOTHESIS. The SA theorems of `MustCoverApply` (`sa_sub`, `sa_covers`, `sa_same_locations`,
     `sa_reaches`, `saLeaves_pairs`) have no hypothesis on the premise. `saP_pairs` restates the pair theorem with the
     premise in the source key: each (premise, source, location) triple stays (`saP_pairs`).
  2. LANDED = SA-P UNDER ZERO, CURRENT OTHERWISE (`saLanded_zero`, `saLanded_nonzero`): SA-P changes only the offers
     with a non-ZERO premise.
  3. A REMOVED DEMAND WITNESS HAS A NORMAL WITNESS OF THE SAME PREMISE AT THE SAME LOCATION (`removed_normal_witness`):
     if a DEMAND reply coordinate that holds the sink location `l` is not in the SA-P output, a cover (a NORMAL fact of
     the same offer, so of the same premise) holds `l`. So the premise keeps its `NormalTarget(sink)`; only the
     `DemandTarget` and the seed of that witness go.
  4. NO NEW FACT AT THE RESUME POINT (`saP_sub`): the output is a part of the native DEMAND replies; NORMAL facts are
     not filtered. REVIEW 1 Dec (finding 4): this holds at the resume point only. At the ALIASES stage, SA7 passes
     the re-emitted identity cover (`x.[any-taint]`) where native passes the reply (`x.g.[any]`): new NORMAL alias
     facts (`MustCoverApply.Vec.sa7_more`). The landed SA has this under ZERO; SA-P has it under every premise.
  5. THE CYCLE VECTOR (`Vec`): the OWASP start `var(7).[any-taint]` (a non-ZERO block premise): the landed rule keeps
     the DEMAND reply `ret.[any]` next to the saved NORMAL reply `ret.[any-taint]`; SA-P removes it. A start with an
     exact leaf keeps its reply (no MUST cover; the per-leaf rule). The target of a DEMAND witness is the MAY form of
     its start: for the MUST start it is the entry itself (no refinement step, the period-2 cycle); for an exact start
     it is one field below the entry.

  REVIEW 1 Dec (finding 6): `saP` does not read its premise argument, so the theorems above say nothing about the
  targets of the premise (where its NORMAL and DEMAND targets join at the callers). `ApSpec.O1Witness` models that:
  after a removed DEMAND witness only the NORMAL arm joins, and a site that joins in DEMAND and not in NORMAL is lost
  (`lost_iff`; vectors `Nd`, `Single`, `SingleOrphan`).

  NOT CLAIMED (as in MustCoverApply): that SA-P hands off a subset of the native demand in every program (a dropped
  reply makes no downstream facts; A-MONO), and that the code applies a summary to a tree as the union of its
  leaves (A-LEAF).

  All proofs are constructive (see the `#print axioms` lines).
-/

namespace ApSpec.O1SaAnyPremise

open ApSpec.MustCoverApply (sa sa_sub sa_covers Holds LeafIn saLeaf leafFacts PairOf saLeaves_pairs)

section Generic
variable {α P : Type} (xcov : α → α → Bool) (zero : P → Bool)

/-- The landed rule (D2): SA acts only under a ZERO premise. -/
def saLanded (p : P) (covers : List α) (replies : List (List α)) : List (List α) :=
  if zero p then sa xcov covers replies else replies

/-- Rule SA-P: SA acts under every premise. -/
def saP (_p : P) (covers : List α) (replies : List (List α)) : List (List α) := sa xcov covers replies

/-- 2. Under ZERO the landed rule and SA-P agree. -/
theorem saLanded_zero {p : P} (h : zero p = true) (covers : List α) (replies : List (List α)) :
    saLanded xcov zero p covers replies = saP xcov p covers replies := by
  simp [saLanded, saP, h]

/-- 2. Under a non-ZERO premise the landed rule is the CURRENT application. -/
theorem saLanded_nonzero {p : P} (h : zero p = false) (covers : List α) (replies : List (List α)) :
    saLanded xcov zero p covers replies = replies := by
  simp [saLanded, h]

/-- 4. SA-P adds no fact: an output coordinate is a coordinate of a native DEMAND reply. The NORMAL facts at the
    resume point (the covers and the NORMAL replies) are not an input of the filter, so they do not change. -/
theorem saP_sub (p : P) {covers : List α} {replies : List (List α)} {r : List α} {x : α}
    (h : r ∈ saP xcov p covers replies) (hx : x ∈ r) : ∃ r0 ∈ replies, x ∈ r0 :=
  sa_sub xcov h hx

variable {Loc : Type} (mem : α → Loc → Bool)
variable (hsound : ∀ n d l, xcov n d = true → mem d l = true → mem n l = true)
include hsound

/-- 3. A REMOVED DEMAND WITNESS HAS A NORMAL WITNESS: a DEMAND reply coordinate `x` that holds `l` and is not in the
    SA-P output has a cover (a NORMAL fact of the same offer and premise) that holds `l`. -/
theorem removed_normal_witness (p : P) {covers : List α} {replies : List (List α)} {r0 : List α} {x : α} {l : Loc}
    (hr0 : r0 ∈ replies) (hx : x ∈ r0) (hl : mem x l = true)
    (hgone : ¬ ∃ r ∈ saP xcov p covers replies, x ∈ r) :
    ∃ n ∈ covers, mem n l = true := by
  rcases sa_covers xcov (covers := covers) hr0 hx with h | ⟨n, hn, hxn⟩
  · exact absurd h hgone
  · exact ⟨n, hn, hsound n x l hxn hl⟩

/-- 3'. The sink form: if the native DEMAND replies of premise `p` reach a sink location and SA-P removes each
    DEMAND coordinate that holds it, then the NORMAL facts of `p` reach that location. -/
theorem removed_sink_normal (p : P) {covers : List α} {replies : List (List α)} {l : Loc}
    (hd : Holds mem replies.flatten l)
    (hgone : ¬ Holds mem (saP xcov p covers replies).flatten l) :
    Holds mem covers l := by
  obtain ⟨x, hx, hl⟩ := hd
  obtain ⟨r0, hr0, hxr⟩ := List.mem_flatten.mp hx
  rcases sa_covers xcov (covers := covers) hr0 hxr with ⟨r, hr, hxr'⟩ | ⟨n, hn, hxn⟩
  · exact absurd ⟨x, List.mem_flatten.mpr ⟨r, hr, hxr'⟩, hl⟩ hgone
  · exact ⟨n, hn, hsound n x l hxn hl⟩

/-- 1. SA-P keeps each (premise, source, location) triple: the per-leaf pair theorem with the premise in the key.
    No ZERO hypothesis is used. -/
theorem saP_pairs {S : Type} (ins : List ((P × S) × LeafIn α)) (key : P × S) (l : Loc) :
    PairOf mem (ins.map (fun e => (e.1, saLeaf xcov e.2))) key l ↔ PairOf mem ins key l :=
  saLeaves_pairs xcov mem hsound ins key l

end Generic

/-! ## 5. The cycle vector (OWASP `BenchmarkTest01446#doPost` block 6, fixture `arrayLoopDoSome2` block 3) -/

namespace Vec

open ApSpec.MustCoverApply.Vec (T Coord xc)

/-- Premises: 0 = ZERO; 7 = the block start `var(7).[any-taint]`; 8 = the block start `var(7).String#bytes.$`. -/
def zeroP (p : Nat) : Bool := p == 0

/-- Under start 7 (leaf `arg(1).[any-taint]`): the saved NORMAL reply `ret.[any-taint]` and the current DEMAND reply
    `ret.[any]` of the publication `arg(1).String#bytes.*/FLOW → ret.[any]/FLOW` (VERIFIED trace, run 3). -/
def coverMust : List Coord := [([], .must)]
def replyMay : List (List Coord) := [[([], .may)]]

/-- The landed rule keeps the DEMAND reply (premise 7 is not ZERO): the DEMAND witness at the sink follows. -/
theorem landed_keeps : saLanded xc zeroP 7 coverMust replyMay = replyMay := by decide

/-- SA-P removes it. -/
theorem saP_removes : saP xc 7 coverMust replyMay = [] := by decide

/-- Under start 8 (leaf `arg(1).String#bytes.$`): the saved NORMAL reply is exact (`ret.String#bytes.$`); it does
    not cover `ret.[any]`, so SA-P keeps the reply (per leaf; the exact start converges by refinement). -/
def coverExact : List Coord := [([1], .exact)]
theorem saP_keeps_exact : saP xc 8 coverExact replyMay = replyMay := by decide

/-- The target of a DEMAND witness is the MAY form of its start (`TARGET => var(7).MAY`). -/
def targetOf (start : Coord) : Coord := (start.1, .may)

/-- The entry of the block (the coarsest demand of the start variable). -/
def entry : Coord := ([], .may)

/-- The MUST start: its target is the entry itself (no refinement step; the backward run renews the same entry). -/
theorem must_target_is_entry : targetOf ([], .must) = entry := by decide

/-- An exact start one field below: its target is strictly below the entry (a refinement step). -/
theorem exact_target_below : targetOf ([1], .exact) ≠ entry ∧ entry.1.isPrefixOf (targetOf ([1], .exact)).1 = true := by
  decide

end Vec

end ApSpec.O1SaAnyPremise

#print axioms ApSpec.O1SaAnyPremise.saLanded_zero
#print axioms ApSpec.O1SaAnyPremise.saLanded_nonzero
#print axioms ApSpec.O1SaAnyPremise.saP_sub
#print axioms ApSpec.O1SaAnyPremise.removed_normal_witness
#print axioms ApSpec.O1SaAnyPremise.removed_sink_normal
#print axioms ApSpec.O1SaAnyPremise.saP_pairs
#print axioms ApSpec.O1SaAnyPremise.Vec.landed_keeps
#print axioms ApSpec.O1SaAnyPremise.Vec.saP_removes
#print axioms ApSpec.O1SaAnyPremise.Vec.saP_keeps_exact
#print axioms ApSpec.O1SaAnyPremise.Vec.must_target_is_entry
#print axioms ApSpec.O1SaAnyPremise.Vec.exact_target_below
