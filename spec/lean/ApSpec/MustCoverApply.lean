import ApSpec.HandoffLaneSubsume
/-
  ApSpec.MustCoverApply — the formal model of spec/must-cover-apply-implementation.md: rule SA (the MUST cover
  at summary application, method calls and blocks, ZERO caller premise only), rule SA7 (the identity update at the
  ALIASES guard), rule HZ (the MUST cover at the forward hand-off by the NORMAL
  rows of the same non-ZERO premise) and their composition with rule H1S (ApSpec.HandoffLaneSubsume).

  Model. A coordinate is an element of `α` (one leaf of a fact: base, path, tail, exclusion, mark). `xcov n d`
  says that the NORMAL coordinate `n` covers the DEMAND coordinate `d` (spec N.6, `crossLayerRemaining`). `mem y l`
  says that the coordinate `y` denotes the location `l`. The only hypothesis on `xcov` is DENOTATION SOUNDNESS:
  `xcov n d → mem d l → mem n l` (`Leaves.xcov_sound` proves it for the TAINT rows of N.6, `Leaves.fxcov_sound` for the FLOW rows; spec P.1).
  A reply or a row is a list of coordinates.

  This file proves:
  1. SA NO NEW FACT: an SA output coordinate is a coordinate of a native reply (`sa_sub`).
  2. SA COVERAGE: each native reply coordinate stays, or a cover coordinate covers it (`sa_covers`).
  3. SA SAME LOCATIONS: at the resume point, the union of the locations of (covers ++ replies) does not change
     (`sa_same_locations`), so a sink test on locations reaches the same sinks (`sa_reaches`). This needs the code
     invariant INV-R of the spec: the covers are at the same resume point as the replies.
  4. HZ NO NEW DEMAND and HZ COVERAGE by NORMAL rows of the SAME premise (`hz_sub`, `hz_covers`); ZERO rows pass
     unchanged (`hz_zero_kept`); the cover row has the same premise, so the same origin when the origin is a
     function of the premise (`hz_same_origin`). The ZERO case is not such a function (`Vec.zero_mixes`).
  5. HZ THEN H1S: every input DEMAND coordinate is covered by an output coordinate of its lane (in-layer law) or by
     a NORMAL coordinate of the same premise (`hz_h1s_covers`), and the output has no new coordinate (`hz_h1s_sub`).
  6. VECTORS: the Conductor case (native 1 demand row, SA alone 2, SA + HZ 0) and "in-layer MUST does not absorb a
     MAY below it" (`Vec`).
  7. SA7 (the identity test counts every applicable summary): each location that passes the ALIASES guard
     natively passes it under SA + SA7 (`guard_keeps_locations`).
  8. SA PER INPUT LEAF: the input tree is a set of facts; SA covers the replies of a leaf only by the saved results
     of the same leaf, so every (source, location) pair stays (`saLeaves_pairs`); the merged form can lose a pair
     (`Vec.merged_loses_pair`).
  9. CONCEPT AND OPTIMIZATION: with no cover, SA changes nothing, so the code keeps the CURRENT application
     (`sa_nil`, `sa_nil_coords`); a fact that comes again adds no location (`holds_dup`, the SA7 once flag).
  10. THE IN-LAYER LAW IS A PREORDER (rows R1-R5; `InLayer.icov_refl`, `InLayer.icov_trans`), so H1S keeps the
     coverage of each lane for the real relation (`InLayer.h1s_covers`).

  NOT CLAIMED: that SA + HZ hands off a subset of the native demand in every program. SA changes the in-run facts
  (a dropped reply makes no downstream facts; the in-layer normal form is not monotone, `Vec.sa_alone`). Not
  claimed: that the code applies a summary to a tree as the union of its leaves (A-LEAF, spec); the pair theorem
  needs it.

  All proofs are constructive (see the `#print axioms` lines).
-/

namespace ApSpec.MustCoverApply

open ApSpec.HandoffLaneSubsume (normalize InLane normalize_sub normalize_covers)

section Generic
variable {α : Type} (xcov : α → α → Bool)

/-- Some coordinate of `covers` covers `x`. -/
def coveredBy (covers : List α) (x : α) : Bool := covers.any (fun n => xcov n x)

/-- The part of a DEMAND reply or row that `covers` does not cover (`crossLayerRemaining`). -/
def remaining (covers row : List α) : List α := row.filter (fun x => !coveredBy xcov covers x)

/-- Rule SA at one resume point: each DEMAND reply loses its covered part; an empty reply goes. -/
def sa (covers : List α) (replies : List (List α)) : List (List α) :=
  (replies.map (remaining xcov covers)).filter (fun r => !r.isEmpty)

theorem coveredBy_spec {covers : List α} {x : α} :
    coveredBy xcov covers x = true ↔ ∃ n ∈ covers, xcov n x = true := by
  simp [coveredBy, List.any_eq_true]

theorem mem_remaining {covers row : List α} {x : α} :
    x ∈ remaining xcov covers row ↔ x ∈ row ∧ coveredBy xcov covers x = false := by
  simp [remaining, List.mem_filter]

theorem nonempty_of_mem {r : List α} {x : α} (hx : x ∈ r) : (!r.isEmpty) = true := by
  cases r with
  | nil => exact absurd hx List.not_mem_nil
  | cons _ _ => rfl

/-! ## 1-3. Rule SA -/

/-- SA NO NEW FACT. -/
theorem sa_sub {covers : List α} {replies : List (List α)} {r : List α} {x : α}
    (h : r ∈ sa xcov covers replies) (hx : x ∈ r) : ∃ r0 ∈ replies, x ∈ r0 := by
  unfold sa at h
  obtain ⟨hm, _⟩ := List.mem_filter.mp h
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hm
  exact ⟨r0, hr0, ((mem_remaining xcov).mp hx).1⟩

/-- SA COVERAGE. -/
theorem sa_covers {covers : List α} {replies : List (List α)} {r0 : List α} {x : α}
    (hr0 : r0 ∈ replies) (hx : x ∈ r0) :
    (∃ r ∈ sa xcov covers replies, x ∈ r) ∨ ∃ n ∈ covers, xcov n x = true := by
  cases hc : coveredBy xcov covers x with
  | true => exact Or.inr ((coveredBy_spec xcov).mp hc)
  | false =>
    have hx' : x ∈ remaining xcov covers r0 := (mem_remaining xcov).mpr ⟨hx, hc⟩
    refine Or.inl ⟨remaining xcov covers r0, ?_, hx'⟩
    unfold sa
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r0, hr0, rfl⟩, nonempty_of_mem hx'⟩

section Locations
variable {Loc : Type} (mem : α → Loc → Bool)

/-- The location `l` is in the denotation of the fact set `S`. -/
def Holds (S : List α) (l : Loc) : Prop := ∃ y ∈ S, mem y l = true

/-- A sink condition, read on locations: the fact set reaches the sink. -/
def Reaches (S : List α) (hit : Loc → Bool) : Prop := ∃ l, hit l = true ∧ Holds mem S l

variable (hsound : ∀ n d l, xcov n d = true → mem d l = true → mem n l = true)
include hsound

/-- SA SAME LOCATIONS: with the covers at the resume point (INV-R), SA does not change the denotation. -/
theorem sa_same_locations (covers : List α) (replies : List (List α)) (l : Loc) :
    Holds mem (covers ++ (sa xcov covers replies).flatten) l ↔ Holds mem (covers ++ replies.flatten) l := by
  constructor
  · rintro ⟨y, hy, hl⟩
    rcases List.mem_append.mp hy with hc | hs
    · exact ⟨y, List.mem_append.mpr (Or.inl hc), hl⟩
    · obtain ⟨r, hr, hyr⟩ := List.mem_flatten.mp hs
      obtain ⟨r0, hr0, hy0⟩ := sa_sub xcov hr hyr
      exact ⟨y, List.mem_append.mpr (Or.inr (List.mem_flatten.mpr ⟨r0, hr0, hy0⟩)), hl⟩
  · rintro ⟨y, hy, hl⟩
    rcases List.mem_append.mp hy with hc | hs
    · exact ⟨y, List.mem_append.mpr (Or.inl hc), hl⟩
    · obtain ⟨r0, hr0, hy0⟩ := List.mem_flatten.mp hs
      rcases sa_covers xcov (covers := covers) hr0 hy0 with ⟨r, hr, hyr⟩ | ⟨n, hn, hxn⟩
      · exact ⟨y, List.mem_append.mpr (Or.inr (List.mem_flatten.mpr ⟨r, hr, hyr⟩)), hl⟩
      · exact ⟨n, List.mem_append.mpr (Or.inl hn), hsound n y l hxn hl⟩

/-- SA REACHES THE SAME SINKS (a reached sink stays reached; the NORMAL replies are not touched by SA). -/
theorem sa_reaches (covers : List α) (replies : List (List α)) (hit : Loc → Bool) :
    Reaches mem (covers ++ (sa xcov covers replies).flatten) hit ↔ Reaches mem (covers ++ replies.flatten) hit := by
  constructor
  · rintro ⟨l, hh, hl⟩
    exact ⟨l, hh, (sa_same_locations xcov mem hsound covers replies l).mp hl⟩
  · rintro ⟨l, hh, hl⟩
    exact ⟨l, hh, (sa_same_locations xcov mem hsound covers replies l).mpr hl⟩

end Locations

/-! ## 4. Rule HZ: one summary store at the forward hand-off -/

/-- A summary row of one store (owner, scope, exit fixed): premise, layer bit (`true` = NORMAL), coordinates. -/
structure Row (P α : Type) where
  premise : P
  normal : Bool
  coords : List α

variable {P : Type} [DecidableEq P] (zero : P → Bool)

/-- The NORMAL coordinates of the rows with premise `p` (`RunSummaryStore.borrow`, NORMAL rows). -/
def normalsOf (rows : List (Row P α)) (p : P) : List α :=
  ((rows.filter (fun r => r.normal && decide (r.premise = p))).map Row.coords).flatten

/-- HZ at one DEMAND row: no change under ZERO; otherwise the part that the same-premise NORMAL rows leave. -/
def hzRow (rows : List (Row P α)) (r : Row P α) : Row P α :=
  if zero r.premise then r else { r with coords := remaining xcov (normalsOf rows r.premise) r.coords }

/-- The hand-off read of one store under HZ: the DEMAND rows, each after `hzRow`; an empty row goes. -/
def hz (rows : List (Row P α)) : List (Row P α) :=
  ((rows.filter (fun r => !r.normal)).map (hzRow xcov zero rows)).filter (fun r => !r.coords.isEmpty)

theorem mem_normalsOf {rows : List (Row P α)} {p : P} {n : α} :
    n ∈ normalsOf rows p ↔ ∃ r ∈ rows, r.normal = true ∧ r.premise = p ∧ n ∈ r.coords := by
  unfold normalsOf
  constructor
  · intro h
    obtain ⟨c, hc, hn⟩ := List.mem_flatten.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hr, hf⟩ := List.mem_filter.mp hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨r, hr, hf.1, hf.2, hn⟩
  · rintro ⟨r, hr, hn, hp, hx⟩
    refine List.mem_flatten.mpr ⟨r.coords, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩, hx⟩
    simp [hn, hp]

theorem hzRow_premise (rows : List (Row P α)) (r : Row P α) : (hzRow xcov zero rows r).premise = r.premise := by
  unfold hzRow; split <;> rfl

theorem hzRow_sub {rows : List (Row P α)} {r : Row P α} {x : α}
    (hx : x ∈ (hzRow xcov zero rows r).coords) : x ∈ r.coords := by
  unfold hzRow at hx
  split at hx
  · exact hx
  · exact ((mem_remaining xcov).mp hx).1

/-- HZ NO NEW DEMAND: a handed-off coordinate is a coordinate of a DEMAND row of the same premise. -/
theorem hz_sub {rows : List (Row P α)} {r : Row P α} {x : α}
    (hr : r ∈ hz xcov zero rows) (hx : x ∈ r.coords) :
    ∃ r0 ∈ rows, r0.normal = false ∧ r0.premise = r.premise ∧ x ∈ r0.coords := by
  unfold hz at hr
  obtain ⟨hm, _⟩ := List.mem_filter.mp hr
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hr0, hd⟩ := List.mem_filter.mp hr0
  refine ⟨r0, hr0, by simpa using hd, (hzRow_premise xcov zero rows r0).symm, hzRow_sub xcov zero hx⟩

/-- HZ COVERAGE: a DEMAND coordinate is handed off, or a NORMAL row of the SAME premise covers it (and then the
    premise is not ZERO). -/
theorem hz_covers {rows : List (Row P α)} {r0 : Row P α} {x : α}
    (hr0 : r0 ∈ rows) (hd : r0.normal = false) (hx : x ∈ r0.coords) :
    (∃ r ∈ hz xcov zero rows, r.premise = r0.premise ∧ x ∈ r.coords) ∨
    (zero r0.premise = false ∧ ∃ n ∈ normalsOf rows r0.premise, xcov n x = true) := by
  have hin : hzRow xcov zero rows r0 ∈ (rows.filter (fun r => !r.normal)).map (hzRow xcov zero rows) :=
    List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0, by simp [hd]⟩, rfl⟩
  cases hz0 : zero r0.premise with
  | true =>
    have hrow : hzRow xcov zero rows r0 = r0 := by unfold hzRow; simp [hz0]
    refine Or.inl ⟨r0, ?_, rfl, hx⟩
    unfold hz
    exact List.mem_filter.mpr ⟨hrow ▸ hin, nonempty_of_mem hx⟩
  | false =>
    cases hc : coveredBy xcov (normalsOf rows r0.premise) x with
    | true => exact Or.inr ⟨rfl, (coveredBy_spec xcov).mp hc⟩
    | false =>
      have hx' : x ∈ (hzRow xcov zero rows r0).coords := by
        unfold hzRow; simp only [hz0]; exact (mem_remaining xcov).mpr ⟨hx, hc⟩
      refine Or.inl ⟨hzRow xcov zero rows r0, ?_, hzRow_premise xcov zero rows r0, hx'⟩
      unfold hz
      exact List.mem_filter.mpr ⟨hin, nonempty_of_mem hx'⟩

/-- A ZERO-premise DEMAND row passes HZ unchanged. -/
theorem hz_zero_kept {rows : List (Row P α)} {r0 : Row P α}
    (hr0 : r0 ∈ rows) (hd : r0.normal = false) (hz0 : zero r0.premise = true) (hne : r0.coords ≠ []) :
    r0 ∈ hz xcov zero rows := by
  have hrow : hzRow xcov zero rows r0 = r0 := by unfold hzRow; simp [hz0]
  unfold hz
  refine List.mem_filter.mpr ⟨hrow ▸ List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0, by simp [hd]⟩, rfl⟩, ?_⟩
  cases h : r0.coords with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-- HZ SAME ORIGIN: when the origins of a row are a function `orig` of its premise (ASSUMED for a non-ZERO premise,
    spec proof P.5), the NORMAL row that covers a removed coordinate has the origins of the DEMAND row. -/
theorem hz_same_origin {S : Type} (orig : P → List S) {rows : List (Row P α)} {r0 : Row P α} {x : α}
    (hcov : ∃ n ∈ normalsOf rows r0.premise, xcov n x = true) :
    ∃ r ∈ rows, r.normal = true ∧ orig r.premise = orig r0.premise ∧ ∃ n ∈ r.coords, xcov n x = true := by
  obtain ⟨n, hn, hxn⟩ := hcov
  obtain ⟨r, hr, hnr, hp, hnc⟩ := mem_normalsOf.mp hn
  exact ⟨r, hr, hnr, by rw [hp], n, hnc, hxn⟩

/-! ## 5. HZ, then H1S on the lane of one premise -/

/-- The handed-off coordinates of premise `p` after HZ: the lane that H1S normalizes. -/
def laneOf (rows : List (Row P α)) (p : P) : List (List α) :=
  ((hz xcov zero rows).filter (fun r => decide (r.premise = p))).map Row.coords

theorem inLane_laneOf {rows : List (Row P α)} {r : Row P α} {x : α}
    (hr : r ∈ hz xcov zero rows) (hx : x ∈ r.coords) : InLane (laneOf xcov zero rows r.premise) x :=
  ⟨r.coords, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, rfl⟩, hx⟩

/-- HZ THEN H1S, NO NEW DEMAND. -/
theorem hz_h1s_sub (cov : α → α → Bool) {rows : List (Row P α)} {p : P} {y : α}
    (hy : InLane (normalize cov (laneOf xcov zero rows p)) y) :
    ∃ r0 ∈ rows, r0.normal = false ∧ r0.premise = p ∧ y ∈ r0.coords := by
  obtain ⟨c, hc, hyc⟩ := normalize_sub cov _ y hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hr, hp⟩ := List.mem_filter.mp hr
  obtain ⟨r0, hr0, hd, hp0, hx0⟩ := hz_sub xcov zero hr hyc
  exact ⟨r0, hr0, hd, by rw [hp0]; simpa using hp, hx0⟩

/-- HZ THEN H1S, COVERAGE: each input DEMAND coordinate is covered by a handed-off coordinate of its lane (in-layer
    law `cov`, a preorder) or by a NORMAL coordinate of the same premise. -/
theorem hz_h1s_covers (cov : α → α → Bool) (hrefl : ∀ x, cov x x = true)
    (htrans : ∀ x y z, cov z y = true → cov y x = true → cov z x = true)
    {rows : List (Row P α)} {r0 : Row P α} {x : α}
    (hr0 : r0 ∈ rows) (hd : r0.normal = false) (hx : x ∈ r0.coords) :
    (∃ y, InLane (normalize cov (laneOf xcov zero rows r0.premise)) y ∧ cov y x = true) ∨
    (∃ n ∈ normalsOf rows r0.premise, xcov n x = true) := by
  rcases hz_covers xcov zero hr0 hd hx with ⟨r, hr, hp, hxr⟩ | ⟨_, hn⟩
  · left
    have hl := inLane_laneOf xcov zero hr hxr
    rw [hp] at hl
    exact normalize_covers cov hrefl htrans _ x hl
  · exact Or.inr hn

end Generic

/-! ## 8. SA per input leaf (user, 30 Nov)

  The input tree of an offer is a compact form of a SET of facts: each leaf (branch) is one fact. SA works per
  leaf: the replies of a leaf are covered only by the saved results of the same leaf. So a MUST leaf cannot remove
  the reply of a `$` leaf. Under the ZERO premise the leaves can come from different sources; per leaf, each
  (source, location) pair stays. -/

section PerLeaf
variable {α : Type} (xcov : α → α → Bool)

/-- One input leaf: its saved cover coordinates and its current replies. -/
structure LeafIn (α : Type) where
  covers : List α
  replies : List (List α)

/-- SA on one leaf. -/
def saLeaf (a : LeafIn α) : LeafIn α := { a with replies := sa xcov a.covers a.replies }

/-- The facts of one leaf at the resume point. -/
def leafFacts (a : LeafIn α) : List α := a.covers ++ a.replies.flatten

variable {S Loc : Type} (mem : α → Loc → Bool)

/-- A (source, location) pair that the input reaches: some leaf of that source holds the location. -/
def PairOf (ins : List (S × LeafIn α)) (s : S) (l : Loc) : Prop :=
  ∃ e ∈ ins, e.1 = s ∧ Holds mem (leafFacts e.2) l

/-- PER-LEAF SA KEEPS EVERY (source, location) PAIR (with INV-R per leaf). -/
theorem saLeaves_pairs (hsound : ∀ n d l, xcov n d = true → mem d l = true → mem n l = true)
    (ins : List (S × LeafIn α)) (s : S) (l : Loc) :
    PairOf mem (ins.map (fun e => (e.1, saLeaf xcov e.2))) s l ↔ PairOf mem ins s l := by
  constructor
  · rintro ⟨e', he', hs, hl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact ⟨e, he, hs, (sa_same_locations xcov mem hsound e.2.covers e.2.replies l).mp hl⟩
  · rintro ⟨e, he, hs, hl⟩
    exact ⟨(e.1, saLeaf xcov e.2), List.mem_map.mpr ⟨e, he, rfl⟩, hs,
      (sa_same_locations xcov mem hsound e.2.covers e.2.replies l).mpr hl⟩

end PerLeaf

/-! ## 9. Concept and optimization

  O1. The no-cover path: when no leaf has a cover, SA per leaf gives the replies of each leaf unchanged, so the code
      keeps the CURRENT application on the whole input (equal by A-LEAF) and does no per-leaf work.
  O2. The SA7 once flag: a fact that is already in the stage input adds no location when it comes again. -/

section Optimization
variable {α : Type} (xcov : α → α → Bool)

/-- O1: with no cover, SA keeps each nonempty reply. -/
theorem sa_nil (replies : List (List α)) : sa xcov [] replies = replies.filter (fun r => !r.isEmpty) := by
  unfold sa
  congr 1
  conv => rhs; rw [← List.map_id replies]
  apply List.map_congr_left
  intro r _
  simp [remaining, coveredBy]

/-- O1: with no cover, the coordinates of the output are the coordinates of the replies. -/
theorem sa_nil_coords (replies : List (List α)) (x : α) :
    (∃ r ∈ sa xcov [] replies, x ∈ r) ↔ ∃ r ∈ replies, x ∈ r := by
  rw [sa_nil]
  constructor
  · rintro ⟨r, hr, hx⟩; exact ⟨r, (List.mem_filter.mp hr).1, hx⟩
  · rintro ⟨r, hr, hx⟩; exact ⟨r, List.mem_filter.mpr ⟨hr, nonempty_of_mem hx⟩, hx⟩

/-- O2: a fact that the stage input already holds adds no location. -/
theorem holds_dup {Loc : Type} (mem : α → Loc → Bool) (S : List α) (y : α) (hy : y ∈ S) (l : Loc) :
    Holds mem (S ++ [y]) l ↔ Holds mem S l := by
  constructor
  · rintro ⟨z, hz, hl⟩
    rcases List.mem_append.mp hz with h | h
    · exact ⟨z, h, hl⟩
    · have hzy : z = y := List.mem_singleton.mp h
      subst hzy; exact ⟨z, hy, hl⟩
  · rintro ⟨z, hz, hl⟩; exact ⟨z, List.mem_append.mpr (Or.inl hz), hl⟩

end Optimization

/-! ## 7. Rule SA7: the identity test counts every applicable summary

  The ALIASES call stage has the guard `Guard.MemoryEffect` (JIRCallPlanBuilder.kt :139): a DEMAND fact passes, a
  NORMAL fact passes only when it is not an identity result. A saved cover can be a NORMAL identity result; the
  DEMAND reply that it covers passes the guard. SA7: a cover that covers a coordinate of a current reply (before the
  subsumption) is not an identity result; SA resumes it again with the identity flag off. -/

/-- A planned fact at a call stage: a coordinate, the identity flag and the layer bit (`true` = DEMAND). -/
structure PF (α : Type) where
  c : α
  identity : Bool
  demand : Bool
  deriving DecidableEq

section Guard
variable {α : Type} (xcov : α → α → Bool)

/-- `Guard.MemoryEffect.admits` (interp/CallPlan.kt :37). -/
def admits (f : PF α) : Bool := f.demand || !f.identity

/-- The coordinates of the facts that pass the guard. -/
def passGuard (fs : List (PF α)) : List α := (fs.filter admits).map PF.c

/-- A DEMAND reply coordinate (`summaryParts`: a DEMAND conclusion has no identity part). -/
def demandFact (x : α) : PF α := ⟨x, false, true⟩

/-- SA7: the covers that cover a reply coordinate, resumed again as non-identity results. -/
def reEmit (covers : List (PF α)) (replyCoords : List α) : List (PF α) :=
  (covers.filter (fun n => replyCoords.any (fun x => xcov n.c x))).map (fun n => { n with identity := false })

/-- Native facts at the call: the covers (saved results, resumed first) and the current DEMAND replies. -/
def nativeAt (covers : List (PF α)) (replies : List (List α)) : List (PF α) :=
  covers ++ replies.flatten.map demandFact

/-- SA with SA7 at the call. -/
def saAt (covers : List (PF α)) (replies : List (List α)) : List (PF α) :=
  covers ++ (reEmit xcov covers replies.flatten ++ (sa xcov (covers.map PF.c) replies).flatten.map demandFact)

/-- A reply coordinate stays, or an admitted re-emitted cover covers it. -/
theorem reEmit_covers {covers : List (PF α)} {replies : List (List α)} {r0 : List α} {x : α}
    (hr0 : r0 ∈ replies) (hx : x ∈ r0) :
    (∃ r ∈ sa xcov (covers.map PF.c) replies, x ∈ r) ∨
    ∃ n ∈ reEmit xcov covers replies.flatten, admits n = true ∧ xcov n.c x = true := by
  rcases sa_covers xcov (covers := covers.map PF.c) hr0 hx with h | ⟨c, hc, hxc⟩
  · exact Or.inl h
  · right
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
    refine ⟨{ n with identity := false }, List.mem_map.mpr ⟨n, List.mem_filter.mpr ⟨hn, ?_⟩, rfl⟩, ?_, hxc⟩
    · exact List.any_eq_true.mpr ⟨x, List.mem_flatten.mpr ⟨r0, hr0, hx⟩, hxc⟩
    · simp [admits]

/-- SA7 KEEPS THE LOCATIONS AFTER THE GUARD: each location that passes the ALIASES guard natively passes it under
    SA + SA7. (INV-R at the guard.) The converse is false: a re-emitted cover passes where native blocks it
    (`Vec.sa7_more`). -/
theorem guard_keeps_locations {Loc : Type} (mem : α → Loc → Bool)
    (hsound : ∀ n d l, xcov n d = true → mem d l = true → mem n l = true)
    (covers : List (PF α)) (replies : List (List α)) (l : Loc) :
    Holds mem (passGuard (nativeAt covers replies)) l → Holds mem (passGuard (saAt xcov covers replies)) l := by
  rintro ⟨y, hy, hl⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hf, hadm⟩ := List.mem_filter.mp hf
  rcases List.mem_append.mp hf with hc | hr
  · exact ⟨f.c, List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨List.mem_append.mpr (Or.inl hc), hadm⟩, rfl⟩, hl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨r0, hr0, hxr⟩ := List.mem_flatten.mp hx
    rcases reEmit_covers xcov hr0 hxr with ⟨r, hr, hxr'⟩ | ⟨n, hn, hadm', hxn⟩
    · refine ⟨x, List.mem_map.mpr ⟨demandFact x, List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩, hl⟩
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨x, List.mem_flatten.mpr ⟨r, hr, hxr'⟩, rfl⟩))))
    · refine ⟨n.c, List.mem_map.mpr ⟨n, List.mem_filter.mpr ⟨?_, hadm'⟩, rfl⟩, hsound n.c x l hxn hl⟩
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hn)))

/-- SA7 adds no coordinate: a re-emitted fact has the coordinate of a cover (a fact already at the call). -/
theorem reEmit_sub {covers : List (PF α)} {cs : List α} {n : PF α} (hn : n ∈ reEmit xcov covers cs) :
    ∃ m ∈ covers, m.c = n.c := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  exact ⟨m, (List.mem_filter.mp hm).1, rfl⟩

end Guard

/-! ## 0'. The cover relation N.6 is sound on locations (the hypothesis `hsound`)

  A leaf of one base and one mark: a path, a tail and an exclusion. Its denotation is a set of locations (paths):
  EXACT `p.$` is `{p}`; MUST `p.[any-taint]/E` and STAR `p.*/E` are `{p ++ s | admits E s}`; MAY `p.[any]` is
  `{p ++ s}` (a MAY leaf has the empty exclusion). `XCov` is N.6 for TAINT leaves of the same base and mark. -/

namespace Leaves

inductive Tl | exact | must | may | star
  deriving DecidableEq

structure Leaf where
  path : List Nat
  tail : Tl
  excl : List Nat

/-- `admits(E, s)`: `s = []` or the first accessor of `s` is not in `E`. -/
def Admits (E s : List Nat) : Prop := ∀ f rest, s = f :: rest → f ∉ E

/-- The exclusion of a DEMAND leaf; empty for `[any]`. -/
def exclOf (d : Leaf) : List Nat := if d.tail = .may then [] else d.excl

def Den (x : Leaf) (l : List Nat) : Prop :=
  match x.tail with
  | .exact => l = x.path
  | .may => ∃ s, l = x.path ++ s
  | .must => ∃ s, l = x.path ++ s ∧ Admits x.excl s
  | .star => ∃ s, l = x.path ++ s ∧ Admits x.excl s

/-- N.6, TAINT: a NORMAL MUST covers each leaf strictly below it whose first step it admits, the exact leaf at its
    path, and each any-tail leaf at its path whose exclusion contains its own; an exact leaf covers the same one. -/
def XCov (n d : Leaf) : Prop :=
  (n.tail = .must ∧ ∃ t, d.path = n.path ++ t ∧ t ≠ [] ∧ Admits n.excl t) ∨
  (n.tail = .must ∧ d.path = n.path ∧ d.tail = .exact) ∨
  (n.tail = .must ∧ d.path = n.path ∧ d.tail ≠ .exact ∧ ∀ f ∈ n.excl, f ∈ exclOf d) ∨
  (n.tail = .exact ∧ d.tail = .exact ∧ d.path = n.path)

/-- Each leaf denotes locations at or below its path. -/
theorem den_below {d : Leaf} {l : List Nat} (h : Den d l) : ∃ s, l = d.path ++ s := by
  unfold Den at h
  cases hd : d.tail <;> rw [hd] at h
  · exact ⟨[], by simp [h]⟩
  · obtain ⟨s, hs, _⟩ := h; exact ⟨s, hs⟩
  · exact h
  · obtain ⟨s, hs, _⟩ := h; exact ⟨s, hs⟩

theorem admits_append {E t s : List Nat} (ht : t ≠ []) (h : Admits E t) : Admits E (t ++ s) := by
  intro f rest he
  cases t with
  | nil => exact absurd rfl ht
  | cons g u =>
    simp only [List.cons_append, List.cons.injEq] at he
    rw [← he.1]
    exact h g u rfl

/-- THE COVER SOUNDNESS THEOREM: `XCov n d` and `l` in the denotation of `d` give `l` in the denotation of `n`. -/
theorem xcov_sound {n d : Leaf} {l : List Nat} (hc : XCov n d) (hl : Den d l) : Den n l := by
  rcases hc with ⟨hn, t, hp, ht, ha⟩ | ⟨hn, hp, hd⟩ | ⟨hn, hp, hd, hE⟩ | ⟨hn, hd, hp⟩
  · obtain ⟨s, rfl⟩ := den_below hl
    unfold Den; rw [hn]
    exact ⟨t ++ s, by simp [hp], admits_append ht ha⟩
  · unfold Den at hl; rw [hd] at hl
    unfold Den; rw [hn]
    exact ⟨[], by simp [hl, hp], fun f rest he => absurd he (by simp)⟩
  · unfold Den; rw [hn]
    have hsub : ∀ s, Admits d.excl s → d.tail ≠ .may → Admits n.excl s := by
      intro s hs hm f rest he hf
      have := hE f hf
      unfold exclOf at this; simp [hm] at this
      exact hs f rest he this
    unfold Den at hl
    cases hdt : d.tail <;> rw [hdt] at hl
    · exact absurd hdt hd
    · obtain ⟨s, rfl, hs⟩ := hl; exact ⟨s, by simp [hp], hsub s hs (by simp [hdt])⟩
    · obtain ⟨s, rfl⟩ := hl
      refine ⟨s, by simp [hp], fun f rest _ hf => ?_⟩
      have := hE f hf
      unfold exclOf at this; simp [hdt] at this
    · obtain ⟨s, rfl, hs⟩ := hl; exact ⟨s, by simp [hp], hsub s hs (by simp [hdt])⟩
  · unfold Den at hl; rw [hd] at hl
    unfold Den; rw [hn]
    rw [hl, hp]

/-- N.6, FLOW, the path part: a NORMAL MUST covers each tail at its path when its exclusion is in the exclusion of
    `d`, and each leaf strictly below it whose first step it admits; a NORMAL EXACT or STAR leaf covers the leaf of
    the same tail at its path when its exclusion is in the exclusion of `d` (`crossLayerRemainingFlow`). -/
def PCovF (n d : Leaf) : Prop :=
  (n.tail = .must ∧ d.path = n.path ∧ ∀ f ∈ n.excl, f ∈ exclOf d) ∨
  (n.tail = .must ∧ ∃ t, d.path = n.path ++ t ∧ t ≠ [] ∧ Admits n.excl t) ∨
  ((n.tail = .exact ∨ n.tail = .star) ∧ d.path = n.path ∧ d.tail = n.tail ∧ ∀ f ∈ n.excl, f ∈ exclOf d)

theorem pcovF_sound {n d : Leaf} {l : List Nat} (hc : PCovF n d) (hl : Den d l) : Den n l := by
  rcases hc with ⟨hn, hp, hE⟩ | ⟨hn, t, hp, ht, ha⟩ | ⟨hnt, hp, hdt, hE⟩
  · unfold Den; rw [hn]
    unfold Den at hl
    cases hdt : d.tail <;> rw [hdt] at hl
    · exact ⟨[], by simp [hl, hp], fun f rest he => absurd he (by simp)⟩
    · obtain ⟨s, rfl, hs⟩ := hl
      refine ⟨s, by simp [hp], fun f rest he hf => hs f rest he ?_⟩
      have := hE f hf
      unfold exclOf at this; simpa [hdt] using this
    · obtain ⟨s, rfl⟩ := hl
      refine ⟨s, by simp [hp], fun f rest _ hf => ?_⟩
      have := hE f hf
      unfold exclOf at this; simp [hdt] at this
    · obtain ⟨s, rfl, hs⟩ := hl
      refine ⟨s, by simp [hp], fun f rest he hf => hs f rest he ?_⟩
      have := hE f hf
      unfold exclOf at this; simpa [hdt] using this
  · obtain ⟨s, rfl⟩ := den_below hl
    unfold Den; rw [hn]
    exact ⟨t ++ s, by simp [hp], admits_append ht ha⟩
  · rcases hnt with hn | hn
    · rw [hn] at hdt
      unfold Den at hl; rw [hdt] at hl
      unfold Den; rw [hn]
      rw [hl, hp]
    · rw [hn] at hdt
      unfold Den at hl; rw [hdt] at hl
      unfold Den; rw [hn]
      obtain ⟨s, rfl, hs⟩ := hl
      refine ⟨s, by simp [hp], fun f rest he hf => hs f rest he ?_⟩
      have := hE f hf
      unfold exclOf at this; simpa [hdt] using this

/-- A FLOW leaf: a leaf and its mark exclusion (the abstract marks that it does not carry). -/
structure FLeaf where
  leaf : Leaf
  mex : List Nat

/-- A FLOW leaf holds the location `l` with the abstract mark `k`. -/
def FDen (x : FLeaf) (l : List Nat) (k : Nat) : Prop := Den x.leaf l ∧ k ∉ x.mex

/-- N.6, FLOW: the mark exclusion of `n` is in the mark exclusion of `d`, and the path part holds. -/
def FXCov (n d : FLeaf) : Prop := (∀ k ∈ n.mex, k ∈ d.mex) ∧ PCovF n.leaf d.leaf

/-- THE FLOW COVER SOUNDNESS THEOREM. -/
theorem fxcov_sound {n d : FLeaf} {l : List Nat} {k : Nat} (hc : FXCov n d) (hl : FDen d l k) : FDen n l k :=
  ⟨pcovF_sound hc.2 hl.1, fun h => hl.2 (hc.1 k h)⟩

end Leaves

/-! ## 10. The in-layer law is a preorder (design record `owasp-cycle-stirling-split-20261126.md` §5.6, Lemma 1)

  A coordinate of a TAINT tree in one lane: the header of its tree (ANY tail, exclusion), a leaf path, the leaf
  kind (`ex` = exact) and one mark. `ICov` is rows R1-R5, the `at` and `below` masks of
  `TaintGroup.subtractSubsumed` (ap/Groups.kt :372-388): R1 exact covers the same exact; R2/R3 a MAY covers each
  coordinate at or below it; R4 a MUST or STAR covers the same tail at the same path with a larger exclusion; R5 a
  MUST covers a MUST strictly below it whose first step it admits. H1S uses this relation; `h1s_covers` is
  Theorem 2 of H1S for it. -/

namespace InLayer

inductive Hd | may | must | star
  deriving DecidableEq

structure ICoord where
  t : Hd
  E : List Nat
  p : List Nat
  ex : Bool
  m : Nat
  deriving DecidableEq

def firstAfter (p q : List Nat) : List Nat := ((q.drop p.length).head?).toList

def ICov (y x : ICoord) : Prop :=
  y.m = x.m ∧ (
    (y.ex = true ∧ x.ex = true ∧ x.p = y.p) ∨
    (y.ex = false ∧ y.t = .may ∧ y.p <+: x.p) ∨
    (y.ex = false ∧ x.ex = false ∧ y.t = x.t ∧ y.t ≠ .may ∧ x.p = y.p ∧ ∀ f ∈ y.E, f ∈ x.E) ∨
    (y.ex = false ∧ x.ex = false ∧ y.t = .must ∧ x.t = .must ∧ y.p <+: x.p ∧ ∃ f ∈ firstAfter y.p x.p, f ∉ y.E))

instance (y x : ICoord) : Decidable (ICov y x) := by unfold ICov; infer_instance

def icov (y x : ICoord) : Bool := decide (ICov y x)

theorem firstAfter_append (p s : List Nat) : firstAfter p (p ++ s) = s.head?.toList := by
  simp [firstAfter]

theorem icov_refl (x : ICoord) : ICov x x := by
  refine ⟨rfl, ?_⟩
  cases hx : x.ex
  · cases ht : x.t
    · exact Or.inr (Or.inl ⟨rfl, rfl, List.prefix_refl _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp, rfl, fun f hf => hf⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp, rfl, fun f hf => hf⟩))
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- y covers x keeps x at or below y. -/
theorem icov_below {y x : ICoord} (h : ICov y x) : y.p <+: x.p := by
  rcases h.2 with ⟨_, _, hp⟩ | ⟨_, _, hp⟩ | ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, hp, _⟩
  · rw [hp]; exact List.prefix_refl _
  · exact hp
  · rw [hp]; exact List.prefix_refl _
  · exact hp

theorem icov_trans (x y z : ICoord) (hzy : ICov z y) (hyx : ICov y x) : ICov z x := by
  refine ⟨hzy.1.trans hyx.1, ?_⟩
  rcases hzy.2 with ⟨hz, hy, hp⟩ | ⟨hz, hzt, hp⟩ | ⟨hz, hy, ht, hnm, hp, hE⟩ | ⟨hz, hy, hzt, hyt, hp, f, hf, hfE⟩
  · -- R1: y exact, so y covers x by R1 only
    rcases hyx.2 with ⟨_, hx, hp'⟩ | ⟨hy', _⟩ | ⟨hy', _⟩ | ⟨hy', _⟩
    · exact Or.inl ⟨hz, hx, hp'.trans hp⟩
    all_goals (rw [hy] at hy'; cases hy')
  · -- R2/R3: z MAY covers everything at or below
    exact Or.inr (Or.inl ⟨hz, hzt, hp.trans (icov_below hyx)⟩)
  · -- R4: same tail (MUST or STAR), same path, smaller exclusion
    rcases hyx.2 with ⟨hy', _⟩ | ⟨_, hyt', _⟩ | ⟨_, hx, ht', _, hp', hE'⟩ | ⟨_, hx, hyt', hxt, hp', g, hg, hgE⟩
    · rw [hy] at hy'; cases hy'
    · exact absurd (ht.trans hyt') hnm
    · exact Or.inr (Or.inr (Or.inl ⟨hz, hx, ht.trans ht', hnm, hp'.trans hp, fun f hf => hE' f (hE f hf)⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨hz, hx, ht.trans hyt', hxt, ?_, g, ?_, fun hgz => hgE (hE g hgz)⟩))
      · rw [← hp]; exact hp'
      · rw [← hp]; exact hg
  · -- R5: z MUST, y MUST strictly below with an admitted first step
    obtain ⟨s, hys⟩ := hp
    have hs : s.head? = some f := by
      rw [← hys, firstAfter_append] at hf
      cases s with
      | nil => simp at hf
      | cons a r => simp at hf; simp [hf]
    rcases hyx.2 with ⟨hy', _⟩ | ⟨_, hyt', _⟩ | ⟨_, hx, ht', _, hp', _⟩ | ⟨_, hx, _, hxt, hp', _⟩
    · rw [hy] at hy'; cases hy'
    · rw [hyt] at hyt'; cases hyt'
    · refine Or.inr (Or.inr (Or.inr ⟨hz, hx, hzt, ht'.symm.trans hyt, ?_, f, ?_, hfE⟩))
      · rw [hp', ← hys]; exact List.prefix_append _ _
      · rw [hp', ← hys, firstAfter_append]; simp [hs]
    · obtain ⟨s', hs'⟩ := hp'
      refine Or.inr (Or.inr (Or.inr ⟨hz, hx, hzt, hxt, ?_, f, ?_, hfE⟩))
      · rw [← hs', ← hys, List.append_assoc]; exact List.prefix_append _ _
      · rw [← hs', ← hys, List.append_assoc, firstAfter_append, List.head?_append, hs]; simp

theorem icov_refl_b (x : ICoord) : icov x x = true := decide_eq_true (icov_refl x)

theorem icov_trans_b (x y z : ICoord) (hzy : icov z y = true) (hyx : icov y x = true) : icov z x = true :=
  decide_eq_true (icov_trans x y z (of_decide_eq_true hzy) (of_decide_eq_true hyx))

theorem h1s_covers (rows : List (List ICoord)) (x : ICoord) (hx : InLane rows x) :
    ∃ y, InLane (normalize icov rows) y ∧ icov y x = true :=
  normalize_covers icov icov_refl_b icov_trans_b rows x hx

end InLayer

/-! ## 6. Vectors (checked by `decide`) -/

namespace Vec

inductive T | may | must | exact
  deriving DecidableEq, Repr

/-- A coordinate under one base: a path and a tail (no exclusions, one mark). -/
abbrev Coord := List Nat × T

/-- The in-layer law (`TaintGroup.subtractSubsumed`, design §5.6 rows R1-R5 without exclusions): an exact leaf
    covers the same exact leaf; MAY covers each leaf at or below it; MUST covers MUST at or below it only. -/
def icov (y x : Coord) : Bool :=
  match y.2, x.2 with
  | .exact, .exact => y.1 == x.1
  | .may, _ => y.1.isPrefixOf x.1
  | .must, .must => y.1.isPrefixOf x.1
  | _, _ => false

/-- The cross-layer cover N.6 without exclusions: a NORMAL MUST covers each leaf at or below it; a NORMAL exact
    leaf covers the same exact leaf. -/
def xc (n d : Coord) : Bool :=
  match n.2 with
  | .must => n.1.isPrefixOf d.1
  | .exact => d.2 == .exact && n.1 == d.1
  | .may => false

/-- Conductor, `ParametersUtils#replace` block 2, premise `var(3).MUST`. Path `[]` is `var(3)`; accessor 1 is
    `Map#MapValue`, accessor 2 is `Iterable#Element`. -/
def coarse : List Coord := [([], .may)]
def finer1 : List Coord := [([1], .may)]
def finer2 : List Coord := [([2], .exact)]
def cover : List Coord := [([], .must)]

/-- Native: the coarse DEMAND reply absorbs the finer DEMAND facts in-layer. One demand row. -/
example : ApSpec.HandoffLaneSubsume.normalize icov [coarse, finer1, finer2] = [coarse] := by decide
example : ApSpec.HandoffLaneSubsume.normalize icov [finer1, finer2, coarse] = [coarse] := by decide

/-- SA at the offer of the coarse reply: the saved MUST record covers it, so it goes. -/
example : sa xc cover [coarse] = [] := by decide

/-- SA on every premise (the measured prototype) alone: the finer facts come from other statements, nothing
    absorbs them. Two demand rows. The premise `var(3).MUST` is not ZERO, so the landed SA does not act here: HZ
    does, at the hand-off (the user's split, 30 Nov). -/
theorem sa_alone : ApSpec.HandoffLaneSubsume.normalize icov [finer1, finer2] = [finer1, finer2] := by decide

/-- In one layer a MUST does not absorb a MAY below it (the user's question: why `a.MUST` does not subsume
    `a.f.MAY` in the run). -/
example : ApSpec.HandoffLaneSubsume.normalize icov [cover, finer1] = [cover, finer1] := by decide

/-- SA + HZ: the NORMAL row of the same premise (`var(3).MUST`) covers both finer rows at the hand-off. -/
def store : List (Row Nat Coord) :=
  [⟨7, true, cover⟩, ⟨7, false, finer1⟩, ⟨7, false, finer2⟩]
def zeroP (p : Nat) : Bool := p == 0
example : (hz xc zeroP store).length = 0 := by decide

/-- The ZERO premise mixes origins: the same rows under premise 0 pass HZ unchanged (`hz_zero_kept`). -/
def zeroStore : List (Row Nat Coord) :=
  [⟨0, true, cover⟩, ⟨0, false, finer1⟩, ⟨0, false, finer2⟩]
example : (hz xc zeroP zeroStore).length = 2 := by decide

/-- Why ZERO is skipped: under ZERO two DEMAND/NORMAL rows can come from different sources (origin per row, not per
    premise): `cover` from source 1 covers `finer1` from source 2, so the covering row does not carry source 2. -/
def originOf : List (List Coord × Nat) := [(cover, 1), (finer1, 2)]
theorem zero_mixes : (originOf.filter (fun e => e.1 == cover)).map Prod.snd = [1] ∧
    (originOf.filter (fun e => e.1 == finer1)).map Prod.snd = [2] ∧ xc ([], .must) ([1], .may) = true := by decide

/-- SA7, the G1 case: `x.MUST` is a NORMAL identity cover, `x.g.MAY` a DEMAND reply. Native: only the reply passes
    the ALIASES guard. SA + SA7: the reply goes and the cover passes the guard. -/
def idCover : List (PF Coord) := [⟨([], .must), true, false⟩]
theorem sa7_native : passGuard (nativeAt idCover [finer1]) = [([1], .may)] := by decide
theorem sa7_more : passGuard (saAt xc idCover [finer1]) = [([], .must)] := by decide

/-- Per leaf (the G2 case). Paths below `r`: accessor 1 is `f`, accessor 2 is `g`. Leaf A (`m.MUST`, source 1):
    cover `r.MUST`, reply `r.g.MAY`. Leaf B (`m.f.$`, source 2): cover `r.f.$`, reply `r.g.MAY`. -/
def coverA : List Coord := [([], .must)]
def coverB : List Coord := [([1], .exact)]
def replyG : List Coord := [([2], .may)]
/-- Leaf A: its own MUST cover removes its reply (source 1 keeps `r.g` through `r.MUST`). -/
theorem leafA_removed : sa xc coverA [replyG] = [] := by decide
/-- Leaf B: no MUST cover of its own, the reply stays (source 2 keeps `r.g`). -/
theorem leafB_kept : sa xc coverB [replyG] = [replyG] := by decide
/-- The merged form: the cover of A removes the reply of B too; the pair (source 2, `r.g`) has no fact left. -/
theorem merged_loses_pair : sa xc (coverA ++ coverB) [replyG] = [] := by decide

end Vec

end ApSpec.MustCoverApply

#print axioms ApSpec.MustCoverApply.Leaves.xcov_sound
#print axioms ApSpec.MustCoverApply.Leaves.pcovF_sound
#print axioms ApSpec.MustCoverApply.Leaves.fxcov_sound
#print axioms ApSpec.MustCoverApply.InLayer.icov_refl
#print axioms ApSpec.MustCoverApply.InLayer.icov_trans
#print axioms ApSpec.MustCoverApply.InLayer.h1s_covers
#print axioms ApSpec.MustCoverApply.sa_nil
#print axioms ApSpec.MustCoverApply.sa_nil_coords
#print axioms ApSpec.MustCoverApply.holds_dup
#print axioms ApSpec.MustCoverApply.sa_sub
#print axioms ApSpec.MustCoverApply.sa_covers
#print axioms ApSpec.MustCoverApply.sa_same_locations
#print axioms ApSpec.MustCoverApply.sa_reaches
#print axioms ApSpec.MustCoverApply.hz_sub
#print axioms ApSpec.MustCoverApply.hz_covers
#print axioms ApSpec.MustCoverApply.hz_zero_kept
#print axioms ApSpec.MustCoverApply.hz_same_origin
#print axioms ApSpec.MustCoverApply.hz_h1s_sub
#print axioms ApSpec.MustCoverApply.hz_h1s_covers
#print axioms ApSpec.MustCoverApply.reEmit_covers
#print axioms ApSpec.MustCoverApply.guard_keeps_locations
#print axioms ApSpec.MustCoverApply.reEmit_sub
#print axioms ApSpec.MustCoverApply.Vec.sa7_more
#print axioms ApSpec.MustCoverApply.saLeaves_pairs
#print axioms ApSpec.MustCoverApply.Vec.leafB_kept
#print axioms ApSpec.MustCoverApply.Vec.merged_loses_pair
#print axioms ApSpec.MustCoverApply.Vec.sa_alone
#print axioms ApSpec.MustCoverApply.Vec.zero_mixes
