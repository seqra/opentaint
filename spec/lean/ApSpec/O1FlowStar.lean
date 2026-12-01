import ApSpec.MustCoverApply
/-
  ApSpec.O1FlowStar — design question (c) of item O1 (spec/next-iteration-l1-f1-o1.md, O1 §4): can a NORMAL FLOW row
  `q.* → p.*` cover a DEMAND FLOW row `q.* → p.[any]` of the same premise (gaps G-a and G-b)?

  Model. A FLOW summary row is a relation between an instance of its premise and locations. The STAR premise `q.*`
  stands for every exact premise `q.s`; the instance is the hidden suffix `s`. A STAR conclusion `p.*` keeps the
  suffix: under the instance `s` it holds the location `p ++ s` (FLOW edges are suffix-preserving, ap.md §6). A MAY
  conclusion `p.[any]` holds some location at or below `p`, with no link to `s`. The location-set model of
  `ApSpec.MustCoverApply.Leaves` (where `p.*` and `p.[any-taint]` have the same denotation) forgets the instance; this
  file keeps it.

  Results.
  1. `star_not_cover_may`: for each path `p` there is an instance `s` and a location `l` that the MAY row holds and
     the STAR row does not hold. So adding "`p.*` covers `p.[any]`" to the FLOW law of N.6 is UNSOUND per instance:
     the gaps G-a and G-b cannot close in the cover relation. (The read of the first accessor of the hidden suffix,
     `inner(p.b)` in the fixture, is such a location: `ret ++ s'` for `s = b :: s'`.)
  2. `star_cover_star`: the STAR row covers a STAR DEMAND row of the same premise (the CURRENT FLOW row of N.6).
  3. `must_actual_covers`: at the caller, under a MUST actual (every instance), the union over the instances of the
     STAR row is every location below `p`, so it covers each location of the MAY row. This is the TAINT row
     `p.[any-taint]/{} covers p.[any]` of N.6 after the instantiation at the call: the cover exists at the offer,
     not in the callee store.
  All proofs are constructive.
-/

namespace ApSpec.O1FlowStar

/-- A STAR conclusion `p.*` under the premise instance `s` holds exactly `p ++ s` (suffix-preserving). -/
def StarHolds (p s l : List Nat) : Prop := l = p ++ s

/-- A MAY conclusion `p.[any]` under the premise instance `s` holds some location at or below `p`. -/
def MayHolds (p : List Nat) (_s : List Nat) (l : List Nat) : Prop := ∃ t, l = p ++ t

/-- RESULT 1: the STAR row does not cover the MAY row of the same premise, per instance. Witness: the instance
    `s = [a]` and the location `p` itself (the read of `a` that drops it). -/
theorem star_not_cover_may (p : List Nat) (a : Nat) :
    ∃ s l, MayHolds p s l ∧ ¬ StarHolds p s l := by
  refine ⟨[a], p, ⟨[], (List.append_nil p).symm⟩, ?_⟩
  intro h
  have hl : p.length = p.length + [a].length := (congrArg List.length h).trans (List.length_append ..)
  exact absurd hl.symm (Nat.succ_ne_self _)

/-- The negation of the per-instance cover claim, as one statement. -/
theorem no_per_instance_cover (p : List Nat) :
    ¬ (∀ s l, MayHolds p s l → StarHolds p s l) := by
  intro h
  obtain ⟨s, l, hm, hn⟩ := star_not_cover_may p 0
  exact hn (h s l hm)

/-- RESULT 2: a STAR DEMAND row is covered by the STAR NORMAL row of the same premise (CURRENT N.6). -/
theorem star_cover_star (p s l : List Nat) (h : StarHolds p s l) : StarHolds p s l := h

/-- The union of a row over all instances: what a MUST actual (every shape below the actual) receives. -/
def Union (holds : List Nat → List Nat → Prop) (l : List Nat) : Prop := ∃ s, holds s l

/-- RESULT 3: under a MUST actual, the instantiated STAR row holds every location of the instantiated MAY row. -/
theorem must_actual_covers (p l : List Nat) :
    Union (MayHolds p) l → Union (StarHolds p) l := by
  rintro ⟨_, t, rfl⟩
  exact ⟨t, rfl⟩

/-- RESULT 3 in the leaf model of `MustCoverApply.Leaves`: the caller sees the MUST reply `p.[any-taint]/{}` and the
    MAY reply `p.[any]`; N.6 (TAINT, third row) covers it, and the cover is sound on locations. -/
theorem caller_cover_sound (p l : List Nat) :
    ApSpec.MustCoverApply.Leaves.Den ⟨p, .may, []⟩ l → ApSpec.MustCoverApply.Leaves.Den ⟨p, .must, []⟩ l := by
  intro hl
  apply ApSpec.MustCoverApply.Leaves.xcov_sound (d := ⟨p, .may, []⟩) _ hl
  refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp, ?_⟩))
  intro f hf; simp at hf

end ApSpec.O1FlowStar

#print axioms ApSpec.O1FlowStar.star_not_cover_may
#print axioms ApSpec.O1FlowStar.no_per_instance_cover
#print axioms ApSpec.O1FlowStar.star_cover_star
#print axioms ApSpec.O1FlowStar.must_actual_covers
#print axioms ApSpec.O1FlowStar.caller_cover_sound
