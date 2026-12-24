/-
Own answers: a fact reads the answers that belong to it, and an answer that is known is not asked again.
Spec: ../../known-defect-fixes.md, section 1. The model has one mark. No theorem here speaks about the number of runs.

A fact is the set of the locations that carry the mark. The body of a callee moves the mark from a location of the input to a
location of the result. A record is a part of these moves that a run has saved.
-/
namespace ApSpec.OwnAnswers

abbrev Region (L : Type) := L → Prop
abbrev Body (L R : Type) := L → R → Prop

variable {L R I : Type}

/-- The answer of the code for one fact. -/
def answer (body : Body L R) (fact : Region L) : Region R := fun r => ∃ l, fact l ∧ body l r

theorem answer_mono (body : Body L R) {small big : Region L} (h : ∀ l, small l → big l) :
    ∀ r, answer body small r → answer body big r :=
  fun _ ⟨l, hl, hb⟩ => ⟨l, h l hl, hb⟩

/-! ## Own starts -/

/-- `C2`: each location of the fact that leads to a demanded result is in a start that the fact made itself. -/
def Started (body : Body L R) (demanded : Region R) (fact : Region L) (starts : I → Region L) : Prop :=
  ∀ l r, fact l → body l r → demanded r → ∃ i, starts i l

/-- The own starts give each demanded result of the fact. No other start is necessary. -/
theorem own_starts_complete (body : Body L R) (demanded : Region R) (fact : Region L) (starts : I → Region L)
    (h : Started body demanded fact starts) :
    ∀ r, answer body fact r → demanded r → ∃ i, answer body (starts i) r :=
  fun r ⟨l, hl, hb⟩ hd => (h l r hl hb hd).elim fun i hi => ⟨i, l, hi, hb⟩

/-- The part of the answer of a foreign start that is true for this fact is in the answers of the own starts already. -/
theorem foreign_start_adds_nothing (body : Body L R) (demanded : Region R) (fact foreign : Region L) (starts : I → Region L)
    (h : Started body demanded fact starts) :
    ∀ r, answer body (fun l => fact l ∧ foreign l) r → demanded r → ∃ i, answer body (starts i) r :=
  fun r hr hd => own_starts_complete body demanded fact starts h r (answer_mono body (fun _ x => x.1) r hr) hd

/-! ## Own records -/

/-- A record with the premise `P` says: if each location of `P` has the mark, then each location of the result has it.
If the fact has all of `P`, the result is true for the fact. -/
theorem own_record_true (body : Body L R) (premise fact : Region L) (h : ∀ l, premise l → fact l) :
    ∀ r, answer body premise r → answer body fact r := answer_mono body h

inductive Loc | xf | xg
  deriving DecidableEq

/-- `if (?) return x.f` : only `x.f` leads to the result. -/
def readF : Body Loc Unit := fun l _ => l = .xf

/-- The record `x.[any-taint] → ret.[any-taint]` applied to the smaller fact `x.g`: the result is false. So it can only be DEMAND,
and no NORMAL row can ever answer it, because the true answer is empty. -/
theorem smaller_fact_wrong_result :
    answer readF (fun _ => True) () ∧ ¬ answer readF (fun l => l = .xg) () :=
  ⟨⟨.xf, trivial, rfl⟩, fun ⟨_, h, hb⟩ => Loc.noConfusion (h.symm.trans hb)⟩

/-- The part of such a result that is true for the fact is in the answers of the own starts already. -/
theorem smaller_fact_adds_nothing (body : Body L R) (demanded : Region R) (premise fact : Region L) (starts : I → Region L)
    (h : Started body demanded fact starts) :
    ∀ r, answer body premise r → answer body fact r → demanded r → ∃ i, answer body (starts i) r :=
  fun r _ hr hd => own_starts_complete body demanded fact starts h r hr hd

/-! ## One precise start -/

/-- Two precise starts of one fact, one inside the other. The big one with the demand of both entries gives all results of the small one. -/
theorem one_precise_start (body : Body L R) (small big : Region L) (h : ∀ l, small l → big l) (exitSmall exitBig : Region R) :
    ∀ r, answer body small r → exitSmall r → answer body big r ∧ (exitSmall r ∨ exitBig r) :=
  fun r hr he => ⟨answer_mono body h r hr, Or.inl he⟩

/-- Without the demand of the small entry the result is lost. This is the rejected form `G`. -/
theorem exits_of_both_needed :
    ∃ (body : Body Unit Bool) (exitSmall exitBig : Region Bool) (r : Bool),
      answer body (fun _ => True) r ∧ exitSmall r ∧ ¬ exitBig r :=
  ⟨fun _ _ => True, fun r => r = true, fun r => r = false, true, ⟨(), trivial, trivial⟩, rfl, fun h => Bool.noConfusion h⟩

/-! ## A saved answer is not cut -/

/-- What a caller gets for a result of the start: the row, if the result is short enough; a question, if it is too long and no record of
the start gives it; or the answer of the saved record, applied to the fact of the caller. -/
theorem saved_answer_not_cut (body saved : Body L R) (short : R → Prop) (start fact : Region L)
    (own : ∀ l, start l → fact l) (decShort : ∀ r, short r ∨ ¬ short r) (decSaved : ∀ r, answer saved start r ∨ ¬ answer saved start r) :
    ∀ r, answer body start r →
      short r ∨ (¬ short r ∧ ¬ answer saved start r) ∨ answer saved fact r :=
  fun r _ => (decShort r).elim Or.inl fun hs => (decSaved r).elim
    (fun h => Or.inr (Or.inr (answer_mono saved own r h))) (fun h => Or.inr (Or.inl ⟨hs, h⟩))

/-- The condition `own` is necessary. The code reads `x.f` or `x.g`. The record knows `x.g` only. A caller with the fact `x.f` that reads
the row of the wide start gets no question and no saved answer. -/
theorem own_needed :
    ∃ (body saved : Body Loc Unit) (start fact : Region Loc),
      (∀ l r, saved l r → body l r) ∧ (∀ l, fact l → start l) ∧
      answer body fact () ∧ answer saved start () ∧ ¬ answer saved fact () :=
  ⟨fun _ _ => True, fun l _ => l = .xg, fun _ => True, fun l => l = .xf, fun _ _ _ => trivial, fun _ _ => trivial,
    ⟨.xf, rfl, trivial⟩, ⟨.xg, trivial, rfl⟩, fun ⟨_, h, hb⟩ => Loc.noConfusion (h.symm.trans hb)⟩

/-- A FLOW row keeps the suffix: `x.s → ret.q.s`. If a saved row has the same route, it gives the same location for each fact at or below `x`.
So for FLOW rows the condition is the equal route, not `own`. -/
theorem same_route_enough (route saved : List Nat) (h : route = saved) (suffix : List Nat) :
    route ++ suffix = saved ++ suffix := h ▸ rfl

/-! ## Protection -/

/-- A row with the flag that a FLOW row must not cover it. -/
structure Row (R : Type) where
  result : Region R
  isProtected : Bool

/-- The cover SA: the saved records give each location of the row for the same fact. The locations do not depend on the flag. -/
def covered (row : Row R) (saved : Region R) : Prop := ∀ r, row.result r → saved r

theorem protection_not_read (result saved : Region R) (a b : Bool) :
    covered ⟨result, a⟩ saved ↔ covered ⟨result, b⟩ saved := Iff.rfl

end ApSpec.OwnAnswers

#print axioms ApSpec.OwnAnswers.answer_mono
#print axioms ApSpec.OwnAnswers.own_starts_complete
#print axioms ApSpec.OwnAnswers.foreign_start_adds_nothing
#print axioms ApSpec.OwnAnswers.own_record_true
#print axioms ApSpec.OwnAnswers.smaller_fact_wrong_result
#print axioms ApSpec.OwnAnswers.smaller_fact_adds_nothing
#print axioms ApSpec.OwnAnswers.one_precise_start
#print axioms ApSpec.OwnAnswers.exits_of_both_needed
#print axioms ApSpec.OwnAnswers.saved_answer_not_cut
#print axioms ApSpec.OwnAnswers.own_needed
#print axioms ApSpec.OwnAnswers.same_route_enough
#print axioms ApSpec.OwnAnswers.protection_not_read
