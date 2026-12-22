import ApSpec.TreeCall

/-! The SA1 branch uses the result of a saved-cover lookup on the legacy scalar.
    Keep the lookup and covered action fixed. Uncovered members retain their
    annotated input even if a sibling requires the per-leaf branch. -/
namespace ApSpec.TreeCoverImpl

open AnyKindsOps

/-- Scalar rebuilt without the header kind, as in annotatedLoopScalars. -/
def rebuilt (f : Fact) := f.withKind .rw

def oldInputs (hasCover : Fact → Bool) (xs : List Fact) :=
  if xs.any (fun x => hasCover (rebuilt x)) then xs.map rebuilt else xs

def chosen (hasCover : Fact → Bool) (x : Fact) :=
  if hasCover (rebuilt x) then rebuilt x else x

theorem single (hasCover : Fact → Bool) (x : Fact) :
    oldInputs hasCover [x] = [chosen hasCover x] := by
  cases h : hasCover (rebuilt x) <;> simp [oldInputs, chosen, h]

def inputs (hasCover : Fact → Bool) (xs : List Fact) :=
  if xs.any (fun x => hasCover (rebuilt x)) then xs.map (chosen hasCover) else xs

theorem refine (hasCover : Fact → Bool) (xs : List Fact) :
    inputs hasCover xs = xs.flatMap (fun x => oldInputs hasCover [x]) := by
  have one : xs.flatMap (fun x => oldInputs hasCover [x]) = xs.map (chosen hasCover) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, single, ih]; rfl
  rw [one]
  unfold inputs
  split
  · rfl
  · rename_i h
    have none := Bool.eq_false_iff.mpr h
    clear one h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at none
      rw [List.map_cons, chosen, if_neg (by simp [none.1]), ← ih none.2]

namespace Ex
open ApSpec.AnyKindsOps.Ex

def ctx : Ctx := ⟨pE .zero [] ZERO, false, .F, 2⟩
def a : Fact := (pA x [] (some .ro) T).d
def b : Fact := (pA x [] (some .ro) U).d
def saved : Row := row (pE x [] U) (pE y [] U).n
def live : Row := row (pS x []) (pA ret [] (some .ro)).d
def hasCover (leaf : Fact) : Bool := !(applyNew ctx .savedDirect leaf saved).isEmpty
def replies (xs : List Fact) := xs.flatMap (fun leaf => applyNew ctx .current leaf live)

theorem mixed :
    hasCover (rebuilt a) = false ∧ hasCover (rebuilt b) = true ∧
    replies (oldInputs hasCover [a]) = [(pA ret [] (some .ro) T).d] ∧
    replies (oldInputs hasCover [a,b]) = [(pA ret [] (some .rw) T).d, (pA ret [] (some .rw) U).d] ∧
    replies (inputs hasCover [a,b]) = [(pA ret [] (some .ro) T).d, (pA ret [] (some .rw) U).d] := by
  decide

end Ex
end ApSpec.TreeCoverImpl
