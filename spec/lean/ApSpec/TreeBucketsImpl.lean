import ApSpec.ConclusionGrouping
import ApSpec.TreeKinds

/-! The two primitive operations used by the typed row and cut implementations.
    Use the active mark catalog after the native run-mode projection. The field
    walker counts only counted accessors but keeps the full prefix length. -/

namespace ApSpec.TreeBucketsImpl

open AnyKindsOps
open ConclusionGrouping (Atom fits)

/-- A single concrete source composes with the target only if it passes the
    premise. A STAR premise is already validated with an empty exclusion. -/
def scalarMark (cat : Catalog) (src dst : Mark) (m : Nat) : List Nat :=
  if markSub cat src (.conc m) then
    match compose dst (.conc m) with
    | some (.conc out) => [out]
    | _ => []
  else []

/-- Set image of one source bucket. A concrete target is emitted once for
    the entire bucket when at least one source survives. -/
def gate (cat : Catalog) (src dst : Mark) (marks : List Nat) : List Nat :=
  let passed := marks.filter fun m => markSub cat src (.conc m)
  match dst with
  | .star excluded => passed.filter fun m => !excluded.contains m
  | .conc t => if passed.isEmpty then [] else [t]

theorem gate_membership (cat : Catalog) (src dst : Mark) (marks : List Nat) (out : Nat) :
    out ∈ gate cat src dst marks ↔ out ∈ marks.flatMap (scalarMark cat src dst) := by
  induction marks with
  | nil => cases dst <;> simp [gate]
  | cons m rest ih =>
    rw [List.flatMap_cons, List.mem_append, ← ih]
    cases dst with
    | star xs =>
      cases hm : markSub cat src (.conc m) <;> cases he : xs.contains m <;>
        simp only [gate, scalarMark, compose, List.filter_cons, hm, he, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, false_or]
    | conc t =>
      cases hm : markSub cat src (.conc m) <;>
        simp only [gate, scalarMark, compose, List.filter_cons, hm, Bool.false_eq_true,
          ↓reduceIte, List.isEmpty_cons, List.not_mem_nil, false_or]
      split <;> simp only [List.not_mem_nil, or_false, or_self]

/-- Memoized field cut as viewed on one root-to-terminal path. -/
def firstOverflow : Nat → Nat → Path → Option Nat
  | _, _, [] => none
  | left, pos, a :: rest =>
    if a.counted then
      match left with
      | 0 => some pos
      | n+1 => firstOverflow n (pos+1) rest
    else firstOverflow left (pos+1) rest

theorem walk_eq_cutIndex (path : Path) (used left pos : Nat) :
    firstOverflow left pos path = cutIndex (used + left) used pos path := by
  induction path generalizing used left pos with
  | nil => rfl
  | cons a rest ih =>
    cases h : a.counted with
    | false => simpa only [firstOverflow, cutIndex, h, Bool.false_eq_true, ↓reduceIte] using ih used left (pos+1)
    | true =>
      cases left with
      | zero => simp [firstOverflow, cutIndex, h]
      | succ n =>
        have bound : ¬used + 1 > used + (n+1) :=
          Nat.not_lt_of_le (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) used)
        simp only [firstOverflow, cutIndex, h, bound, ↓reduceIte]
        rw [ih (used+1) n, Nat.add_right_comm used 1 n, Nat.add_assoc]

/-- The successful-image lookup in A uses the first overflowing accessor.
    No start-relative kind is assigned for the C2 query. -/
def queryImage (budget : Nat) (f : Fact) : Fact :=
  match firstOverflow budget 0 f.path with
  | none => f
  | some i => ⟨{ f.toPat with path := f.path.take i, tail := .any none, excl := [] }, .D⟩

theorem queryImage_eq (budget : Nat) (f : Fact) :
    queryImage budget f = limit f budget := by
  unfold queryImage limit
  rw [walk_eq_cutIndex, Nat.zero_add]
  cases cutIndex budget 0 0 f.path <;> rfl

/-- A TAINT cut needs two decisions for a uniform header. An EXACT slot has
    empty exclusions. The other slot uses the native non-exact header. -/
def slotKind (premise : Pat) (run1 : Bool) (k : GroupKey) (exact : Bool) : AnyKinds.Kind :=
  let sample : Fact := ⟨⟨k.base, [], if exact then .exact else k.tail, .conc 1,
    if exact then [] else k.excl⟩, k.layer⟩
  cutKind premise run1 sample

theorem slot_eq (premise : Pat) (run1 : Bool) (k : GroupKey) (a : Atom) (mark : Nat)
    (concrete : a.fact.mark = .conc mark) (valid : fits k a = true) :
    slotKind premise run1 k (a.fact.tail == .exact) = cutKind premise run1 a.fact := by
  simp only [fits, concrete, Bool.and_eq_true, beq_iff_eq] at valid
  have layer := valid.1.1.1
  have slot := valid.2.2
  split at slot
  · rename_i h
    have e : a.fact.excl = [] := List.isEmpty_iff.mp slot
    simp [slotKind, cutKind, h, e]
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at slot
    simp only [slotKind, beq_iff_eq, h, ↓reduceIte, ← slot.1, ← slot.2, ← layer]
    rfl

/-- Materialize the overflow prefix with the decision of the original slot.
    The TAINT walker converts slots to ANY only after the cut. -/
def materialize (budget : Nat) (premise : Pat) (run1 : Bool) (k : GroupKey) (a : Atom) :
    TreeKinds.Leaf :=
  match firstOverflow budget 0 a.fact.path with
  | none => ⟨a.fact, a.isProtected⟩
  | some i =>
    let kind := slotKind premise run1 k (a.fact.tail == .exact)
    ⟨⟨{ a.fact.toPat with path := a.fact.path.take i, tail := .any (some kind), excl := [] }, .D⟩,
      a.isProtected⟩

theorem materialize_eq (budget : Nat) (premise : Pat) (run1 : Bool) (k : GroupKey) (a : Atom) (mark : Nat)
    (concrete : a.fact.mark = .conc mark) (valid : fits k a = true) :
    materialize budget premise run1 k a = TreeKinds.cutLeaf budget premise run1 ⟨a.fact, a.isProtected⟩ := by
  unfold materialize TreeKinds.cutLeaf limitNew
  rw [walk_eq_cutIndex, Nat.zero_add, slot_eq premise run1 k a mark concrete valid]
  cases cutIndex budget 0 0 a.fact.path <;> rfl

theorem test_walk :
    firstOverflow 2 0 [.cls 0, .fld 1, .elem, .cls 1, .fld 2] = some 4 ∧
    firstOverflow 2 0 [.cls 0, .fld 1, .elem, .cls 1] = none := by decide

theorem test_gate :
    gate Catalog.plain .STAR (.star [2]) [1] = [1] ∧
    gate Catalog.plain .STAR (.star [2]) [2] = [] ∧
    gate Catalog.plain (.conc 2) (.conc 3) [2, 1, 2] = [3] := by decide

end ApSpec.TreeBucketsImpl
