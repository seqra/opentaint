/-
  ApSpec.SortOnly — F1 part 3 (`next-l1f1o1-20261201/f1/design.md` §F1.24-§F1.28): rule SO, "one replay of
  saved records is one batch, and the batch goes on whole in one general-first order".

  Production (prototype `proto/f1-sortonly-20261201`, flag `org.opentaint.bidi.protoSortOnly`):
  `RunMethodCallServices.sortReplay` (call replay) and `MethodBlockRuntime.sortBlockBatch` (block replay)
  collect the results of all records and views of one offer, sort them by `GeneralFirstOrder`, and give
  ALL of them, in this order, to the existing path (call stages, field bound, loop restriction, statement
  and completion stores). Nothing is removed before the existing path. The removal batch RB1-RB8
  (`ApSpec.ReplayBatch`) removed covered results BEFORE the field bound; the adversarial review showed
  that this loses DEMAND images of the field bound (vector `Vec.rb_loses_demand_image` below).

  Model: as in `ApSpec.ReplayBatch` (`sent`, `after`, `current`): a coordinate is an element of `α`;
  `cov y x` says that `y` covers `x` (reflexive, transitive). A per-result downstream step (field bound,
  pending demotion, a loop restriction that reads one result) is `post : α → List α`; the store after it
  sends only fresh coordinates and never takes one back.

  This file proves:
  1. SO IS AN ARRIVAL ORDER OF CURRENT'S PATH. The arrival list of SO is a permutation of the arrival list of
     CURRENT, before and after every per-result step `post` (`so_perm_current`, `so_post_perm`); SO is the
     CURRENT path fed with the replay as one record whose results arrive in the sorted order
     (`so_eq_current_one_row`). CORRECTED (part 4 review): this order is NOT one that CURRENT produces. CURRENT
     has a launch-independent structure (offer leaf, entry records before exit views, prefix trie nodes first);
     SO can put a cover from an exit view before a deep result of an entry record, so it does not send the deep
     result and its second route (`Vec.so_drops_structural_route`). SO-min keeps the structure
     (`somin_keeps_structure`).
  2. NO LOST COVERAGE, FOR EVERY `post`. After the replay, the sent coordinates of SO and of CURRENT
     (any store order) cover each other (`so_post_equiv_current`).
  3. EXACT LAUNCH INDEPENDENCE. Two launches (two permutations of the same results) send exactly the
     same coordinates in the same order, for every `post`, when the order is total and has no ties
     between different results (`so_post_perm_eq`).
  4. THE LEAF KEY IS GENERAL-FIRST. On a model of the store law `subsumes` (ap/Reference.kt), the
     numeric part of the leaf key of `GeneralFirstOrder` is monotone: when `s` subsumes `n`, the key of
     `s` is lexicographically at most the key of `n` (`key_monotone`).
  5. VECTORS. The removal batch loses the DEMAND image of a covered deep result after the field bound;
     CURRENT (both orders) and SO send it (`Vec`). On the Stirling-PDF lane, SO with the general-first
     order sends only the cover in both store orders.

  NOT PROVED HERE: that the result order (sorted leaf lists, the longer list first at a common prefix)
  is general-first for whole trees; the design document argues it for trees in which no leaf subsumes
  another leaf of the same tree (ASSUMED normal form). A per-result `post` does not model a loop
  restriction whose observers keep state between results.

  All proofs are constructive (only `propext`, `Quot.sound`; see the `#print axioms` lines).
-/
import ApSpec.ReplayBatch

namespace ApSpec.SortOnly
open ApSpec.ReplayBatch

section Generic
variable {α : Type} (cov : α → α → Bool) (le : α → α → Bool)

/-- SO: the results of one replay arrive in the sorted order; then the per-result step; then the store. -/
def soPost (post : α → List α) (store xs : List α) : List α := sent cov store ((xs.mergeSort le).flatMap post)

/-- CURRENT with a per-result step: the results arrive in the store order of the records. -/
def currentPost (post : α → List α) (store : List α) (rows : List (List α)) : List α :=
  sent cov store (rows.flatten.flatMap post)

/-- The arrival list of SO is a permutation of the results of the replay. -/
theorem so_perm_current (rows : List (List α)) : (rows.flatten.mergeSort le).Perm rows.flatten :=
  List.mergeSort_perm _ _

/-- THEOREM 1 (by construction). SO is CURRENT in which the replay is one record with the sorted results. -/
theorem so_eq_current_one_row (store : List α) (rows : List (List α)) :
    soPost cov le (fun x => [x]) store rows.flatten = current cov store [rows.flatten.mergeSort le] := by
  simp [soPost, current]

/-- THEOREM 1 with a per-result step: the arrival list at the store is a permutation of CURRENT's. -/
theorem so_post_perm (post : α → List α) (rows : List (List α)) :
    ((rows.flatten.mergeSort le).flatMap post).Perm (rows.flatten.flatMap post) :=
  (List.mergeSort_perm _ _).flatMap_right post

variable (hrefl : ∀ x, cov x x = true) (htrans : ∀ x y z, cov y x = true → cov z y = true → cov z x = true)
include hrefl

/-- Two arrival lists with the same members end with sent coordinates that cover each other. -/
theorem perm_after_covers (store xs ys : List α) (hsame : ∀ x, x ∈ xs → x ∈ ys) :
    ∀ y ∈ after cov store xs, ∃ z ∈ after cov store ys, cov z y = true := by
  intro y hy
  rcases (mem_after cov xs store y).mp hy with h | h
  · exact after_covers cov hrefl ys store y (hsame y (sent_sub cov xs store y h))
  · exact ⟨y, after_mono cov ys store y h, hrefl y⟩

/-- THEOREM 2. For every per-result step and every store order, the sent coordinates of SO and of
    CURRENT cover each other after the replay. -/
theorem so_post_equiv_current (post : α → List α) (store : List α) (rows : List (List α)) :
    (∀ y ∈ after cov store ((rows.flatten.mergeSort le).flatMap post),
        ∃ z ∈ after cov store (rows.flatten.flatMap post), cov z y = true) ∧
    (∀ y ∈ after cov store (rows.flatten.flatMap post),
        ∃ z ∈ after cov store ((rows.flatten.mergeSort le).flatMap post), cov z y = true) :=
  have hp := so_post_perm le post rows
  ⟨perm_after_covers cov hrefl store _ _ (fun _ hx => hp.mem_iff.mp hx),
   perm_after_covers cov hrefl store _ _ (fun _ hx => hp.mem_iff.mpr hx)⟩

end Generic

section Exact
variable {α : Type} (cov : α → α → Bool) (le : α → α → Bool)
  (le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
  (le_total : ∀ a b, (le a b || le b a) = true)
  (le_antisymm : ∀ a b, le a b = true → le b a = true → a = b)
include le_trans le_total le_antisymm

/-- Two store orders of the same results sort to one list. -/
theorem sorted_perm_eq (xs ys : List α) (hp : xs.Perm ys) : xs.mergeSort le = ys.mergeSort le :=
  List.Perm.eq_of_pairwise (le := fun a b => le a b = true)
    (fun a b _ _ h1 h2 => le_antisymm a b h1 h2)
    (List.pairwise_mergeSort le_trans le_total xs)
    (List.pairwise_mergeSort le_trans le_total ys)
    ((List.mergeSort_perm xs le).trans (hp.trans (List.mergeSort_perm ys le).symm))

/-- THEOREM 3. For every per-result step, two launches (two permutations of the same results) send
    exactly the same coordinates in the same order. No coverage hypothesis is used. -/
theorem so_post_perm_eq (post : α → List α) (store xs ys : List α) (hp : xs.Perm ys) :
    soPost cov le post store xs = soPost cov le post store ys := by
  unfold soPost
  rw [sorted_perm_eq le le_trans le_total le_antisymm xs ys hp]

end Exact

/-! ## SO-min (part 4): sort only the launch-dependent parts

    A replay is a list of rows (records). CURRENT gives the rows in an order that has a launch-independent
    STRUCTURE (`st`: offer leaf, entry records before exit records, prefix trie nodes by depth before descendants)
    and a launch-dependent order inside one structure class. SO-min sorts by `st` first, then by a canonical order
    `le` inside a class (`leMin`). Then: SO-min is CURRENT with one row order (by definition of `current`); two
    launches give the same output (theorem 3 for rows); and the SO-min order keeps the structure of CURRENT
    (`somin_keeps_structure`): a row of a lower class never comes after a row of a higher class. -/
section SoMin
variable {β : Type} (st : β → Nat) (le : β → β → Bool)
  (le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
  (le_total : ∀ a b, (le a b || le b a) = true)

/-- The SO-min order: the structure class first, then the canonical order. -/
def leMin (a b : β) : Bool := decide (st a < st b) || (decide (st a = st b) && le a b)

include le_trans in
theorem leMin_trans (a b c : β) (h1 : leMin st le a b = true) (h2 : leMin st le b c = true) :
    leMin st le a c = true := by
  unfold leMin at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, le_trans a b c l1 l2⟩

include le_total in
theorem leMin_total (a b : β) : (leMin st le a b || leMin st le b a) = true := by
  unfold leMin
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases Nat.lt_trichotomy (st a) (st b) with h | h | h
  · exact Or.inl (Or.inl h)
  · have := le_total a b
    simp only [Bool.or_eq_true] at this
    rcases this with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

include le_trans le_total in
/-- SO-min keeps the launch-independent structure of CURRENT: in the sorted rows, the structure class never
    decreases. -/
theorem somin_keeps_structure (rows : List β) :
    (rows.mergeSort (leMin st le)).Pairwise (fun a b => st a ≤ st b) := by
  have hp := List.pairwise_mergeSort (le := leMin st le) (leMin_trans st le le_trans) (leMin_total st le le_total) rows
  refine hp.imp ?_
  intro a b h
  unfold leMin at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h

end SoMin

/-! ## 4. The leaf key of `GeneralFirstOrder` is monotone for the store laws -/
section Leaf

inductive Tl | any | anyTaint | star | exact
  deriving DecidableEq

/-- A leaf (ap/Reference.kt `Conclusion` in one layer): base, path, tail, exclusion, mark slot (Star with its
    exclusions, or one concrete mark), layer. -/
structure Leaf where
  base : Nat
  path : List Nat
  tail : Tl
  excl : List Nat
  star : Bool
  markExcl : List Nat
  concrete : Nat
  demand : Bool

def Sub (a b : List Nat) : Prop := ∀ x, x ∈ a → x ∈ b

/-- The store laws: `subsumes` (ap/Reference.kt, TaintGroup) and FlowGroup (`Groups.kt` `subtractSubsumed`). The
    `admits` test of a deeper `[any-taint]` fact is left out, so the relation is LARGER than production. For EXACT
    the FlowGroup form is modelled (a subset exclusion); `subsumes` ignores the exclusion of EXACT leaves, and then
    two EXACT leaves at one path cover each other, so every order between them is general-first. -/
def Subsumes (s n : Leaf) : Prop :=
  s.base = n.base ∧ s.demand = n.demand ∧
  (if s.star then n.star = true ∧ Sub s.markExcl n.markExcl else n.star = false ∧ n.concrete = s.concrete) ∧
  match s.tail with
  | .any => s.path <+: n.path
  | .anyTaint => n.tail = .anyTaint ∧ s.path <+: n.path ∧ (n.path.length = s.path.length → Sub s.excl n.excl)
  | .star => n.tail = .star ∧ s.path = n.path ∧ Sub s.excl n.excl
  | .exact => n.tail = .exact ∧ s.path = n.path ∧ Sub s.excl n.excl

/-- Well-formed leaf (ap/Reference.kt `Conclusion.init`): an `[any]` leaf excludes nothing; exclusion
    lists have no repeats (production keeps them sorted and distinct). -/
structure Wf (s : Leaf) : Prop where
  anyEmpty : s.tail = .any → s.excl = []
  exclNodup : s.excl.Nodup
  markNodup : s.markExcl.Nodup

def rank : Tl → Nat
  | .any => 0 | .anyTaint => 1 | .star => 1 | .exact => 2

/-- The numeric part of the leaf key (path length, tail rank, exclusion size, mark kind, mark exclusions). -/
def key (s : Leaf) : Nat × Nat × Nat × Nat × Nat :=
  (s.path.length, rank s.tail, s.excl.length,
   (if s.star then 0 else 1), (if s.star then s.markExcl.length else 0))

/-- Lexicographic order on the key. -/
def LexLe : Nat × Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat × Nat → Prop
  | (a1, a2, a3, a4, a5), (b1, b2, b3, b4, b5) =>
    a1 < b1 ∨ (a1 = b1 ∧ (a2 < b2 ∨ (a2 = b2 ∧ (a3 < b3 ∨ (a3 = b3 ∧ (a4 < b4 ∨ (a4 = b4 ∧ a5 ≤ b5)))))))

/-- Remove the first occurrence (local and structural, so that the proofs stay constructive: the `List.erase`
    lemmas of the core library use `Classical.choice`). -/
def rm (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: rm x ys

theorem rm_length (x : Nat) : ∀ (b : List Nat), x ∈ b → (rm x b).length + 1 = b.length
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    cases Nat.decEq y x with
    | isTrue hy => simp only [rm, if_pos hy, List.length_cons]
    | isFalse hy =>
      have hm : x ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact h
      simp only [rm, if_neg hy, List.length_cons]
      rw [rm_length x ys hm]

theorem mem_rm (x y : Nat) (hne : y ≠ x) : ∀ (b : List Nat), y ∈ b → y ∈ rm x b
  | [], h => absurd h List.not_mem_nil
  | z :: zs, h => by
    cases Nat.decEq z x with
    | isTrue hz =>
      simp only [rm, if_pos hz]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (h.trans hz) hne
      · exact h
    | isFalse hz =>
      simp only [rm, if_neg hz]
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (mem_rm x y hne zs h)

/-- A list without repeats that is a subset of `b` is at most as long as `b`. -/
theorem length_le_of_sub : ∀ {a b : List Nat}, a.Nodup → Sub a b → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, b, ha, h => by
    have hx : x ∉ xs := (List.nodup_cons.mp ha).1
    have hxs : xs.Nodup := (List.nodup_cons.mp ha).2
    have hxb : x ∈ b := h x List.mem_cons_self
    have hsub : Sub xs (rm x b) := fun y hy =>
      mem_rm x y (fun (e : y = x) => hx (e ▸ hy)) b (h y (List.mem_cons_of_mem x hy))
    have ih := length_le_of_sub hxs hsub
    have hl := rm_length x b hxb
    simp only [List.length_cons]
    rw [← hl]
    exact Nat.succ_le_succ ih

/-- The mark part: equal kinds, and the exclusions of `s` are at most those of `n`. -/
theorem mark_part (s n : Leaf) (hw : Wf s)
    (hm : if s.star then n.star = true ∧ Sub s.markExcl n.markExcl else n.star = false ∧ n.concrete = s.concrete) :
    (if s.star then 0 else 1) = (if n.star then 0 else 1) ∧
    (if s.star then s.markExcl.length else 0) ≤ (if n.star then n.markExcl.length else 0) := by
  cases hs : s.star with
  | true =>
    rw [hs] at hm
    obtain ⟨hn, hsub⟩ := hm
    refine ⟨by simp [hn], ?_⟩
    simpa [hn] using length_le_of_sub hw.markNodup hsub
  | false =>
    rw [hs] at hm
    obtain ⟨hn, _⟩ := hm
    simp [hn]

/-- THEOREM 4. When `s` subsumes `n`, the key of `s` is at most the key of `n`. -/
theorem key_monotone (s n : Leaf) (hw : Wf s) (h : Subsumes s n) : LexLe (key s) (key n) := by
  obtain ⟨_, _, hm, ht⟩ := h
  obtain ⟨hmk, hme⟩ := mark_part s n hw hm
  unfold key LexLe
  cases hst : s.tail with
  | any =>
    rw [hst] at ht
    have hl := ht.length_le
    rcases Nat.lt_or_eq_of_le hl with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      cases hnt : n.tail <;> simp [rank, hw.anyEmpty hst, hmk, hme] <;> omega
  | anyTaint =>
    rw [hst] at ht
    obtain ⟨hnt, hp, hex⟩ := ht
    rcases Nat.lt_or_eq_of_le hp.length_le with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, Or.inr ⟨by simp [rank, hnt], ?_⟩⟩
      have hle := length_le_of_sub hw.exclNodup (hex heq.symm)
      rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
      · exact Or.inl hlt2
      · exact Or.inr ⟨heq2, Or.inr ⟨hmk, hme⟩⟩
  | star =>
    rw [hst] at ht
    obtain ⟨hnt, hp, hex⟩ := ht
    refine Or.inr ⟨by rw [hp], Or.inr ⟨by simp [rank, hnt], ?_⟩⟩
    have hle := length_le_of_sub hw.exclNodup hex
    rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
    · exact Or.inl hlt2
    · exact Or.inr ⟨heq2, Or.inr ⟨hmk, hme⟩⟩
  | exact =>
    rw [hst] at ht
    obtain ⟨hnt, hp, hex⟩ := ht
    refine Or.inr ⟨by rw [hp], Or.inr ⟨by simp [rank, hnt], ?_⟩⟩
    have hle := length_le_of_sub hw.exclNodup hex
    rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
    · exact Or.inl hlt2
    · exact Or.inr ⟨heq2, Or.inr ⟨hmk, hme⟩⟩

end Leaf

/-! ## 5. Vectors (checked by `decide`) -/
namespace Vec
/-- A coordinate: path, MUST tail bit, DEMAND layer bit. A MUST coordinate covers the coordinates below its
    path in its layer; a cover never crosses layers. -/
abbrev Coord := List Nat × Bool × Bool
def vcov (y x : Coord) : Bool := (y.2.2 == x.2.2) && ((y == x) || (y.2.1 && y.1.isPrefixOf x.1))
/-- The field bound with limit 1: a deeper coordinate becomes one DEMAND coordinate at its first accessor
    (the overflow part of `limitFacts`, ap/Limit.kt). -/
def lim (x : Coord) : List Coord := if x.1.length ≤ 1 then [x] else [(x.1.take 1, true, true)]
/-- General-first order: the shorter path first. -/
def vle (a b : Coord) : Bool := a.1.length ≤ b.1.length
/-- The vectors sort with an insertion sort (structural, so `decide` reduces it); for a total order without
    ties between different results it gives the same list as `mergeSort` (both are sorted permutations). -/
def ins (x : Coord) : List Coord → List Coord
  | [] => [x]
  | y :: ys => if vle x y then x :: y :: ys else y :: ins x ys
def isort : List Coord → List Coord
  | [] => []
  | x :: xs => ins x (isort xs)
/-- SO on the vectors. -/
def soV (post : Coord → List Coord) (store xs : List Coord) : List Coord := sent vcov store ((isort xs).flatMap post)
/-- K: a NORMAL MUST cover at the base; R: a NORMAL MUST result two fields below it. -/
def k : Coord := ([], true, false)
def r : Coord := ([1, 2], true, false)
/-- CURRENT sends the DEMAND image of R after the field bound, in both store orders. -/
example : currentPost vcov lim [] [[r], [k]] = [([1], true, true), ([], true, false)] := by decide
example : currentPost vcov lim [] [[k], [r]] = [([], true, false), ([1], true, true)] := by decide
/-- The removal batch (scratch store BEFORE the field bound) removes R, so its DEMAND image is lost. -/
def rbPost (store : List Coord) (xs : List Coord) : List Coord :=
  sent vcov store ((sent vcov [] (isort xs)).flatMap lim)
theorem rb_loses_demand_image : rbPost [] [r, k] = [([], true, false)] := by decide
/-- SO sends it, in both store orders, in one order. -/
example : soV lim [] [r, k] = [([], true, false), ([1], true, true)] := by decide
example : soV lim [] [k, r] = [([], true, false), ([1], true, true)] := by decide
/-- The Stirling-PDF lane (`ApSpec.ReplayBatch.Vec`): the cover `ret.MUST` and the deep MUST results. SO
    (no field bound) sends only the cover, in both store orders. -/
def rs : Coord := ([], true, false)
def rd : List Coord := [([1], true, false), ([2], true, false), ([3], true, false), ([4], true, false)]
example : soV (fun x => [x]) [] (rd ++ [rs]) = [([], true, false)] := by decide
example : soV (fun x => [x]) [] (rs :: rd) = [([], true, false)] := by decide
/-- Review of SO (part 4), `rootMayRenewal` run 5: CURRENT applies the entry record (deep result
    `var(1).f.f.MUST`, here `[1, 1]`) before the exit view (cover `var(1).MUST`, here `[]`) in EVERY launch (the
    structure of `replayPersistedSummaries`), so it sends both, and the deep result starts a second route. SO
    (global general-first) sends only the cover. SO-min keeps the structure, so it is CURRENT here. -/
def deep : Coord := ([1, 1], true, false)
def cover : Coord := ([], true, false)
example : currentPost vcov (fun x => [x]) [] [[deep], [cover]] = [deep, cover] := by decide
example : soV (fun x => [x]) [] [deep, cover] = [cover] := by decide
theorem so_drops_structural_route :
    soV (fun x => [x]) [] [deep, cover] ≠ currentPost vcov (fun x => [x]) [] [[deep], [cover]] := by decide
end Vec

#print axioms so_eq_current_one_row
#print axioms so_post_perm
#print axioms so_post_equiv_current
#print axioms so_post_perm_eq
#print axioms length_le_of_sub
#print axioms key_monotone
#print axioms somin_keeps_structure
#print axioms Vec.so_drops_structural_route
#print axioms Vec.rb_loses_demand_image

end ApSpec.SortOnly
