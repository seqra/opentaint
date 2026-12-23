import ApSpec.FlowPublicationIndex

/-! Pre-batch collection. The two sets are modeled by membership in
lists. The output list is ordered. Directory reads have no side effects. -/

namespace ApSpec.FlowPublication.Collect

open Index PointDelivery

/-- Left-to-right insertion in the identity set. Emit only on first insert. -/
def scan (seen : List Key) : List Key → List Key
  | [] => []
  | k :: ks => if k ∈ seen then scan seen ks else k :: scan (k :: seen) ks

theorem unique_snoc (xs : List Key) (x : Key) :
    unique (xs ++ [x]) = (unique xs).filter (fun k => decide (k ≠ x)) ++ [x] := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      by_cases hy : x ∈ ys <;> simp [unique, ih, hy]
    · by_cases hy : y ∈ ys <;> simp [unique, ih, h, hy]

theorem first_cons (x : Key) (xs : List Key) :
    firstOnly (x :: xs) = x :: (firstOnly xs).filter (fun k => decide (k ≠ x)) := by
  simp [firstOnly, unique_snoc, List.filter_reverse]

theorem scan_eq (seen xs : List Key) :
    scan seen xs = (firstOnly xs).filter (fun k => decide (k ∉ seen)) := by
  induction xs generalizing seen with
  | nil => simp [scan, firstOnly, unique]
  | cons x xs ih =>
    rw [scan, first_cons, List.filter_cons, List.filter_filter]
    by_cases h : x ∈ seen
    · simp only [h, ↓reduceIte, ih, decide_not, decide_true, Bool.not_true, Bool.false_eq_true]
      apply List.filter_congr
      intro k _
      by_cases e : k = x
      · subst k
        simp [h]
      · simp [e]
    · simp only [h, ↓reduceIte, ih, decide_not, decide_false, Bool.not_false]
      congr 1
      apply List.filter_congr
      intro k _
      apply Bool.eq_iff_iff.mpr
      simp [and_comm]

theorem scan_empty (xs : List Key) : scan [] xs = firstOnly xs := by
  rw [scan_eq]
  simp

/-- Directory queries after repeated inputs are redundant, even when
their original bucket intersected several others. -/
def bucket (lookup : Key → List Key) (i : Key) := i :: lookup i

def plan (lookup : Key → List Key) (writes : List Key) :=
  scan [] ((scan [] writes).flatMap (bucket lookup))

theorem scan_congr (xs a b : List Key) (h : ∀ k, k ∈ a ↔ k ∈ b) :
    scan a xs = scan b xs := by
  rw [scan_eq, scan_eq]
  apply List.filter_congr
  intro k _
  simp [h]

theorem scan_append (xs ys seen : List Key) :
    scan seen (xs ++ ys) = scan seen xs ++ scan (xs ++ seen) ys := by
  induction xs generalizing seen with
  | nil => simp [scan]
  | cons x xs ih =>
    by_cases hx : x ∈ seen
    · simp only [List.cons_append, scan, hx, ↓reduceIte, ih]
      congr 1
      apply scan_congr
      intro k
      simp only [List.mem_cons, List.mem_append]
      exact ⟨fun h => .inr h, fun h => h.elim (fun e => .inr (e.symm ▸ hx)) id⟩
    · simp only [List.cons_append, scan, hx, ↓reduceIte, ih, List.cons_append]
      congr 2
      apply scan_congr
      intro k
      simp only [List.mem_cons, List.mem_append]
      exact ⟨fun h => h.elim (fun l => .inr (.inl l))
        (fun r => r.elim Or.inl (fun w => .inr (.inr w))),
        fun h => h.elim (fun l => .inr (.inl l))
        (fun r => r.elim Or.inl (fun w => .inr (.inr w)))⟩

theorem scan_absorbed (seen xs : List Key) (h : ∀ k ∈ xs, k ∈ seen) : scan seen xs = [] := by
  rw [scan_eq]
  apply filter_none
  intro k hk
  have hm : k ∈ xs := by simpa [firstOnly] using hk
  simp [h k hm]

theorem skip_repeated (b : Key → List Key) (writes queried seen : List Key)
    (inv : ∀ i ∈ queried, ∀ k ∈ b i, k ∈ seen) :
    scan seen ((scan queried writes).flatMap b) = scan seen (writes.flatMap b) := by
  induction writes generalizing queried seen with
  | nil => rfl
  | cons i rest ih =>
    by_cases hi : i ∈ queried
    · rw [scan, if_pos hi, List.flatMap_cons, scan_append, scan_absorbed _ _ (inv i hi),
        List.nil_append, ih queried seen inv]
      apply scan_congr
      intro k
      rw [List.mem_append]
      exact ⟨Or.inr, fun h => h.elim (inv i hi k) id⟩
    · rw [scan, if_neg hi, List.flatMap_cons, List.flatMap_cons, scan_append, scan_append (b i) (rest.flatMap b)]
      congr 1
      apply ih
      intro j hj k hk
      rw [List.mem_append]
      rcases List.mem_cons.mp hj with e | old
      · exact .inl (e ▸ hk)
      · exact .inr (inv j old k hk)

theorem plan_eq (lookup : Key → List Key) (writes : List Key) :
    plan lookup writes = visit lookup writes := by
  rw [plan, skip_repeated _ _ _ _ (by simp), scan_empty]
  rfl

theorem query_count (writes : List Key) :
    (scan [] writes).Nodup ∧ ∀ k, k ∈ scan [] writes ↔ k ∈ writes := by
  rw [scan_empty]
  refine ⟨?_, by simp [firstOnly]⟩
  unfold firstOnly List.Nodup
  rw [List.pairwise_reverse]
  exact List.Pairwise.imp (fun h => Ne.symm h) (unique_nodup _)

end ApSpec.FlowPublication.Collect
