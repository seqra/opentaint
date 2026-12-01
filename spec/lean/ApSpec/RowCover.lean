/-
  ApSpec.RowCover — rules L1-C (row cover at the hand-off), L1-B (L1-C that keeps the rows backed by a forward
  NORMAL fact) and L1-W (L1-C on call cycles, ablation only) of l1/design.md part 2 (L1b).

  Model. One hand-off group (owner = method, block scope, exit port; one protection flag) is a finite
  list `s` of rows. `ge y x` reads "row y is at least as general as row x" (request-language entry
  cover and output-selector exit cover, driver/L1RowCover.kt). `ge` is a preorder. A row is dropped
  when another row of the group is STRICTLY more general (`ge y x ∧ ¬ ge x y`). The kept rows are
  `kept ge s`.

  PROVED here (no axioms beyond the core logic):
    * `mem_kept`: membership in the kept list depends only on the members of `s`, so the result does
      not depend on the arrival order or on duplicates (`kept_same_members`);
    * `exists_kept_above`: every row of the group has a kept row that is at least as general;
    * `kept_eq_nil_iff`: the kept list is empty iff the group is empty (the "no demand row" end test
      of an owner does not change);
    * `service_covered`: if the service of a row (its C2 emissions or its C5 outputs) is covered by
      the service of every more general row, every answer of a dropped row is covered by an answer
      of a kept row.
    * `kept_sub_keptB`, `exists_keptB_above`, `keptB_all_backed`, `keptB_mono`, `dropped_unbacked`:
      rule L1-B keeps every row L1-C keeps; every row has a kept row at least as general; L1-B changes
      nothing when every row is backed; more backing keeps more rows; a dropped row is dominated and
      not backed.
    * `keptW_acyclic` / `keptW_cyclic`: rule L1-W leaves every group off a call cycle unchanged and
      is L1-C on a call cycle.
  NOT PROVED (counterexample `exact_service_changes`): the kept rows give the SAME answers. A more
  general row gives coarser answers (first-field C2 emission, shallower C5 cut). The result gate is
  a measurement (l1/design.md §L1b-6).
-/
namespace RowCover

variable {R : Type}

/-- Strict domination, as a Bool test for a decidable preorder. -/
def gtB (ge : R → R → Bool) (y x : R) : Bool := ge y x && !ge x y

/-- A row is dropped when some row of the group strictly dominates it. -/
def dominated (ge : R → R → Bool) (s : List R) (x : R) : Bool := s.any (fun y => gtB ge y x)

def kept (ge : R → R → Bool) (s : List R) : List R := s.filter (fun x => !dominated ge s x)

theorem mem_kept (ge : R → R → Bool) (s : List R) (x : R) :
    x ∈ kept ge s ↔ x ∈ s ∧ ∀ y ∈ s, gtB ge y x = false := by
  unfold kept dominated
  simp [List.mem_filter, List.any_eq_true]

/-- Order and duplicate independence. -/
theorem kept_same_members (ge : R → R → Bool) (s t : List R) (h : ∀ z, z ∈ s ↔ z ∈ t) (x : R) :
    x ∈ kept ge s ↔ x ∈ kept ge t := by
  rw [mem_kept, mem_kept]
  constructor
  · intro ⟨hx, hy⟩; exact ⟨(h x).1 hx, fun y hyt => hy y ((h y).2 hyt)⟩
  · intro ⟨hx, hy⟩; exact ⟨(h x).2 hx, fun y hys => hy y ((h y).1 hys)⟩

/-- Rule L1-B: a dominated row stays when its forward-premise side is backed (`bk x = true`). -/
def keptB (bk : R → Bool) (ge : R → R → Bool) (s : List R) : List R :=
  s.filter (fun x => !dominated ge s x || bk x)

theorem mem_keptB (bk : R → Bool) (ge : R → R → Bool) (s : List R) (x : R) :
    x ∈ keptB bk ge s ↔ x ∈ s ∧ (dominated ge s x = false ∨ bk x = true) := by
  unfold keptB
  rw [List.mem_filter]
  cases dominated ge s x <;> cases bk x <;> simp

/-- L1-B keeps every row that L1-C keeps. -/
theorem kept_sub_keptB (bk : R → Bool) (ge : R → R → Bool) (s : List R) (x : R)
    (h : x ∈ kept ge s) : x ∈ keptB bk ge s := by
  unfold kept at h
  rw [List.mem_filter] at h
  rw [mem_keptB]
  refine ⟨h.1, Or.inl ?_⟩
  cases hd : dominated ge s x
  · rfl
  · rw [hd] at h; simp at h

/-- When every row is backed, L1-B keeps every row. -/
theorem keptB_all_backed (bk : R → Bool) (ge : R → R → Bool) (s : List R)
    (h : ∀ x ∈ s, bk x = true) : keptB bk ge s = s := by
  unfold keptB
  rw [List.filter_eq_self]
  intro x hx
  simp [h x hx]

/-- More backing keeps more rows (the backing record only grows over the runs). -/
theorem keptB_mono (bk bk' : R → Bool) (ge : R → R → Bool) (s : List R)
    (hb : ∀ x, bk x = true → bk' x = true) (x : R) (h : x ∈ keptB bk ge s) : x ∈ keptB bk' ge s := by
  rw [mem_keptB] at h ⊢
  rcases h with ⟨hx, hd | hb'⟩
  · exact ⟨hx, Or.inl hd⟩
  · exact ⟨hx, Or.inr (hb x hb')⟩

/-- A row that L1-B drops is dominated and not backed. -/
theorem dropped_unbacked (bk : R → Bool) (ge : R → R → Bool) (s : List R) (x : R)
    (hx : x ∈ s) (h : x ∉ keptB bk ge s) : bk x = false ∧ dominated ge s x = true := by
  rw [mem_keptB] at h
  cases hb : bk x <;> cases hd : dominated ge s x <;> simp_all

/-- A filter with a weaker predicate that misses one element of the list is strictly shorter. -/
theorem filter_length_lt (p q : R → Bool) (l : List R) (hpq : ∀ z, p z = true → q z = true)
    (a : R) (ha : a ∈ l) (hqa : q a = true) (hpa : p a = false) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    have hle : (l.filter p).length ≤ (l.filter q).length := by
      clear ih ha
      induction l with
      | nil => simp
      | cons c l ih2 =>
        by_cases hpc : p c = true
        · simp [List.filter_cons, hpc, hpq c hpc]; exact ih2
        · by_cases hqc : q c = true
          · simp [List.filter_cons, hpc, hqc]; omega
          · simp [List.filter_cons, hpc, hqc]; exact ih2
    rcases List.mem_cons.1 ha with h | h
    · subst h
      simp [hqa, hpa]; omega
    · have := ih h
      by_cases hpb : p b = true
      · simp [hpb, hpq b hpb]; omega
      · by_cases hqb : q b = true
        · simp [hpb, hqb]; omega
        · simp [hpb, hqb]; omega

section Preorder
variable (ge : R → R → Bool) (refl : ∀ x, ge x x = true)
  (trans : ∀ x y z, ge x y = true → ge y z = true → ge x z = true)

include refl trans in
/-- Every row of the group has a kept row that is at least as general. -/
theorem exists_kept_above (s : List R) :
    ∀ n, ∀ x ∈ s, (s.filter (fun y => gtB ge y x)).length ≤ n → ∃ y ∈ kept ge s, ge y x = true := by
  intro n
  induction n with
  | zero =>
    intro x hx hlen
    refine ⟨x, (mem_kept ge s x).2 ⟨hx, fun y hy => ?_⟩, refl x⟩
    cases hg : gtB ge y x with
    | false => rfl
    | true =>
      have : y ∈ s.filter (fun y => gtB ge y x) := List.mem_filter.2 ⟨hy, hg⟩
      have := List.length_pos_of_mem this
      omega
  | succ n ih =>
    intro x hx hlen
    by_cases hd : ∃ y ∈ s, gtB ge y x = true
    · obtain ⟨y, hy, hyx⟩ := hd
      have hyx' : ge y x = true ∧ ge x y = false := by
        unfold gtB at hyx; simp at hyx; exact hyx
      -- Rows strictly above y are strictly above x; y itself is above x but not above y.
      have hsub : ∀ z, gtB ge z y = true → gtB ge z x = true := by
        intro z hz
        unfold gtB at hz ⊢; simp at hz ⊢
        refine ⟨trans z y x hz.1 hyx'.1, ?_⟩
        cases hxz : ge x z with
        | false => rfl
        | true => have := trans y x z hyx'.1 hxz; rw [this] at hz; simp at hz
      have hlt := filter_length_lt (fun z => gtB ge z y) (fun z => gtB ge z x) s hsub y hy hyx
        (by unfold gtB; simp [refl y])
      obtain ⟨w, hw, hwy⟩ := ih y hy (by omega)
      exact ⟨w, hw, trans w y x hwy hyx'.1⟩
    · refine ⟨x, (mem_kept ge s x).2 ⟨hx, fun y hy => ?_⟩, refl x⟩
      cases hg : gtB ge y x with
      | false => rfl
      | true => exact absurd ⟨y, hy, hg⟩ hd

include refl trans in
theorem exists_kept_above' (s : List R) (x : R) (hx : x ∈ s) : ∃ y ∈ kept ge s, ge y x = true :=
  exists_kept_above ge refl trans s _ x hx (Nat.le_refl _)

include refl trans in
/-- The kept list is empty iff the group is empty. -/
theorem kept_eq_nil_iff (s : List R) : kept ge s = [] ↔ s = [] := by
  constructor
  · intro h
    cases s with
    | nil => rfl
    | cons x t =>
      obtain ⟨y, hy, _⟩ := exists_kept_above' ge refl trans (x :: t) x (List.mem_cons_self ..)
      rw [h] at hy; cases hy
  · intro h; subst h; rfl

include refl trans in
/-- Service cover: answers of every row are covered by answers of kept rows. -/
theorem service_covered {A : Type} (serves : R → A → Prop) (cov : A → A → Prop)
    (mono : ∀ x y, ge y x = true → ∀ a, serves x a → ∃ b, serves y b ∧ cov b a)
    (s : List R) (x : R) (hx : x ∈ s) (a : A) (ha : serves x a) :
    ∃ y ∈ kept ge s, ∃ b, serves y b ∧ cov b a := by
  obtain ⟨y, hy, hyx⟩ := exists_kept_above' ge refl trans s x hx
  obtain ⟨b, hb, hcov⟩ := mono x y hyx a ha
  exact ⟨y, hy, b, hb, hcov⟩

include refl trans in
/-- Under L1-B every row has a kept row that is at least as general. -/
theorem exists_keptB_above (bk : R → Bool) (s : List R) (x : R) (hx : x ∈ s) :
    ∃ y ∈ keptB bk ge s, ge y x = true := by
  obtain ⟨y, hy, hyx⟩ := exists_kept_above' ge refl trans s x hx
  exact ⟨y, kept_sub_keptB bk ge s y hy, hyx⟩

end Preorder

/-- Rule L1-W (ablation arm only, a call-graph condition): the cover acts only on a group whose method is
on a call cycle (`cyc = true`). -/
def keptW (cyc : Bool) (ge : R → R → Bool) (s : List R) : List R := if cyc then kept ge s else s

/-- An owner that is not on a call cycle keeps every row (native refinement and requirement AC unchanged). -/
theorem keptW_acyclic (ge : R → R → Bool) (s : List R) : keptW false ge s = s := rfl

/-- On a call cycle, L1-W is L1-C. -/
theorem keptW_cyclic (ge : R → R → Bool) (s : List R) : keptW true ge s = kept ge s := rfl

/-- Counterexample: the kept rows do not give the same answers. Rows are path depths of one exit;
a more general row is a shallower one (`ge y x := y ≤ x`), and the C5 cut of a row of depth `d`
keeps `d + 1` fields. The dropped deeper row is the only one that keeps 3 fields. -/
theorem exact_service_changes :
    let ge : Nat → Nat → Bool := fun y x => decide (y ≤ x)
    let cut : Nat → Nat := fun d => d + 1
    (kept ge [1, 2]).map cut ≠ [1, 2].map cut := by
  decide

end RowCover

#print axioms RowCover.kept_same_members
#print axioms RowCover.exists_kept_above'
#print axioms RowCover.kept_eq_nil_iff
#print axioms RowCover.service_covered
#print axioms RowCover.exact_service_changes
#print axioms RowCover.keptW_acyclic
#print axioms RowCover.kept_sub_keptB
#print axioms RowCover.exists_keptB_above
#print axioms RowCover.keptB_all_backed
#print axioms RowCover.keptB_mono
#print axioms RowCover.dropped_unbacked
