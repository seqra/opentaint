import Std

/-! Exact delivery at one point for one selected header. An atom includes the full path
and the mark. Lists represent finite sets. A step records the raw offer and the visible
projection *after* the existing store call, even when either is empty. The selected
ordinary delta is the exact difference of successive projections. -/

namespace ApSpec.PointDelivery

variable {α : Type} [DecidableEq α]

def unique : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

@[simp] theorem mem_unique (x : α) (xs : List α) : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · simp [unique, h, ih]
      exact fun he => he ▸ h
    · simp [unique, h, ih]

theorem unique_nodup (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [unique, h, ih]

theorem unique_id {xs : List α} (h : xs.Nodup) : unique xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    simp [unique, hn, ih ht]

def diff (xs ys : List α) : List α := xs.filter fun x => decide (x ∉ ys)

@[simp] theorem mem_diff (x : α) (xs ys : List α) :
    x ∈ diff xs ys ↔ x ∈ xs ∧ x ∉ ys := by simp [diff]

structure Step (α : Type) where
  raw : List α
  after : List α
  deriving Repr, DecidableEq

structure Delta (α : Type) where
  ordinary : List α
  extra : List α
  deriving Repr, DecidableEq

def Delta.sent (d : Delta α) := d.ordinary ++ d.extra

def Step.fresh (s : Step α) (old : List α) := diff s.after old

/-- The full history is independent of the visible store. -/
def supplement (old seen : List α) (s : Step α) :=
  diff (unique s.raw) (seen ++ s.fresh old)

def remember (old seen : List α) (s : Step α) :=
  unique (seen ++ s.fresh old ++ s.raw)

def reference (old seen : List α) : List (Step α) → List (Delta α)
  | [] => []
  | s :: ss => ⟨s.fresh old, supplement old seen s⟩ :: reference s.after (remember old seen s) ss

/-- Keep only the history absent from the current store. Test the offered atoms
against both visible images. Keep atoms that left the old image, even on a call
that does not add a supplement. -/
def missing (old hidden : List α) (s : Step α) :=
  diff (diff (unique s.raw) s.after) (old ++ hidden)

def retire (old hidden : List α) (s : Step α) :=
  diff (unique (hidden ++ diff old s.after ++ missing old hidden s)) s.after

def sparse (old hidden : List α) : List (Step α) → List (Delta α)
  | [] => []
  | s :: ss => ⟨s.fresh old, missing old hidden s⟩ :: sparse s.after (retire old hidden s) ss

def Represents (old hidden seen : List α) : Prop :=
  ∀ x, x ∈ seen ↔ x ∈ old ∨ x ∈ hidden

theorem same_extra {old hidden seen : List α} (h : Represents old hidden seen) (s : Step α) :
    missing old hidden s = supplement old seen s := by
  unfold missing supplement diff
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  by_cases ho : x ∈ old <;> simp [Step.fresh, h x, ho, and_comm]

theorem retire_correct {old hidden seen : List α} (h : Represents old hidden seen) (s : Step α) :
    Represents s.after (retire old hidden s) (remember old seen s) ∧
    (retire old hidden s).Nodup ∧ ∀ x ∈ retire old hidden s, x ∉ s.after := by
  refine ⟨?_, (unique_nodup _).filter _, fun x hx => (mem_diff _ _ _).mp hx |>.2⟩
  intro x
  by_cases ha : x ∈ s.after <;> by_cases ho : x ∈ old <;> by_cases hh : x ∈ hidden <;>
    simp [remember, retire, missing, Step.fresh, h x, ha, ho, hh]

/-- Equality of every delta, including order and repetitions of the ordinary part. -/
theorem sparse_eq {old hidden seen : List α} (h : Represents old hidden seen) (ss : List (Step α)) :
    sparse old hidden ss = reference old seen ss := by
  induction ss generalizing old hidden seen with
  | nil => rfl
  | cons s ss ih => rw [sparse, reference, same_extra h, ih (retire_correct h s).1]

def run (ss : List (Step α)) := sparse [] [] ss

theorem run_eq (ss : List (Step α)) : run ss = reference [] [] ss :=
  sparse_eq (by intro x; simp) ss

/-- All raw inputs and ordinary deltas in this trace, independent of delivery. -/
def required (old : List α) : List (Step α) → List α
  | [] => []
  | s :: ss => s.raw ++ s.fresh old ++ required s.after ss

theorem history_step (x : α) (old seen : List α) (s : Step α) :
    x ∈ seen ∨ x ∈ s.fresh old ++ supplement old seen s ↔ x ∈ remember old seen s := by
  by_cases hs : x ∈ seen <;> by_cases hf : x ∈ s.fresh old <;>
    simp [remember, supplement, hs, hf]

theorem history (x : α) (old seen : List α) (ss : List (Step α)) :
    x ∈ seen ∨ x ∈ (reference old seen ss).flatMap Delta.sent ↔ x ∈ seen ∨ x ∈ required old ss := by
  induction ss generalizing old seen with
  | nil => simp [reference, required]
  | cons s ss ih =>
    simp only [reference, required, List.flatMap_cons, List.mem_append, Delta.sent]
    rw [← or_assoc, ← List.mem_append, history_step, ih]
    simp only [remember, mem_unique, List.mem_append, or_left_comm, or_comm]

theorem support (x : α) (ss : List (Step α)) :
    x ∈ (run ss).flatMap Delta.sent ↔ x ∈ required [] ss := by
  rw [run_eq]
  simpa using history x [] [] ss

theorem extras_from_raw (x : α) (old seen : List α) (ss : List (Step α)) :
    x ∈ (reference old seen ss).flatMap Delta.extra → x ∈ ss.flatMap Step.raw ∧ x ∉ seen := by
  induction ss generalizing old seen with
  | nil => simp [reference]
  | cons s ss ih =>
    rw [reference, List.flatMap_cons, List.mem_append, List.flatMap_cons, List.mem_append]
    rintro (he | ht)
    · simp [supplement] at he
      exact ⟨Or.inl he.1, he.2.1⟩
    · obtain ⟨hr, hn⟩ := ih _ _ ht
      exact ⟨Or.inr hr, fun hs => hn (by simp [remember, hs])⟩

theorem extra_once (old seen : List α) (ss : List (Step α)) :
    ((reference old seen ss).flatMap Delta.extra).Nodup := by
  induction ss generalizing old seen with
  | nil => exact List.nodup_nil
  | cons s ss ih =>
    rw [reference, List.flatMap_cons, List.nodup_append]
    refine ⟨(unique_nodup _).filter _, ih _ _, ?_⟩
    rintro x hx y hy rfl
    have hr := (mem_unique _ _).mp ((mem_diff _ _ _).mp hx).1
    exact (extras_from_raw _ _ _ _ hy).2 (by simp [remember, hr])

/-- Constructive counting. Remove the head of the sublist from the upper bound. -/
private theorem shorter {x : α} {ys : List α} (hx : x ∈ ys) :
    (diff ys [x]).length < ys.length := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : y = x
    · simp only [diff, List.filter_cons, h, List.mem_singleton, not_true_eq_false,
        decide_false, Bool.false_eq_true, if_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hlt := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))
      simpa [diff, h] using Nat.succ_lt_succ hlt

private theorem count_subset {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hs : xs ⊆ diff ys [x] := by
      intro y hy
      exact (mem_diff _ _ _).mpr ⟨sub (List.mem_cons_of_mem _ hy),
        fun he => hn ((List.mem_singleton.mp he) ▸ hy)⟩
    exact Nat.lt_of_le_of_lt (ih ht hs) (shorter (sub (List.mem_cons_self ..)))

theorem work_bound (ss : List (Step α)) (fanout : Nat) :
    ((run ss).flatMap Delta.extra).length * fanout ≤ (unique (ss.flatMap Step.raw)).length * fanout := by
  rw [run_eq]
  apply Nat.mul_le_mul_right
  apply count_subset (extra_once _ _ _)
  exact fun {x} hx => (mem_unique _ _).mpr (extras_from_raw x _ _ _ hx).1

/-- Number of extra history entries for n distinct siblings that all stay visible.
The ordinary tree is common to both implementations. -/
theorem sibling_space (n : Nat) :
    let s : Step Nat := ⟨List.range n, List.range n⟩
    (remember [] [] s).length = n ∧ (retire [] [] s).length = 0 := by
  dsimp only
  have nd : (List.range n).Nodup := by
    induction n with
    | zero => exact List.nodup_nil
    | succ k ih =>
      rw [List.range_succ, List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact Nat.ne_of_lt (List.mem_range.mp hx)
  have he : diff (List.range n) (List.range n) = [] := by
    cases eq : diff (List.range n) (List.range n) with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ diff (List.range n) (List.range n) := eq.symm ▸ (List.mem_cons_self ..)
      exact False.elim ((mem_diff _ _ _ |>.mp hx).2 (mem_diff _ _ _ |>.mp hx).1)
  have hd : diff (List.range n) [] = List.range n := by simp [diff]
  have hu : ∀ xs : List Nat, unique (xs ++ xs) = unique xs := by
    suffices ∀ xs ys : List Nat, xs ⊆ ys → unique (xs ++ ys) = unique ys from
      fun xs => this xs xs (List.Subset.refl _)
    intro xs ys
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      have hxy := h (List.mem_cons_self ..)
      have ht : xs ⊆ ys := fun _ hx => h (List.mem_cons_of_mem _ hx)
      simp [unique, hxy, ih ht]
  simp only [remember, retire, missing, Step.fresh, hd, hu, unique_id nd, he,
    List.nil_append, List.length_range]
  exact ⟨trivial, rfl⟩

/-- A store that only selects from old and offered atoms. This condition is local
to the projection. A kind join can violate it. -/
def Selects (old : List α) : List (Step α) → Prop
  | [] => True
  | s :: ss => s.after ⊆ old ++ s.raw ∧ Selects s.after ss

theorem raw_required (x : α) (old : List α) (ss : List (Step α)) (h : Selects old ss) :
    x ∈ required old ss ↔ x ∈ ss.flatMap Step.raw := by
  induction ss generalizing old with
  | nil => simp [required]
  | cons s ss ih =>
    obtain ⟨hs, ht⟩ := h
    simp only [required, List.mem_append, List.flatMap_cons, ih _ ht, Step.fresh, mem_diff]
    have lift : x ∈ s.after ∧ x ∉ old → x ∈ s.raw :=
      fun hx => (List.mem_append.mp (hs hx.1)).resolve_left hx.2
    exact ⟨fun h => h.imp_left (fun hu => hu.elim id lift), fun h => h.imp_left Or.inl⟩

theorem exact_delivery (x : α) {ss : List (Step α)} (h : Selects [] ss) :
    x ∈ (run ss).flatMap Delta.sent ↔ x ∈ ss.flatMap Step.raw :=
  (support x ss).trans (raw_required x [] ss h)

theorem repartition {xs ys : List (Step α)} (hx : Selects [] xs) (hy : Selects [] ys)
    (same : ∀ x, x ∈ xs.flatMap Step.raw ↔ x ∈ ys.flatMap Step.raw) (x : α) :
    x ∈ (run xs).flatMap Delta.sent ↔ x ∈ (run ys).flatMap Delta.sent :=
  (exact_delivery x hx).trans ((same x).trans (exact_delivery x hy).symm)

end ApSpec.PointDelivery
