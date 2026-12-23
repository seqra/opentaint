import ApSpec.GroupingPublication

/-! FLOW notifications at one publication index. K identifies the entire premise,
H the complete group key, and P a full output path. Inputs are the eligible rows
before and after a batch and the existing output stream. Eligibility and routing
are separate from the delta calculation. A row id is bookkeeping only. -/

namespace ApSpec.FlowPublication

open FlowGroupInc FlowGroupImpl GroupingPublication

variable {K P H : Type}
abbrev View (K P H : Type) := K → List (Row P H)
abbrev Packet (K P H : Type) := K × Row P H

variable [DecidableEq K] [DecidableEq P] [DecidableEq H]

/-- Scalar reference. Keep each final row in place, remove old and already
sent positions, drop empty packets. -/
def scalar (old : List (Row P H)) (r : Row P H) : Option (Row P H) :=
  let ps := r.pos.filter fun p => decide ((r.hdr,p) ∉ atoms old)
  if ps.isEmpty then none else some {r with pos := ps}

theorem scalar_eq (old : List (Row P H)) (r : Row P H) :
    scalar old r = deltaRow id old r := by
  have eq : r.pos.filter (fun p => decide ((r.hdr,p) ∉ atoms old)) =
      r.pos.filter (fun p =>
        !((old.filter (fun o => decide (o.hdr = r.hdr))).any (fun o => decide (p ∈ o.pos)))) := by
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp [atoms]
    exact ⟨fun h o ho he hp => h o ho hp he, fun h o ho hp he => h o ho he hp⟩
  simp only [scalar, deltaRow, id_eq, eq]

theorem decode (old now : List (Row P H)) :
    atoms (delta id old now) =
      (atoms now).filter (fun a => decide (a ∉ atoms old)) := by
  induction now with
  | nil => rfl
  | cons r rs ih =>
    change atoms (List.filterMap (deltaRow id old) (r :: rs)) = _
    rw [List.filterMap_cons, ← scalar_eq]
    have step : atoms (r :: rs) = r.pos.map (fun p => (r.hdr,p)) ++ atoms rs := rfl
    rw [step, List.filter_append, List.filter_map, ← ih]
    simp only [scalar, Function.comp_def]
    cases r.pos.filter (fun p => decide ((r.hdr,p) ∉ atoms old)) with
    | nil => rfl
    | cons => rfl

/-- The suffix cannot insert a duplicate or invert the order of paths. -/
theorem ordered (old now : List (Row P H)) :
    (atoms (delta id old now)).Sublist (atoms now) := by
  rw [decode]
  exact List.filter_sublist

theorem once (old now : List (Row P H)) (h : (atoms now).Nodup) :
    (atoms (delta id old now)).Nodup := h.sublist (ordered old now)

def rowsAt (k : K) (packets : List (Packet K P H)) : List (Row P H) :=
  packets.filterMap fun (j,r) => if j = k then some r else none

def missing (k : K) (before final : View K P H) (sent : List (Packet K P H)) :=
  delta id (before k ++ rowsAt k sent) (final k)

theorem mem_missing (k : K) (before final : View K P H) (sent : List (Packet K P H)) (a : H × P) :
    a ∈ atoms (missing k before final sent) ↔
      a ∈ atoms (final k) ∧ a ∉ atoms (before k) ∧ a ∉ atoms (rowsAt k sent) := by
  rw [missing, decode]
  simp [atoms]

/-- keys is a duplicate-free traversal of the finite support, in the order
specified for the endpoint. The old stream is an exact prefix. -/
def reference (keys : List K) (before final : View K P H) (sent : List (Packet K P H)) :=
  sent ++ keys.flatMap fun k =>
    ((final k).filterMap (scalar (before k ++ rowsAt k sent))).map (Prod.mk k)

def extra (keys : List K) (before final : View K P H) (sent : List (Packet K P H)) :=
  keys.flatMap fun k => (missing k before final sent).map (Prod.mk k)

theorem reference_eq (keys : List K) (before final : View K P H) (sent : List (Packet K P H)) :
    reference keys before final sent = sent ++ extra keys before final sent := by
  simp only [reference, extra, missing, delta, funext (scalar_eq _)]

omit [DecidableEq P] [DecidableEq H] in
theorem rows_append (k : K) (xs ys : List (Packet K P H)) :
    rowsAt k (xs ++ ys) = rowsAt k xs ++ rowsAt k ys := by
  simp [rowsAt]

theorem rows_extra (k : K) (keys : List K) (before final : View K P H)
    (sent : List (Packet K P H)) (nd : keys.Nodup) :
    rowsAt k (extra keys before final sent) =
      if k ∈ keys then missing k before final sent else [] := by
  induction keys with
  | nil => simp [extra, rowsAt]
  | cons j js ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp nd
    change rowsAt k (((missing j before final sent).map (Prod.mk j)) ++ extra js before final sent) = _
    rw [rows_append, ih hn]
    by_cases h : j = k
    · subst j
      simp [rowsAt, hne, Function.comp_def]
    · simp [rowsAt, h, Ne.symm h]

theorem delivered (k : K) (keys : List K) (before final : View K P H)
    (sent : List (Packet K P H)) (nd : keys.Nodup) (hk : k ∈ keys) (a : H × P) :
    a ∈ atoms (rowsAt k (reference keys before final sent)) ↔
      a ∈ atoms (rowsAt k sent) ∨ (a ∈ atoms (final k) ∧ a ∉ atoms (before k)) := by
  rw [reference_eq, rows_append, rows_extra k keys before final sent nd, if_pos hk]
  rw [show ∀ x y : List (Row P H), atoms (x ++ y) = atoms x ++ atoms y from
    fun _ _ => List.flatMap_append, List.mem_append, mem_missing]
  by_cases h : a ∈ atoms (rowsAt k sent) <;> simp [h]

/-- For an existing reader, a previously available member may already
have been consumed. Compare the union with replay on the final basis.
Removed historical events are never retracted. -/
theorem live_replay (k : K) (keys : List K) (before final : View K P H)
    (sent : List (Packet K P H)) (nd : keys.Nodup) (hk : k ∈ keys)
    (accept : H × P → Bool) (a : H × P) :
    (a ∈ atoms (final k) ∧ accept a = true ∧
      (a ∈ atoms (before k) ∨ a ∈ atoms (rowsAt k (reference keys before final sent)))) ↔
      (a ∈ atoms (final k) ∧ accept a = true) := by
  rw [delivered k keys before final sent nd hk]
  refine ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,?_⟩⟩
  by_cases old : a ∈ atoms (before k)
  · exact .inl old
  · exact .inr (.inr ⟨h.1,old⟩)

/-- The caller can carry this invariant from one completed batch to
the next. The log represents observations, not required runtime state. -/
theorem history (k : K) (keys : List K) (before final : View K P H)
    (sent : List (Packet K P H)) (nd : keys.Nodup) (hk : k ∈ keys)
    (accept : H × P → Bool) (seen : List (H × P))
    (prior : ∀ a ∈ atoms (before k), accept a = true → a ∈ seen) :
    let added := (atoms (rowsAt k (reference keys before final sent))).filter accept
    ∀ a ∈ atoms (final k), accept a = true → a ∈ seen ++ added := by
  intro added a ha ok
  have h := (live_replay k keys before final sent nd hk accept a).mpr ⟨ha,ok⟩
  apply List.mem_append.mpr
  exact h.2.2.elim (fun old => .inl (prior a old ok))
    (fun fresh => .inr (List.mem_filter.mpr ⟨fresh,ok⟩))

/-- The extra events are always eligible. The existing final-membership
filter is responsible for this invariant on the original prefix. -/
theorem sound (k : K) (keys : List K) (before final : View K P H)
    (sent : List (Packet K P H)) (nd : keys.Nodup) (hk : k ∈ keys) (a : H × P)
    (valid : a ∈ atoms (rowsAt k sent) → a ∈ atoms (final k)) :
    a ∈ atoms (rowsAt k (reference keys before final sent)) → a ∈ atoms (final k) := by
  rw [delivered k keys before final sent nd hk]
  exact fun h => h.elim valid And.left

/-- Only keys where a new member can appear require a comparison. -/
def Frame (watch : K → Bool) (before final : View K P H) : Prop :=
  ∀ k, watch k = false → ∀ a, a ∈ atoms (final k) → a ∈ atoms (before k)

/-- Constructive forms of the empty-list tests used in the refinement. -/
theorem nil_of_absent {α : Type} {xs : List α} (h : ∀ a ∈ xs, False) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a xs => exact (h a (List.mem_cons_self ..)).elim

theorem filter_none {α : Type} {xs : List α} {f : α → Bool}
    (h : ∀ a ∈ xs, f a ≠ true) : xs.filter f = [] := by
  apply nil_of_absent
  intro a ha
  exact h a (List.mem_filter.mp ha).1 (List.mem_filter.mp ha).2

theorem no_extra (k : K) (before final : View K P H) (sent : List (Packet K P H))
    (covered : ∀ a, a ∈ atoms (final k) → a ∈ atoms (before k) ∨ a ∈ atoms (rowsAt k sent)) :
    missing k before final sent = [] := by
  unfold missing delta
  apply FlowGroupImpl.filterMap_none
  intro r hr
  rw [← scalar_eq]
  have no : r.pos.filter (fun p => decide ((r.hdr,p) ∉ atoms (before k ++ rowsAt k sent))) = [] := by
    apply filter_none
    intro p hp
    have present : (r.hdr,p) ∈ atoms (before k ++ rowsAt k sent) := by
      unfold atoms
      rw [List.flatMap_append, List.mem_append]
      exact covered _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨p,hp,rfl⟩⟩)
    simp [present]
  simp only [scalar, no]
  rfl

/-- Sparse refinement. The observation here is equality of ordered packets,
including ids, boundaries and repeated packets in the original prefix. -/
def sparse (keys : List K) (watch : K → Bool) (before final : View K P H)
    (sent : List (Packet K P H)) :=
  sent ++ extra (keys.filter watch) before final sent

theorem sparse_eq (keys : List K) (watch : K → Bool) (before final : View K P H)
    (sent : List (Packet K P H)) (frame : Frame watch before final) :
    sparse keys watch before final sent = reference keys before final sent := by
  rw [sparse, reference_eq]
  congr 1
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    cases h : watch k with
    | true =>
      simp only [List.filter_cons, h, ↓reduceIte, extra, List.flatMap_cons] at ih ⊢
      rw [ih]
    | false =>
      have empty := no_extra k before final sent (fun a ha => .inl (frame k h a ha))
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, extra, List.flatMap_cons,
        empty, List.map_nil, List.nil_append] at ih ⊢
      exact ih

end ApSpec.FlowPublication
