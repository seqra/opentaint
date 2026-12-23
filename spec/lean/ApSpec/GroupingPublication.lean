import ApSpec.FocusedFlowGroup

/-! A single B4 batch from PassGroupingSiblingTest. Fix one premise, base,
DEMAND layer, RW ANY kind and empty field exclusion. Keep full mark
exclusions. The common path prefix is suppressed. Row ids only distinguish
objects during a pass. No MUST, kind change or aligned NORMAL rule applies. -/

namespace ApSpec.GroupingPublication

open FlowGroupInc FlowGroupImpl FocusedFlowGroup.Concrete

def f : P := [1]
def g : P := [2]
def fg := [f,g]
def t := rw [1]
def u := rw [2]
def plain := rw []

/-- Equal header has priority over equal root. In these traces roots are
in field order, so list equality suffices. Each restart removes one row. -/
def insertAux : Nat → List R → R → List R
  | 0, rows, x => rows ++ [x]
  | n + 1, rows, x =>
    if rows.any (fun y => decide (y.hdr = x.hdr)) then
      rows.map fun y => if y.hdr = x.hdr then
        { x with pos := y.pos ++ newPos rows x } else y
    else match rows.find? (fun y => decide (y.pos = x.pos)) with
    | none => rows ++ [x]
    | some y => insertAux n (rows.erase y) { x with hdr := jh x.hdr y.hdr }

/-- On these offers no incoming position has a covering row of a
different header before insertion. The full pass removes old covered
positions. All surviving headers are RW, hence kindJoin skips every pair. -/
def add (rows : List R) (x : R) : List R :=
  passC (insertAux rows.length rows x)

def rebuild (rows : List R) := rows.foldl add []

section
variable {Pos H : Type} [DecidableEq Pos] [DecidableEq H]

def atoms (rows : List (Row Pos H)) : List (H × Pos) :=
  rows.flatMap fun r => r.pos.map fun p => (r.hdr, p)

/-- The existing FLOW delta includes every position new under its header. -/
theorem fresh (a : H × Pos) (prev rows : List (Row Pos H))
    (now : a ∈ atoms rows) (old : a ∉ atoms prev) :
    a ∈ atoms (delta id prev rows) := by
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp now
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  let ps := r.pos.filter fun q =>
    !((prev.filter (fun o => decide (o.hdr = r.hdr))).any (fun o => decide (q ∈ o.pos)))
  have h : p ∈ ps := by
    refine List.mem_filter.mpr ⟨hp, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_filter, decide_eq_true_eq]
    intro o ho hmem
    apply old
    exact List.mem_flatMap.mpr ⟨o, ho.1, List.mem_map.mpr ⟨p, hmem, by rw [ho.2]⟩⟩
  have hn : ps.isEmpty = false := by
    cases e : ps with
    | nil => rw [e] at h; contradiction
    | cons => rfl
  refine List.mem_flatMap.mpr ⟨{r with pos := ps}, ?_, List.mem_map.mpr ⟨p,h,rfl⟩⟩
  refine List.mem_filterMap.mpr ⟨r, hr, ?_⟩
  change (if ps.isEmpty then none else some {r with pos := ps}) = _
  rw [hn]
  rfl

end

abbrev Atom := Hd × P
abbrev Batch := List R × List R

/-- Compare the delta before and after the authoritative rebuild.
Only the publication store rebuilds in this model. -/
def step (compact late : Bool) (state : Batch) (x : R) : Batch :=
  let now := add state.1 x
  let final := if compact then rebuild now else now
  (final, state.2 ++ delta id state.1 (if late then final else now))

def process (compact late : Bool) (offers : List R) : Batch :=
  offers.foldl (step compact late) ([], [])

def deliver (late : Bool) (offers : List R) : List Atom :=
  let (rows, pending) := process true late offers
  (atoms pending).filter fun a => decide (a ∈ atoms rows)

def direct : List R := [⟨1,u,[f]⟩, ⟨2,t,[f]⟩, ⟨3,t,[g]⟩, ⟨4,u,[g]⟩]
def packed : List R := [⟨1,u,[f]⟩, ⟨2,t,fg⟩, ⟨4,u,[g]⟩]

/-- At the producer grouping preserves every annotated position.
At the point the two histories already have different headers. -/
theorem point :
    atoms direct = atoms packed ∧ below f g = false ∧ below g f = false ∧
    atoms (process false false direct).2 = [(u,f),(plain,f),(t,g),(plain,g)] ∧
    atoms (process false false packed).2 = atoms packed ∧
    atoms (process false false packed).1 = [(u,f),(u,g),(t,f),(t,g)] := by decide

/-- Recorded arrival order at the summary boundary. The singletons at
the point reach this boundary with the middle two deltas interchanged. -/
def directBatch : List R :=
  match (process false false direct).2 with
  | [a,b,c,d] => [a,c,b,d]
  | rows => rows
def packedBatch := (process false false packed).2
def finalAtoms : List Atom := [(plain,f),(plain,g)]

theorem rebuild_changes_header :
    atoms directBatch = [(u,f),(t,g),(plain,f),(plain,g)] ∧
    packedBatch = packed ∧
    atoms (process true false directBatch).1 = finalAtoms ∧
    atoms (process true false packed).1 = finalAtoms ∧
    atoms (process true false packed).2 = atoms packed ∧
    deliver false directBatch = finalAtoms ∧ deliver false packed = [] ∧
    deliver true directBatch = finalAtoms ∧ deliver true packed = finalAtoms := by decide

/-- After a late delta every surviving member is either old or pending.
This holds for an arbitrary sequence of updates, even if a member leaves
the basis and returns under another header. -/
theorem pending (a : Atom) (offers : List R) (state : Batch)
    (h : a ∉ atoms state.1 ∨ a ∈ atoms state.2) :
    let result := offers.foldl (step true true) state
    a ∈ atoms result.1 → a ∈ atoms result.2 := by
  induction offers generalizing state with
  | nil =>
    intro result ha
    exact h.resolve_left (fun hn => hn ha)
  | cons x tail ih =>
    apply ih (step true true state x)
    by_cases hn : a ∈ atoms (step true true state x).1
    · right
      simp only [step, atoms, List.flatMap_append, List.mem_append]
      exact h.elim (fun hold => .inr (fresh a state.1 (rebuild (add state.1 x)) hn hold)) Or.inl
    · exact .inl hn

/-- With an empty initial basis the final filter retains exactly the
members of the final basis. Order and multiplicity are outside this law. -/
theorem complete (a : Atom) (offers : List R) :
    a ∈ deliver true offers ↔ a ∈ atoms (process true true offers).1 := by
  simp only [deliver, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun ha => ⟨pending a offers ([],[]) (.inl (by simp [atoms])) ha, ha⟩⟩

/-- A sufficient grouping test at this boundary, on the same empty
initial state. It requires equal final membership, regardless of order. -/
theorem equal_delivery (xs ys : List R)
    (same : ∀ a, a ∈ atoms (process true true xs).1 ↔ a ∈ atoms (process true true ys).1)
    (a : Atom) : a ∈ deliver true xs ↔ a ∈ deliver true ys :=
  (complete a xs).trans ((same a).trans (complete a ys).symm)

end ApSpec.GroupingPublication
