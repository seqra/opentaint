/-
  ApSpec.RoAny — the read-only MAY tail `[ro-any]` (proto/ro-any-20261201, design ro/design.md §A).

  Model. A FLOW row under one premise instance is a relation `src t s`: the location `t` below the row target holds the
  value of the location `s` below the premise root (the instance link of `ApSpec.O1FlowStar`). A must instance
  `P.[any-taint]/E` taints every location below `P` whose first accessor `E` admits (the empty suffix is admitted).

  `[ro-any](r)`: every target location has a source, and the source path starts with an accessor of `r` (`first l`), or
  with anything (`all`). `[wo-any]` is the reverse: every premise location reaches some target location.
  Plain `[any]`: some flow exists (no claim per target location).

  Results (all constructive).
  1. `key_rule_sound`: `ro(r)` applied to a must instance whose exclusion `r` admits taints every target location
     (the `[any-taint]` NORMAL conclusion of the application rule).
  2. `excluded_first_no_image`: VECTOR — without the exclusion check the rule is unsound.
  3. `normalize_iff`: the must FLOW record `P.[any-taint]/{} → y.[any-taint]/{}` (ap.md: every admitted end comes from
     some admitted start) is exactly `P.* → y.[ro-any](all)`.
  4. `read_makes_ro`, `move_keeps_ro`, `compose_ro`: the composition entries that keep ro (read of `b` below a STAR
     fact at the premise root; a move; an ro summary row applied to an ro or STAR fact).
  5. `write_breaks_ro`: VECTOR — a write of a foreign value into an ro target loses ro (so a write keep gives plain).
  6. `plain_not_ro`: VECTOR — a plain `[any]` row does not hold the ro claim, so it must not cover an ro row
     (the store law); `cover_sound`, `prefix_ro`: an ro row with a weaker requirement, at the same position or at a
     prefix, keeps every NORMAL conclusion of the covered row.
  7. `ro_rev_wo`: reversal maps ro(all) to wo and back.
  Model differences: one premise instance and one target position per row; joins (the union of facts in the engine)
  and the field limit are outside the model; marks are one bit (tainted).
-/

namespace ApSpec.RoAny

abbrev Path := List Nat

/-- `E` admits a suffix when its first accessor is not in `E`. The empty suffix is admitted. -/
def Admits (E : List Nat) (s : Path) : Prop := ∀ a, s.head? = some a → a ∉ E

/-- A must instance `P.[any-taint]/E`. -/
def MustInst (taint : Path → Prop) (E : List Nat) : Prop := ∀ s, Admits E s → taint s

/-- A FLOW row under one premise instance: `src t s` — target location `t` holds premise location `s`. -/
abbrev Rel := Path → Path → Prop

inductive Req
  | all
  | first (l : List Nat)

/-- The requirement admits the actual exclusion `E`. -/
def Req.AdmitsE : Req → List Nat → Prop
  | .all, E => E = []
  | .first l, E => ∀ a, a ∈ l → a ∉ E

/-- The source path shape that the requirement promises. -/
def Req.Src : Req → Path → Prop
  | .all, _ => True
  | .first l, s => ∃ a rest, s = a :: rest ∧ a ∈ l

/-- `[ro-any](r)` semantics. -/
def Ro (r : Req) (src : Rel) : Prop := ∀ t, ∃ s, src t s ∧ r.Src s

/-- Plain `[any]` (MAY) semantics: some flow exists. -/
def May (src : Rel) : Prop := ∃ t s, src t s

/-- `[wo-any]` semantics: every premise location reaches some target location. -/
def Wo (src : Rel) : Prop := ∀ s, ∃ t, src t s

/-- The application of a row to an instance: target location `t` is tainted when its source is tainted. -/
def Image (src : Rel) (taint : Path → Prop) (t : Path) : Prop := ∃ s, src t s ∧ taint s

/-- RESULT 1: the application rule. -/
theorem key_rule_sound (r : Req) (src : Rel) (taint : Path → Prop) (E : List Nat)
    (hro : Ro r src) (hE : r.AdmitsE E) (hm : MustInst taint E) : ∀ t, Image src taint t := by
  intro t
  obtain ⟨s, hs, hshape⟩ := hro t
  refine ⟨s, hs, hm s ?_⟩
  intro a ha
  cases r with
  | all =>
    simp only [Req.AdmitsE] at hE
    subst hE
    simp
  | first l =>
    obtain ⟨b, rest, rfl, hb⟩ := hshape
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    exact hE b hb

/-- RESULT 2 (VECTOR): the read of `b` under the actual exclusion `{b}` taints nothing below the target. -/
theorem excluded_first_no_image (b : Nat) :
    let src : Rel := fun t s => s = b :: t
    let taint : Path → Prop := Admits [b]
    Ro (.first [b]) src ∧ MustInst taint [b] ∧ ¬ Image src taint [] := by
  refine ⟨?_, fun s h => h, ?_⟩
  · intro t; exact ⟨b :: t, rfl, b, t, rfl, by simp⟩
  · rintro ⟨s, rfl, hs⟩
    exact hs b rfl (by simp)

/-- The must FLOW record with empty exclusions (ap.md: each admitted end comes from some admitted start). -/
def MustRec (Ef Et : List Nat) (src : Rel) : Prop := ∀ t, Admits Et t → ∃ s, src t s ∧ Admits Ef s

/-- RESULT 3: normalization of the must FLOW record into STAR + ro(all). -/
theorem normalize_iff (src : Rel) : MustRec [] [] src ↔ Ro .all src := by
  constructor
  · intro h t
    obtain ⟨s, hs, _⟩ := h t (fun a _ => by simp)
    exact ⟨s, hs, trivial⟩
  · intro h t _
    obtain ⟨s, hs, _⟩ := h t
    exact ⟨s, hs, fun a _ => by simp⟩

/-- RESULT 4a: a read `y = x.b` from a STAR fact at the premise root (identity `x.t ← P.t`) gives ro({b}). -/
theorem read_makes_ro (b : Nat) : Ro (.first [b]) (fun t s => s = b :: t) := by
  intro t; exact ⟨b :: t, rfl, b, t, rfl, by simp⟩

/-- RESULT 4b: a move keeps the relation, so it keeps ro. -/
theorem move_keeps_ro (r : Req) (src : Rel) (h : Ro r src) : Ro r (fun t s => src t s) := h

/-- RESULT 4c: an ro summary row `rowSrc` (callee) applied to a caller fact whose own relation is ro(rc): the target is
    ro(rc). Every callee target location has a callee-premise source, and that one has a caller-premise source. -/
theorem compose_ro (rn rc : Req) (rowSrc factSrc : Rel) (hn : Ro rn rowSrc) (hc : Ro rc factSrc) :
    Ro rc (fun t s => ∃ u, rowSrc t u ∧ factSrc u s) := by
  intro t
  obtain ⟨u, hu, _⟩ := hn t
  obtain ⟨s, hs, hshape⟩ := hc u
  exact ⟨s, ⟨u, hu, hs⟩, hshape⟩

/-- RESULT 4d: an ro summary row applied to a STAR fact at the caller premise root (identity) keeps its requirement. -/
theorem compose_star (rn : Req) (rowSrc : Rel) (hn : Ro rn rowSrc) :
    Ro rn (fun t s => ∃ u, rowSrc t u ∧ s = u) := by
  intro t
  obtain ⟨u, hu, hshape⟩ := hn t
  exact ⟨u, ⟨u, hu, rfl⟩, hshape⟩

/-- RESULT 5 (VECTOR): a strong write of a foreign value at field `f` of the target loses ro. -/
theorem write_breaks_ro (r : Req) (src : Rel) (f : Nat) :
    ¬ Ro r (fun t s => t.head? ≠ some f ∧ src t s) := by
  intro h
  obtain ⟨_, ⟨hne, _⟩, _⟩ := h [f]
  exact hne rfl

/-- RESULT 6a (VECTOR): a plain MAY row does not hold the ro claim; only the target root has a source. -/
theorem plain_not_ro (r : Req) : ∃ src : Rel, May src ∧ ¬ Ro r src := by
  refine ⟨fun t s => t = [] ∧ s = [], ⟨[], [], rfl, rfl⟩, ?_⟩
  intro h
  obtain ⟨_, ⟨hne, _⟩, _⟩ := h [0]
  exact absurd hne (by simp)

/-- `r` is weaker than `r'`: every exclusion that `r'` admits, `r` admits. -/
def Weaker (r r' : Req) : Prop := ∀ E, r'.AdmitsE E → r.AdmitsE E

theorem weaker_first (l l' : List Nat) (h : ∀ a, a ∈ l → a ∈ l') : Weaker (.first l) (.first l') := by
  intro E hE a ha
  exact hE a (h a ha)

theorem weaker_all (r : Req) : Weaker r .all := by
  intro E hE
  simp only [Req.AdmitsE] at hE
  subst hE
  cases r with
  | all => rfl
  | first l => intro a _ h; simp at h

/-- RESULT 6b: the store law. A stored ro(r) row with a weaker requirement keeps every NORMAL conclusion of a new
    ro(r') row at the same position. -/
theorem cover_sound (r r' : Req) (src : Rel) (taint : Path → Prop) (E : List Nat)
    (hw : Weaker r r') (hro : Ro r src) (hE : r'.AdmitsE E) (hm : MustInst taint E) : ∀ t, Image src taint t :=
  key_rule_sound r src taint E hro (hw E hE) hm

/-- RESULT 6c: an ro row at a target prefix `y` holds at every position `y.f` below it. -/
theorem prefix_ro (r : Req) (src : Rel) (f : Nat) (h : Ro r src) : Ro r (fun t s => src (f :: t) s) :=
  fun t => h (f :: t)

/-- RESULT 7: reversal maps ro(all) to wo of the flipped relation, and back. -/
theorem ro_rev_wo (src : Rel) : Ro .all src ↔ Wo (fun s t => src t s) := by
  constructor
  · intro h t
    obtain ⟨s, hs, _⟩ := h t
    exact ⟨s, hs⟩
  · intro h t
    obtain ⟨s, hs⟩ := h t
    exact ⟨s, hs, trivial⟩

end ApSpec.RoAny

#print axioms ApSpec.RoAny.key_rule_sound
#print axioms ApSpec.RoAny.excluded_first_no_image
#print axioms ApSpec.RoAny.normalize_iff
#print axioms ApSpec.RoAny.read_makes_ro
#print axioms ApSpec.RoAny.compose_ro
#print axioms ApSpec.RoAny.compose_star
#print axioms ApSpec.RoAny.write_breaks_ro
#print axioms ApSpec.RoAny.plain_not_ro
#print axioms ApSpec.RoAny.weaker_all
#print axioms ApSpec.RoAny.cover_sound
#print axioms ApSpec.RoAny.prefix_ro
#print axioms ApSpec.RoAny.ro_rev_wo
