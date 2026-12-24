/-!
# One graph for the forward and the backward run

This file models spec/known-defect-fixes.md, section 3. A statement that reaches no exit gets a way to the
exceptional exit. The way is an artificial edge from one statement of each closed part.

* `every_statement_reaches_an_exit`: on the patched graph every statement reaches an exit.
  Therefore a backward run that starts at the exits reaches every statement.
* `nothing_to_patch`: a method in which every statement reaches an exit keeps its graph.
* `forward_unchanged`: no forward fact travels the artificial edge, so the forward facts are the facts of the source graph.
* `an_exit_rule_needs_this`: with a forward fact over the artificial edge, a fact comes to an exit that no execution reaches.

The second part models the entries of a region (section 7).

* `inside_or_entry`: an arrival at a region either continues the same traversal or it is an entry.
* `a_repeat_edge_was_not_an_entry`: the entry test of the engine before the change misses a repeat edge of an
  enclosing loop when both of its ends are in the region.
-/

namespace ApSpec.OneGraph

variable {S : Type}

/-- A walk over the edges `E`. -/
inductive Walk (E : S → S → Prop) : S → S → Prop
  | here (s : S) : Walk E s s
  | step {a b c : S} : E a b → Walk E b c → Walk E a c

theorem Walk.trans {E : S → S → Prop} {a b c : S} (p : Walk E a b) (q : Walk E b c) : Walk E a c := by
  induction p with
  | here _ => exact q
  | step e _ ih => exact .step e (ih q)

theorem Walk.mono {E F : S → S → Prop} (sub : ∀ a b, E a b → F a b) {a b : S} (p : Walk E a b) : Walk F a b := by
  induction p with
  | here s => exact .here s
  | step e _ ih => exact .step (sub _ _ e) ih

theorem Walk.snoc {E : S → S → Prop} {a b c : S} (p : Walk E a b) (e : E b c) : Walk E a c :=
  p.trans (.step e (.here c))

/-- A method: the edges of the source, the normal exits and the exceptional exit. -/
structure Method (S : Type) where
  edge : S → S → Prop
  normal : S → Prop
  thrown : S

def Method.isExit (m : Method S) (s : S) : Prop := m.normal s ∨ s = m.thrown

/-- `s` reaches an exit in the source graph. -/
def Method.leaves (m : Method S) (s : S) : Prop := ∃ x, m.isExit x ∧ Walk m.edge s x

/-- The statements with an artificial edge. A chosen statement reaches no exit, and each statement either reaches an
exit or reaches a chosen statement. One statement for each closed part is sufficient. -/
structure Chosen (m : Method S) where
  at_ : S → Prop
  closed : ∀ s, at_ s → ¬ m.leaves s
  covers : ∀ s, m.leaves s ∨ ∃ c, at_ c ∧ Walk m.edge s c

/-- The patched graph. -/
def patched (m : Method S) (c : Chosen m) (a b : S) : Prop := m.edge a b ∨ (c.at_ a ∧ b = m.thrown)

theorem every_statement_reaches_an_exit (m : Method S) (c : Chosen m) (s : S) :
    ∃ x, m.isExit x ∧ Walk (patched m c) s x := by
  cases c.covers s with
  | inl h =>
    obtain ⟨x, hx, p⟩ := h
    exact ⟨x, hx, p.mono fun _ _ e => Or.inl e⟩
  | inr h =>
    obtain ⟨w, hw, p⟩ := h
    exact ⟨m.thrown, Or.inr rfl, (p.mono fun _ _ e => Or.inl e).snoc (Or.inr ⟨hw, rfl⟩)⟩

/-- The backward run follows the edges from the target to the source. -/
theorem backward_reaches_every_statement (m : Method S) (c : Chosen m) (s : S) :
    ∃ x, m.isExit x ∧ Walk (fun a b => patched m c b a) x s := by
  obtain ⟨x, hx, p⟩ := every_statement_reaches_an_exit m c s
  refine ⟨x, hx, ?_⟩
  clear hx
  induction p with
  | here s => exact .here s
  | step e _ ih => exact ih.snoc e

theorem nothing_to_patch (m : Method S) (c : Chosen m) (all : ∀ s, m.leaves s) (a b : S) :
    patched m c a b ↔ m.edge a b :=
  ⟨fun h => h.elim id fun ⟨ha, _⟩ => absurd (all a) (c.closed a ha), Or.inl⟩

/-- A forward fact travels an edge of the patched graph, but not an artificial edge. -/
def travels (m : Method S) (c : Chosen m) (a b : S) : Prop := patched m c a b ∧ ¬ (c.at_ a ∧ b = m.thrown)

/-- The two graphs have the same forward facts. The exceptional exit is not the target of a source edge from a chosen
statement, because a chosen statement reaches no exit. -/
theorem forward_unchanged (m : Method S) (c : Chosen m) (a b : S) :
    Walk (travels m c) a b ↔ Walk m.edge a b := by
  constructor
  · exact fun p => p.mono fun _ _ ⟨h, no⟩ => h.elim id fun art => absurd art no
  · refine fun p => p.mono fun x y e => ⟨Or.inl e, fun ⟨hx, hy⟩ => ?_⟩
    exact c.closed x hx ⟨m.thrown, Or.inr rfl, .step (hy ▸ e) (.here _)⟩

/-! `void serve(a) { while (true) use(a); }` -/

inductive Serve | use | normalExit | thrownExit

def serve : Method Serve where
  edge a b := a = .use ∧ b = .use
  normal s := s = .normalExit
  thrown := .thrownExit

theorem serve_stays {a b : Serve} (p : Walk serve.edge a b) (h : a = .use) : b = .use := by
  induction p with
  | here _ => exact h
  | step e _ ih => exact ih e.2

/-- The fact at `use` comes to no exit in the source graph, but it comes to the exceptional exit over the artificial
edge. A rule "at the exit the argument has the mark" would report it. -/
theorem an_exit_rule_needs_this (c : Chosen serve) (h : c.at_ .use) :
    (¬ ∃ x, serve.isExit x ∧ Walk serve.edge .use x) ∧ Walk (patched serve c) .use serve.thrown := by
  refine ⟨fun ⟨x, hx, p⟩ => ?_, .step (Or.inr ⟨h, rfl⟩) (.here _)⟩
  have hu := serve_stays p rfl
  subst hu
  cases hx with
  | inl e => cases e
  | inr e => cases e

/-! ## The entries of a region -/

/-- A region of the layout. `cut a b` is a repeat edge of a loop that contains the region (or of the region itself).
A traversal of the region ends at such an edge. -/
structure Region (S : Type) where
  inside : S → Prop
  cut : S → S → Prop

/-- The arrival continues the traversal: both ends are in the region and the edge is not a repeat edge. -/
def continues (r : Region S) (a b : S) : Prop := r.inside a ∧ r.inside b ∧ ¬ r.cut a b

/-- The entry test after the change. -/
def enters (r : Region S) (a b : S) : Prop := r.inside b ∧ (¬ r.inside a ∨ r.cut a b)

/-- The entry test before the change. It sees only the repeat edges `own` of the region itself. -/
def entersBefore (r : Region S) (own : S → S → Prop) (a b : S) : Prop := r.inside b ∧ (¬ r.inside a ∨ own a b)

theorem inside_or_entry (r : Region S) [∀ s, Decidable (r.inside s)] [∀ a b, Decidable (r.cut a b)] (a b : S)
    (hb : r.inside b) : continues r a b ∨ enters r a b :=
  if ha : r.inside a then
    if hc : r.cut a b then .inr ⟨hb, .inr hc⟩ else .inl ⟨ha, hb, hc⟩
  else .inr ⟨hb, .inl ha⟩

theorem not_both (r : Region S) (a b : S) : continues r a b → ¬ enters r a b :=
  fun ⟨ha, _, hc⟩ ⟨_, h⟩ => h.elim (fun no => no ha) hc

/-! `while (a) { if (b) { x = source(); observe(x); continue; }  while (c) ...; }`: the region before the inner loop
has the statements `head` and `observe`, and the repeat edge of the outer loop goes from `observe` to `head`. -/

inductive Before | head | observe | innerLoop

def before : Region Before where
  inside s := s = .head ∨ s = .observe
  cut a b := a = .head ∧ b = .observe -- the backward direction of `continue`

theorem a_repeat_edge_was_not_an_entry :
    ¬ entersBefore before (fun _ _ => False) .head .observe ∧ ¬ continues before .head .observe ∧
      enters before .head .observe :=
  ⟨fun ⟨_, h⟩ => h.elim (fun no => no (.inl rfl)) id, fun ⟨_, _, h⟩ => h ⟨rfl, rfl⟩, .inr rfl, .inr ⟨rfl, rfl⟩⟩

end ApSpec.OneGraph
