/-! # PROPOSED: a FLOW leaf has a mark exclusion for its root and one for the locations below (FX)

  The model of spec/star-entry-region.md. The engine does not have this rule.

  A STAR leaf `y.q.*(FLOW\X)` speaks for the location `y.q` (the ROOT) and for all locations below it. CURRENT has one set
  `X` for both. An exact reset cleans the root only, but CURRENT then excludes the mark in the whole region, and the row no
  longer carries a mark that the code keeps. NEW has one set for each part. The other cleaners do not change.

  * §1 `Excl`: the join of two rows and the order are exact (`join_exact`, `sub_exact`); the form for an `[any]` leaf is the
    best one (`widen_sound`, `widen_least`).
  * §2 the cleaner: `clean_exact` (one exception: the root under a below-only cleaner, as CURRENT), `clean_sound`,
    `clean_extends` (NEW keeps all that CURRENT keeps), `cleanCur_gap`.
  * §3 a route: value moves and cleaners. `route_exact`: strictly below its premise the FLOW row says exactly what the code
    does. `route_sound`: at the premise it says nothing false. `same_route`: a STAR row for one mark has the FLOW leaf of
    the same route.
  * §4 a call: `call_exact`: a FLOW leaf through a FLOW row is exact again, so §3 holds for each call depth.
  * §5 the design assumption of a STAR entry: `star_entry_needs_no_start`. The CURRENT witness: `rendered`.
  * §6 a fact for one mark through the FLOW row: no kept location is lost (`tails_cover`); an N result that is not a MUST
    leaf has no location that the reset removed (`tails_normal_true`).

  Not modeled: how a FLOW row gets into the record store (field limits, demand), more than one route in one tree, group
  marks, statics.
-/

namespace ApSpec.FlowRootExclusion

abbrev Path := List Nat

/-! ## 1. The two exclusions -/

structure Excl where
  below : List Nat
  root : List Nat
  deriving DecidableEq, Repr

/-- The leaf speaks for the mark at `rest` below its root. -/
def Excl.keeps (x : Excl) : Path → Nat → Bool
  | [], mark => !x.root.contains mark
  | _ :: _, mark => !x.below.contains mark

def Excl.none : Excl := ⟨[], []⟩

theorem none_keeps (rest : Path) (mark : Nat) : Excl.none.keeps rest mark = true := by
  cases rest <;> simp [Excl.none, Excl.keeps]

/-- The merge of two rows that differ in their mark exclusions only. -/
def Excl.join (x y : Excl) : Excl := ⟨x.below.filter y.below.contains, x.root.filter y.root.contains⟩

/-- The merge says exactly what the two rows say together. -/
theorem join_exact (x y : Excl) (rest : Path) (mark : Nat) :
    (x.join y).keeps rest mark = (x.keeps rest mark || y.keeps rest mark) := by
  cases rest <;> simp only [Excl.join, Excl.keeps] <;>
    rw [Bool.eq_iff_iff] <;> simp [List.mem_filter] <;> exact Decidable.not_and_iff_or_not_not

def Excl.sub (x y : Excl) : Bool := x.below.all y.below.contains && x.root.all y.root.contains

/-- The subset test is exactly "`x` says all that `y` says". -/
theorem sub_exact (x y : Excl) : x.sub y = true ↔ ∀ rest mark, y.keeps rest mark = true → x.keeps rest mark = true := by
  constructor
  · intro h rest mark hy
    simp only [Excl.sub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    cases rest with
    | nil =>
      simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hy ⊢
      exact fun hx => hy (h.2 mark hx)
    | cons f rest =>
      simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hy ⊢
      exact fun hx => hy (h.1 mark hx)
  · intro h
    simp only [Excl.sub, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro mark hx
      cases hc : y.below.contains mark with
      | true => rfl
      | false =>
        have := h [0] mark (by simp only [Excl.keeps, hc]; rfl)
        simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
        exact absurd hx this
    · intro mark hx
      cases hc : y.root.contains mark with
      | true => rfl
      | false =>
        have := h [] mark (by simp only [Excl.keeps, hc]; rfl)
        simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
        exact absurd hx this

/-- INVARIANT: a mark that is out below is out at the root. -/
def Excl.wf (x : Excl) : Prop := ∀ mark ∈ x.below, mark ∈ x.root

theorem none_wf : Excl.none.wf := by intro mark h; cases h

theorem join_wf (x y : Excl) (hx : x.wf) (hy : y.wf) : (x.join y).wf := by
  intro mark h
  simp only [Excl.join, List.mem_filter, List.contains_iff_mem] at h ⊢
  exact ⟨hx mark h.1, hy mark h.2⟩

/-- A STAR leaf over a leaf that is DEEPER: only the `below` set of the upper leaf is read. This test is exact. -/
def Excl.subDeeper (x y : Excl) : Bool := x.below.all y.below.contains && x.below.all y.root.contains

theorem subDeeper_exact (x y : Excl) : x.subDeeper y = true ↔
    ∀ f rest mark, y.keeps rest mark = true → x.keeps (f :: rest) mark = true := by
  constructor
  · intro h f rest mark hy
    simp only [Excl.subDeeper, Bool.and_eq_true, List.all_eq_true] at h
    cases hc : x.below.contains mark with
    | false => simp only [Excl.keeps, hc]; rfl
    | true =>
      have hm : mark ∈ x.below := by simpa using hc
      cases rest with
      | nil => simp only [Excl.keeps, h.2 mark hm] at hy; cases hy
      | cons g rest => simp only [Excl.keeps, h.1 mark hm] at hy; cases hy
  · intro h
    simp only [Excl.subDeeper, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun mark hm => ?_, fun mark hm => ?_⟩
    · cases hc : y.below.contains mark with
      | true => rfl
      | false =>
        have := h 0 [0] mark (by simp only [Excl.keeps, hc]; rfl)
        simp only [Excl.keeps, List.contains_iff_mem.mpr hm] at this
        cases this
    · cases hc : y.root.contains mark with
      | true => rfl
      | false =>
        have := h 0 [] mark (by simp only [Excl.keeps, hc]; rfl)
        simp only [Excl.keeps, List.contains_iff_mem.mpr hm] at this
        cases this

/-- The test of the prototype is the plain order. It is sound here too, but it can keep a redundant row. -/
theorem sub_deeper (x y : Excl) (hx : x.wf) (h : x.sub y = true) : x.subDeeper y = true := by
  simp only [Excl.sub, Excl.subDeeper, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun mark hm => h.2 mark (hx mark hm)⟩

/-- WITNESS: the plain order keeps the leaf `y.f.*(FLOW)` beside `y.*(FLOW\root{7})`, which has all its locations. -/
theorem sub_stricter : (Excl.mk [] [7]).sub .none = false ∧ (Excl.mk [] [7]).subDeeper .none = true := by decide

/-- An `[any]` leaf has one set: the marks that are out at each location. -/
def Excl.widen (x : Excl) : List Nat := x.below

theorem widen_sound (x : Excl) (hx : x.wf) (rest : Path) (mark : Nat) (h : x.keeps rest mark = true) : mark ∉ x.widen := by
  intro hm
  cases rest with
  | nil =>
    simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact h (hx mark hm)
  | cons f rest =>
    simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact h hm

/-- No larger set is sound. -/
theorem widen_least (x : Excl) (one : List Nat)
    (h : ∀ rest mark, x.keeps rest mark = true → mark ∉ one) : ∀ mark ∈ one, mark ∈ x.widen := by
  intro mark hm
  cases hc : x.below.contains mark with
  | true => simpa [Excl.widen] using hc
  | false => exact absurd hm (h [0] mark (by simp only [Excl.keeps, hc]; rfl))

/-! ## 2. The cleaner -/

inductive Reach where
  | exact
  | below
  | atAndBelow
  deriving DecidableEq, Repr

/-- The cleaner removes its mark at `rest` below its position. -/
def Reach.removes : Reach → Path → Bool
  | .exact, rest => rest.isEmpty
  | .below, rest => !rest.isEmpty
  | .atAndBelow, _ => true

/-- CURRENT (F75): one set, "before any path or reach test". `depth`: the leaf is at `depth` below the cleaned position. -/
def cleanCur (_reach : Reach) (mark : Nat) (_depth : Path) (x : Excl) : Excl := ⟨mark :: x.below, mark :: x.root⟩

/-- NEW: an exact reset reads the position of the leaf. The two other cleaners stay as CURRENT. -/
def clean (reach : Reach) (mark : Nat) (depth : Path) (x : Excl) : Excl :=
  match reach, depth with
  | .exact, [] => ⟨x.below, mark :: x.root⟩
  | .exact, _ :: _ => x
  | .below, _ => ⟨mark :: x.below, mark :: x.root⟩
  | .atAndBelow, _ => ⟨mark :: x.below, mark :: x.root⟩

theorem clean_wf (reach : Reach) (t : Nat) (depth : Path) (x : Excl) (hx : x.wf) : (clean reach t depth x).wf := by
  intro mark h
  cases reach <;> cases depth <;> simp only [clean, List.mem_cons] at h ⊢
  · exact Or.inr (hx mark h)
  · exact hx mark h
  all_goals exact h.imp id (hx mark)

/-- The leaf loses exactly the locations that the cleaner removes. The one exception is the cleaned position itself under a
    below-only cleaner. -/
theorem clean_exact (reach : Reach) (t : Nat) (depth : Path) (x : Excl) (rest : Path) (mark : Nat)
    (hex : rest ≠ [] ∨ depth ≠ [] ∨ reach ≠ .below) :
    (clean reach t depth x).keeps rest mark = (x.keeps rest mark && !(reach.removes (depth ++ rest) && mark == t)) := by
  have hc : ∀ list : List Nat, (!(t :: list).contains mark) = (!list.contains mark && !(mark == t)) := by
    intro list; rw [List.contains_cons, Bool.not_or, Bool.and_comm]
  cases depth <;> cases reach <;> cases rest <;> simp only [clean, Excl.keeps, Reach.removes, hc] <;> simp_all

/-- NEW is sound: it keeps nothing that the cleaner removes. -/
theorem clean_sound (reach : Reach) (t : Nat) (depth : Path) (x : Excl) (rest : Path) (mark : Nat)
    (h : (clean reach t depth x).keeps rest mark = true) :
    x.keeps rest mark = true ∧ (reach.removes (depth ++ rest) && mark == t) = false := by
  cases reach <;> cases depth <;> cases rest <;> simp_all [clean, Excl.keeps, Reach.removes]

/-- NEW keeps all that CURRENT keeps. -/
theorem clean_extends (reach : Reach) (t : Nat) (depth : Path) (x : Excl) (rest : Path) (mark : Nat)
    (h : (cleanCur reach t depth x).keeps rest mark = true) : (clean reach t depth x).keeps rest mark = true := by
  cases reach <;> cases depth <;> cases rest <;> simp_all [clean, cleanCur, Excl.keeps]

/-- WITNESS, CURRENT: an exact reset loses the mark in a field, and in a leaf that is deeper than the reset. -/
theorem cleanCur_gap :
    ((cleanCur .exact 7 [] .none).keeps [1] 7 = false ∧ Reach.exact.removes ([] ++ [1]) = false) ∧
    ((cleanCur .exact 7 [1] .none).keeps [] 7 = false ∧ Reach.exact.removes ([1] ++ []) = false) := by decide

/-! ## 3. A route through a method -/

/-- `x.src.* → y.dst.*`. The variables are the first elements of the paths. -/
structure Leaf where
  src : Path
  dst : Path
  fields : List Nat
  marks : Excl
  deriving DecidableEq, Repr

def admits (fields : List Nat) : Path → Bool
  | [] => true
  | f :: _ => !fields.contains f

/-- The rest of `loc` below `path`. -/
def restOf : Path → Path → Option Path
  | [], loc => some loc
  | _ :: _, [] => none
  | a :: path, b :: loc => if a = b then restOf path loc else none

theorem restOf_append : ∀ path rest : Path, restOf path (path ++ rest) = some rest
  | [], _ => rfl
  | a :: path, rest => by simp [restOf, restOf_append path rest]

theorem restOf_eq : ∀ {path loc rest : Path}, restOf path loc = some rest → loc = path ++ rest
  | [], loc, rest, h => by simp [restOf] at h; simp [h]
  | _ :: _, [], _, h => by simp [restOf] at h
  | a :: path, b :: loc, rest, h => by
    simp only [restOf] at h
    split at h
    · rename_i hab; subst hab; simp [restOf_eq h]
    · simp at h

/-- What the leaf says about one location and one mark. -/
def Leaf.carry (l : Leaf) (loc : Path) (mark : Nat) : Option Path :=
  match restOf l.src loc with
  | some rest => if admits l.fields rest && l.marks.keeps rest mark then some (l.dst ++ rest) else none
  | none => none

/-- One step of the code on the way of the value. A cleaner at another position is not a step of the route. -/
inductive Step where
  | move (src dst : Path) (fields : List Nat)
  | reset (at_ : Path) (reach : Reach) (mark : Nat)
  deriving DecidableEq, Repr

/-- The code: one location and one mark at a time. -/
def Step.run : Step → Path → Nat → Option Path
  | .move src dst fields, loc, _ => match restOf src loc with
    | some rest => if admits fields rest then some (dst ++ rest) else none
    | none => none
  | .reset at_ reach t, loc, mark => match restOf at_ loc with
    | some rest => if reach.removes rest && mark == t then none else some loc
    | none => some loc

/-- The FLOW leaf after one step, with the cleaner rule `cl`. `none`: the step reads strictly below the leaf. The engine
    then makes a demand, and a later run starts at the deeper path. -/
def Step.leaf (cl : Reach → Nat → Path → Excl → Excl) (l : Leaf) : Step → Option Leaf
  | .move src dst fields => match restOf src l.dst with
    | some [] => some ⟨l.src, dst, l.fields ++ fields, l.marks⟩
    | some (f :: rest) => if fields.contains f then none else some ⟨l.src, dst ++ f :: rest, l.fields, l.marks⟩
    | none => none
  | .reset at_ reach t => match restOf at_ l.dst with
    | some depth => some ⟨l.src, l.dst, l.fields, cl reach t depth l.marks⟩
    | none => none

/-- `if a && b then v` is `if a then (if b then v)`. -/
theorem if_and {α : Type} (a b : Bool) (v w : α) (next : α → Option α) (h : next v = if b then some w else none) :
    (if a && b then some w else none) = (if a then some v else none).bind next := by
  cases a <;> cases b <;> simp_all

/-- The one proof pattern: the new leaf has the same premise, and `next` moves the kept part of the rest. -/
theorem carry_next (l l' : Leaf) (mark : Nat) (kept : Path → Bool) (next : Path → Option Path) (rest : Path)
    (hsrc : l'.src = l.src)
    (hkeep : (admits l'.fields rest && l'.marks.keeps rest mark) =
      ((admits l.fields rest && l.marks.keeps rest mark) && kept rest))
    (hnext : next (l.dst ++ rest) = if kept rest then some (l'.dst ++ rest) else none) :
    l'.carry (l.src ++ rest) mark = (l.carry (l.src ++ rest) mark).bind next := by
  simp only [Leaf.carry, hsrc, restOf_append, hkeep]
  exact if_and _ _ _ _ next hnext

theorem admits_append (a b : List Nat) (rest : Path) : admits (a ++ b) rest = (admits a rest && admits b rest) := by
  cases rest <;> simp [admits]

theorem restOf_shift {path base rest : Path} (h : restOf path base = some rest) (more : Path) :
    restOf path (base ++ more) = some (rest ++ more) := by
  rw [restOf_eq h, List.append_assoc]
  exact restOf_append path (rest ++ more)

theorem leaf_src {cl : Reach → Nat → Path → Excl → Excl} {l l' : Leaf} {s : Step} (h : s.leaf cl l = some l') :
    l'.src = l.src := by
  cases s <;> simp only [Step.leaf] at h
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h

/-- NEW: one step keeps the leaf exact, except at the root under a below-only cleaner. -/
theorem step_exact (l l' : Leaf) (s : Step) (h : s.leaf clean l = some l') (rest : Path) (mark : Nat)
    (hex : rest ≠ [] ∨ ∀ at_ t, s ≠ .reset at_ .below t) :
    l'.carry (l.src ++ rest) mark = (l.carry (l.src ++ rest) mark).bind fun out => s.run out mark := by
  cases s with
  | move src dst fields =>
    simp only [Step.leaf] at h
    split at h
    · rename_i hr
      cases h
      refine carry_next l ⟨l.src, dst, l.fields ++ fields, l.marks⟩ mark (fun rest => admits fields rest) _ rest rfl ?_ ?_
      · simp only [admits_append]
        exact Bool.and_right_comm _ _ _
      · simp only [Step.run, restOf_shift hr rest, List.nil_append]
    · rename_i f more hr
      split at h
      · cases h
      · rename_i hf
        cases h
        refine carry_next l ⟨l.src, dst ++ f :: more, l.fields, l.marks⟩ mark (fun _ => true) _ rest rfl ?_ ?_
        · exact (Bool.and_true _).symm
        · have hf' : fields.contains f = false := by
            cases hc : fields.contains f with
            | true => exact absurd hc hf
            | false => rfl
          simp only [Step.run, restOf_shift hr rest, List.cons_append, admits, hf', List.append_assoc, Bool.not_false]
    · cases h
  | reset at_ reach t =>
    simp only [Step.leaf] at h
    split at h
    · rename_i depth hr
      cases h
      have hex' : rest ≠ [] ∨ depth ≠ [] ∨ reach ≠ .below := by
        rcases hex with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr fun hb => h at_ t (by rw [hb]))
      refine carry_next l ⟨l.src, l.dst, l.fields, clean reach t depth l.marks⟩ mark
        (fun rest => !(reach.removes (depth ++ rest) && mark == t)) _ rest rfl ?_ ?_
      · simp only [clean_exact reach t depth l.marks rest mark hex']
        exact (Bool.and_assoc _ _ _).symm
      · simp only [Step.run, restOf_shift hr rest]
        cases reach.removes (depth ++ rest) && mark == t <;> rfl
    · cases h

/-- NEW: one step says nothing that the code does not do, at each location. -/
theorem step_sound (l l' : Leaf) (s : Step) (h : s.leaf clean l = some l') (rest : Path) (mark : Nat) (out : Path)
    (hc : l'.carry (l.src ++ rest) mark = some out) :
    ((l.carry (l.src ++ rest) mark).bind fun out => s.run out mark) = some out := by
  cases s with
  | move src dst fields => rw [← step_exact l l' _ h rest mark (Or.inr fun _ _ h => by cases h)]; exact hc
  | reset at_ reach t =>
    simp only [Step.leaf] at h
    split at h
    · rename_i depth hr
      cases h
      simp only [Leaf.carry, restOf_append] at hc ⊢
      split at hc
      · rename_i hk
        simp only [Bool.and_eq_true] at hk
        have hs := clean_sound reach t depth l.marks rest mark hk.2
        rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨hk.1, hs.1⟩)]
        simp only [Option.bind_some, Step.run, restOf_shift hr rest, hs.2]
        exact hc
      · cases hc
    · cases h

def runCode : List Step → Path → Nat → Option Path
  | [], loc, _ => some loc
  | s :: steps, loc, mark => (s.run loc mark).bind fun out => runCode steps out mark

def runLeaf (cl : Reach → Nat → Path → Excl → Excl) : List Step → Leaf → Option Leaf
  | [], l => some l
  | s :: steps, l => (s.leaf cl l).bind (runLeaf cl steps)

/-- The FLOW start `x.p.*`. -/
def start (path : Path) : Leaf := ⟨path, path, [], .none⟩

theorem runLeaf_exact : ∀ (steps : List Step) (l l' : Leaf), runLeaf clean steps l = some l' →
    ∀ rest mark, rest ≠ [] →
      l'.carry (l.src ++ rest) mark = (l.carry (l.src ++ rest) mark).bind fun out => runCode steps out mark
  | [], l, l', h, rest, mark, _ => by
    simp only [runLeaf, Option.some.injEq] at h
    subst h
    cases l.carry (l.src ++ rest) mark <;> rfl
  | s :: steps, l, l', h, rest, mark, hrest => by
    simp only [runLeaf] at h
    cases hs : s.leaf clean l with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      have hstep := step_exact l mid s hs rest mark (Or.inl hrest)
      have hmore := runLeaf_exact steps mid l' h rest mark hrest
      rw [leaf_src hs] at hmore
      rw [hmore, hstep]
      cases l.carry (l.src ++ rest) mark <;> rfl

theorem runLeaf_sound : ∀ (steps : List Step) (l l' : Leaf), runLeaf clean steps l = some l' → ∀ rest mark out,
    l'.carry (l.src ++ rest) mark = some out →
      ((l.carry (l.src ++ rest) mark).bind fun out => runCode steps out mark) = some out
  | [], l, l', h, rest, mark, out, hc => by
    simp only [runLeaf, Option.some.injEq] at h
    subst h
    rw [hc]; rfl
  | s :: steps, l, l', h, rest, mark, out, hc => by
    simp only [runLeaf] at h
    cases hs : s.leaf clean l with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      have hmore := runLeaf_sound steps mid l' h rest mark out (by rw [leaf_src hs]; exact hc)
      rw [leaf_src hs] at hmore
      cases hm : mid.carry (l.src ++ rest) mark with
      | none => rw [hm] at hmore; cases hmore
      | some to =>
        rw [hm] at hmore
        have hstep := step_sound l mid s hs rest mark to hm
        cases hl : l.carry (l.src ++ rest) mark with
        | none => rw [hl] at hstep; cases hstep
        | some from_ =>
          rw [hl] at hstep
          simp only [Option.bind_some] at hstep hmore ⊢
          simp only [runCode, hstep, Option.bind_some]
          exact hmore

theorem start_carry (path rest : Path) (mark : Nat) : (start path).carry (path ++ rest) mark = some (path ++ rest) := by
  have h : (admits [] rest && Excl.none.keeps rest mark) = true := by cases rest <;> rfl
  simp only [Leaf.carry, start, restOf_append, h, if_true]

/-- NEW: strictly below its premise the FLOW row says what the code does, for each mark. Not more and not less. -/
theorem route_exact (steps : List Step) (path : Path) (row : Leaf) (h : runLeaf clean steps (start path) = some row)
    (rest : Path) (hrest : rest ≠ []) (mark : Nat) : row.carry (path ++ rest) mark = runCode steps (path ++ rest) mark := by
  have := runLeaf_exact steps (start path) row h rest mark hrest
  rw [show (start path).src = path from rfl, start_carry] at this
  exact this

/-- NEW: also at its premise the FLOW row says nothing that the code does not do. -/
theorem route_sound (steps : List Step) (path : Path) (row : Leaf) (h : runLeaf clean steps (start path) = some row)
    (rest : Path) (mark : Nat) (out : Path) (hc : row.carry (path ++ rest) mark = some out) :
    runCode steps (path ++ rest) mark = some out := by
  have := runLeaf_sound steps (start path) row h rest mark out hc
  rw [show (start path).src = path from rfl, start_carry] at this
  exact this

/-- The geometry of a STAR row for one mark: the steps move it as they move the FLOW leaf, and no step reads a mark. -/
def runShape : List Step → Path × Path × List Nat → Option (Path × Path × List Nat)
  | [], l => some l
  | s :: steps, l => ((s.leaf clean ⟨l.1, l.2.1, l.2.2, .none⟩).map fun r => (r.src, r.dst, r.fields)).bind (runShape steps)

theorem step_shape (cl : Reach → Nat → Path → Excl → Excl) (s : Step) (l : Leaf) (x : Excl) :
    ((s.leaf cl l).map fun r => (r.src, r.dst, r.fields)) =
      ((s.leaf clean ⟨l.src, l.dst, l.fields, x⟩).map fun r => (r.src, r.dst, r.fields)) := by
  cases s <;> simp only [Step.leaf]
  · split <;> rename_i hr
    · rfl
    · split <;> rfl
    · rfl
  · split <;> rfl

/-- A STAR row of one mark has the FLOW leaf of the same route: same premise path, same target path, same fields. -/
theorem same_route : ∀ (steps : List Step) (l : Leaf) (shape : Path × Path × List Nat),
    runShape steps (l.src, l.dst, l.fields) = some shape →
    ∃ row, runLeaf clean steps l = some row ∧ (row.src, row.dst, row.fields) = shape
  | [], l, shape, h => by
    simp only [runShape, Option.some.injEq] at h
    exact ⟨l, rfl, h⟩
  | s :: steps, l, shape, h => by
    simp only [runShape] at h
    rw [← step_shape clean s l .none] at h
    cases hs : s.leaf clean l with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.map_some, Option.bind_some] at h
      obtain ⟨row, hr, hsh⟩ := same_route steps mid shape h
      exact ⟨row, by simp [runLeaf, hs, hr], hsh⟩

/-! ## 4. A call -/

/-- The exclusions of a caller leaf at `depth` below the premise of the row. Below the premise only the `below` set of the
    row is read. -/
def after (row caller : Excl) : Path → Excl
  | [] => ⟨caller.below ++ row.below, caller.root ++ row.root⟩
  | _ :: _ => ⟨caller.below ++ row.below, caller.root ++ row.below⟩

theorem after_exact (row caller : Excl) (depth rest : Path) (mark : Nat) :
    (after row caller depth).keeps rest mark = (caller.keeps rest mark && row.keeps (depth ++ rest) mark) := by
  cases depth <;> cases rest <;> simp [after, Excl.keeps, Bool.not_or]

/-- The caller leaf through the FLOW row of the callee. `none`: the leaf is above the premise, or in an excluded field. -/
def call (row caller : Leaf) : Option Leaf :=
  match restOf row.src caller.dst with
  | some [] => some ⟨caller.src, row.dst, caller.fields ++ row.fields, after row.marks caller.marks []⟩
  | some (f :: rest) => if row.fields.contains f then none
      else some ⟨caller.src, row.dst ++ f :: rest, caller.fields, after row.marks caller.marks (f :: rest)⟩
  | none => none

theorem after_wf (row caller : Excl) (hr : row.wf) (hc : caller.wf) (depth : Path) : (after row caller depth).wf := by
  intro mark h
  cases depth <;> simp only [after, List.mem_append] at h ⊢
  · exact h.imp (hc mark) (hr mark)
  · exact h.imp (hc mark) id

/-- The leaf after the call says what the caller leaf and then the row say, at each location. With `route_exact` for the
    row, the leaf is exact again: a location strictly below the caller premise is strictly below the premise of the row. -/
theorem call_exact (row caller res : Leaf) (h : call row caller = some res) (rest : Path) (mark : Nat) :
    res.carry (caller.src ++ rest) mark = (caller.carry (caller.src ++ rest) mark).bind fun out => row.carry out mark := by
  have hswap : ∀ a b c d : Bool, (a && b && (c && d)) = (a && c && (b && d)) := by decide
  simp only [call] at h
  split at h
  · rename_i hr
    cases h
    refine carry_next caller ⟨caller.src, row.dst, caller.fields ++ row.fields, after row.marks caller.marks []⟩ mark
      (fun rest => admits row.fields rest && row.marks.keeps rest mark) _ rest rfl ?_ ?_
    · simp only [admits_append, after_exact, List.nil_append]
      exact hswap _ _ _ _
    · simp only [Leaf.carry, restOf_shift hr rest, List.nil_append]
  · rename_i f more hr
    split at h
    · cases h
    · rename_i hf
      cases h
      refine carry_next caller ⟨caller.src, row.dst ++ f :: more, caller.fields, after row.marks caller.marks (f :: more)⟩ mark
        (fun rest => row.marks.keeps (f :: more ++ rest) mark) _ rest rfl ?_ ?_
      · simp only [after_exact]
        exact (Bool.and_assoc _ _ _).symm
      · have hf' : row.fields.contains f = false := by
          cases hc : row.fields.contains f with
          | true => exact absurd hc hf
          | false => rfl
        simp only [Leaf.carry, restOf_shift hr rest, List.cons_append, admits, hf', List.append_assoc, Bool.not_false,
          Bool.true_and]
  · cases h

/-! ## 5. The design assumption of a STAR entry -/

/-- THE ASSUMPTION, now a theorem: the entry `x.path.*(T)` needs no start below it. A FLOW row of the route, with its premise
    at the entry or above it, carries `T` from each location strictly below the entry, exactly as the code does. The entry
    location itself has the `$` start, as CURRENT. -/
theorem star_entry_needs_no_start (steps : List Step) (above more : Path) (row : Leaf)
    (h : runLeaf clean steps (start above) = some row) (f : Nat) (rest : Path) (mark : Nat) :
    row.carry ((above ++ more) ++ f :: rest) mark = runCode steps ((above ++ more) ++ f :: rest) mark := by
  rw [List.append_assoc]
  exact route_exact steps above row h (more ++ f :: rest) (by cases more <;> simp) mark

/-- `render`: `ret = x; RemoveMark(T, ret)`. Variables `x = 0`, `ret = 1`; fields `f = 10`, `g = 11`; `T = 7`. -/
def render : List Step := [.move [0] [1] [], .reset [1] .exact 7]

/-- WITNESS, CURRENT: the code moves T from `x.f.g` to `ret.f.g`, and the row does not say it. NEW says it, and it still
    does not carry T at the cleaned position. -/
theorem rendered :
    runCode render [0, 10, 11] 7 = some [1, 10, 11] ∧
    (runLeaf cleanCur render (start [0])).map (·.carry [0, 10, 11] 7) = some none ∧
    (runLeaf clean render (start [0])).map (·.carry [0, 10, 11] 7) = some (some [1, 10, 11]) ∧
    runCode render [0] 7 = none ∧ (runLeaf clean render (start [0])).map (·.carry [0] 7) = some none := by decide

/-- Without a cleaner the two rules are equal. This is why the assumption looked correct. -/
theorem no_reset_equal : ∀ (steps : List Step) (l : Leaf), (∀ s ∈ steps, ∀ p r t, s ≠ .reset p r t) →
    runLeaf cleanCur steps l = runLeaf clean steps l
  | [], _, _ => rfl
  | s :: steps, l, h => by
    have hs : s.leaf cleanCur l = s.leaf clean l := by
      cases s with
      | move => rfl
      | reset p r t => exact absurd rfl (h _ List.mem_cons_self p r t)
    simp only [runLeaf, hs]
    cases s.leaf clean l with
    | none => rfl
    | some mid => exact no_reset_equal steps mid fun s' hs' => h s' (List.mem_cons_of_mem _ hs')

/-! ## 6. A fact for one mark through the FLOW row -/

inductive Tail where
  | exact
  | star
  | any
  | must
  deriving DecidableEq, Repr

def Tail.locs : Tail → Path → Bool
  | .exact, rest => rest.isEmpty
  | _, _ => true

/-- The result tails of a caller fact AT the premise and their layer (`true`: the layer of the caller fact, `false`: D).
    `root`, `below`: the row keeps the mark at its root, and below it. The middle case is new. It is the table of the
    exact cleaner for a fact of one mark (ap.md §4.7); a MUST fact is not changed there (rule R2). -/
def tailsAt (root below : Bool) (tail : Tail) : List (Tail × Bool) :=
  match below, root with
  | true, true => [(tail, match tail with | .any => false | _ => true)]
  | true, false => match tail with
    | .exact => []
    | .star => [(.any, false)]
    | .any => [(.any, false)]
    | .must => [(.must, true)]
  | false, _ => []

/-- No kept location is lost. -/
theorem tails_cover (x : Excl) (hx : x.wf) (mark : Nat) (tail : Tail) (rest : Path) (hloc : tail.locs rest = true)
    (hkeep : x.keeps rest mark = true) :
    ∃ r ∈ tailsAt (x.keeps [] mark) (x.keeps [0] mark) tail, r.1.locs rest = true := by
  have hb : x.keeps [0] mark = true := by
    cases rest with
    | cons f more => exact hkeep
    | nil =>
      simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hkeep ⊢
      exact fun h => hkeep (hx mark h)
  rw [hb]
  cases rest with
  | nil => rw [hkeep]; exact ⟨_, List.mem_cons_self, hloc⟩
  | cons f more => cases x.keeps [] mark <;> cases tail <;> simp_all [tailsAt, Tail.locs]

/-- An N result has only locations that the row keeps, except the root of a MUST fact (R2, as CURRENT). -/
theorem tails_normal_true (x : Excl) (mark : Nat) (tail : Tail) (rest : Path) (r : Tail × Bool)
    (hr : r ∈ tailsAt (x.keeps [] mark) (x.keeps [0] mark) tail) (hn : r.2 = true) (hmust : r.1 ≠ .must) :
    x.keeps rest mark = true := by
  have hb : ∀ f more, x.keeps (f :: more) mark = x.keeps [0] mark := fun _ _ => rfl
  cases h1 : x.keeps [0] mark <;> cases h0 : x.keeps [] mark <;> rw [h0, h1] at hr <;> cases tail <;>
    simp_all [tailsAt] <;> (cases rest <;> simp_all)

end ApSpec.FlowRootExclusion

#print axioms ApSpec.FlowRootExclusion.join_exact
#print axioms ApSpec.FlowRootExclusion.sub_exact
#print axioms ApSpec.FlowRootExclusion.widen_sound
#print axioms ApSpec.FlowRootExclusion.subDeeper_exact
#print axioms ApSpec.FlowRootExclusion.sub_deeper
#print axioms ApSpec.FlowRootExclusion.widen_least
#print axioms ApSpec.FlowRootExclusion.clean_exact
#print axioms ApSpec.FlowRootExclusion.clean_sound
#print axioms ApSpec.FlowRootExclusion.clean_extends
#print axioms ApSpec.FlowRootExclusion.clean_wf
#print axioms ApSpec.FlowRootExclusion.route_sound
#print axioms ApSpec.FlowRootExclusion.route_exact
#print axioms ApSpec.FlowRootExclusion.same_route
#print axioms ApSpec.FlowRootExclusion.call_exact
#print axioms ApSpec.FlowRootExclusion.star_entry_needs_no_start
#print axioms ApSpec.FlowRootExclusion.rendered
#print axioms ApSpec.FlowRootExclusion.no_reset_equal
#print axioms ApSpec.FlowRootExclusion.tails_cover
#print axioms ApSpec.FlowRootExclusion.tails_normal_true
