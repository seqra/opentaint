/-! # PROPOSED: a mark exclusion of a FLOW leaf has a kind: this only, below only, this and below (FX)

  The model of the rule "mark kinds", spec/known-defect-fixes.md §4. The engine does not have this rule.

  A STAR leaf `y.q.*(FLOW\X)` speaks for the location `y.q` (the ROOT) and for all locations below it. CURRENT has one set
  `X` for both. An exact reset cleans the root only, but CURRENT then excludes the mark in the whole region, and the row no
  longer carries a mark that the code keeps. NEW gives each excluded mark one of three kinds, one for each cleaner reach.
  The same thing as data: two INDEPENDENT sets, `root` and `below`.

  * §1 `Excl`: the three kinds are the two sets (`kind_keeps`, `ofKind_kind`); the join of two rows and the order are exact
    (`join_exact`, `sub_exact`); the form for an `[any]` leaf is the best one (`widen_sound`, `widen_least`); a cover of a
    DEEPER leaf needs its own test (`subDeeper_exact`), the plain order loses a mark (`sub_deeper_wrong`); a MUST leaf needs
    the union (`widenMust_exact`).
  * §2 the cleaner: `clean_exact` for each reach and each position, with no exception; `clean_kind`; `clean_extends` (NEW
    keeps all that CURRENT keeps); `cleanCur_gap`; `point_needs_below`: a `$` leaf keeps the kind too.
  * §3 a route: value moves and cleaners. `route_exact`: the FLOW row says exactly what the code does, at each location.
    `same_route`: a STAR row for one mark has the FLOW leaf of the same route.
  * §4 a call: `call_exact`: a FLOW leaf through a FLOW row is exact again, so §3 holds for each call depth.
  * §5 the design assumption of a STAR entry: `star_entry_needs_no_start`, for the entry location too. The CURRENT
    witnesses: `rendered`, `kept_here`.
  * §6 a fact for one mark through the FLOW row: no kept location is lost (`tails_cover`); an N result has no location
    that the cleaner removed, except the root of a MUST fact (`tails_normal_true`). The same above the premise.

  * §7 the principal examples of the spec, row by row: `spec_cleaner`, `spec_join`, `spec_flow_at_call`, `spec_fact_at_call`.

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

/-- WITNESS: with independent sets the plain order is WRONG for a deeper leaf. Both rows exclude 7 below their roots. The
    deeper row has 7 at its root, and the upper row does not have it there. -/
theorem sub_deeper_wrong : (Excl.mk [7] []).sub ⟨[7], []⟩ = true ∧
    (Excl.mk [7] []).keeps [] 7 = true ∧ (Excl.mk [7] []).keeps ([1] ++ []) 7 = false := by decide

/-- WITNESS: the plain order can also keep a redundant row: `y.f.*(FLOW)` beside `y.*(FLOW\root{7})`. -/
theorem sub_stricter : (Excl.mk [] [7]).sub .none = false ∧ (Excl.mk [] [7]).subDeeper .none = true := by decide

/-- The kind of an excluded mark, one for each cleaner reach. -/
inductive Kind where
  | thisOnly
  | belowOnly
  | thisAndBelow
  deriving DecidableEq, Repr

def Kind.excludes : Kind → Path → Bool
  | .thisOnly, rest => rest.isEmpty
  | .belowOnly, rest => !rest.isEmpty
  | .thisAndBelow, _ => true

/-- The kind of the mark in the two sets. `none`: the mark is not excluded. -/
def Excl.kind (x : Excl) (mark : Nat) : Option Kind :=
  match x.root.contains mark, x.below.contains mark with
  | true, true => some .thisAndBelow
  | true, false => some .thisOnly
  | false, true => some .belowOnly
  | false, false => Option.none

/-- The kinds say the same as the two sets. -/
theorem kind_keeps (x : Excl) (rest : Path) (mark : Nat) :
    x.keeps rest mark = !((x.kind mark).any fun kind => kind.excludes rest) := by
  cases rest <;> simp only [Excl.keeps, Excl.kind] <;> cases x.root.contains mark <;> cases x.below.contains mark <;> rfl

def ofKind (mark : Nat) : Kind → Excl
  | .thisOnly => ⟨[], [mark]⟩
  | .belowOnly => ⟨[mark], []⟩
  | .thisAndBelow => ⟨[mark], [mark]⟩

/-- Each kind is one state of the two sets, so the two forms are equal in power. -/
theorem ofKind_kind (mark : Nat) (kind : Kind) : (ofKind mark kind).kind mark = some kind := by
  cases kind <;> simp [ofKind, Excl.kind]

/-- The join of two rows for one mark: the locations that BOTH rows exclude. `thisOnly` with `belowOnly` leaves nothing. -/
def Kind.join : Option Kind → Option Kind → Option Kind
  | some .thisAndBelow, y => y
  | x, some .thisAndBelow => x
  | some .thisOnly, some .thisOnly => some .thisOnly
  | some .belowOnly, some .belowOnly => some .belowOnly
  | _, _ => none

theorem join_kind (x y : Excl) (mark : Nat) : (x.join y).kind mark = Kind.join (x.kind mark) (y.kind mark) := by
  have h : ∀ a b : List Nat, (a.filter b.contains).contains mark = (a.contains mark && b.contains mark) := by
    intro a b; rw [Bool.eq_iff_iff]; simp [List.mem_filter]
  simp only [Excl.kind, Excl.join, h]
  cases x.root.contains mark <;> cases x.below.contains mark <;> cases y.root.contains mark <;>
    cases y.below.contains mark <;> rfl

/-- An `[any]` leaf has no root: it has one set, the marks that are out at EACH location (kind `thisAndBelow`). -/
def Excl.widen (x : Excl) : List Nat := x.below.filter x.root.contains

theorem widen_sound (x : Excl) (rest : Path) (mark : Nat) (h : x.keeps rest mark = true) : mark ∉ x.widen := by
  intro hm
  simp only [Excl.widen, List.mem_filter] at hm
  cases rest with
  | nil => simp only [Excl.keeps, hm.2] at h; cases h
  | cons f rest => simp only [Excl.keeps, List.contains_iff_mem.mpr hm.1] at h; cases h

/-- No larger set is sound. -/
theorem widen_least (x : Excl) (one : List Nat)
    (h : ∀ rest mark, x.keeps rest mark = true → mark ∉ one) : ∀ mark ∈ one, mark ∈ x.widen := by
  intro mark hm
  simp only [Excl.widen, List.mem_filter]
  constructor
  · cases hc : x.below.contains mark with
    | true => simpa using hc
    | false => exact absurd hm (h [0] mark (by simp only [Excl.keeps, hc]; rfl))
  · cases hc : x.root.contains mark with
    | true => rfl
    | false => exact absurd hm (h [] mark (by simp only [Excl.keeps, hc]; rfl))

/-- A MUST leaf says "at EACH location", so it excludes a mark that is out at ONE location or more. -/
def Excl.widenMust (x : Excl) : List Nat := x.below ++ x.root

theorem widenMust_exact (x : Excl) (mark : Nat) :
    mark ∉ x.widenMust ↔ ∀ rest, x.keeps rest mark = true := by
  simp only [Excl.widenMust, List.mem_append, not_or]
  constructor
  · intro h rest
    cases rest <;> simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    · exact h.2
    · exact h.1
  · intro h
    have h0 := h []
    have h1 := h [0]
    simp only [Excl.keeps, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h0 h1
    exact ⟨h1, h0⟩

/-- WITNESS: the set of an `[any]` leaf is wrong for a MUST leaf. T is out at the root, and the MUST leaf would say it. -/
theorem widen_wrong_for_must : 7 ∉ (Excl.mk [] [7]).widen ∧ (Excl.mk [] [7]).keeps [] 7 = false := by decide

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

/-- NEW: the cleaner excludes its mark with the kind of its reach at the leaf of the cleaned position. A leaf that is deeper
    has all its locations below the cleaned position. -/
def clean (reach : Reach) (mark : Nat) (depth : Path) (x : Excl) : Excl :=
  match reach, depth with
  | .exact, [] => ⟨x.below, mark :: x.root⟩
  | .exact, _ :: _ => x
  | .below, [] => ⟨mark :: x.below, x.root⟩
  | .below, _ :: _ => ⟨mark :: x.below, mark :: x.root⟩
  | .atAndBelow, _ => ⟨mark :: x.below, mark :: x.root⟩

def Reach.kind : Reach → Kind
  | .exact => .thisOnly
  | .below => .belowOnly
  | .atAndBelow => .thisAndBelow

/-- At the cleaned position the reach IS the kind. -/
theorem clean_kind (reach : Reach) (mark : Nat) : (clean reach mark [] .none).kind mark = some reach.kind := by
  cases reach <;> simp [clean, Excl.none, Excl.kind, Reach.kind]

/-- The leaf loses exactly the locations that the cleaner removes: each reach, each position. -/
theorem clean_exact (reach : Reach) (t : Nat) (depth : Path) (x : Excl) (rest : Path) (mark : Nat) :
    (clean reach t depth x).keeps rest mark = (x.keeps rest mark && !(reach.removes (depth ++ rest) && mark == t)) := by
  have hc : ∀ list : List Nat, (!(t :: list).contains mark) = (!list.contains mark && !(mark == t)) := by
    intro list; rw [List.contains_cons, Bool.not_or, Bool.and_comm]
  cases depth <;> cases reach <;> cases rest <;> simp only [clean, Excl.keeps, Reach.removes, hc] <;> simp_all

/-- WITNESS: a FLOW leaf `y.$` must keep the kind `belowOnly` too, although it has no location below. The store publishes the
    row `x.$ → y.$` as `x.* → y.*`: the value takes its fields with it. Without the mark the wide row says that T passes
    below, and the cleaner removes it there (`clean .below` against no change). -/
theorem point_needs_below :
    (Excl.none).keeps [] 7 = (clean .below 7 [] .none).keeps [] 7 ∧
    (Excl.none).keeps [1] 7 = true ∧ (clean .below 7 [] .none).keeps [1] 7 = false ∧
    Reach.below.removes ([] ++ [1]) = true := by decide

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

/-- NEW: one step keeps the leaf exact, at each location. -/
theorem step_exact (l l' : Leaf) (s : Step) (h : s.leaf clean l = some l') (rest : Path) (mark : Nat) :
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
      refine carry_next l ⟨l.src, l.dst, l.fields, clean reach t depth l.marks⟩ mark
        (fun rest => !(reach.removes (depth ++ rest) && mark == t)) _ rest rfl ?_ ?_
      · simp only [clean_exact reach t depth l.marks rest mark]
        exact (Bool.and_assoc _ _ _).symm
      · simp only [Step.run, restOf_shift hr rest]
        cases reach.removes (depth ++ rest) && mark == t <;> rfl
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
    ∀ rest mark, l'.carry (l.src ++ rest) mark = (l.carry (l.src ++ rest) mark).bind fun out => runCode steps out mark
  | [], l, l', h, rest, mark => by
    simp only [runLeaf, Option.some.injEq] at h
    subst h
    cases l.carry (l.src ++ rest) mark <;> rfl
  | s :: steps, l, l', h, rest, mark => by
    simp only [runLeaf] at h
    cases hs : s.leaf clean l with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      have hstep := step_exact l mid s hs rest mark
      have hmore := runLeaf_exact steps mid l' h rest mark
      rw [leaf_src hs] at hmore
      rw [hmore, hstep]
      cases l.carry (l.src ++ rest) mark <;> rfl

theorem start_carry (path rest : Path) (mark : Nat) : (start path).carry (path ++ rest) mark = some (path ++ rest) := by
  have h : (admits [] rest && Excl.none.keeps rest mark) = true := by cases rest <;> rfl
  simp only [Leaf.carry, start, restOf_append, h, if_true]

/-- NEW: the FLOW row says what the code does, for each mark and each location, its premise too. Not more and not less. -/
theorem route_exact (steps : List Step) (path : Path) (row : Leaf) (h : runLeaf clean steps (start path) = some row)
    (rest : Path) (mark : Nat) : row.carry (path ++ rest) mark = runCode steps (path ++ rest) mark := by
  have := runLeaf_exact steps (start path) row h rest mark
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

/-- The exclusions of a caller leaf that is ABOVE the premise of the row, at `f :: more`. The row reads locations below the
    caller leaf only. The result has an any tail, so it takes `widen` or `widenMust` of this. -/
def afterAbove (row caller : Excl) : Excl := ⟨caller.below ++ row.below, caller.below ++ row.root⟩

theorem afterAbove_exact (row caller : Excl) (f : Nat) (more rest : Path) (mark : Nat) :
    (afterAbove row caller).keeps rest mark = (caller.keeps (f :: more ++ rest) mark && row.keeps rest mark) := by
  cases rest <;> simp [afterAbove, Excl.keeps, Bool.not_or]

/-- WITNESS: the plain union of both sets is wrong below the premise. The callee cleans 7 below `x`. The caller has 7 at the
    root of its leaf `x.f.*`, which is below `x`. -/
theorem union_wrong : (after ⟨[7], []⟩ .none [1]).keeps [] 7 = false ∧ (Excl.mk [7] []).keeps ([1] ++ []) 7 = false ∧
    (Excl.mk ([] ++ [7]) ([] ++ [])).keeps [] 7 = true := by decide

/-- The leaf after the call says what the caller leaf and then the row say, at each location. With `route_exact` for the
    row, the leaf is exact again. -/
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

/-- THE ASSUMPTION, now a theorem: the entry `x.path.*(T)` needs no other start. A FLOW row of the route, with its premise at
    the entry or above it, carries `T` from each location of the entry, exactly as the code does. -/
theorem star_entry_needs_no_start (steps : List Step) (above more : Path) (row : Leaf)
    (h : runLeaf clean steps (start above) = some row) (rest : Path) (mark : Nat) :
    row.carry ((above ++ more) ++ rest) mark = runCode steps ((above ++ more) ++ rest) mark := by
  rw [List.append_assoc]
  exact route_exact steps above row h (more ++ rest) mark

/-- `render`: `ret = x; RemoveMark(T, ret)`. Variables `x = 0`, `ret = 1`; fields `f = 10`, `g = 11`; `T = 7`. -/
def render : List Step := [.move [0] [1] [], .reset [1] .exact 7]

/-- WITNESS, CURRENT: the code moves T from `x.f.g` to `ret.f.g`, and the row does not say it. NEW says it, and it still
    does not carry T at the cleaned position. -/
theorem rendered :
    runCode render [0, 10, 11] 7 = some [1, 10, 11] ∧
    (runLeaf cleanCur render (start [0])).map (·.carry [0, 10, 11] 7) = some none ∧
    (runLeaf clean render (start [0])).map (·.carry [0, 10, 11] 7) = some (some [1, 10, 11]) ∧
    runCode render [0] 7 = none ∧ (runLeaf clean render (start [0])).map (·.carry [0] 7) = some none := by decide

/-- WITNESS, CURRENT: a below-only cleaner keeps T at `x`, and the row does not say it. NEW says it, and nothing below. -/
theorem kept_here :
    runCode [.move [0] [1] [], .reset [1] .below 7] [0] 7 = some [1] ∧
    (runLeaf cleanCur [.move [0] [1] [], .reset [1] .below 7] (start [0])).map (·.carry [0] 7) = some none ∧
    (runLeaf clean [.move [0] [1] [], .reset [1] .below 7] (start [0])).map (·.carry [0] 7) = some (some [1]) ∧
    (runLeaf clean [.move [0] [1] [], .reset [1] .below 7] (start [0])).map (·.carry [0, 10] 7) = some none := by decide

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
    `root`, `below`: the row keeps the mark at its root, and below it. The two middle cases are new. They are the table of the
    exact and of the below-only cleaner for a fact of one mark (ap.md §4.7); an exact cleaner does not change a MUST fact
    (rule R2). -/
def tailsAt (root below : Bool) (tail : Tail) : List (Tail × Bool) :=
  match root, below with
  | true, true => [(tail, match tail with | .any => false | _ => true)]
  | false, true => match tail with
    | .exact => []
    | .star => [(.any, false)]
    | .any => [(.any, false)]
    | .must => [(.must, true)]
  | true, false => [(.exact, match tail with | .any => false | _ => true)]
  | false, false => []

/-- No kept location is lost. -/
theorem tails_cover (x : Excl) (mark : Nat) (tail : Tail) (rest : Path) (hloc : tail.locs rest = true)
    (hkeep : x.keeps rest mark = true) :
    ∃ r ∈ tailsAt (x.keeps [] mark) (x.keeps [0] mark) tail, r.1.locs rest = true := by
  cases rest with
  | nil =>
    rw [hkeep]
    cases x.keeps [0] mark
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_self, hloc⟩
  | cons f more =>
    have hb : x.keeps [0] mark = true := hkeep
    rw [hb]
    cases x.keeps [] mark <;> cases tail <;> simp_all [tailsAt, Tail.locs]

/-- The result tails of a caller fact ABOVE the premise. The fact has an any tail. A MUST fact has each location of the
    premise, so its result has the layer of the fact, as at the premise. Each other fact gives D. -/
def tailsAbove (root below : Bool) (tail : Tail) : List (Tail × Bool) :=
  match root, below, tail with
  | _, true, .must => [(.must, true)]
  | _, true, _ => [(.any, false)]
  | true, false, .must => [(.exact, true)]
  | true, false, _ => [(.exact, false)]
  | false, false, _ => []

theorem tailsAbove_cover (x : Excl) (mark : Nat) (tail : Tail) (rest : Path) (hkeep : x.keeps rest mark = true) :
    ∃ r ∈ tailsAbove (x.keeps [] mark) (x.keeps [0] mark) tail, r.1.locs rest = true := by
  cases rest with
  | nil => rw [hkeep]; cases x.keeps [0] mark <;> cases tail <;> simp [tailsAbove, Tail.locs]
  | cons f more =>
    have hb : x.keeps [0] mark = true := hkeep
    rw [hb]; cases x.keeps [] mark <;> cases tail <;> simp [tailsAbove, Tail.locs]

/-- Only a MUST fact gives an N result, and its locations are kept by the row, except the root under an exact reset (R2). -/
theorem tailsAbove_normal_true (x : Excl) (mark : Nat) (tail : Tail) (rest : Path) (r : Tail × Bool)
    (hr : r ∈ tailsAbove (x.keeps [] mark) (x.keeps [0] mark) tail) (hn : r.2 = true) (hloc : r.1.locs rest = true) :
    tail = .must ∧ (rest ≠ [] → x.keeps rest mark = true) := by
  have hb : ∀ f more, x.keeps (f :: more) mark = x.keeps [0] mark := fun _ _ => rfl
  cases h1 : x.keeps [0] mark <;> cases h0 : x.keeps [] mark <;> rw [h0, h1] at hr <;> cases tail <;> cases rest <;>
    simp_all [tailsAbove, Tail.locs]

/-- An N result has only locations that the row keeps, except the root of a MUST fact under an exact reset (R2, CURRENT). -/
theorem tails_normal_true (x : Excl) (mark : Nat) (tail : Tail) (rest : Path) (r : Tail × Bool)
    (hr : r ∈ tailsAt (x.keeps [] mark) (x.keeps [0] mark) tail) (hn : r.2 = true) (hloc : r.1.locs rest = true)
    (hmust : tail ≠ .must ∨ rest ≠ []) : x.keeps rest mark = true := by
  have hb : ∀ f more, x.keeps (f :: more) mark = x.keeps [0] mark := fun _ _ => rfl
  cases h1 : x.keeps [0] mark <;> cases h0 : x.keeps [] mark <;> rw [h0, h1] at hr <;> cases tail <;> cases rest <;>
    simp_all [tailsAt, Tail.locs]

/-! ## 7. The principal examples of the spec

  Field `f = 10`, `h = 12`; T = 7. `this`, `belowT`, `both` are the three kinds of T. -/

private def this : Excl := ⟨[], [7]⟩
private def belowT : Excl := ⟨[7], []⟩
private def both : Excl := ⟨[7], [7]⟩

/-- §4.2: the leaves `x.*` and `x.f.*` after `RemoveMark(T, x)` with each reach, NEW. CURRENT gives `both` in each case. -/
theorem spec_cleaner :
    clean .exact 7 [] .none = this ∧ clean .below 7 [] .none = belowT ∧ clean .atAndBelow 7 [] .none = both ∧
    clean .exact 7 [10] .none = .none ∧ clean .below 7 [10] .none = both ∧ clean .atAndBelow 7 [10] .none = both ∧
    (clean .below 7 [] this).kind 7 = some .thisAndBelow ∧
    (∀ reach ∈ [Reach.exact, .below, .atAndBelow], ∀ depth ∈ [[], [10]], cleanCur reach 7 depth .none = both) := by decide

/-- §4.3: the join of two rows. -/
theorem spec_join :
    this.join .none = .none ∧ this.join this = this ∧ this.join belowT = .none ∧ this.join both = this ∧
    belowT.join both = belowT ∧ both.join both = both := by decide

/-- §4.4: a FLOW leaf of the caller through the row `x.f.* → ret.g.*` with T *this only*, then *below only*. The leaf is
    `x.f.*`, `x.f.h.*`, `x.[any]` (its tail takes `widen`), `x.[any-taint]` (`widenMust`). -/
theorem spec_flow_at_call :
    after this .none [] = this ∧ after this .none [12] = .none ∧
    (afterAbove this .none).widen = [] ∧ (afterAbove this .none).widenMust = [7] ∧
    after belowT .none [] = belowT ∧ after belowT .none [12] = both ∧
    (afterAbove belowT .none).widen = [] ∧ (afterAbove belowT .none).widenMust = [7] := by decide

/-- §4.5: a T fact at the premise `x.f` and above it. First the row with T *this only*, then *below only*. A fact below the
    premise is `Excl.keeps` at `[12]`: it moves for *this only*, and not for *below only*. -/
theorem spec_fact_at_call :
    this.keeps [12] 7 = true ∧ belowT.keeps [12] 7 = false ∧
    tailsAt false true .exact = [] ∧ tailsAt false true .star = [(.any, false)] ∧
    tailsAt false true .any = [(.any, false)] ∧ tailsAt false true .must = [(.must, true)] ∧
    tailsAbove false true .must = [(.must, true)] ∧ tailsAbove false true .any = [(.any, false)] ∧
    tailsAt true false .exact = [(.exact, true)] ∧ tailsAt true false .star = [(.exact, true)] ∧
    tailsAt true false .any = [(.exact, false)] ∧ tailsAt true false .must = [(.exact, true)] ∧
    tailsAbove true false .must = [(.exact, true)] ∧ tailsAbove true false .any = [(.exact, false)] := by decide

end ApSpec.FlowRootExclusion

#print axioms ApSpec.FlowRootExclusion.join_exact
#print axioms ApSpec.FlowRootExclusion.sub_exact
#print axioms ApSpec.FlowRootExclusion.subDeeper_exact
#print axioms ApSpec.FlowRootExclusion.sub_deeper_wrong
#print axioms ApSpec.FlowRootExclusion.sub_stricter
#print axioms ApSpec.FlowRootExclusion.kind_keeps
#print axioms ApSpec.FlowRootExclusion.ofKind_kind
#print axioms ApSpec.FlowRootExclusion.join_kind
#print axioms ApSpec.FlowRootExclusion.widen_sound
#print axioms ApSpec.FlowRootExclusion.widen_least
#print axioms ApSpec.FlowRootExclusion.widenMust_exact
#print axioms ApSpec.FlowRootExclusion.widen_wrong_for_must
#print axioms ApSpec.FlowRootExclusion.clean_kind
#print axioms ApSpec.FlowRootExclusion.clean_exact
#print axioms ApSpec.FlowRootExclusion.point_needs_below
#print axioms ApSpec.FlowRootExclusion.clean_extends
#print axioms ApSpec.FlowRootExclusion.cleanCur_gap
#print axioms ApSpec.FlowRootExclusion.step_exact
#print axioms ApSpec.FlowRootExclusion.runLeaf_exact
#print axioms ApSpec.FlowRootExclusion.route_exact
#print axioms ApSpec.FlowRootExclusion.same_route
#print axioms ApSpec.FlowRootExclusion.after_exact
#print axioms ApSpec.FlowRootExclusion.afterAbove_exact
#print axioms ApSpec.FlowRootExclusion.union_wrong
#print axioms ApSpec.FlowRootExclusion.call_exact
#print axioms ApSpec.FlowRootExclusion.star_entry_needs_no_start
#print axioms ApSpec.FlowRootExclusion.rendered
#print axioms ApSpec.FlowRootExclusion.kept_here
#print axioms ApSpec.FlowRootExclusion.no_reset_equal
#print axioms ApSpec.FlowRootExclusion.tails_cover
#print axioms ApSpec.FlowRootExclusion.tailsAbove_cover
#print axioms ApSpec.FlowRootExclusion.tailsAbove_normal_true
#print axioms ApSpec.FlowRootExclusion.tails_normal_true
#print axioms ApSpec.FlowRootExclusion.spec_cleaner
#print axioms ApSpec.FlowRootExclusion.spec_join
#print axioms ApSpec.FlowRootExclusion.spec_flow_at_call
#print axioms ApSpec.FlowRootExclusion.spec_fact_at_call
