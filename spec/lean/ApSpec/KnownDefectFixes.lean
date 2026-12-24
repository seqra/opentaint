/-! # PROPOSED: the fixes of the known defects 2 to 6 and 8

  The model of spec/known-defect-fixes.md, without the rule "mark kinds" (FlowRootExclusion.lean). The engine does not have
  these rules. Each section has the claim that the fix needs and the CURRENT witness.

  * §1 defect 4, mark-copy protection: a row that used a copy of ONE mark is protected. `cover_safe`: an unprotected row has
    only routes that the FLOW row has too. Witness `copied`.
  * §10.3 defect 3, target ports (withdrawn, "one graph" of OneGraph.lean replaces it): a target is found INSIDE a block, so its demand is asked at each port. `target_exact`,
    `target_extends`. Witness `forever5`.
  * §3 defect 2, loop readers (NOT proposed): a loop drops a value only if no chain of its saved rows brings it to a reader.
    `drop_safe`, `keep_extends`. Witness `loop5`.
  * §4 defects 5 and 6, precise start: a MUST fact ONE field below an `[any]` entry starts as it is. `must_start_exact`,
    `coarse_start_more` (why the CURRENT start must be DEMAND), `start_path` (the number of starts does not grow),
    `deeper_same`. Witness `inspects`. Not repaired: `inspects_deep`. The deep form is rejected: `paths_count`,
    `deep_injective`, `burst`. `spec_starts`: the principal examples of the spec.
  * §5 defect 8, exit rows: the saved rows of the exceptional exit. `exit_extends`, `exit_complete`. Witness `thrown`.

  Not modeled: the convergence of the runs (measured only), field limits, layers of a whole run, more than one mark.
-/

namespace ApSpec.KnownDefectFixes

abbrev Path := List Nat

/-! ## 1. Mark-copy protection (defect 4) -/

/-- An edge of a rule or of the code: it moves `src.rest` to `dst.rest`, for every mark or for one mark. -/
structure Edge where
  only : Option Nat
  src : Path
  dst : Path
  deriving DecidableEq, Repr

def Edge.speaks (e : Edge) (mark : Nat) : Bool :=
  match e.only with
  | none => true
  | some t => t == mark

/-- The FLOW row speaks for all marks, so it has the routes that use no edge of one mark. -/
def isFlow (route : List Edge) : Bool := route.all fun e => e.only.isNone

/-- NEW: a route that used an edge of one mark is protected. CURRENT protects the results of cleaners and assignments only. -/
def isProtected (route : List Edge) : Bool := route.any fun e => e.only.isSome

/-- The routes of the row for `mark`, and of the FLOW row. -/
def rowOf (routes : List (List Edge)) (mark : Nat) : List (List Edge) :=
  routes.filter fun route => route.all fun e => e.speaks mark

def flowRowOf (routes : List (List Edge)) : List (List Edge) := routes.filter isFlow

theorem isFlow_of_unprotected : ∀ route : List Edge, isProtected route = false → isFlow route = true
  | [], _ => rfl
  | e :: route, h => by
    simp only [isProtected, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [isFlow, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, isFlow_of_unprotected route h.2⟩
    cases hm : e.only with
    | none => rfl
    | some t => rw [hm] at h; cases h.1

/-- A FLOW row may cover the unprotected part of a row for one mark: it has all routes of that part. -/
theorem cover_safe (routes : List (List Edge)) (mark : Nat) (route : List Edge) (h : route ∈ rowOf routes mark)
    (hu : isProtected route = false) : route ∈ flowRowOf routes := by
  simp only [rowOf, flowRowOf, List.mem_filter] at h ⊢
  exact ⟨h.1, isFlow_of_unprotected route hu⟩

/-- `ext(a)`: `result.g = a.h.f` for each mark, and `CopyMark(T, a.h.f, result.h.g)`. `h = 1`, `f = 2`, `g = 3`, `T = 7`. -/
def ext : List (List Edge) := [[⟨none, [1, 2], [3]⟩], [⟨some 7, [1, 2], [1, 3]⟩]]

/-- WITNESS: the row for T has two routes and the FLOW row has one. CURRENT marks none as protected, so the cover drops the
    second route. P protects exactly this one. -/
theorem copied : (rowOf ext 7).length = 2 ∧ (flowRowOf ext).length = 1 ∧
    (rowOf ext 7).filter isProtected = [[⟨some 7, [1, 2], [1, 3]⟩]] := by decide

/-! ## 2. Target ports (defect 3) -/

/-- A demand pair of a block: `entry → target` at one port of the block. -/
structure Pair where
  entry : Nat
  port : Nat
  deriving DecidableEq, Repr

/-- CURRENT asks the normal output ports only. -/
def acceptsCur (normal : List Nat) (pairs : List Pair) (entry : Nat) : Bool :=
  pairs.any fun p => p.entry == entry && normal.contains p.port

/-- T: the premise of the found target must be demanded. The port of the pair is not read. -/
def accepts (pairs : List Pair) (entry : Nat) : Bool := pairs.any fun p => p.entry == entry

theorem target_exact (pairs : List Pair) (entry : Nat) :
    accepts pairs entry = true ↔ ∃ port, Pair.mk entry port ∈ pairs := by
  simp only [accepts, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.port, hp⟩
  · rintro ⟨port, hp⟩; exact ⟨_, hp, rfl⟩

/-- NEW hands off all that CURRENT hands off. -/
theorem target_extends (normal : List Nat) (pairs : List Pair) (entry : Nat) (h : acceptsCur normal pairs entry = true) :
    accepts pairs entry = true := by
  simp only [acceptsCur, accepts, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨p, hp, he, _⟩ := h
  exact ⟨p, hp, he⟩

/-- WITNESS, F5 of `forever5`: the pair `x.f.$ → observer` is at the artificial exits 16, 17, 18. The repeat port is 8. -/
theorem forever5 : acceptsCur [8] [⟨1, 16⟩, ⟨1, 17⟩, ⟨1, 18⟩] 1 = false ∧
    accepts [⟨1, 16⟩, ⟨1, 17⟩, ⟨1, 18⟩] 1 = true := by decide

/-! ## 3. Loop readers (defect 2, not proposed) -/

section Loop
variable {V : Type} [DecidableEq V]

/-- `w` can be made from `v` by saved rows of the loop. `step v`: the results of one row, cut by the field limit. -/
inductive Reaches (step : V → List V) : V → V → Prop
  | refl (v : V) : Reaches step v v
  | next {v w u : V} : Reaches step v w → u ∈ step w → Reaches step v u

/-- One round of the search. -/
def grow (step : V → List V) (seen : List V) : List V :=
  seen ++ (seen.flatMap step).filter fun w => !seen.contains w

def search (step : V → List V) : Nat → List V → List V
  | 0, seen => seen
  | n + 1, seen => search step n (grow step seen)

/-- The search is complete: no step leaves the set. The engine stops when its queue is empty, which is this state. -/
def isClosed (step : V → List V) (seen : List V) : Bool := seen.all fun v => (step v).all seen.contains

theorem closed_complete (step : V → List V) (seen : List V) (hc : isClosed step seen = true) (v : V) (hv : v ∈ seen) :
    ∀ w, Reaches step v w → w ∈ seen := by
  intro w h
  induction h with
  | refl => exact hv
  | next _ hu ih =>
    simp only [isClosed, List.all_eq_true] at hc
    simpa using hc _ ih _ hu

theorem search_sound (step : V → List V) (v : V) : ∀ n seen, (∀ w ∈ seen, Reaches step v w) →
    ∀ w ∈ search step n seen, Reaches step v w
  | 0, _, h => h
  | n + 1, seen, h => by
    apply search_sound step v n (grow step seen)
    intro w hw
    simp only [grow, List.mem_append, List.mem_filter, List.mem_flatMap] at hw
    rcases hw with hw | ⟨⟨u, hu, hs⟩, _⟩
    · exact h w hw
    · exact .next (h u hu) hs

/-- CURRENT keeps a value that something reads directly. -/
def keepCur (reads : V → Bool) (v : V) : Bool := reads v

/-- L asks the search only if nothing reads the value directly. -/
def keep (reads : V → Bool) (seen : List V) (v : V) : Bool := reads v || seen.any reads

omit [DecidableEq V] in
/-- NEW keeps all that CURRENT keeps. -/
theorem keep_extends (reads : V → Bool) (seen : List V) (v : V) (h : keepCur reads v = true) : keep reads seen v = true := by
  simp only [keepCur, keep] at h ⊢; rw [h]; rfl

/-- A value that NEW drops has no reader, after any number of saved rows. -/
theorem drop_safe (step : V → List V) (reads : V → Bool) (seen : List V) (hc : isClosed step seen = true) (v : V)
    (hv : v ∈ seen) (hd : keep reads seen v = false) : ∀ w, Reaches step v w → reads w = false := by
  intro w hw
  have hm := closed_complete step seen hc v hv w hw
  simp only [keep, Bool.or_eq_false_iff, List.any_eq_false] at hd
  cases hr : reads w with
  | false => rfl
  | true => exact absurd hr (hd.2 w hm)

/-- A value that only NEW keeps has a real chain to a reader. So NEW keeps no value without a reason. -/
theorem keep_reason (step : V → List V) (reads : V → Bool) (n : Nat) (v : V)
    (hk : keep reads (search step n [v]) v = true) : ∃ w, Reaches step v w ∧ reads w = true := by
  simp only [keep, Bool.or_eq_true, List.any_eq_true] at hk
  rcases hk with h | ⟨w, hw, hr⟩
  · exact ⟨v, .refl v, h⟩
  · exact ⟨w, search_sound step v n [v] (fun u hu => by simp at hu; subst hu; exact .refl _) w hw, hr⟩

end Loop

/-- WITNESS, B6 of `loop5`. A value is the number of fields in `x.f^n.$`. The saved row is `x.* → x.f.*`, cut at 5 fields.
    The entry is `x.f^3.[any]`. CURRENT drops `x.f.f.$`; NEW keeps it. -/
theorem loop5 :
    let step := fun n : Nat => if n < 5 then [n + 1] else []
    let reads := fun n : Nat => decide (3 ≤ n)
    keepCur reads 2 = false ∧ keep reads (search step 4 [2]) 2 = true ∧ isClosed step (search step 4 [2]) = true := by decide

/-- WITNESS: the November boundary holds. The identity row `x.* → x.*` is not a reason to keep a value. -/
theorem identity_is_no_reader : keep (fun _ : Nat => false) (search (fun n => [n]) 3 [2]) 2 = false := by decide

/-! ## 4. Precise start (defects 5 and 6) -/

/-- The first field below the path is not in `fields`. -/
def admits (fields : List Nat) : Path → Bool
  | [] => true
  | f :: _ => !fields.contains f

/-- The rest of `loc` below `path`. -/
def restOf : Path → Path → Option Path
  | [], loc => some loc
  | _ :: _, [] => none
  | a :: path, b :: loc => if a = b then restOf path loc else none

/-- The locations of `path.[any-taint]/fields`, and of `path.*/fields`. -/
def has (path : Path) (fields : List Nat) (loc : Path) : Bool :=
  match restOf path loc with
  | some rest => admits fields rest
  | none => false

structure Start where
  path : Path
  fields : List Nat
  normal : Bool
  deriving DecidableEq, Repr

/-- CURRENT, for the entry `entry.[any](T)` and the added fact `entry.f.more.[any-taint]/fields`: the first field and STAR. -/
def startCur (entry : Path) (f : Nat) (_more : Path) (_fields : List Nat) : Start := ⟨entry ++ [f], [], false⟩

/-- NEW: a MUST fact one field below the entry starts as it is. A deeper fact keeps the CURRENT start. -/
def startNew (entry : Path) (f : Nat) (more : Path) (fields : List Nat) : Start :=
  match more with
  | [] => ⟨entry ++ [f], fields, true⟩
  | _ :: _ => startCur entry f more fields

/-- REJECTED, the deep form: each fact starts as it is. -/
def startDeep (entry : Path) (f : Nat) (more : Path) (fields : List Nat) : Start := ⟨entry ++ f :: more, fields, true⟩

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

/-- NEW: the start has the locations of the fact, not more and not less. T is at each of them, so the start is NORMAL. -/
theorem must_start_exact (entry : Path) (f : Nat) (fields : List Nat) (loc : Path) :
    has (startNew entry f [] fields).path (startNew entry f [] fields).fields loc = has (entry ++ [f]) fields loc := rfl

/-- The rule changes no start of a deeper fact. -/
theorem deeper_same (entry : Path) (f g : Nat) (more : Path) (fields : List Nat) :
    startNew entry f (g :: more) fields = startCur entry f (g :: more) fields := rfl

/-- The guard stays: the path of a start is the entry and ONE field. So the facts below one entry give at most one start path
    for each first field, however many and however deep they are. -/
theorem start_path (entry : Path) (f : Nat) (more : Path) (fields : List Nat) :
    (startNew entry f more fields).path = entry ++ [f] := by
  cases more <;> rfl

/-- CURRENT is complete too: its start has each location of the fact. -/
theorem coarse_start_covers (entry : Path) (f : Nat) (more : Path) (fields : List Nat) (loc : Path)
    (h : has (entry ++ f :: more) fields loc = true) :
    has (startCur entry f more fields).path (startCur entry f more fields).fields loc = true := by
  simp only [has] at h
  split at h
  · rename_i rest hr
    rw [restOf_eq hr, show entry ++ f :: more ++ rest = (entry ++ [f]) ++ (more ++ rest) by simp]
    simp only [startCur, has, restOf_append]
    cases more ++ rest <;> rfl
  · cases h

/-- But its start has the location `entry.f`, which the fact does not have if it is deeper. So the start cannot be NORMAL. -/
theorem coarse_start_more (entry : Path) (f g : Nat) (more : Path) (fields : List Nat) :
    has (startCur entry f (g :: more) fields).path [] (entry ++ [f]) = true ∧
    has (entry ++ f :: g :: more) fields (entry ++ [f]) = false := by
  constructor
  · have := restOf_append (entry ++ [f]) []
    simp only [List.append_nil] at this
    simp only [startCur, has, this]; rfl
  · have : ∀ entry : Path, restOf (entry ++ f :: g :: more) (entry ++ [f]) = none := by
      intro entry
      induction entry with
      | nil => simp [restOf]
      | cons a entry ih => simpa [restOf] using ih
    simp only [has, this]

/-- C5: a start gets the exits of an entry `entry.[any]/out` if it is at the entry or one field below. The rule needs no other path:
    only the MUST tail is new at the second place. -/
def exits (entry : Path) (start : Path) : Bool :=
  match restOf entry start with
  | some [] => true
  | some [_] => true
  | _ => false

theorem must_start_exits (entry : Path) (f : Nat) (more : Path) (fields : List Nat) :
    exits entry (startNew entry f more fields).path = true := by
  rw [start_path]; simp [exits, restOf_append]

/-- WITNESS, `twoInspects`: the entry `a.[any]`, the added fact `a.f.[any-taint]`. CURRENT: DEMAND. NEW: NORMAL. -/
theorem inspects : (startCur [0] 1 [] []).normal = false ∧ (startNew [0] 1 [] []).normal = true := by decide

/-- WITNESS, `twoInspectsDeep`: one more box. The rule does not help: the start is DEMAND, as now. -/
theorem inspects_deep : (startNew [0] 1 [1] []).normal = false := by decide

/-- The principal examples of the spec, §1. Entry `x.[any] (T)`; `f = 1`, `g = 2`, `h = 3`. The facts `x.f.[any-taint]`,
    `x.f.[any-taint]/{h}`, `x.f.g.[any-taint]`. -/
theorem spec_starts :
    startCur [0] 1 [] [] = ⟨[0, 1], [], false⟩ ∧ startNew [0] 1 [] [] = ⟨[0, 1], [], true⟩ ∧
    startNew [0] 1 [] [3] = ⟨[0, 1], [3], true⟩ ∧ startNew [0] 1 [2] [] = ⟨[0, 1], [], false⟩ := by decide

/-! ### Why not the deep form -/

/-- All paths with `n` fields, each one `0` or `1`. A loop or a recursion that writes one of two fields makes all of them. -/
def paths : Nat → List Path
  | 0 => [[]]
  | n + 1 => (paths n).map (0 :: ·) ++ (paths n).map (1 :: ·)

theorem paths_count : ∀ n, (paths n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp only [paths, List.length_append, List.length_map, paths_count n, Nat.pow_succ]; omega

/-- The deep form gives different facts different start paths, so it keeps all of them. -/
theorem deep_injective (entry : Path) (f g : Nat) (more rest : Path)
    (h : (startDeep entry f more []).path = (startDeep entry g rest []).path) : f :: more = g :: rest :=
  List.append_cancel_left h

/-- The start paths of a rule for the facts `entry.p.[any-taint]`, `p` in `ps`. -/
def startPaths (rule : Path → Nat → Path → List Nat → Start) (ps : List Path) : List Path :=
  (ps.filterMap fun p => match p with | [] => none | f :: more => some (rule [] f more []).path).eraseDups

/-- WITNESS: 16 facts, four fields deep. The deep form has 16 start paths, NEW and CURRENT have 2. This is
    `LoopOutputRestrictionTest`, "binary path family has two retained first-field images". -/
theorem burst : (startPaths startDeep (paths 4)).length = 16 ∧ (startPaths startNew (paths 4)).length = 2 ∧
    (startPaths startCur (paths 4)).length = 2 := by decide

/-! ## 5. Exit rows (defect 8) -/

/-- A saved row of a block: it goes from `src` to `dst`. A backward run enters the block at `dst`. -/
structure Row where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr

/-- CURRENT asks for the rows at the port of the edge that it follows. -/
def rowsCur (rows : List Row) (port : Nat) : List Row := rows.filter fun r => r.dst == port

/-- NEW: at the exceptional exit it asks for the rows of the logical exit port too. -/
def rowsNew (rows : List Row) (port exit : Nat) : List Row := rows.filter fun r => r.dst == port || r.dst == exit

theorem exit_extends (rows : List Row) (port exit : Nat) (r : Row) (h : r ∈ rowsCur rows port) :
    r ∈ rowsNew rows port exit := by
  simp only [rowsCur, rowsNew, List.mem_filter, Bool.or_eq_true] at h ⊢
  exact ⟨h.1, Or.inl h.2⟩

/-- Each row that a forward run saved at the exceptional exit is found, whatever edge the backward run follows. -/
theorem exit_complete (rows : List Row) (port exit : Nat) (r : Row) (hr : r ∈ rows) (he : r.dst = exit) :
    r ∈ rowsNew rows port exit := by
  simp only [rowsNew, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
  exact ⟨hr, Or.inr he⟩

/-- WITNESS, B2 of `loop4Throw`: the row goes from port 8 to the exceptional exit (4). The backward run enters at port 18. -/
theorem thrown : rowsCur [⟨8, 4⟩] 18 = [] ∧ rowsNew [⟨8, 4⟩] 18 4 = [⟨8, 4⟩] := by decide

end ApSpec.KnownDefectFixes

#print axioms ApSpec.KnownDefectFixes.cover_safe
#print axioms ApSpec.KnownDefectFixes.copied
#print axioms ApSpec.KnownDefectFixes.target_exact
#print axioms ApSpec.KnownDefectFixes.target_extends
#print axioms ApSpec.KnownDefectFixes.forever5
#print axioms ApSpec.KnownDefectFixes.closed_complete
#print axioms ApSpec.KnownDefectFixes.keep_extends
#print axioms ApSpec.KnownDefectFixes.drop_safe
#print axioms ApSpec.KnownDefectFixes.keep_reason
#print axioms ApSpec.KnownDefectFixes.loop5
#print axioms ApSpec.KnownDefectFixes.identity_is_no_reader
#print axioms ApSpec.KnownDefectFixes.must_start_exact
#print axioms ApSpec.KnownDefectFixes.deeper_same
#print axioms ApSpec.KnownDefectFixes.start_path
#print axioms ApSpec.KnownDefectFixes.coarse_start_covers
#print axioms ApSpec.KnownDefectFixes.coarse_start_more
#print axioms ApSpec.KnownDefectFixes.must_start_exits
#print axioms ApSpec.KnownDefectFixes.inspects
#print axioms ApSpec.KnownDefectFixes.inspects_deep
#print axioms ApSpec.KnownDefectFixes.spec_starts
#print axioms ApSpec.KnownDefectFixes.paths_count
#print axioms ApSpec.KnownDefectFixes.deep_injective
#print axioms ApSpec.KnownDefectFixes.burst
#print axioms ApSpec.KnownDefectFixes.exit_extends
#print axioms ApSpec.KnownDefectFixes.exit_complete
#print axioms ApSpec.KnownDefectFixes.thrown
