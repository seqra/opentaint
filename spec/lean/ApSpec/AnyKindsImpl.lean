import ApSpec.AnyKindsOps

/-!
  ApSpec.AnyKindsImpl — the implementation-level model of `spec/any-kinds-implementation.md`.

  The spec operations (`ApSpec.AnyKindsOps`) work on single rows and facts. The engine works on trees, on stores that
  return deltas, and on compiled edges. This file proves that the engine forms of the proposal compute the spec values:

  * §1 `KindMap`: a sparse map (an entry only for `ro` and `wo`; no entry = `rw`) joined by `merge` gives the K.4 join
    of the spec (`merge_kind`) and keeps its invariant (`merge_wf`).
  * §2 The delta with kinds: a position is in the delta when it is new or when its kind changes (`delta`). A subscriber
    that merges the deltas holds the store (`view_seq`); without kinds the delta is the CURRENT delta (`delta_cur`); a
    position is delivered at most twice (`deliveries_le_two`, the engine form of DV1 `changes_le_one`).
  * §3 One compiled edge per row kind: `callKind`, `moveKind` and `keyFires` read the row conclusion only through its
    tail (with the kind), its mark, its exclusion and its layer, not through its path (`callKind_leaf_free`,
    `keyFires_leaf_free`). So one edge serves every leaf of one kind in a group.
  * §4 The lift loop: the lift goes into every covering row only when the loop computes the covered part from the
    original arrival (`subtractLift_eq_insertNew`); the loop that uses the rest misses a covering row
    (`naive_lift_misses`).
  * §5 The entry index: the builder join of the pair kinds per entry is `entryKindOf` (`indexKind_eq_entryKindOf`).
  * §6 The walk condition of the key rule above the premise is `instanceCovers` (`instanceCovers_above`).

  Constructive proofs only; `#print axioms` at the end.
-/

namespace ApSpec.AnyKindsImpl

open ApSpec.AnyKinds (Kind)
open ApSpec.AnyKindsOps

/-! ## 1. The kind map (`KindMap`) -/

/-- A tree at the level of its `[any]` positions. `pos p`: the tree has an `[any]` leaf at `p`. `entry p`: the
    `KindMap` entry of `p`; `none` is no entry, the kind `rw`. FLOW: `κ = Path`; TAINT: `κ = Path × mark`. -/
structure KTree (κ : Type) where
  pos : κ → Bool
  entry : κ → Option Kind

variable {κ : Type}

/-- The kind of a position: the entry, or `rw` (`KindMap.kindOf`). -/
def KTree.kindOf (t : KTree κ) (p : κ) : Kind := (t.entry p).getD .rw

/-- The map invariant: no `rw` entry, and an entry only at a position. -/
def KTree.Wf (t : KTree κ) : Prop := ∀ p, t.entry p ≠ some .rw ∧ (t.entry p ≠ none → t.pos p = true)

/-- The spec (K.4): the kind of a position of the union is the join of the kinds of the trees that hold it. -/
def conceptKind (old new : KTree κ) (p : κ) : Kind :=
  if old.pos p && new.pos p then (old.kindOf p).join (new.kindOf p)
  else if old.pos p then old.kindOf p else new.kindOf p

/-- The implementation (`KindMap.merge`, called by `mergeAddDelta`): the union of the positions; at a common position
    the entry stays when both trees give the same kind, and goes (`rw`) when they differ. -/
def merge (old new : KTree κ) : KTree κ where
  pos p := old.pos p || new.pos p
  entry p :=
    if old.pos p && new.pos p then (if old.kindOf p = new.kindOf p then old.entry p else none)
    else if old.pos p then old.entry p else new.entry p

theorem join_ne (kind1 kind2 : Kind) (h : kind1 ≠ kind2) : kind1.join kind2 = .rw := by
  cases kind1 <;> cases kind2 <;> first | rfl | exact absurd rfl h

theorem merge_entry (old new : KTree κ) (p : κ) : (merge old new).entry p =
    if old.pos p && new.pos p then (if old.kindOf p = new.kindOf p then old.entry p else none)
    else if old.pos p then old.entry p else new.entry p := rfl

/-- `merge` computes the K.4 join at every position. -/
theorem merge_kind (old new : KTree κ) (p : κ) : (merge old new).kindOf p = conceptKind old new p := by
  unfold conceptKind
  unfold KTree.kindOf
  rw [merge_entry]
  unfold KTree.kindOf
  generalize old.pos p = b1
  generalize new.pos p = b2
  generalize old.entry p = e1
  generalize new.entry p = e2
  cases b1 <;> cases b2 <;> rcases e1 with _ | ⟨_ | _ | _⟩ <;> rcases e2 with _ | ⟨_ | _ | _⟩ <;> decide

/-- `merge` keeps the invariant. -/
theorem merge_wf (old new : KTree κ) (ho : old.Wf) (hn : new.Wf) : (merge old new).Wf := by
  intro p
  obtain ⟨ho1, ho2⟩ := ho p
  obtain ⟨hn1, hn2⟩ := hn p
  unfold merge
  simp only
  constructor
  · split
    · split
      · exact ho1
      · simp
    · split
      · exact ho1
      · exact hn1
  · intro hne
    split at hne
    · rename_i hb
      simp at hb
      simp [hb.1]
    · split at hne
      · rename_i _ ho'
        simp [ho']
      · simp [hn2 hne]

/-! ## 2. The delta with kinds and the re-delivery -/

/-- A position is in the delta when the arrival holds it and it is new, or its kind changes. -/
def deltaPos (old new : KTree κ) (p : κ) : Bool :=
  new.pos p && (!old.pos p || decide ((merge old new).kindOf p ≠ old.kindOf p))

/-- The delta that `mergeAddDelta` returns: the delta positions with their merged kinds. -/
def delta (old new : KTree κ) : KTree κ where
  pos := deltaPos old new
  entry p := if deltaPos old new p then (merge old new).entry p else none

theorem delta_kindOf (old new : KTree κ) (p : κ) :
    (delta old new).kindOf p = if deltaPos old new p then (merge old new).kindOf p else .rw := by
  unfold KTree.kindOf
  show (if deltaPos old new p = true then (merge old new).entry p else none).getD Kind.rw = _
  by_cases h : deltaPos old new p = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; rfl

/-- A delta position carries the merged (final) kind. -/
theorem delta_kind (old new : KTree κ) (p : κ) (h : deltaPos old new p = true) :
    (delta old new).kindOf p = (merge old new).kindOf p := by
  rw [delta_kindOf, if_pos h]

/-- `deltaPos` in the atoms of one position. -/
theorem deltaPos_eq (old new : KTree κ) (p : κ) :
    deltaPos old new p = (new.pos p && (!old.pos p || decide (conceptKind old new p ≠ old.kindOf p))) := by
  unfold deltaPos; rw [merge_kind]

/-- R0: with no kind entries the delta is the CURRENT delta, the new positions. -/
theorem delta_cur (old new : KTree κ) (ho : ∀ p, old.entry p = none) (hn : ∀ p, new.entry p = none) (p : κ) :
    deltaPos old new p = (new.pos p && !old.pos p) := by
  rw [deltaPos_eq]
  unfold conceptKind
  have hk1 : old.kindOf p = .rw := by simp [KTree.kindOf, ho p]
  have hk2 : new.kindOf p = .rw := by simp [KTree.kindOf, hn p]
  rw [hk1, hk2]
  cases old.pos p <;> cases new.pos p <;> rfl

/-- A stored position is in the delta only once: when its kind changes from `ro` or `wo` to `rw`. -/
theorem redelivery_once (old new : KTree κ) (p : κ) (ho : old.pos p = true) (hd : deltaPos old new p = true) :
    old.kindOf p ≠ .rw ∧ (merge old new).kindOf p = .rw := by
  rw [deltaPos_eq] at hd
  rw [merge_kind]
  unfold conceptKind at hd ⊢
  rw [ho] at hd ⊢
  revert hd
  cases new.pos p <;> cases old.kindOf p <;> cases new.kindOf p <;> decide

/-- A subscriber view agrees with the store: the same positions and the same kinds. -/
def Equiv (t1 t2 : KTree κ) : Prop := ∀ p, t1.pos p = t2.pos p ∧ (t2.pos p = true → t1.kindOf p = t2.kindOf p)

/-- One step: a view that agrees with the store before the arrival, merged with the delta, agrees with the store
    after the arrival. -/
theorem view_step (view old new : KTree κ) (h : Equiv view old) :
    Equiv (merge view (delta old new)) (merge old new) := by
  intro p
  obtain ⟨hpos, hkind⟩ := h p
  have hmp : ∀ a b : KTree κ, (merge a b).pos p = (a.pos p || b.pos p) := fun _ _ => rfl
  have hdp : (delta old new).pos p = deltaPos old new p := rfl
  rw [hmp, hmp, merge_kind, merge_kind]
  unfold conceptKind
  rw [hdp, delta_kindOf, merge_kind, deltaPos_eq, hpos]
  unfold conceptKind
  generalize view.kindOf p = v at hkind ⊢
  generalize old.kindOf p = a at hkind ⊢
  generalize new.kindOf p = b
  generalize old.pos p = bo at hkind ⊢
  generalize new.pos p = bn
  revert hkind
  cases bo <;> cases bn <;> cases v <;> cases a <;> cases b <;> decide

/-- The arrivals at one store: the store merges each arrival, the subscriber merges each delta. -/
def run (store view : KTree κ) : List (KTree κ) → KTree κ × KTree κ
  | [] => (store, view)
  | arrival :: rest => run (merge store arrival) (merge view (delta store arrival)) rest

/-- After any arrivals the subscriber view agrees with the store: the deltas re-deliver every kind change. -/
theorem view_seq (arrivals : List (KTree κ)) : ∀ (store view : KTree κ), Equiv view store →
    Equiv (run store view arrivals).2 (run store view arrivals).1 := by
  induction arrivals with
  | nil => intro store view h; exact h
  | cons arrival rest ih => intro store view h; exact ih _ _ (view_step view store arrival h)

/-- The number of deliveries of one position over the arrivals. -/
def deliveries (p : κ) (store : KTree κ) : List (KTree κ) → Nat
  | [] => 0
  | arrival :: rest => (if deltaPos store arrival p then 1 else 0) + deliveries p (merge store arrival) rest

theorem rw_stays (store arrival : KTree κ) (p : κ) (hp : store.pos p = true) (hk : store.kindOf p = .rw) :
    (merge store arrival).pos p = true ∧ (merge store arrival).kindOf p = .rw := by
  constructor
  · simp [merge, hp]
  · rw [merge_kind]; unfold conceptKind; rw [hk, hp]
    cases arrival.pos p <;> cases arrival.kindOf p <;> rfl

theorem deliveries_rw (p : κ) (arrivals : List (KTree κ)) : ∀ (store : KTree κ), store.pos p = true →
    store.kindOf p = .rw → deliveries p store arrivals = 0 := by
  induction arrivals with
  | nil => intro _ _ _; rfl
  | cons arrival rest ih =>
    intro store hp hk
    have hnd : deltaPos store arrival p = false := by
      cases hd : deltaPos store arrival p
      · rfl
      · exact absurd hk (redelivery_once store arrival p hp hd).1
    obtain ⟨hp', hk'⟩ := rw_stays store arrival p hp hk
    simp [deliveries, hnd, ih _ hp' hk']

theorem deliveries_stored (p : κ) (arrivals : List (KTree κ)) : ∀ (store : KTree κ), store.pos p = true →
    deliveries p store arrivals ≤ 1 := by
  induction arrivals with
  | nil => intro _ _; simp [deliveries]
  | cons arrival rest ih =>
    intro store hp
    have hp' : (merge store arrival).pos p = true := by simp [merge, hp]
    by_cases hd : deltaPos store arrival p = true
    · have hk := (redelivery_once store arrival p hp hd).2
      simp [deliveries, hd, deliveries_rw p rest _ hp' hk]
    · simp [deliveries, hd]
      exact ih _ hp'

/-- DV1 in engine form: a position is delivered at most twice, once as new and once on its kind change. -/
theorem deliveries_le_two (p : κ) (arrivals : List (KTree κ)) : ∀ (store : KTree κ),
    deliveries p store arrivals ≤ 2 := by
  induction arrivals with
  | nil => intro _; simp [deliveries]
  | cons arrival rest ih =>
    intro store
    by_cases hp : store.pos p = true
    · have := deliveries_stored p (arrival :: rest) store hp
      omega
    · by_cases hd : deltaPos store arrival p = true
      · have hn : arrival.pos p = true := by simp [deltaPos] at hd; exact hd.1
        have hp' : (merge store arrival).pos p = true := by simp [merge, hn]
        have := deliveries_stored p rest _ hp'
        simp [deliveries, hd]
        omega
      · simp [deliveries, hd]
        exact Nat.le_trans (ih _) (Nat.le_refl 2)

/-! ## 3. One compiled edge per row kind -/

/-- `callKind` does not read the path of the row conclusion: rows with one premise and one conclusion tail (with its
    kind), exclusion and layer give one kind. So one compiled edge serves every leaf of one kind of a group. -/
theorem callKind_leaf_free (ctx : Ctx) (role : Role) (c : Fact) (premise : Pat) (concl1 concl2 : Fact)
    (htail : concl1.tail = concl2.tail) (hexcl : concl1.excl = concl2.excl) (hlayer : concl1.layer = concl2.layer) :
    callKind ctx role c ⟨premise, concl1⟩ = callKind ctx role c ⟨premise, concl2⟩ := by
  unfold callKind moveKind
  simp only [htail, hexcl, hlayer]

/-- The key rule does not read the path of the row conclusion either. -/
theorem keyFires_leaf_free (ctx : Ctx) (c : Fact) (premise : Pat) (concl1 concl2 : Fact)
    (htail : concl1.tail = concl2.tail) (hmark : concl1.mark = concl2.mark) :
    keyFires ctx c ⟨premise, concl1⟩ = keyFires ctx c ⟨premise, concl2⟩ := by
  unfold keyFires
  simp only [htail, hmark]

/-! ## 4. The lift loop of `subtractSubsumed` -/

/-- One covering row takes the lift of the covered row (`insertNew`, second case). -/
def liftInto (run1 : Bool) (stored row : Row) : Row :=
  { stored with
    concl := stored.concl.withKindOpt (joinOpt stored.concl.kind (lift run1 stored.premise stored.concl row.concl)) }

/-- The engine loop with the lift: each stored row tests the cover against the ORIGINAL arrival. The second value
    tells if the arrival is covered (dropped). -/
def subtractLift (run1 : Bool) (row : Row) : List Row → List Row × Bool
  | [] => ([], false)
  | stored :: rest =>
    let tail := subtractLift run1 row rest
    if rowCovers stored row then (liftInto run1 stored row :: tail.1, true) else (stored :: tail.1, tail.2)

/-- The loop that tests the cover against the REST of the arrival (the CURRENT subtraction order): after the first
    cover the rest is empty, and no later stored row takes the lift. -/
def subtractLiftRest (run1 : Bool) : Option Row → List Row → List Row
  | _, [] => []
  | none, stored :: rest => stored :: subtractLiftRest run1 none rest
  | some row, stored :: rest =>
    if rowCovers stored row then liftInto run1 stored row :: subtractLiftRest run1 none rest
    else stored :: subtractLiftRest run1 (some row) rest

theorem subtractLift_map (run1 : Bool) (row : Row) (store : List Row) :
    (subtractLift run1 row store).1 = store.map fun stored => if rowCovers stored row then liftInto run1 stored row
      else stored := by
  induction store with
  | nil => rfl
  | cons stored rest ih =>
    simp only [subtractLift, List.map_cons]
    split <;> simp [ih]

/-- The loop against the original arrival is the spec store insert (§6, second case). -/
theorem subtractLift_eq_insertNew (run1 : Bool) (store : List Row) (row : Row)
    (hsame : store.any (samePos · row) = false) (hcov : store.any (rowCovers · row) = true) :
    (subtractLift run1 row store).1 = insertNew run1 store row := by
  rw [subtractLift_map]
  simp [insertNew, hsame, hcov, liftInto]

namespace Ex

def premise : Pat := ⟨.var 1, [], .star, .STAR, []⟩
/-- `ret.[any-taint](T)/∅` D: a must row (no kind). -/
def coverT : Fact := ⟨⟨.var 5, [], .must, .conc 1, []⟩, .D⟩
/-- `ret.f.[ro-any](T)` D: neither stored row covers the other (a must row covers only must rows). -/
def coverF : Fact := ⟨⟨.var 5, [.fld 1], .any (some .ro), .conc 1, []⟩, .D⟩
/-- `ret.f.g.[any-taint](T)/∅` D: both stored rows cover it; a D must row lifts to `rw` (LF8). -/
def covered : Fact := ⟨⟨.var 5, [.fld 1, .fld 2], .must, .conc 1, []⟩, .D⟩

def store : List Row := [⟨premise, coverT⟩, ⟨premise, coverF⟩]

end Ex

/-- The loop against the rest misses the second covering row: it stays `ro`, but the covered derivation is a
    derivation of it too (LF8: a D must row lifts to `rw`). -/
theorem naive_lift_misses :
    insertNew false Ex.store ⟨Ex.premise, Ex.covered⟩ =
      [⟨Ex.premise, Ex.coverT⟩, ⟨Ex.premise, Ex.coverF.withKind .rw⟩] ∧
    subtractLiftRest false (some ⟨Ex.premise, Ex.covered⟩) Ex.store =
      [⟨Ex.premise, Ex.coverT⟩, ⟨Ex.premise, Ex.coverF⟩] ∧
    (subtractLift false ⟨Ex.premise, Ex.covered⟩ Ex.store).1 = insertNew false Ex.store ⟨Ex.premise, Ex.covered⟩ := by
  decide

/-! ## 5. The entry index of C2 -/

/-- The builder adds one pair to the entry index: the pair kinds of one entry pattern join (PD5). -/
def indexAdd (index : Pat → Option Kind) (pair : Pair) : Pat → Option Kind :=
  fun entry => if pair.entry.forget = entry then joinOpt (index entry) (some pair.kind) else index entry

/-- C2 reads the index: no value is `rw` (no pair). -/
def indexKind (index : Pat → Option Kind) (entry : Pat) : Kind := (index entry.forget).getD .rw

theorem foldl_joinOpt (kinds : List Kind) (kind : Kind) :
    kinds.foldl (fun acc k => joinOpt acc (some k)) (some kind) = some (kinds.foldl Kind.join kind) := by
  induction kinds generalizing kind with
  | nil => rfl
  | cons k rest ih => exact ih (kind.join k)

theorem foldl_indexAdd (pairs : List Pair) (entry : Pat) : ∀ (index : Pat → Option Kind),
    (pairs.foldl indexAdd index) entry =
      ((pairs.filter fun pair => pair.entry.forget == entry).map (·.kind)).foldl
        (fun acc k => joinOpt acc (some k)) (index entry) := by
  induction pairs with
  | nil => intro _; rfl
  | cons pair rest ih =>
    intro index
    rw [List.foldl_cons, ih]
    by_cases h : pair.entry.forget = entry
    · simp [indexAdd, h]
    · simp [indexAdd, h]

theorem joinOpt_none_left (kinds : List Kind) :
    kinds.foldl (fun acc k => joinOpt acc (some k)) none =
      (match kinds with | [] => none | k :: rest => some (rest.foldl Kind.join k)) := by
  cases kinds with
  | nil => rfl
  | cons k rest => exact foldl_joinOpt rest k

/-- The index that the builder fills gives `entryKindOf` (PD5), for every order of the pairs (`fold_perm`). -/
theorem indexKind_eq_entryKindOf (pairs : List Pair) (entry : Pat) :
    indexKind (pairs.foldl indexAdd fun _ => none) entry = entryKindOf pairs entry := by
  unfold indexKind entryKindOf
  rw [foldl_indexAdd, joinOpt_none_left]
  generalize ((pairs.filter fun pair => pair.entry.forget == entry.forget).map (·.kind)) = kinds
  cases kinds <;> rfl

/-! ## 6. The key rule above the premise: the walk condition -/

/-- The walk of `EdgeApplication.flow` meets the added fact above the premise path at depth `actual.length`; it tests
    `exclusion.admits(fromPath[depth])`. That test is `instanceCovers` above (§2.3). -/
theorem instanceCovers_above (actual rest : Path) (next : Acc) (actualExcl premiseExcl : Excl) :
    instanceCovers actual (actual ++ next :: rest) actualExcl premiseExcl = !actualExcl.contains next := by
  unfold instanceCovers exclAdmits
  have hne : (actual ++ next :: rest == actual) = false := by
    simp
  simp [hne]

end ApSpec.AnyKindsImpl

#print axioms ApSpec.AnyKindsImpl.merge_kind
#print axioms ApSpec.AnyKindsImpl.merge_wf
#print axioms ApSpec.AnyKindsImpl.delta_kind
#print axioms ApSpec.AnyKindsImpl.delta_cur
#print axioms ApSpec.AnyKindsImpl.redelivery_once
#print axioms ApSpec.AnyKindsImpl.view_step
#print axioms ApSpec.AnyKindsImpl.view_seq
#print axioms ApSpec.AnyKindsImpl.deliveries_le_two
#print axioms ApSpec.AnyKindsImpl.callKind_leaf_free
#print axioms ApSpec.AnyKindsImpl.keyFires_leaf_free
#print axioms ApSpec.AnyKindsImpl.subtractLift_eq_insertNew
#print axioms ApSpec.AnyKindsImpl.naive_lift_misses
#print axioms ApSpec.AnyKindsImpl.indexKind_eq_entryKindOf
#print axioms ApSpec.AnyKindsImpl.instanceCovers_above
