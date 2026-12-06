import ApSpec.AnyKindsOps

/-!
  ApSpec.AnyKindsImpl — the implementation-level model of `spec/any-kinds-implementation.md` (round 40).

  The spec operations (`ApSpec.AnyKindsOps`) work on single rows and facts. The engine works on trees: one tree per
  header, and the kind is a field of the header (`FlowTree.anyKind`, `TaintTree.anyKind`; user decision of round 40:
  the kind is inside the fact). This file proves that the engine forms of the proposal compute the spec values:

  * §1 The group with the kind in the header: one tree per kind, the cover rule C1 (only an `rw` leaf covers another
    position), the compaction C2 and the kind join KJ1 give the round-40 store (`ApSpec.AnyKinds.insertRw`) for every
    arrival sequence of the bound (`group_eq_spec`, `group_eq_spec_multi`).
  * §2 The delivery: `newPart` per group key delivers exactly the rows that the spec store gains, so a join to `rw` is
    delivered as a new fact (`delivery_eq_spec`); a position is delivered at most twice (`deliveries_le_two`).
  * §3 One compiled edge per row kind: `callKind`, `moveKind` and `keyFires` read the row conclusion only through its
    tail (with the kind), its mark, its exclusion and its layer, not through its path (`callKind_leaf_free`,
    `keyFires_leaf_free`). So one edge serves every leaf of one tree.
  * §4 The entry index: the builder join of the pair kinds per entry is `entryKindOf` (`indexKind_eq_entryKindOf`).
  * §5 The walk condition of the key rule above the premise is `instanceCovers` (`instanceCovers_above`).

  Constructive proofs and bounded `decide` checks only; `#print axioms` at the end.
-/

namespace ApSpec.AnyKindsImpl

open ApSpec.AnyKinds (Kind)
open ApSpec.AnyKindsOps

/-! ## 1. The group with the kind in the header -/

/-- A leaf position of a FLOW group (field indices). -/
abbrev LPath := List Nat

/-- One FLOW group header modulo the kind (`FlowGroup`: one base, layer, exclusion and mark exclusion): the leaves of
    the tree of each kind. The `rw` tree is the CURRENT `[any]` tree. -/
structure Group where
  rw : List LPath
  ro : List LPath
  wo : List LPath
  deriving DecidableEq, Repr

def Group.empty : Group := ⟨[], [], []⟩

def Group.leaves (group : Group) : Kind → List LPath
  | .rw => group.rw
  | .ro => group.ro
  | .wo => group.wo

def Group.set (group : Group) : Kind → List LPath → Group
  | .rw, leaves => { group with rw := leaves }
  | .ro, leaves => { group with ro := leaves }
  | .wo, leaves => { group with wo := leaves }

/-- `mergeAddDelta` into the tree of one header: the union of the leaf sets. -/
def union (leaves1 leaves2 : List LPath) : List LPath := leaves1 ++ leaves2.filter (!leaves1.contains ·)

/-- C1, `subtractSubsumed` with the kind: an `rw` leaf covers its position and every position below; an `ro` or `wo`
    leaf covers only the equal leaf of its own tree (the same fact). -/
def coveredBy (group : Group) (kind : Kind) (path : LPath) : Bool :=
  group.rw.any (·.isPrefixOf path) || (group.leaves kind).contains path

/-- C2, `canonicalize`: the `rw` tree drops the leaves of the other trees at and below its leaves, and its own leaves
    below another of its leaves (`compactPacket`). An `ro` or `wo` tree is not compacted. -/
def canon (group : Group) : Group :=
  let underRw (path : LPath) : Bool := group.rw.any (·.isPrefixOf path)
  { rw := group.rw.filter (fun path => !group.rw.any fun other => other != path && other.isPrefixOf path),
    ro := group.ro.filter (!underRw ·),
    wo := group.wo.filter (!underRw ·) }

/-- KJ1, the kind join (Q-A): a leaf of both the `ro` and the `wo` tree goes to the `rw` tree. -/
def kindJoin (group : Group) : Group :=
  let common := group.ro.filter (group.wo.contains ·)
  { rw := union group.rw common,
    ro := group.ro.filter (!common.contains ·),
    wo := group.wo.filter (!common.contains ·) }

/-- `FlowGroup.addAll` of one tree of one kind: C1 on the arrival, the union into the tree of its kind, KJ1, C2. -/
def insertTree (group : Group) (kind : Kind) (leaves : List LPath) : Group :=
  let fresh := leaves.filter (!coveredBy group kind ·)
  canon (kindJoin (group.set kind (union (group.leaves kind) fresh)))

/-- The rows of a group: one per leaf, with the kind of its tree. -/
def Group.rows (group : Group) : List (ApSpec.AnyKinds.Row LPath) :=
  group.rw.map (⟨·, .rw⟩) ++ group.ro.map (⟨·, .ro⟩) ++ group.wo.map (⟨·, .wo⟩)

def onPath (path1 path2 : LPath) : Bool := path1.isPrefixOf path2

/-- The spec store of round 40 on leaf rows (`ApSpec.AnyKinds.insertRw`, the cover is the path prefix). -/
def specInsert (store : List (ApSpec.AnyKinds.Row LPath)) (kind : Kind) (leaves : List LPath) :
    List (ApSpec.AnyKinds.Row LPath) :=
  leaves.foldl (fun acc path => ApSpec.AnyKinds.insertRw onPath acc ⟨path, kind⟩) store

def sameSet (rows1 rows2 : List (ApSpec.AnyKinds.Row LPath)) : Bool :=
  rows1.all (rows2.contains ·) && rows2.all (rows1.contains ·)

def runGroup (arrivals : List (Kind × List LPath)) : Group :=
  arrivals.foldl (fun group arrival => insertTree group arrival.1 arrival.2) Group.empty

def runSpec (arrivals : List (Kind × List LPath)) : List (ApSpec.AnyKinds.Row LPath) :=
  arrivals.foldl (fun store arrival => specInsert store arrival.1 arrival.2) []

def kinds : List Kind := [.ro, .wo, .rw]
def paths : List LPath := [[], [0], [0, 1], [1]]

/-- Single-leaf arrivals: each path, each kind. -/
def singles : List (Kind × List LPath) := kinds.flatMap fun kind => paths.map fun path => (kind, [path])

/-- Two-leaf arrivals (one tree with two leaves). -/
def doubles : List (Kind × List LPath) :=
  kinds.flatMap fun kind => [([], [0]), ([0], [0, 1]), ([0, 1], [1]), ([], [1])].map fun (p1, p2) => (kind, [p1, p2])

/-- CHECK (bounded): for every sequence of three single-leaf arrivals the engine group holds the rows of the spec
    store. -/
theorem group_eq_spec :
    singles.all (fun a1 => singles.all fun a2 => singles.all fun a3 =>
      sameSet (runGroup [a1, a2, a3]).rows (runSpec [a1, a2, a3])) = true := by
  decide

/-- CHECK (bounded): the same for two arrivals of one or two leaves each. -/
theorem group_eq_spec_multi :
    (singles ++ doubles).all (fun a1 => (singles ++ doubles).all fun a2 =>
      sameSet (runGroup [a1, a2]).rows (runSpec [a1, a2])) = true := by
  decide

/-! ## 2. The delivery -/

/-- `newPart` per group key (`FlowGroup.newPart`): the leaves of a tree that the tree of the same key (the same kind)
    did not hold before. -/
def delivered (before after : Group) : List (ApSpec.AnyKinds.Row LPath) :=
  kinds.flatMap fun kind => ((after.leaves kind).filter (!(before.leaves kind).contains ·)).map (⟨·, kind⟩)

/-- CHECK (bounded): the delivery of each step is the set of rows that the spec store gains. A join to `rw` is a new
    fact, so it is delivered (DV1). -/
theorem delivery_eq_spec :
    singles.all (fun a1 => singles.all fun a2 => singles.all fun a3 =>
      let before := runGroup [a1, a2]
      let after := insertTree before a3.1 a3.2
      sameSet (delivered before after)
        ((runSpec [a1, a2, a3]).filter (!(runSpec [a1, a2]).contains ·))) = true := by
  decide

/-- VECTOR (DV1): `ro`, then `wo` at one position: the second step delivers the `rw` leaf. -/
theorem join_delivered :
    delivered (runGroup [(.ro, [[0]])]) (runGroup [(.ro, [[0]]), (.wo, [[0]])]) = [⟨[0], .rw⟩] := by
  decide

def deliveryCount (path : LPath) (arrivals : List (Kind × List LPath)) : Nat :=
  (arrivals.foldl (fun (state : Group × Nat) arrival =>
    let after := insertTree state.1 arrival.1 arrival.2
    (after, state.2 + ((delivered state.1 after).filter (·.position == path)).length)) (Group.empty, 0)).2

def smallSingles : List (Kind × List LPath) := kinds.flatMap fun kind => [[], [0], [0, 1]].map fun path => (kind, [path])

set_option maxHeartbeats 8000000 in
/-- CHECK (bounded): over four arrivals a position is delivered at most twice: its first kind, then `rw`. -/
theorem deliveries_le_two :
    smallSingles.all (fun a1 => smallSingles.all fun a2 => smallSingles.all fun a3 => smallSingles.all fun a4 =>
      [[], [0], [0, 1]].all fun path => decide (deliveryCount path [a1, a2, a3, a4] ≤ 2)) = true := by
  decide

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

/-! ## 4. The entry index of C2 -/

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

/-! ## 5. The key rule above the premise: the walk condition -/

/-- The walk of `EdgeApplication.flow` meets the added fact above the premise path at depth `actual.length`; it tests
    `exclusion.admits(fromPath[depth])`. That test is `instanceCovers` above (§2.3). -/
theorem instanceCovers_above (actual rest : Path) (next : Acc) (actualExcl premiseExcl : Excl) :
    instanceCovers actual (actual ++ next :: rest) actualExcl premiseExcl = !actualExcl.contains next := by
  unfold instanceCovers exclAdmits
  have hne : (actual ++ next :: rest == actual) = false := by
    simp
  simp [hne]

end ApSpec.AnyKindsImpl

#print axioms ApSpec.AnyKindsImpl.group_eq_spec
#print axioms ApSpec.AnyKindsImpl.group_eq_spec_multi
#print axioms ApSpec.AnyKindsImpl.delivery_eq_spec
#print axioms ApSpec.AnyKindsImpl.join_delivered
#print axioms ApSpec.AnyKindsImpl.deliveries_le_two
#print axioms ApSpec.AnyKindsImpl.callKind_leaf_free
#print axioms ApSpec.AnyKindsImpl.keyFires_leaf_free
#print axioms ApSpec.AnyKindsImpl.indexKind_eq_entryKindOf
#print axioms ApSpec.AnyKindsImpl.instanceCovers_above
