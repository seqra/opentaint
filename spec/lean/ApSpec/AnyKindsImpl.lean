import ApSpec.AnyKindsOps

/-!
  ApSpec.AnyKindsImpl — the implementation-level model of `spec/any-kinds-implementation.md` (rev 3; spec round 42).

  The spec operations (`ApSpec.AnyKindsOps`) work on single rows and facts. The engine works on trees: one tree per
  header, and the kind is a field of the header (`FlowTree.anyKind`, `TaintTree.anyKind`; user decision of round 40:
  the kind is inside the fact). This file checks that the engine forms of the proposal compute the spec values:

  * §1 One header modulo the kind (the TAINT group of one lane and mark; a FLOW group of one mark exclusion): one tree
    per kind, the cover rule C1 (only an `rw` leaf covers another position), the compaction C2 and the kind join KJ
    give the spec store for every arrival sequence of the bound (`group_eq_spec`, `group_eq_spec_multi`; against the
    round-42 `insertNew` on TAINT rows: `taint_group_eq_insertNew`, §7).
  * §2 The delivery: `newPart` per group key delivers exactly the rows that the spec store gains, so a join to `rw` is
    delivered as a new fact (`delivery_eq_spec`); a position is delivered at most twice (`deliveries_le_two`).
  * §3 One compiled edge per row kind: `callKind`, `moveKind` and `keyFires` read the row conclusion only through its
    tail (with the kind), its mark, its exclusion and its layer, not through its path (`callKind_leaf_free`,
    `keyFires_leaf_free`). So one edge serves every leaf of one tree.
  * §4 The entry index: the builder join of the pair kinds per entry is `entryKindOf` (`indexKind_eq_entryKindOf`).
  * §5 The walk condition of the key rule above the premise is `instanceCovers` (`instanceCovers_above`).
  * §6 The FLOW group with mark exclusions (rev 3): the header test with the kind (E0), the LJ2 join with LF9 (KJ2),
    the kind join of any two trees with a common leaf (KJ), C1 and C2, against `AnyKindsOps.insertNew`. After each
    step of each arrival order every kind is sound on its position (`flow_ks`); every final row was delivered
    (`flow_delivered`); the engine has the claims of the spec store of some order of the same arrivals
    (`flow_engine_spec_order`); without an `rw` row with a mark exclusion it has the spec claims of the same order
    and does not depend on the order (`flow_eq_spec_plain`, `flow_order_free_plain`). Vectors: the rev-2 group
    (`rev2_vector`), LF9 (`lf9_engine`), the order dependence of the spec store itself (`spec_order_vector`), the two
    engine forms whose rows differ from `insertNew` (`after_cover_vector`, `drop_first_vector`).

  Constructive proofs and bounded `decide` checks only (`decide +kernel`: kernel evaluation, no extra axiom);
  `#print axioms` at the end.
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

/-- KJ, the kind join (Q-A) for one header modulo the kind: a leaf of both the `ro` and the `wo` tree goes to the `rw`
    tree (an `rw` leaf covers the equal leaf of the other trees, C1). -/
def kindJoin (group : Group) : Group :=
  let common := group.ro.filter (group.wo.contains ·)
  { rw := union group.rw common,
    ro := group.ro.filter (!common.contains ·),
    wo := group.wo.filter (!common.contains ·) }

/-- `FlowGroup.addAll` of one tree of one kind: C1 on the arrival, the union into the tree of its kind, KJ, C2. -/
def insertTree (group : Group) (kind : Kind) (leaves : List LPath) : Group :=
  let fresh := leaves.filter (!coveredBy group kind ·)
  canon (kindJoin (group.set kind (union (group.leaves kind) fresh)))

/-- The rows of a group: one per leaf, with the kind of its tree. -/
def Group.rows (group : Group) : List (ApSpec.AnyKinds.Row LPath) :=
  group.rw.map (⟨·, .rw⟩) ++ group.ro.map (⟨·, .ro⟩) ++ group.wo.map (⟨·, .wo⟩)

def onPath (path1 path2 : LPath) : Bool := path1.isPrefixOf path2

/-- The spec store on leaf rows of one mark (`ApSpec.AnyKinds.insertRw`, the cover is the path prefix). With one mark
    (TAINT) or one mark exclusion, LF9 (round 41) does not apply, so this is the round-42 law
    (`taint_group_eq_insertNew`). -/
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

/-! ## 6. The FLOW group with mark exclusions (rev 3, spec round 42)

  A FLOW group has the mark exclusion in the header too (`FlowTree.markExclusion`), and FLOW `[any]` leaves of one
  path meet whatever their mark exclusions (spec LJ2, `posKey`). The model: one premise, base and layer; `[any]` trees
  only (the exclusion of an `[any]` tree is `∅`; STAR, `$` and `[any-taint]` trees keep the CURRENT cover). -/

/-- A FLOW `[any]` tree: the header is the kind and the mark exclusion; the root is a set of leaf paths. -/
structure FTree where
  kind : Kind
  mx : List Nat
  root : List LPath
  deriving DecidableEq, Repr

def sameLeaves (leaves1 leaves2 : List LPath) : Bool :=
  leaves1.all (leaves2.contains ·) && leaves2.all (leaves1.contains ·)

/-- C1 (`FlowGroup.subtractSubsumed`): the stored tree `s` covers the leaf `path` of `t` when its mark exclusion is a
    subset of the one of `t`: an `rw` tree at and below its leaves; an `ro` or `wo` tree only the equal leaf of a tree
    of its own kind. -/
def coversLeaf (s t : FTree) (path : LPath) : Bool :=
  natSub s.mx t.mx &&
    (if s.kind == .rw then s.root.any (·.isPrefixOf path) else s.kind == t.kind && s.root.contains path)

def subtractE (t : FTree) (others : List FTree) : Option FTree :=
  let rest := t.root.filter fun path => !others.any (coversLeaf · t path)
  if rest.isEmpty then none else some { t with root := rest }

/-- C2 (`compactPacket`): only an `rw` tree drops its own leaves below its leaves. -/
def compactE (t : FTree) : FTree :=
  if t.kind != .rw then t
  else { t with root := t.root.filter fun path => !t.root.any fun other => other != path && other.isPrefixOf path }

/-- `FlowGroup.insert`. The first branch finds the tree of the same header; E0: the header test reads the kind. The
    second branch is LJ2 (one root; the exclusion of `[any]` is always `∅`); KJ2: the kind is the join (LF9, round 41),
    and the early return compares the kind. `rev3 = false` is rev 2: the round-40 LF9 (`rw` where a mark is lost). -/
def insertE (rev3 : Bool) : Nat → List FTree → FTree → List FTree
  | 0, list, _ => list
  | fuel + 1, list, pending =>
    match list.find? (fun s => s.kind == pending.kind && s.mx == pending.mx) with
    | some stored =>
      match subtractE pending list with
      | none => list
      | some rest => list.map fun s => if s == stored then { s with root := union s.root rest.root } else s
    | none =>
      match list.find? (fun s => sameLeaves s.root pending.root) with
      | some stored =>
        let mx := natInter stored.mx pending.mx
        let kind := if rev3 then stored.kind.join pending.kind else
          (if stored.mx == mx then stored.kind else .rw).join (if pending.mx == mx then pending.kind else .rw)
        if mx == stored.mx && kind == stored.kind then list
        else insertE rev3 fuel (list.erase stored) ⟨kind, mx, stored.root⟩
      | none =>
        match subtractE pending list with
        | none => list
        | some fresh => list ++ [fresh]

/-- One pass of `canonicalize`: each tree is compacted (C2) and loses the leaves that the other trees cover (C1). -/
def passE (list : List FTree) : List FTree :=
  list.filterMap fun t => subtractE (compactE t) (list.erase t)

/-- KJ (rev 3): two `[any]` trees of other headers, not both `rw`, with a common leaf. Rev 2 (KJ1): only an `ro` and a
    `wo` tree of one mark exclusion. -/
def kjPair (rev3 : Bool) (list : List FTree) : Option (FTree × FTree × List LPath) :=
  list.findSome? fun a => list.findSome? fun b =>
    if a != b && !(a.kind == .rw && b.kind == .rw) &&
        (rev3 || a.mx == b.mx && a.kind == .ro && b.kind == .wo) then
      let common := a.root.filter (b.root.contains ·)
      if common.isEmpty then none else some (a, b, common)
    else none

/-- The common leaves leave both trees and go to one tree with the joined kind and the intersection of the mark
    exclusions (Q-A, LF9). -/
def kindJoinE (rev3 : Bool) (list : List FTree) : Option (List FTree × FTree) :=
  match kjPair rev3 list with
  | none => none
  | some (a, b, common) =>
    let rest (t : FTree) : List FTree :=
      let leaves := t.root.filter (!common.contains ·)
      if leaves.isEmpty then [] else [{ t with root := leaves }]
    some (list.flatMap (fun t => if t == a || t == b then rest t else [t]),
      ⟨a.kind.join b.kind, natInter a.mx b.mx, common⟩)

/-- `canonicalize`: a pass, then KJ (its tree goes through `insert`), until KJ finds nothing. -/
def canonE (rev3 : Bool) : Nat → List FTree → List FTree
  | 0, list => list
  | fuel + 1, list =>
    let list := passE list
    match kindJoinE rev3 list with
    | some (rest, merged) => canonE rev3 fuel (insertE rev3 8 rest merged)
    | none => list

/-- `newPart` per group key: the leaves of a tree that the tree of the same header did not hold before. -/
def newPartE (before after : List FTree) : List FTree :=
  after.filterMap fun t =>
    let old := before.filter (fun s => s.kind == t.kind && s.mx == t.mx)
    let leaves := t.root.filter fun path => !old.any (·.root.contains path)
    if leaves.isEmpty then none else some { t with root := leaves }

/-- `FlowGroup.addAll`: the new store and the delivered trees. -/
def addAllE (rev3 : Bool) (list : List FTree) (t : FTree) : List FTree × List FTree :=
  let inserted := insertE rev3 8 list t
  if inserted == list then (list, [])
  else
    let after := canonE rev3 16 inserted
    (after, newPartE list after)

/-- The spec rows of a tree: `x.*/∅ → ret.path.[kind-any]∖mx` D. -/
def premX : Pat := ⟨.var 1, [], .star, .STAR, []⟩
def leafRow (kind : Kind) (mx : List Nat) (path : LPath) : Row :=
  ⟨premX, ⟨⟨.var 5, path.map Acc.fld, .any (some kind), .star mx, []⟩, .D⟩⟩
def FTree.rows (t : FTree) : List Row := t.root.map (leafRow t.kind t.mx)
def rowsE (list : List FTree) : List Row := list.flatMap FTree.rows

def runE (rev3 : Bool) (arrivals : List FTree) : List FTree :=
  arrivals.foldl (fun list t => (addAllE rev3 list t).1) []
def runS (arrivals : List FTree) : List Row :=
  arrivals.foldl (fun store t => t.rows.foldl (insertNew false) store) []

def sameRowSet (rows1 rows2 : List Row) : Bool := rows1.all (rows2.contains ·) && rows2.all (rows1.contains ·)

/-- A leaf with its kind and mark exclusion. -/
abbrev Leaf := Kind × List Nat × LPath
def accNat : Acc → Nat
  | .fld n => n
  | _ => 0
def markExcl (row : Row) : List Nat :=
  match row.concl.mark with
  | .star excluded => excluded
  | .conc _ => []
def leavesR (rows : List Row) : List Leaf :=
  rows.map fun row => (row.concl.kind.getD .rw, markExcl row, row.concl.path.map accNat)
def leavesT (trees : List FTree) : List Leaf := trees.flatMap fun t => t.root.map fun path => (t.kind, t.mx, path)

/-- The marks of the model: `4` and `5` occur in mark exclusions, `6` stands for every other mark. -/
def marksU : List Nat := [4, 5, 6]

/-- KS, the kind of a position on its may union: an `ro` or `wo` leaf has the kind of every arrival at its path that
    shares a mark with it, unless a stored `rw` leaf at a strict prefix covers that arrival (the `rw` leaf holds it). -/
def ks (arrivals store : List Leaf) : Bool :=
  store.all fun (kind, mx, path) => kind == .rw || marksU.all fun mark => mx.contains mark ||
    arrivals.all fun (kind', mx', path') => path' != path || mx'.contains mark || kind' == kind ||
      store.any fun (kind'', mx'', path'') =>
        kind'' == .rw && natSub mx'' mx' && path''.isPrefixOf path' && path'' != path'

/-- Every final leaf was delivered (it was in the new part of a step), so a reader saw it with its final kind. -/
def deliveredAll (arrivals : List FTree) : Bool :=
  let state := arrivals.foldl (fun (state : List FTree × List Leaf) t =>
    let step := addAllE true state.1 t
    (step.1, state.2 ++ leavesT step.2)) ([], [])
  (leavesT state.1).all (state.2.contains ·)

/-- The claim order of `AnyKindsOpsExamples.sameClaims`: the same row, a drop by the cover, or the same position with
    a kind at least as weak and no more excluded marks. -/
def claimCovers (stored other : Row) : Bool :=
  stored == other || dropsCovered stored other ||
    (samePos stored other && (match other.concl.kind, stored.concl.kind with
      | some kind1, some kind2 => kind1.le kind2
      | _, _ => true) &&
      match stored.concl.mark, other.concl.mark with
      | .star excluded1, .star excluded2 => excluded1.all (excluded2.contains ·)
      | _, _ => true)

/-- An `rw` row whose marks the `rw` rows at or above its path hold together (CURRENT keeps `rw∖{4}` and `rw∖{5}` of
    one path as two trees: one tree per root, LJ2). -/
def rwMarkCover (store : List Row) (other : Row) : Bool :=
  other.concl.kind == some .rw && marksU.all fun mark => (markExcl other).contains mark ||
    store.any fun s => s.concl.kind == some .rw && s.concl.path.isPrefixOf other.concl.path &&
      !(markExcl s).contains mark

def sameClaimsPM (store1 store2 : List Row) : Bool :=
  store1.all (fun row => store2.any (claimCovers · row) || rwMarkCover store2 row) &&
    store2.all (fun row => store1.any (claimCovers · row) || rwMarkCover store1 row)

def sameClaims (store1 store2 : List Row) : Bool :=
  store1.all (fun row => store2.any (claimCovers · row)) && store2.all (fun row => store1.any (claimCovers · row))

def orders : List FTree → List (List FTree)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | arrivals => [arrivals]

/-- Single-leaf arrivals: two paths (`ret`, `ret.f`), three mark exclusions, three kinds. -/
def flowSingles : List FTree :=
  kinds.flatMap fun kind => [[], [4], [5]].flatMap fun mx => [[], [0]].map fun path => ⟨kind, mx, [path]⟩

/-- The arrivals without an `rw` tree with a mark exclusion. -/
def flowPlain : List FTree := flowSingles.filter fun t => !(t.kind == .rw && !t.mx.isEmpty)

def every3 (arrivals : List FTree) (check : List FTree → Bool) : Bool :=
  arrivals.all fun a => arrivals.all fun b => arrivals.all fun c => check [a, b, c]

/-- CHECK (bounded): after each sequence of one, two or three arrivals (so after each step of each order), every
    `ro` or `wo` leaf of the engine group and of the spec store has the kind of its position (KS). -/
theorem flow_ks :
    every3 flowSingles (fun arrivals =>
      [arrivals.take 1, arrivals.take 2, arrivals].all fun steps =>
        ks (leavesT steps) (leavesT (runE true steps)) && ks (leavesT steps) (leavesR (runS steps))) = true := by
  decide +kernel

/-- CHECK (bounded): every final leaf of the engine group was delivered with its final header. -/
theorem flow_delivered : every3 flowSingles deliveredAll = true := by
  decide +kernel

/-- CHECK (bounded): the engine group of each order has the claims of the spec store of some order of the same
    arrivals. -/
theorem flow_engine_spec_order :
    every3 flowSingles (fun arrivals =>
      (orders arrivals).any fun order => sameClaimsPM (rowsE (runE true arrivals)) (runS order)) = true := by
  decide +kernel

/-- CHECK (bounded): without an `rw` arrival with a mark exclusion, the engine group has the claims of the spec store
    of the same order. -/
theorem flow_eq_spec_plain :
    every3 flowPlain (fun arrivals => sameClaims (rowsE (runE true arrivals)) (runS arrivals)) = true := by
  decide +kernel

/-- CHECK (bounded): without an `rw` arrival with a mark exclusion, the engine group does not depend on the order. -/
theorem flow_order_free_plain :
    every3 flowPlain (fun arrivals =>
      (orders arrivals).all fun order => sameClaims (rowsE (runE true order)) (rowsE (runE true arrivals))) = true := by
  decide +kernel

/-- VECTOR (rev 2): `ret.[ro-any]∖{4}`, `ret.f.[ro-any]∖{4}`, `ret.[wo-any]∖{5}`. The `ro` tree is not compacted, so its
    root `{ret, ret.f}` is not the root `{ret}` of the `wo` tree: LJ2 (one root) does not meet them, and KJ1 (one mark
    exclusion) does not either. Rev 2 keeps `ro` and `wo` at `ret` (KS fails); rev 3 (KJ) gives `ret.[rw-any]∖∅`, as
    the spec. -/
theorem rev2_vector :
    let arrivals : List FTree := [⟨.ro, [4], [[]]⟩, ⟨.ro, [4], [[0]]⟩, ⟨.wo, [5], [[]]⟩]
    runE false arrivals = [⟨.ro, [4], [[], [0]]⟩, ⟨.wo, [5], [[]]⟩] ∧
      ks (leavesT arrivals) (leavesT (runE false arrivals)) = false ∧
      runE true arrivals = [⟨.rw, [], [[]]⟩] ∧ leavesR (runS arrivals) = [(.rw, [], [])] := by
  decide +kernel

/-- VECTOR (LF9, ST10, ST11): rev 3 keeps `ro` (round 41); rev 2 gave `rw` (round 40). -/
theorem lf9_engine :
    runE true [⟨.ro, [4], [[]]⟩, ⟨.ro, [5], [[]]⟩] = [⟨.ro, [], [[]]⟩] ∧
      runE true [⟨.ro, [], [[]]⟩, ⟨.ro, [4], [[]]⟩] = [⟨.ro, [], [[]]⟩] ∧
      runE false [⟨.ro, [4], [[]]⟩, ⟨.ro, [5], [[]]⟩] = [⟨.rw, [], [[]]⟩] ∧
      runE false [⟨.ro, [], [[]]⟩, ⟨.ro, [4], [[]]⟩] = [⟨.rw, [], [[]]⟩] := by
  decide +kernel

/-- VECTOR (the spec store depends on the order): `ret.f.[ro-any]∖∅`, `ret.f.[wo-any]∖{4}`, `ret.[rw-any]∖{4}`.
    In the first order the `ro` and the `wo` row join (`ret.f.[rw-any]∖∅`) before the `rw` row arrives; in the second
    order the `rw` row drops the `wo` row first, and the `ro` row stays. Both stores satisfy KS (`flow_ks`). The engine
    gives the same two stores. -/
theorem spec_order_vector :
    let first : List FTree := [⟨.ro, [], [[0]]⟩, ⟨.wo, [4], [[0]]⟩, ⟨.rw, [4], [[]]⟩]
    let second : List FTree := [⟨.rw, [4], [[]]⟩, ⟨.wo, [4], [[0]]⟩, ⟨.ro, [], [[0]]⟩]
    leavesR (runS first) = [(.rw, [], [0]), (.rw, [4], [])] ∧
      leavesR (runS second) = [(.rw, [4], []), (.ro, [], [0])] ∧
      runE true first = [⟨.rw, [], [[0]]⟩, ⟨.rw, [4], [[]]⟩] ∧
      runE true second = [⟨.rw, [4], [[]]⟩, ⟨.ro, [], [[0]]⟩] := by
  decide +kernel

/-- VECTOR (the cover of the joined row): `ret.f.[ro-any]∖∅`, `ret.[ro-any]∖{4}`, `ret.[wo-any]∖∅`. The join gives
    `ret.[rw-any]∖∅`. The engine drops `ret.f.[ro-any]∖∅`, which the joined row covers (spec §6 text: "it drops the
    rows that it covers"); `insertNew` drops only the rows that the row before the join covered, so it keeps it. The
    claims are equal. -/
theorem after_cover_vector :
    let arrivals : List FTree := [⟨.ro, [], [[0]]⟩, ⟨.ro, [4], [[]]⟩, ⟨.wo, [], [[]]⟩]
    runE true arrivals = [⟨.rw, [], [[]]⟩] ∧ leavesR (runS arrivals) = [(.ro, [], [0]), (.rw, [], [])] ∧
      sameClaims (rowsE (runE true arrivals)) (runS arrivals) = true := by
  decide +kernel

/-- VECTOR (the cover before the join): `ret.f.[ro-any]∖∅`, `ret.[rw-any]∖{4}`, `ret.f.[rw-any]∖{4}`. The stored
    `ret.[rw-any]∖{4}` covers the third arrival. The engine drops it first (C1 in `insert`) and keeps `ro`;
    `insertNew` joins it with the `ro` row first (spec §6 text: "if a stored row has position(row)") and gives `rw`.
    The engine store is the spec store of another order. -/
theorem drop_first_vector :
    let arrivals : List FTree := [⟨.ro, [], [[0]]⟩, ⟨.rw, [4], [[]]⟩, ⟨.rw, [4], [[0]]⟩]
    runE true arrivals = [⟨.ro, [], [[0]]⟩, ⟨.rw, [4], [[]]⟩] ∧
      leavesR (runS arrivals) = [(.rw, [], [0]), (.rw, [4], [])] ∧
      leavesR (runS [⟨.rw, [4], [[]]⟩, ⟨.rw, [4], [[0]]⟩, ⟨.ro, [], [[0]]⟩]) = [(.rw, [4], []), (.ro, [], [0])] := by
  decide +kernel

/-! ## 7. §1 against the round-42 operation on TAINT rows -/

/-- `x.*(T)/∅ → ret.path.[kind-any](T)` D. -/
def premT : Pat := ⟨.var 1, [], .star, .conc 1, []⟩
def taintRow (kind : Kind) (path : LPath) : Row :=
  ⟨premT, ⟨⟨.var 5, path.map Acc.fld, .any (some kind), .conc 1, []⟩, .D⟩⟩
def Group.taintRows (group : Group) : List Row :=
  group.rw.map (taintRow .rw) ++ group.ro.map (taintRow .ro) ++ group.wo.map (taintRow .wo)
def runSpecT (arrivals : List (Kind × List LPath)) : List Row :=
  arrivals.foldl (fun store arrival => arrival.2.foldl (fun acc path => insertNew false acc (taintRow arrival.1 path))
    store) []

/-- CHECK (bounded): for every sequence of three single-leaf arrivals the group of §1 holds the rows of
    `AnyKindsOps.insertNew` on TAINT rows of one mark. -/
theorem taint_group_eq_insertNew :
    singles.all (fun a1 => singles.all fun a2 => singles.all fun a3 =>
      sameRowSet (runGroup [a1, a2, a3]).taintRows (runSpecT [a1, a2, a3])) = true := by
  decide +kernel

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
#print axioms ApSpec.AnyKindsImpl.taint_group_eq_insertNew
#print axioms ApSpec.AnyKindsImpl.flow_ks
#print axioms ApSpec.AnyKindsImpl.flow_delivered
#print axioms ApSpec.AnyKindsImpl.flow_engine_spec_order
#print axioms ApSpec.AnyKindsImpl.flow_eq_spec_plain
#print axioms ApSpec.AnyKindsImpl.flow_order_free_plain
#print axioms ApSpec.AnyKindsImpl.rev2_vector
#print axioms ApSpec.AnyKindsImpl.lf9_engine
#print axioms ApSpec.AnyKindsImpl.spec_order_vector
#print axioms ApSpec.AnyKindsImpl.after_cover_vector
#print axioms ApSpec.AnyKindsImpl.drop_first_vector
