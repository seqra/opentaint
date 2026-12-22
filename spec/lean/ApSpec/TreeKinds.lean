import ApSpec.AnyKindsOps

/-! Leafwise K.4 for field cuts and applications. A packet is a grouping of input leaves.
    A result is observed by the presence and kind at each output coordinate. -/

namespace ApSpec.TreeKinds

open AnyKinds (Kind)
open AnyKindsOps (Ctx Fact Facts Mark Pat Role Row)

structure Leaf where
  fact : Fact
  protectionClass : Bool
  deriving DecidableEq, Repr

/-- The base, path, tail form, mark (including mark exclusions), field exclusions, and layer
    come from the fact. The protection class is a separate part of the coordinate. -/
structure Coordinate where
  fact : Fact
  protectionClass : Bool
  deriving DecidableEq, Repr

def Leaf.coordinate (leaf : Leaf) : Coordinate := ⟨leaf.fact.forget, leaf.protectionClass⟩

abbrev Packet := List Leaf

/-- Decode the model's tree before any cut or row application. -/
def treePacket (tree : Facts) : Packet :=
  let protectionClass := match tree with
    | .taint _ _ _ _ _ isProtected _ => isProtected
    | _ => false
  tree.leafFacts.map fun fact => ⟨fact, protectionClass⟩

inductive Cell where
  | absent
  | present (kind : Option Kind)
  deriving DecidableEq, Repr

namespace Cell

def join : Cell → Cell → Cell
  | .absent, right => right
  | left, .absent => left
  | .present left, .present right => .present (AnyKindsOps.joinOpt left right)

@[simp] theorem absent_join (cell : Cell) : join .absent cell = cell := rfl

@[simp] theorem join_absent (cell : Cell) : join cell .absent = cell := by
  cases cell <;> rfl

theorem join_comm (left right : Cell) : left.join right = right.join left := by
  cases left with
  | absent => simp
  | present left =>
    cases right with
    | absent => simp
    | present right => cases left <;> cases right <;> simp [join, AnyKindsOps.joinOpt, Kind.join_comm]

theorem join_assoc (left middle right : Cell) :
    (left.join middle).join right = left.join (middle.join right) := by
  cases left with
  | absent => simp
  | present left =>
    cases middle with
    | absent => simp
    | present middle =>
      cases right with
      | absent => simp
      | present right =>
        cases left <;> cases middle <;> cases right <;> simp [join, AnyKindsOps.joinOpt, Kind.join_assoc]

theorem join_idem (cell : Cell) : cell.join cell = cell := by
  cases cell with
  | absent => rfl
  | present kind => cases kind <;> simp [join, AnyKindsOps.joinOpt, Kind.join_idem]

def Below (left right : Cell) : Prop := left.join right = right

theorem below_join_left (left right : Cell) : Below left (left.join right) := by
  unfold Below
  rw [← join_assoc, join_idem]

theorem below_join_right (left right : Cell) : Below right (left.join right) := by
  rw [join_comm left right]
  exact below_join_left right left

theorem below_trans {a b c : Cell} (hab : Below a b) (hbc : Below b c) : Below a c := by
  unfold Below at *
  calc
    a.join c = a.join (b.join c) := by rw [hbc]
    _ = (a.join b).join c := (join_assoc a b c).symm
    _ = c := by rw [hab, hbc]

theorem join_below {a b c : Cell} (hac : Below a c) (hbc : Below b c) : Below (a.join b) c := by
  unfold Below at *
  rw [join_assoc, hbc, hac]

theorem below_antisymm {a b : Cell} (hab : Below a b) (hba : Below b a) : a = b := by
  calc
    a = b.join a := hba.symm
    _ = a.join b := join_comm b a
    _ = b := hab

end Cell

def contribution (coordinate : Coordinate) (leaf : Leaf) : Cell :=
  if leaf.coordinate = coordinate then .present leaf.fact.kind else .absent

/-- K.4 folds only contributions at this output coordinate. -/
def lookup (coordinate : Coordinate) (leaves : List Leaf) : Cell :=
  leaves.foldr (fun leaf acc => (contribution coordinate leaf).join acc) .absent

theorem lookup_append (coordinate : Coordinate) (left right : List Leaf) :
    lookup coordinate (left ++ right) = (lookup coordinate left).join (lookup coordinate right) := by
  induction left with
  | nil => rfl
  | cons leaf rest ih =>
    change (contribution coordinate leaf).join (lookup coordinate (rest ++ right)) =
      ((contribution coordinate leaf).join (lookup coordinate rest)).join (lookup coordinate right)
    rw [ih, Cell.join_assoc]

theorem lookup_same_coordinate (first second : Leaf) (same : second.coordinate = first.coordinate) :
    lookup first.coordinate [first, second] = .present (AnyKindsOps.joinOpt first.fact.kind second.fact.kind) := by
  simp [lookup, contribution, same, Cell.join]

theorem lookup_distinct_coordinate (first second : Leaf) (distinct : second.coordinate ≠ first.coordinate) :
    lookup first.coordinate [first, second] = .present first.fact.kind := by
  simp [lookup, contribution, distinct]

private theorem contribution_below_lookup (coordinate : Coordinate) {leaf : Leaf} {leaves : List Leaf}
    (member : leaf ∈ leaves) : Cell.Below (contribution coordinate leaf) (lookup coordinate leaves) := by
  induction leaves with
  | nil => cases member
  | cons head rest ih =>
    cases member with
    | head => exact Cell.below_join_left _ _
    | tail _ member => exact Cell.below_trans (ih member) (Cell.below_join_right _ _)

private theorem lookup_below_lookup (coordinate : Coordinate) {left right : List Leaf}
    (subset : ∀ leaf, leaf ∈ left → leaf ∈ right) : Cell.Below (lookup coordinate left) (lookup coordinate right) := by
  induction left with
  | nil => rfl
  | cons leaf rest ih =>
    exact Cell.join_below (contribution_below_lookup coordinate (subset leaf (.head _)))
      (ih fun other member => subset other (.tail _ member))

def SameLeaves (left right : List Leaf) : Prop := ∀ leaf, leaf ∈ left ↔ leaf ∈ right

theorem lookup_congr (coordinate : Coordinate) {left right : List Leaf} (same : SameLeaves left right) :
    lookup coordinate left = lookup coordinate right :=
  Cell.below_antisymm (lookup_below_lookup coordinate fun leaf member => (same leaf).mp member)
    (lookup_below_lookup coordinate fun leaf member => (same leaf).mpr member)

private theorem flatMap_congr (transfer : Leaf → List Leaf) {left right : List Leaf}
    (same : SameLeaves left right) : SameLeaves (left.flatMap transfer) (right.flatMap transfer) := by
  intro result
  rw [List.mem_flatMap, List.mem_flatMap]
  constructor <;> intro member
  · obtain ⟨source, sourceMember, outputMember⟩ := member
    exact ⟨source, (same source).mp sourceMember, outputMember⟩
  · obtain ⟨source, sourceMember, outputMember⟩ := member
    exact ⟨source, (same source).mpr sourceMember, outputMember⟩

/-- The packet list is flattened before the leaf transfer. Its outputs meet only at lookup. -/
def outputMap (transfer : Leaf → List Leaf) (packets : List Packet) (coordinate : Coordinate) : Cell :=
  lookup coordinate (packets.flatten.flatMap transfer)

theorem outputMap_congr (transfer : Leaf → List Leaf) {left right : List Packet}
    (same : SameLeaves left.flatten right.flatten) (coordinate : Coordinate) :
    outputMap transfer left coordinate = outputMap transfer right coordinate :=
  lookup_congr coordinate (flatMap_congr transfer same)

theorem outputMap_append (transfer : Leaf → List Leaf) (left right : List Packet) (coordinate : Coordinate) :
    outputMap transfer (left ++ right) coordinate =
      (outputMap transfer left coordinate).join (outputMap transfer right coordinate) := by
  simp [outputMap, List.flatten_append, List.flatMap_append, lookup_append]

theorem outputMap_repartition (transfer : Leaf → List Leaf) (packets : List Packet) (coordinate : Coordinate) :
    outputMap transfer packets coordinate = outputMap transfer [packets.flatten] coordinate := by
  apply outputMap_congr
  intro leaf
  simp

theorem outputMap_duplicate (transfer : Leaf → List Leaf) (packets : List Packet) (coordinate : Coordinate) :
    outputMap transfer (packets ++ packets) coordinate = outputMap transfer packets coordinate := by
  apply outputMap_congr
  intro leaf
  simp

theorem outputMap_permute (transfer : Leaf → List Leaf) {left right : List Packet}
    (permuted : left.flatten.Perm right.flatten) (coordinate : Coordinate) :
    outputMap transfer left coordinate = outputMap transfer right coordinate :=
  outputMap_congr transfer (fun _ => permuted.mem_iff) coordinate

/-- The public ApOps.limit transports the mask through the same cut, including overflow.
    A singleton that changes path or layer still carries its own protection membership. -/
def cutLeaf (budget : Nat) (premise : Pat) (run1 : Bool) (source : Leaf) : Leaf :=
  ⟨AnyKindsOps.limitNew budget premise run1 source.fact, source.protectionClass⟩

theorem cut_protection (budget : Nat) (premise : Pat) (run1 : Bool) (source : Leaf) :
    (cutLeaf budget premise run1 source).protectionClass = source.protectionClass := rfl

def cutMap (budget : Nat) (premise : Pat) (run1 : Bool) : List Packet → Coordinate → Cell :=
  outputMap (fun source => [cutLeaf budget premise run1 source])

theorem cutMap_congr (budget : Nat) (premise : Pat) (run1 : Bool) {left right : List Packet}
    (same : SameLeaves left.flatten right.flatten) (coordinate : Coordinate) :
    cutMap budget premise run1 left coordinate = cutMap budget premise run1 right coordinate :=
  outputMap_congr _ same coordinate

/-- The existing raw read and concatenation with the scalar key/kind rule, before the call cut. -/
def rawRowFacts (ctx : Ctx) (role : Role) (row : Row) (source : Fact) : List Fact :=
  (AnyKindsOps.applyRaw ctx role source row).map fun result =>
    if !result.tail.isMay then result
    else if AnyKindsOps.keyFires ctx source row then ⟨{ result.toPat with tail := .must, excl := [] }, .N⟩
    else result.withKind (AnyKindsOps.callKind ctx role source row)

theorem limit_rawRowFacts (ctx : Ctx) (role : Role) (row : Row) (source : Fact) :
    (rawRowFacts ctx role row source).map (AnyKindsOps.limitNew ctx.fieldLimit ctx.start ctx.run1) =
      AnyKindsOps.applyNew ctx role source row := by
  simp [rawRowFacts, AnyKindsOps.applyNew, Function.comp_def]

/-- The caller supplies the scalar output protection policy for the fixed call and row. -/
abbrev RowProtection := Leaf → Fact → Bool

def rawRowLeaf (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row) (source : Leaf) : List Leaf :=
  (rawRowFacts ctx role row source.fact).map fun fact => ⟨fact, protection source fact⟩

def rowLeaf (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row) (source : Leaf) : List Leaf :=
  (rawRowLeaf protection ctx role row source).map (cutLeaf ctx.fieldLimit ctx.start ctx.run1)

theorem rowLeaf_facts (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row) (source : Leaf) :
    (rowLeaf protection ctx role row source).map Leaf.fact = AnyKindsOps.applyNew ctx role source.fact row := by
  simpa [rowLeaf, rawRowLeaf, cutLeaf, Function.comp_def] using limit_rawRowFacts ctx role row source.fact

def rawRowMap (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row) : List Packet → Coordinate → Cell :=
  outputMap (rawRowLeaf protection ctx role row)

def rowMap (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row) : List Packet → Coordinate → Cell :=
  outputMap (rowLeaf protection ctx role row)

theorem rawRowMap_congr (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row)
    {left right : List Packet} (same : SameLeaves left.flatten right.flatten) (coordinate : Coordinate) :
    rawRowMap protection ctx role row left coordinate = rawRowMap protection ctx role row right coordinate :=
  outputMap_congr _ same coordinate

theorem rowMap_congr (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row)
    {left right : List Packet} (same : SameLeaves left.flatten right.flatten) (coordinate : Coordinate) :
    rowMap protection ctx role row left coordinate = rowMap protection ctx role row right coordinate :=
  outputMap_congr _ same coordinate

namespace Examples

private def mkLeaf (base : Nat) (path : AnyKindsOps.Path) (tail : AnyKindsOps.Tail) (mark : Nat) : Leaf :=
  ⟨⟨⟨.var base, path, tail, .conc mark, []⟩, .D⟩, false⟩

private def cutPremise : Pat := ⟨.var 1, [], .star, .conc 1, []⟩

theorem protected_overflow :
    let a := mkLeaf 1 [.fld 1, .fld 2] .exact 1
    let x := { a with protectionClass := true }
    let y := { mkLeaf 1 [.fld 1] (.any (some .rw)) 1 with protectionClass := true }
    cutLeaf 1 cutPremise false x = y ∧
    cutMap 1 cutPremise false [[x]] y.coordinate = .present (some .rw) ∧
    cutMap 1 cutPremise false [[x]] { y.coordinate with protectionClass := false } = .absent := by
  decide

private def mixedCut : Packet :=
  treePacket (.taint (.var 1) .D [] .star [([.fld 1], ⟨[], [1]⟩),
    ([.fld 1, .fld 1, .fld 1], ⟨[1], []⟩)] false [])

private def starCut : Packet :=
  treePacket (.taint (.var 1) .D [] .star [([.fld 2, .fld 2, .fld 2], ⟨[], [1]⟩)] false [])

private def starCutKey : Coordinate := (mkLeaf 1 [.fld 2, .fld 2] (.any none) 1).coordinate

/-- The shared cut header of `taintCutKind` on these inputs. Only truncated leaves
    contribute to the header, which is then put on every truncated leaf. -/
private def broadcastCut (packet : Packet) : Packet :=
  let isCut := fun (leaf : Leaf) => (AnyKindsOps.cutIndex 2 0 0 leaf.fact.path).isSome
  let cut := cutLeaf 2 cutPremise false
  let kind := (packet.filter isCut).foldr (fun leaf acc => AnyKindsOps.joinOpt (cut leaf).fact.kind acc) none
  packet.map fun source =>
    let result := cut source
    if isCut source then { result with fact := result.fact.withKindOpt kind } else result

/-- Both packets have the same TAINT group header and maximum depth. The disjoint STAR
    overflow has kind WO by scalar CT1. The mixed header broadcasts CT6's RW to it. -/
theorem cut_broadcast_counterexample :
    lookup starCutKey (([mixedCut, starCut] : List Packet).flatMap broadcastCut) = .present (some .wo) ∧
    lookup starCutKey (([mixedCut ++ starCut] : List Packet).flatMap broadcastCut) = .present (some .rw) ∧
    cutMap 2 cutPremise false [mixedCut ++ starCut] starCutKey = .present (some .wo) := by
  decide

private def rowPremise : Pat := ⟨.var 1, [], .star, .STAR, []⟩
private def rowCtx : Ctx := ⟨rowPremise, false, .B, 5⟩
private def readRow : Row := ⟨rowPremise, ⟨⟨.var 2, [], .any (some .ro), .STAR, []⟩, .D⟩⟩
private def atMark : Leaf := mkLeaf 1 [] (.any (some .ro)) 1
private def belowMark : Leaf := mkLeaf 1 [.fld 1] (.any (some .ro)) 2
private def atMarkKey : Coordinate := (mkLeaf 2 [] (.any none) 1).coordinate
private def unprotectedOutput : RowProtection := fun _ _ => false

/-- For the STAR-to-ANY row at the root, `EdgeApplication.kt` reduces the selected
    at/below contributions to one kind and puts that header on all output marks. -/
private def broadcastRow (row : Row) (packet : Packet) : Packet :=
  let selected := packet.filter fun leaf =>
    AnyKindsOps.selects AnyKindsOps.Catalog.plain false false .current row.premise leaf.fact.forget
  let kind := selected.foldr (fun leaf acc =>
    AnyKindsOps.joinOpt (some (AnyKindsOps.callKind rowCtx .current leaf.fact row)) acc) none
  selected.flatMap fun leaf =>
    (AnyKindsOps.applyNew rowCtx .current leaf.fact row).map fun fact => ⟨fact.withKindOpt kind, false⟩

/-- The at mark has kind RO and the below mark has kind RW at the row result. Their
    distinct marks have the same output path. The shared header changes the at mark. -/
theorem row_broadcast_counterexample :
    lookup atMarkKey (([[atMark], [belowMark]] : List Packet).flatMap (broadcastRow readRow)) = .present (some .ro) ∧
    lookup atMarkKey (([[atMark, belowMark]] : List Packet).flatMap (broadcastRow readRow)) = .present (some .rw) ∧
    rowMap unprotectedOutput rowCtx .current readRow [[atMark, belowMark]] atMarkKey = .present (some .ro) := by
  decide

private def excludingRow : Row := { readRow with concl := { readRow.concl with mark := .star [2] } }

/-- The below leaf can influence the packet header even when its mark is excluded
    from the result. It supplies no contribution to leafwise K.4. -/
theorem row_excluded_mark_counterexample :
    AnyKindsOps.applyNew rowCtx .current belowMark.fact excludingRow = [] ∧
    lookup atMarkKey (([[atMark], [belowMark]] : List Packet).flatMap (broadcastRow excludingRow)) =
      .present (some .ro) ∧
    lookup atMarkKey (([[atMark, belowMark]] : List Packet).flatMap (broadcastRow excludingRow)) =
      .present (some .rw) ∧
    rowMap unprotectedOutput rowCtx .current excludingRow [[atMark, belowMark]] atMarkKey =
      .present (some .ro) := by
  decide

end Examples
end ApSpec.TreeKinds
