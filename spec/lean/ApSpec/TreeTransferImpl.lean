import ApSpec.TreeKinds

/-! Typed output batches for R and C. List buckets model trie masks, and their
    entries keep the complete association between the coordinate and payload. -/
namespace ApSpec.TreeTransferImpl

open AnyKinds (Kind)
open AnyKindsOps (Ctx Excl Fact Layer Pat Role Row Tail)
open TreeKinds (Cell Coordinate Leaf Packet RowProtection SameLeaves)

structure Bucket (Key Value : Type) where
  key : Key
  values : List Value

private def insert [DecidableEq Key] (classify : Value → Key) (value : Value) :
    List (Bucket Key Value) → List (Bucket Key Value)
  | [] => [⟨classify value, [value]⟩]
  | b :: rest =>
    if classify value = b.key then ⟨b.key, value :: b.values⟩ :: rest
    else b :: insert classify value rest

def partition [DecidableEq Key] (classify : Value → Key) (values : List Value) : List (Bucket Key Value) :=
  values.foldr (insert classify) []

private theorem mem_insert [DecidableEq Key] (classify : Value → Key) (value other : Value)
    (groups : List (Bucket Key Value)) :
    (∃ b ∈ insert classify value groups, other ∈ b.values) ↔
      other = value ∨ ∃ b ∈ groups, other ∈ b.values := by
  induction groups with
  | nil => simp [insert]
  | cons b rest ih =>
    simp only [insert]
    split <;> simp [ih, or_assoc, or_left_comm, or_comm]

theorem mem_partition [DecidableEq Key] (classify : Value → Key) (values : List Value) (value : Value) :
    (∃ b ∈ partition classify values, value ∈ b.values) ↔ value ∈ values := by
  induction values with
  | nil => simp [partition]
  | cons head rest ih =>
    change (∃ b ∈ insert classify head (partition classify rest), value ∈ b.values) ↔ _
    rw [mem_insert, ih, List.mem_cons]

private theorem insert_typed [DecidableEq Key] (classify : Value → Key) (value : Value)
    (groups : List (Bucket Key Value))
    (typed : ∀ b ∈ groups, ∀ v ∈ b.values, classify v = b.key) :
    ∀ b ∈ insert classify value groups, ∀ v ∈ b.values, classify v = b.key := by
  induction groups with
  | nil => simp [insert]
  | cons head rest ih =>
    have tailTyped : ∀ b ∈ rest, ∀ v ∈ b.values, classify v = b.key :=
      fun b hb => typed b (.tail _ hb)
    intro b hb v hv
    unfold insert at hb
    split at hb
    · rename_i hkey
      rcases List.mem_cons.mp hb with rfl | inRest
      · rcases List.mem_cons.mp hv with rfl | inHead
        · exact hkey
        · exact typed head (.head _) v inHead
      · exact tailTyped b inRest v hv
    · rcases List.mem_cons.mp hb with rfl | inRest
      · exact typed b (.head _) v hv
      · exact ih tailTyped b inRest v hv

theorem partition_typed [DecidableEq Key] (classify : Value → Key) (values : List Value) :
    ∀ b ∈ partition classify values, ∀ v ∈ b.values, classify v = b.key := by
  induction values with
  | nil => simp [partition]
  | cons head rest ih => exact insert_typed classify head (partition classify rest) ih

/-- The mask representation may retain duplicates or coalesce them by exact union. -/
def applyBuckets [DecidableEq Key] (classify : Value → Key) (apply : Key → Value → Leaf) (values : List Value) :
    List Leaf := (partition classify values).flatMap fun b => b.values.map (apply b.key)

theorem applyBuckets_members [DecidableEq Key] (classify : Value → Key) (apply : Key → Value → Leaf)
    (values : List Value) : SameLeaves (applyBuckets classify apply values)
      (values.map fun v => apply (classify v) v) := by
  intro out
  simp only [applyBuckets, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨b, hb, v, hv, rfl⟩
    have h := partition_typed classify values b hb v hv
    exact ⟨v, (mem_partition classify values v).mp ⟨b, hb, hv⟩, by rw [h]⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, hb, inGroup⟩ := (mem_partition classify values v).mpr hv
    have h := partition_typed classify values b hb v inGroup
    exact ⟨b, hb, v, inGroup, by rw [h]⟩

structure CutClass where
  tail : Tail
  excl : Excl
  layer : Layer
  protectionClass : Bool
  deriving DecidableEq

def cutClass (source : Leaf) : CutClass :=
  ⟨source.fact.tail, source.fact.excl, source.fact.layer, source.protectionClass⟩

def cutClassKind (premise : Pat) (run1 : Bool) (shape : CutClass) : Kind :=
  AnyKindsOps.cutKind premise run1 ⟨⟨.zero, [], shape.tail, .STAR, shape.excl⟩, shape.layer⟩

theorem cutClassKind_eq (premise : Pat) (run1 : Bool) (source : Leaf) :
    cutClassKind premise run1 (cutClass source) = AnyKindsOps.cutKind premise run1 source.fact := rfl

/-- The pathwise readout of `FieldLimitCut`. Class accessors do not consume
    budget. A counted edge at zero budget records the current prefix. -/
def overflowPrefix : Nat → AnyKindsOps.Path → Option AnyKindsOps.Path
  | _, [] => none
  | budget, acc :: rest =>
    if acc.counted then
      match budget with
      | 0 => some []
      | next + 1 => (overflowPrefix next rest).map (acc :: ·)
    else (overflowPrefix budget rest).map (acc :: ·)

theorem overflowPrefix_index (budget consumed index : Nat) (path : AnyKindsOps.Path)
    (bounded : consumed ≤ budget) : AnyKindsOps.cutIndex budget consumed index path =
      (overflowPrefix (budget - consumed) path).map (fun keptPath => index + keptPath.length) := by
  induction path generalizing consumed index with
  | nil => rfl
  | cons acc rest ih =>
    cases counted : acc.counted with
    | false =>
      simp only [AnyKindsOps.cutIndex, overflowPrefix, counted, Bool.false_eq_true, ↓reduceIte]
      rw [ih consumed (index + 1) bounded]
      cases overflowPrefix (budget - consumed) rest <;> simp [Nat.add_comm, Nat.add_left_comm]
    | true =>
      by_cases over : budget < consumed + 1
      · have restBudget : budget - consumed = 0 := by omega
        simp [AnyKindsOps.cutIndex, overflowPrefix, counted, over, restBudget]
      · have room : consumed + 1 ≤ budget := by omega
        have restBudget : budget - consumed = (budget - (consumed + 1)) + 1 := by omega
        simp only [AnyKindsOps.cutIndex, overflowPrefix, counted, ↓reduceIte, gt_iff_lt, over, restBudget]
        rw [ih (consumed + 1) (index + 1) room]
        cases overflowPrefix (budget - (consumed + 1)) rest <;>
          simp [Nat.add_comm, Nat.add_left_comm]

private theorem overflowPrefix_take (budget : Nat) (path keptPath : AnyKindsOps.Path)
    (found : overflowPrefix budget path = some keptPath) : path.take keptPath.length = keptPath := by
  induction path generalizing budget keptPath with
  | nil => simp [overflowPrefix] at found
  | cons acc rest ih =>
    have extend (b : Nat) (h : (overflowPrefix b rest).map (acc :: ·) = some keptPath) :
        (acc :: rest).take keptPath.length = keptPath := by
      cases e : overflowPrefix b rest with
      | none => simp [e] at h
      | some p =>
        simp only [e, Option.map_some, Option.some.injEq] at h
        subst keptPath
        simpa [List.take_succ_cons] using congrArg (acc :: ·) (ih b p e)
    cases h : acc.counted with
    | false => exact extend budget (by simpa [overflowPrefix, h] using found)
    | true =>
      cases budget with
      | zero =>
        simp only [overflowPrefix, h, ↓reduceIte, Option.some.injEq] at found
        subst keptPath
        rfl
      | succ b => exact extend b (by simpa [overflowPrefix, h] using found)

theorem overflowPrefix_eq (budget : Nat) (path : AnyKindsOps.Path) :
    overflowPrefix budget path = (AnyKindsOps.cutIndex budget 0 0 path).map (fun i => path.take i) := by
  rw [overflowPrefix_index budget 0 0 path (Nat.zero_le _), Nat.sub_zero]
  cases h : overflowPrefix budget path with
  | none => rfl
  | some keptPath => simp [overflowPrefix_take budget path keptPath h]

/-- The geometry scan retains the whole input, including protection, until the
    overflow mask is emitted. Within-budget members keep their original headers. -/
def placeCut (source : Leaf) (cutPath : Option AnyKindsOps.Path) (kind : Kind) : Leaf :=
  match cutPath with
  | none => source
  | some path =>
    { source with fact := ⟨{ source.fact.toPat with path, tail := .any (some kind), excl := [] }, .D⟩ }

def bucketCut (budget : Nat) (premise : Pat) (run1 : Bool) (shape : CutClass) (source : Leaf) : Leaf :=
  placeCut source (overflowPrefix budget source.fact.path) (cutClassKind premise run1 shape)

theorem bucketCut_eq (budget : Nat) (premise : Pat) (run1 : Bool) (source : Leaf) :
    bucketCut budget premise run1 (cutClass source) source = TreeKinds.cutLeaf budget premise run1 source := by
  simp only [bucketCut, overflowPrefix_eq, cutClassKind_eq, TreeKinds.cutLeaf, AnyKindsOps.limitNew]
  cases AnyKindsOps.cutIndex budget 0 0 source.fact.path <;> rfl

def cutOutputs (budget : Nat) (premise : Pat) (run1 : Bool) (sources : Packet) : Packet :=
  applyBuckets cutClass (bucketCut budget premise run1) sources

theorem cutOutputs_refines (budget : Nat) (premise : Pat) (run1 : Bool) (packets : List Packet)
    (key : Coordinate) : TreeKinds.lookup key (cutOutputs budget premise run1 packets.flatten) =
      TreeKinds.cutMap budget premise run1 packets key := by
  apply TreeKinds.lookup_congr
  have h := applyBuckets_members cutClass (bucketCut budget premise run1) packets.flatten
  have single (sources : Packet) :
      sources.flatMap (fun f => [TreeKinds.cutLeaf budget premise run1 f]) =
        sources.map (TreeKinds.cutLeaf budget premise run1) := by
    induction sources with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  simpa only [cutOutputs, TreeKinds.cutMap, TreeKinds.outputMap, single, bucketCut_eq] using h

/-- One runtime TAINT header admits at most the EXACT shape and the non-exact
    shape once protection membership is fixed. Both can use one overflow mask
    if their CT kinds agree. -/
theorem uniform_overflow (budget : Nat) (premise : Pat) (run1 : Bool) (kind : Kind)
    (source : Leaf) (uniform : cutClassKind premise run1 (cutClass source) = kind) :
    placeCut source (overflowPrefix budget source.fact.path) kind = TreeKinds.cutLeaf budget premise run1 source := by
  rw [← uniform]
  exact bucketCut_eq budget premise run1 source

inductive Geometry where
  | atPos
  | below (rowAdmits moveAdmits : Bool)
  | above (sourceAdmits : Bool)
  | apart
  deriving DecidableEq

def rowGeometry (row : Row) (source : Fact) : Geometry :=
  match AnyKindsOps.relPos row.premise.path source.path with
  | .atPos => .atPos
  | .belowBy rest => .below (AnyKindsOps.exclAdmits row.premise.excl rest)
      (AnyKindsOps.exclAdmits (AnyKindsOps.exclUnion row.premise.excl row.concl.excl) rest)
  | .aboveBy rest => .above (AnyKindsOps.exclAdmits source.excl rest)
  | .apart => .apart

structure RowClass where
  tail : Tail
  excl : Excl
  layer : Layer
  place : Geometry
  keyFires : Bool
  deriving DecidableEq

def rowClass (ctx : Ctx) (row : Row) (source : Leaf) : RowClass :=
  ⟨source.fact.tail, source.fact.excl, source.fact.layer, rowGeometry row source.fact,
    AnyKindsOps.keyFires ctx source.fact row⟩

/-- The kind table reads a compact source geometry. For a collapsing ANY row the
    BELOW part reads only row admission, and the ABOVE part reads source admission.
    STAR moves also consult the combined edge exclusions on BELOW. -/
def classKind (ctx : Ctx) (role : Role) (row : Row) (shape : RowClass) : Kind :=
  let rowExcl := row.premise.excl
  let premiseExcl := ctx.start.excl
  let starId := shape.tail == .star && (shape.layer == .N || !ctx.run1)
  let flowDollar := shape.tail == .exact && ctx.start.tail == .exact && ctx.start.mark.isStar
  let taintDollar := shape.tail == .exact && ctx.start.tail == .exact && !ctx.start.mark.isStar
  match row.concl.tail with
  | .any (some kind) =>
    if row.premise.tail != .star then .rw
    else match kind with
    | .ro =>
      let holds : Bool := match shape.place with
        | .atPos => (starId && AnyKindsOps.exclSub shape.excl rowExcl) || shape.tail == .any (some .ro) ||
            (flowDollar && AnyKindsOps.exclSub shape.excl rowExcl)
        | .above admits => (starId && role == .savedOpposite && admits) || shape.tail == .any (some .ro)
        | _ => false
      if holds then .ro else .rw
    | .wo =>
      let holds : Bool := match shape.place with
        | .atPos => (starId && AnyKindsOps.exclSub shape.excl premiseExcl &&
            AnyKindsOps.exclSub rowExcl premiseExcl) || (shape.tail == .any (some .wo) && rowExcl.isEmpty) ||
            (flowDollar && shape.excl.isEmpty && rowExcl.isEmpty) || taintDollar
        | .below admits _ => (starId && AnyKindsOps.exclSub shape.excl premiseExcl) || shape.tail == .any (some .wo) ||
            (flowDollar && shape.excl.isEmpty && admits) || (taintDollar && admits)
        | _ => false
      if holds then .wo else .rw
    | .rw => .rw
  | .star =>
    let edgeExcl := AnyKindsOps.exclUnion rowExcl row.concl.excl
    let keepsId := row.concl.layer == .N || !ctx.run1
    if !keepsId || row.premise.tail != .star then .rw
    else match shape.place, shape.tail with
      | .below _ admits, .any (some k) => if admits then k else .rw
      | .atPos, .any (some k) => if edgeExcl.isEmpty then k else .rw
      | .above _, .any (some .ro) => if edgeExcl.isEmpty then .ro else .rw
      | .above admits, _ =>
        if starId && role == .savedOpposite && admits && edgeExcl.isEmpty then .ro else .rw
      | _, _ => .rw
  | _ => .rw

theorem classKind_eq (ctx : Ctx) (role : Role) (row : Row) (source : Leaf) :
    classKind ctx role row (rowClass ctx row source) = AnyKindsOps.callKind ctx role source.fact row := by
  cases htail : row.concl.tail with
  | exact => simp [classKind, AnyKindsOps.callKind, htail]
  | must => simp [classKind, AnyKindsOps.callKind, htail]
  | any kind =>
    cases kind with
    | none => simp [classKind, AnyKindsOps.callKind, htail]
    | some kind =>
      cases kind <;> cases h : AnyKindsOps.relPos row.premise.path source.fact.path <;>
        simp [classKind, rowClass, rowGeometry, AnyKindsOps.callKind, htail, h]
  | star =>
    cases h : AnyKindsOps.relPos row.premise.path source.fact.path <;>
      cases hs : source.fact.tail <;>
      simp [classKind, rowClass, rowGeometry, AnyKindsOps.callKind, AnyKindsOps.moveKind, htail, h, hs]
    case atPos.any kind => cases kind <;> rfl
    case belowBy.any _ kind => cases kind <;> rfl
    case aboveBy.any _ kind =>
      cases kind with
      | none => rfl
      | some k => cases k <;> rfl

/-- The four TAINT masks are AT/BELOW times EXACT/non-exact within a fixed
    native header. For a collapsing ANY row, each admitted BELOW branch has
    the same path decision; the extra move check belongs only to STAR moves.
    ABOVE, apart, or an unverified BELOW branch uses the scalar fallback. -/
def collapsingBucket (shape : RowClass) : Option RowClass :=
  match shape.place with
  | .atPos => some shape
  | .below true _ => some { shape with place := .below true false }
  | _ => none

theorem collapsingBucket_kind (ctx : Ctx) (role : Role) (row : Row) (kind : Option Kind)
    (anyRow : row.concl.tail = .any kind) (source : Leaf) {bucket : RowClass}
    (classified : collapsingBucket (rowClass ctx row source) = some bucket) :
    classKind ctx role row bucket = AnyKindsOps.callKind ctx role source.fact row := by
  rw [← classKind_eq]
  generalize rowClass ctx row source = shape at *
  cases shape with
  | mk tail excl layer place fires =>
    cases place with
    | atPos =>
      simp only [collapsingBucket, Option.some.injEq] at classified
      rw [← classified]
    | above _ => simp [collapsingBucket] at classified
    | apart => simp [collapsingBucket] at classified
    | below admits moveAdmits =>
      cases admits with
      | false => simp [collapsingBucket] at classified
      | true =>
        simp only [collapsingBucket, Option.some.injEq] at classified
        rw [← classified]
        cases kind with
        | none => simp [classKind, anyRow]
        | some kind => cases kind <;> simp [classKind, anyRow]

/-- The key bit also stays uniform in a fast bucket. Use it before packing ANY
    output; a successful key emits MUST in the normal layer. -/
theorem collapsingBucket_key (ctx : Ctx) (row : Row) (source : Leaf) {bucket : RowClass}
    (classified : collapsingBucket (rowClass ctx row source) = some bucket) :
    bucket.keyFires = AnyKindsOps.keyFires ctx source.fact row := by
  change bucket.keyFires = (rowClass ctx row source).keyFires
  generalize rowClass ctx row source = shape at *
  cases shape with
  | mk tail excl layer place fires =>
    cases place with
    | atPos =>
      simp only [collapsingBucket, Option.some.injEq] at classified
      rw [← classified]
    | above _ => simp [collapsingBucket] at classified
    | apart => simp [collapsingBucket] at classified
    | below admits moveAdmits =>
      cases admits with
      | false => simp [collapsingBucket] at classified
      | true =>
        simp only [collapsingBucket, Option.some.injEq] at classified
        rw [← classified]

/-- The TAINT mark gate on projected slots. A concrete premise reads any
    covered atom. A concrete conclusion can map several accepted atoms to
    one result. A STAR conclusion retains each accepted atom it does not exclude. -/
def gateMark (covers : Nat → Nat → Bool) (premise conclusion : AnyKindsOps.Mark) (input : Nat) : Option Nat :=
  let accepts := match premise with
    | .conc mark => covers mark input
    | .star _ => true
  if accepts then
    match conclusion with
    | .conc mark => some mark
    | .star excl => if excl.contains input then none else some input
  else none

theorem gate_fold (covers : Nat → Nat → Bool) (premise conclusion : AnyKindsOps.Mark)
    (left right : List Nat) : (left ++ right).filterMap (gateMark covers premise conclusion) =
      left.filterMap (gateMark covers premise conclusion) ++ right.filterMap (gateMark covers premise conclusion) :=
  List.filterMap_append

theorem gate_witness (covers : Nat → Nat → Bool) (premise conclusion : AnyKindsOps.Mark)
    (input : List Nat) (output : Nat) : output ∈ input.filterMap (gateMark covers premise conclusion) ↔
      ∃ source ∈ input, gateMark covers premise conclusion source = some output :=
  List.mem_filterMap

structure Raw where
  source : Leaf
  fact : Fact

def raw (ctx : Ctx) (role : Role) (row : Row) (sources : Packet) : List Raw :=
  sources.flatMap fun source => (AnyKindsOps.applyRaw ctx role source.fact row).map fun fact => ⟨source, fact⟩

inductive RowDecision where
  | unchanged
  | key
  | kinded (kind : Kind)
  deriving DecidableEq

/-- Work buckets retain the typed source class until their decision is computed
    once. The general shape is the precise fallback when the native fast mask
    cannot certify a uniform position or exclusion decision. -/
def rowWork (ctx : Ctx) (row : Row) (r : Raw) : Option RowClass :=
  if !r.fact.tail.isMay then none
  else
    let shape := rowClass ctx row r.source
    if row.concl.tail.isMay then some ((collapsingBucket shape).getD shape) else some shape

def rowDecision (ctx : Ctx) (role : Role) (row : Row) : Option RowClass → RowDecision
  | none => .unchanged
  | some shape => if shape.keyFires then .key else .kinded (classKind ctx role row shape)

def rowResult (protection : RowProtection) (decision : RowDecision) (r : Raw) : Leaf :=
  let fact := match decision with
    | .unchanged => r.fact
    | .key => ⟨{ r.fact.toPat with tail := .must, excl := [] }, .N⟩
    | .kinded kind => r.fact.withKind kind
  ⟨fact, protection r.source fact⟩

def rawRowOutputs (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row) (sources : Packet) : Packet :=
  applyBuckets (rowWork ctx row) (fun key => rowResult protection (rowDecision ctx role row key))
    (raw ctx role row sources)

private theorem rowResult_eq (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row)
    (source : Leaf) (rawFact : Fact) :
    rowResult protection (rowDecision ctx role row (rowWork ctx row ⟨source, rawFact⟩)) ⟨source, rawFact⟩ =
      let fact := if !rawFact.tail.isMay then rawFact
        else if AnyKindsOps.keyFires ctx source.fact row then ⟨{ rawFact.toPat with tail := .must, excl := [] }, .N⟩
        else rawFact.withKind (AnyKindsOps.callKind ctx role source.fact row)
      ⟨fact, protection source fact⟩ := by
  have fallback : (rowClass ctx row source).keyFires = AnyKindsOps.keyFires ctx source.fact row := rfl
  have fallbackKind := classKind_eq ctx role row source
  have rawDecision (shape : RowClass) (hk : shape.keyFires = AnyKindsOps.keyFires ctx source.fact row)
      (hc : classKind ctx role row shape = AnyKindsOps.callKind ctx role source.fact row) :
      rowDecision ctx role row (some shape) =
        if AnyKindsOps.keyFires ctx source.fact row then .key
        else .kinded (AnyKindsOps.callKind ctx role source.fact row) := by
    simp only [rowDecision, hk, hc]
  cases hm : rawFact.tail.isMay with
  | false => simp [rowWork, rowDecision, rowResult, hm]
  | true =>
    simp only [rowWork, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have collapse (k : Option Kind) (hk : row.concl.tail = .any k) :
        rowDecision ctx role row
          (some ((collapsingBucket (rowClass ctx row source)).getD (rowClass ctx row source))) =
          if AnyKindsOps.keyFires ctx source.fact row then .key
          else .kinded (AnyKindsOps.callKind ctx role source.fact row) := by
      cases h : collapsingBucket (rowClass ctx row source) with
      | none => exact rawDecision _ fallback fallbackKind
      | some shape =>
        exact rawDecision _ (collapsingBucket_key ctx row source h) (collapsingBucket_kind ctx role row k hk source h)
    have full : rowDecision ctx role row
        (if row.concl.tail.isMay then
          some ((collapsingBucket (rowClass ctx row source)).getD (rowClass ctx row source))
        else some (rowClass ctx row source)) =
          if AnyKindsOps.keyFires ctx source.fact row then .key
          else .kinded (AnyKindsOps.callKind ctx role source.fact row) := by
      cases ht : row.concl.tail with
      | exact => exact rawDecision _ fallback fallbackKind
      | star => exact rawDecision _ fallback fallbackKind
      | must => exact rawDecision _ fallback fallbackKind
      | any k => exact collapse k ht
    rw [full]
    cases AnyKindsOps.keyFires ctx source.fact row <;> simp [rowResult]

theorem rawRowOutputs_members (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row)
    (sources : Packet) : SameLeaves (rawRowOutputs protection ctx role row sources)
      (sources.flatMap (TreeKinds.rawRowLeaf protection ctx role row)) := by
  unfold rawRowOutputs
  have flat : (raw ctx role row sources).map
      (fun r => rowResult protection (rowDecision ctx role row (rowWork ctx row r)) r) =
      sources.flatMap (TreeKinds.rawRowLeaf protection ctx role row) := by
    rw [raw, List.map_flatMap]
    apply congrArg (fun f => sources.flatMap f)
    funext source
    simp only [List.map_map, Function.comp_def, TreeKinds.rawRowLeaf, TreeKinds.rawRowFacts, rowResult_eq]
  rw [← flat]
  exact applyBuckets_members (rowWork ctx row) (fun key => rowResult protection (rowDecision ctx role row key))
    (raw ctx role row sources)

theorem rawRowOutputs_refines (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row)
    (packets : List Packet) (key : Coordinate) :
    TreeKinds.lookup key (rawRowOutputs protection ctx role row packets.flatten) =
      TreeKinds.rawRowMap protection ctx role row packets key :=
  TreeKinds.lookup_congr key (rawRowOutputs_members protection ctx role row packets.flatten)

def rowOutputs (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row) (sources : Packet) : Packet :=
  cutOutputs ctx.fieldLimit ctx.start ctx.run1 (rawRowOutputs protection ctx role row sources)

theorem rowOutputs_refines (protection : RowProtection) (ctx : Ctx) (role : Role) (row : Row)
    (packets : List Packet) (key : Coordinate) :
    TreeKinds.lookup key (rowOutputs protection ctx role row packets.flatten) =
      TreeKinds.rowMap protection ctx role row packets key := by
  unfold rowOutputs
  rw [show rawRowOutputs protection ctx role row packets.flatten =
    [rawRowOutputs protection ctx role row packets.flatten].flatten by simp]
  rw [cutOutputs_refines]
  unfold TreeKinds.cutMap TreeKinds.rowMap TreeKinds.outputMap
  apply TreeKinds.lookup_congr
  have h := rawRowOutputs_members protection ctx role row packets.flatten
  intro leaf
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_flatMap, List.mem_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs, hraw⟩ := List.mem_flatMap.mp ((h r).mp hr)
    exact ⟨s, hs, List.mem_map.mpr ⟨r, hraw, rfl⟩⟩
  · rintro ⟨s, hs, hout⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hout
    exact ⟨r, (h r).mpr (List.mem_flatMap.mpr ⟨s, hs, hr⟩), rfl⟩

/-- The output handle refines the runtime header by distinguishing exact and
    non-exact TAINT. When both fit one TAINT header, a later exact trie union
    can combine them. Neither form drops the source mark/path association. -/
structure OutputHeader where
  base : AnyKindsOps.Base
  layer : Layer
  tail : Tail
  excl : Excl
  flowExclusions : Option (List Nat)
  protectionClass : Bool
  deriving DecidableEq

def outputHeader (source : Leaf) : OutputHeader :=
  ⟨source.fact.base, source.fact.layer, source.fact.tail, source.fact.excl,
    (match source.fact.mark with | .star mx => some mx | .conc _ => none), source.protectionClass⟩

def typedPackets (outputs : Packet) : List (Bucket OutputHeader Leaf) := partition outputHeader outputs

theorem typedPackets_members (outputs : Packet) :
    SameLeaves ((typedPackets outputs).flatMap Bucket.values) outputs := by
  intro leaf
  rw [List.mem_flatMap]
  exact mem_partition outputHeader outputs leaf

theorem typedPackets_lookup (outputs : Packet) (key : Coordinate) :
    TreeKinds.lookup key ((typedPackets outputs).flatMap Bucket.values) = TreeKinds.lookup key outputs :=
  TreeKinds.lookup_congr key (typedPackets_members outputs)

namespace Examples

private def premise : Pat := ⟨.var 1, [], .star, .conc 1, []⟩

private def sibling (field : Nat) (isProtected : Bool) : Leaf :=
  ⟨⟨⟨.var 1, [.fld 1, .fld field], .star, .conc 1, []⟩, .D⟩, isProtected⟩

private def selected (isProtected : Bool) : Coordinate :=
  ⟨⟨⟨.var 1, [.fld 1], .any none, .conc 1, []⟩, .D⟩, isProtected⟩

/-- Equal-kind overflows can have the same fact at the same path and still
    require two memberships. Attaching one positive mask to a combined root
    would erase the plain member in this example. -/
theorem protected_collision :
    TreeKinds.lookup (selected true) (cutOutputs 1 premise false [sibling 2 true, sibling 3 false]) =
      .present (some .wo) ∧
    TreeKinds.lookup (selected false) (cutOutputs 1 premise false [sibling 2 true, sibling 3 false]) =
      .present (some .wo) ∧
    TreeKinds.lookup (selected false) (cutOutputs 1 premise false [sibling 2 true]) = .absent := by
  decide

end Examples
end ApSpec.TreeTransferImpl
