import ApSpec.AnyKindsOpsExamples

/-!
  ApSpec.PjPrOps — PJ and PR (spec/pj-pr.md) on the executable operations of `ApSpec.AnyKindsOps`, and the example
  checks of the spec.

  Definitions.
  * `pjApplies policy d a`: the guards of `emit` before the position test (EX1, EX3) and the EA1 position test: a STAR
    added fact strictly above the entry, whose tail admits the rest of the entry path, at an entry that is not must.
    It is the condition of `Policy.ea1` without the legality test of the EA1 start at the added path.
  * `projectPat d a = x.p.*(markA)/∅`; `emitBase` is `Policy.emitNew` without EA1; `emitPj` is the NEW C2 of one entry
    with PJ; `c2Pj` is the C2 of one added fact against the pairs of a store.
  * `canStoreInitialPj`, `publishPj`: C5 without IA (the NF1 image of any-kinds.md §4, `lookupPrefixes`).
  * `mayForm c`: the MAY form `x.q.[ro-any]` D of a caller leaf; `applyPr`: a row of a PJ start applied with the read
    of a saved opposite record (`Role.savedOpposite`).

  Results.
  * `emitNew_of_ea1_none`, `ea1_none_of_not_pj`, `emitPj_off`: where PJ does not apply, `emitPj` is `Policy.emitNew`.
  * `emitPj_on`: where PJ applies, `emitPj` is the NEW at-entry cell of the projection.
  * `canStoreInitialPj_cur`, `canStoreInitialPj_new`: the C5 image of PJ lies in the CURRENT image and in the
    image of any-kinds.md.
  * `pr_eq_may_form` (THE PR LAW): a STAR caller leaf strictly above a row premise, with an exclusion that admits the
    rest of the premise path, gets from the PR read exactly the results of its MAY form `[ro-any]` D by the CURRENT
    read: the same facts, the same layer (D), the same kind.
  * `pr_current_none`: the CURRENT read gives no result there (CA13).
  * The example checks (namespace `Ex`), one theorem per example of the spec, named by its spec id.
-/

namespace ApSpec.PjPrOps

open ApSpec.AnyKindsOps
open ApSpec.AnyKinds (Kind)

/-! ## 1. C2 with PJ -/

/-- The PJ condition: the guards of `emit` before the position test, and the EA1 position test (§4.4). -/
def pjApplies (policy : Policy) (demand actual : Pat) : Bool :=
  if !validDemand demand then false
  else
    let d := normalizeDemandFieldExclusion demand
    if d.base != actual.base || !markSub policy.cat d.mark actual.mark then false
    else if d.base == .zero && !canonicalZero actual then false
    else if !policy.fitsBudget d || !policy.fitsBudget actual then false
    else
      let p := d.path
      let q := actual.path
      actual.tail == .star && q.length < p.length && q.isPrefixOf p && actual.tailAdmits (p.drop q.length) &&
        d.tail != .must

/-- `project(a, p) = x.p.*(markA)/∅`. -/
def projectPat (demand actual : Pat) : Pat :=
  ⟨actual.base, (normalizeDemandFieldExclusion demand).path, .star, actual.mark, []⟩

/-- `Policy.emitNew` without EA1: ES1, ES2, ES3, EE1, NF1, CP1. -/
def emitBase (policy : Policy) (entry : Pat) (entryKind : Kind) (added : Fact) (cp1 : Bool := true) : List Fact :=
  let d := entry.forget
  let a := added.toPat.forget
  let isBelow := d.path.length < a.path.length && d.path.isPrefixOf a.path
  if d.tail == .star && isBelow && !exclAdmits d.excl (a.path.drop d.path.length) then []
  else if d.tail.isMay && entryKind == .ro then
    if isBelow then
      if !d.mark.isStar then []
      else if (policy.emitAdmission d a added.layer).isSome then [companion d] else []
    else (policy.emitAdmission { d with tail := .star, excl := [] } a added.layer).toList
  else if d.tail.isMay && entryKind == .wo && isBelow then (policy.emitAdmission d a added.layer).toList
  else policy.emitAdmissionsNF1 d a added.layer cp1

/-- NEW C2 of one entry with PJ: the at-entry cell of the projection where PJ applies, in the layer of the added
    fact (`admissionLayer(start, project(a), layer(a))`). -/
def emitPj (policy : Policy) (entry : Pat) (entryKind : Kind) (added : Fact) : List Fact :=
  let d := entry.forget
  let a := added.toPat.forget
  if pjApplies policy d a then emitBase policy entry entryKind ⟨projectPat d a, added.layer⟩
  else emitBase policy entry entryKind added

/-- C2 of one added fact with PJ (`Policy.c2New` with `emitPj`). -/
def c2Pj (policy : Policy) (pairs : List Pair) (added : Fact) : List Fact :=
  let a := limit added policy.fieldLimit
  let carry := if policy.carries a then emitPj policy (carryEntryNew a.toPat) .rw a else []
  dedup ((entriesOf pairs).flatMap (fun entry => emitPj policy entry (entryKindOf pairs entry) a) ++ carry)

theorem emitNew_of_ea1_none (policy : Policy) (entry : Pat) (entryKind : Kind) (added : Fact)
    (h : policy.ea1 entry.forget added.toPat.forget = none) :
    policy.emitNew entry entryKind added = emitBase policy entry entryKind added := by
  simp only [Policy.emitNew, h]
  rfl

theorem ea1_none_of_not_pj (policy : Policy) (d a : Pat) (h : pjApplies policy d a = false) : policy.ea1 d a = none := by
  unfold pjApplies at h
  unfold Policy.ea1
  simp only at h ⊢
  simp_all
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine absurd (h h1 h2 h3 ?_ h5 h6 h7 h8 h9 h10) h11
  by_cases hz : a.base = .zero
  · exact Or.inr (h4 hz)
  · exact Or.inl hz

/-- Where PJ does not apply, the starts are the starts of any-kinds.md. -/
theorem emitPj_off (policy : Policy) (entry : Pat) (entryKind : Kind) (added : Fact)
    (h : pjApplies policy entry.forget added.toPat.forget = false) :
    emitPj policy entry entryKind added = policy.emitNew entry entryKind added := by
  rw [emitNew_of_ea1_none policy entry entryKind added (ea1_none_of_not_pj policy _ _ h)]
  simp [emitPj, h]

/-- Where PJ applies, the starts are the at-entry cell of the projection. -/
theorem emitPj_on (policy : Policy) (entry : Pat) (entryKind : Kind) (added : Fact)
    (h : pjApplies policy entry.forget added.toPat.forget = true) :
    emitPj policy entry entryKind added =
      emitBase policy entry entryKind ⟨projectPat entry.forget added.toPat.forget, added.layer⟩ := by
  simp [emitPj, h]

/-! ## 2. C5 without IA -/

/-- The C5 image of this spec: the NF1 image of any-kinds.md (no FLOW-form clause) without IA1 (`aboveImage`). -/
def canStoreInitialPj (policy : Policy) (entry stored : Pat) : Bool :=
  let fits : Pat → Bool := fun raw => policy.canEmitInitial entry raw && insideDemand policy.cat raw entry
  let primaryImage : Pat → Bool := fun candidate =>
    fits candidate ||
      (candidate.mark.isStar && candidate.tail == .star && candidate.excl.isEmpty &&
        fits { candidate with tail := .exact })
  validDemand entry && primaryImage stored

/-- C5 of one row: NZ1 with the kind kept, the pair look-up `lookupPrefixes` (no IA3), the image without IA1, the
    restriction kinds of any-kinds.md §5, NZ4, `normalize`, the NZ5c cut. -/
def publishPj (policy : Policy) (pairs : List Pair) (row : Row) : List Row :=
  let normal := nz1 row
  let indexed := pairs.filter fun pair => lookupPrefixes pair.entry.forget normal.premise
  (indexed ++ policy.carryPairs normal.premise).flatMap fun pair =>
    let entry := pair.entry.forget
    if canStoreInitialPj policy entry normal.premise then
      match restrictNew policy.cat normal.concl pair.exit with
      | none => []
      | some c => [⟨normal.premise, limitNew (policy.c5Budget pair.exit) normal.premise false (normalizeFact (nz4 c))⟩]
    else []

theorem canStoreInitialPj_cur (policy : Policy) (entry stored : Pat) (h : canStoreInitialPj policy entry stored = true) :
    policy.canStoreInitial entry stored = true := by
  unfold canStoreInitialPj at h
  unfold Policy.canStoreInitial
  simp only [Bool.and_eq_true] at h
  obtain ⟨hv, hp⟩ := h
  simp only at hp ⊢
  rw [if_neg (by simp [hv]), if_pos hp]

theorem canStoreInitialPj_new (policy : Policy) (entry stored : Pat) (h : canStoreInitialPj policy entry stored = true) :
    policy.canStoreInitialNew entry stored = true := by
  unfold canStoreInitialPj at h
  unfold Policy.canStoreInitialNew
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | h2
  · exact Or.inl (Or.inl h2)
  · exact Or.inr ⟨h2.1, Or.inl h2.2⟩

/-! ## 3. PR: the read of a PJ row -/

/-- The MAY form of a caller leaf: `x.q.[ro-any]` D. -/
def mayForm (c : Fact) : Fact := ⟨{ c.toPat with tail := .any (some .ro), excl := [] }, .D⟩

/-- PR: a row of a PJ start applied with the read of a saved opposite record. -/
def applyPr (ctx : Ctx) (c : Fact) (row : Row) : List Fact := applyNew ctx .savedOpposite c row

theorem prefix_not_longer (path rest : Path) (hne : rest ≠ []) : (path ++ rest).isPrefixOf path = false := by
  cases h : (path ++ rest).isPrefixOf path
  · rfl
  · have hlen := (List.isPrefixOf_iff_prefix.1 h).length_le
    simp only [List.length_append] at hlen
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne

theorem prefix_append_true (path rest : Path) : path.isPrefixOf (path ++ rest) = true :=
  List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)

theorem relPos_above (path rest : Path) (hne : rest ≠ []) : relPos (path ++ rest) path = .aboveBy rest := by
  have h1 : ¬ (path = path ++ rest) := fun h => hne (by simpa using h)
  simp [relPos, h1, prefix_not_longer path rest hne, prefix_append_true]

theorem len_lt_ne (path rest : Path) (hne : rest ≠ []) : (path.length == (path ++ rest).length) = false := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons first tail =>
    simp only [List.length_append, List.length_cons]
    exact beq_false_of_ne (by omega)

theorem drop_rest (path rest : Path) : (path ++ rest).drop path.length = rest := List.drop_left

/-- No leaf strictly above the premise is in `applicablePart`. -/
theorem applicable_above (j : Pat) (a : Fact) (rest : Path) (hpath : j.path = a.path ++ rest) (hne : rest ≠ []) :
    applicableLeaf j a = false := by
  unfold applicableLeaf
  rw [hpath, prefix_not_longer _ _ hne, Bool.false_and]

/-- No STAR or `[any]` leaf is a must leaf. -/
theorem definite_not_must (j : Pat) (a : Fact) (htail : a.tail = .star ∨ a.tail = .any none) :
    definiteMustLeaf j a = false := by
  unfold definiteMustLeaf
  rcases htail with h | h <;> rw [h] <;> rfl

/-- `insidePart` strictly above the premise: the STAR leaf in the SAVED_OPPOSITE role and the `[any]` leaf in the
    CURRENT role. -/
theorem inside_above_star (j : Pat) (a : Fact) (rest : Path) (htail : a.tail = .star)
    (hpath : j.path = a.path ++ rest) (hne : rest ≠ []) (hadm : exclAdmits a.excl rest = true) :
    insideLeaf .savedOpposite j a = true := by
  unfold insideLeaf leafFlag
  rw [hpath, prefix_append_true, len_lt_ne _ _ hne, drop_rest, htail]
  simp only [hadm]
  rfl

theorem inside_above_any (j : Pat) (a : Fact) (rest : Path) (htail : a.tail = .any none) (hexcl : a.excl = [])
    (hpath : j.path = a.path ++ rest) (hne : rest ≠ []) : insideLeaf .current j a = true := by
  unfold insideLeaf leafFlag
  rw [hpath, prefix_append_true, len_lt_ne _ _ hne, drop_rest, htail, hexcl]
  cases rest with
  | nil => exact absurd rfl hne
  | cons first tail => rfl

theorem selects_pr (cat : Catalog) (run1 : Bool) (c : Fact) (j : Pat) (rest : Path) (htail : c.tail = .star)
    (hpath : j.path = c.path ++ rest) (hne : rest ≠ []) (hadm : exclAdmits c.excl rest = true) :
    selects cat run1 true .savedOpposite j c.forget = selects cat run1 false .current j (mayForm c).forget := by
  have ht1 : c.forget.tail = .star := by simp only [Fact.forget, htail]; rfl
  have ht2 : (mayForm c).forget.tail = .any none := rfl
  have ha1 := applicable_above j c.forget rest hpath hne
  have ha2 := applicable_above j (mayForm c).forget rest hpath hne
  have hd1 := definite_not_must j c.forget (Or.inl ht1)
  have hd2 := definite_not_must j (mayForm c).forget (Or.inr ht2)
  have hi1 := inside_above_star j c.forget rest ht1 hpath hne hadm
  have hi2 := inside_above_any j (mayForm c).forget rest ht2 rfl hpath hne
  unfold selects
  simp only [ha1, ha2, hd1, hd2, hi1, hi2, Bool.and_false, Bool.false_or, Bool.and_true]
  rfl

theorem concatProd_pr (c : Fact) (edge : Edge) (rest : Path) (htail : c.tail = .star)
    (hpath : edge.frm.path = c.path ++ rest) (hne : rest ≠ []) (hadm : exclAdmits c.excl rest = true)
    (edgeDemand restricted : Bool) :
    concatProd c.forget edge edgeDemand restricted false =
      concatProd (mayForm c).forget edge edgeDemand restricted false := by
  obtain ⟨first, tail, rfl⟩ : ∃ first tail, rest = first :: tail := by
    cases rest with
    | nil => exact absurd rfl hne
    | cons f t => exact ⟨f, t, rfl⟩
  have hnot : first ∉ c.excl := by
    intro hm
    simp [exclAdmits, hm] at hadm
  have hlen : c.path.length < edge.frm.path.length := by rw [hpath]; simp
  simp [concatProd, concat, above, Fact.forget, Tail.forget, mayForm, htail, hpath, prefix_not_longer _ _ hne,
    prefix_append_true, exclAdmits, hnot]

theorem callKind_pr (ctx : Ctx) (c : Fact) (row : Row) (rest : Path) (hrun : ctx.run1 = false)
    (htail : c.tail = .star) (hpath : row.premise.path = c.path ++ rest) (hne : rest ≠ [])
    (hadm : exclAdmits c.excl rest = true) :
    callKind ctx .savedOpposite c row = callKind ctx .current (mayForm c) row := by
  have hrel := relPos_above c.path rest hne
  rw [← hpath] at hrel
  simp [callKind, moveKind, hrel, hrun, htail, mayForm, hadm]

theorem keyFires_pr (ctx : Ctx) (c : Fact) (row : Row) (htail : c.tail = .star) :
    keyFires ctx c row = false ∧ keyFires ctx (mayForm c) row = false := by
  constructor <;> simp [keyFires, htail, mayForm]

theorem pr_eq_may_form (ctx : Ctx) (c : Fact) (row : Row) (rest : Path) (hrun : ctx.run1 = false)
    (htail : c.tail = .star) (hpath : row.premise.path = c.path ++ rest) (hne : rest ≠ [])
    (hadm : exclAdmits c.excl rest = true) :
    applyPr ctx c row = applyNew ctx .current (mayForm c) row := by
  have hsel := selects_pr Catalog.plain false c row.premise rest htail hpath hne hadm
  have hcon := concatProd_pr c (summaryEdge row.premise row.concl.forget.toPat) rest htail
    (by simp [summaryEdge, hpath]) hne hadm (row.concl.layer == .D) true
  have hkind := callKind_pr ctx c row rest hrun htail hpath hne hadm
  obtain ⟨hk1, hk2⟩ := keyFires_pr ctx c row htail
  have r1 : (Role.savedOpposite != Role.current) = true := by decide
  have r2 : (Role.current != Role.current) = false := by decide
  have r3 : (Role.savedOpposite == Role.savedDirect) = false := by decide
  have r4 : (Role.current == Role.savedDirect) = false := by decide
  unfold applyPr applyNew applyRaw
  simp only [hrun, Bool.not_false, r1, r2, r3, r4, hsel, hcon, hkind, hk1, hk2, Bool.false_and]

/-- CA13: the CURRENT read gives a STAR caller leaf strictly above a row premise no result. -/
theorem pr_current_none (ctx : Ctx) (c : Fact) (row : Row) (rest : Path) (htail : c.tail = .star)
    (hz : c.base ≠ .zero) (hpath : row.premise.path = c.path ++ rest) (hne : rest ≠ []) :
    applyNew ctx .current c row = [] := by
  have hpath' : row.premise.path = c.forget.path ++ rest := hpath
  have ht1 : c.forget.tail = .star := by simp only [Fact.forget, htail]; rfl
  have ha := applicable_above row.premise c.forget rest hpath' hne
  have hd := definite_not_must row.premise c.forget (Or.inl ht1)
  have hi : insideLeaf .current row.premise c.forget = false := by
    unfold insideLeaf leafFlag
    rw [hpath', prefix_append_true, len_lt_ne _ _ hne, drop_rest, ht1]
    rfl
  have hz' : (c.forget.base == .zero) = false := beq_false_of_ne hz
  have hsel : selects Catalog.plain ctx.run1 false .current row.premise c.forget = false := by
    unfold selects
    simp only [hz', ha, hd, hi, Bool.and_false, Bool.false_or, ite_self]
    split <;> rfl
  have r2 : (Role.current != Role.current) = false := rfl
  unfold applyNew applyRaw
  simp only [r2, hsel, Bool.not_false, ↓reduceIte, List.map_nil]

/-! ## 3b. PR on target rows -/

/-- The binding of a target row (a sink `NormalTarget`, a `DemandTarget`) to the caller leaf (`applyTarget`
    `RunMethodCallServices.kt:507-522`): the leaf must be selected; the binding is D when the caller layer or the
    layer of the selected leaf is D; a `NormalTarget` binds only N, and not in B. -/
def targetBind (ctx : Ctx) (role : Role) (record : Bool) (callerLayer : Layer) (normalTarget : Bool) (premise : Pat)
    (c : Fact) : Option Layer :=
  if ctx.dir == .B && normalTarget then none
  else if !selects Catalog.plain ctx.run1 record role premise c.forget then none
  else
    let layer : Layer := if callerLayer == .D || c.layer == .D then .D else .N
    if normalTarget && layer != .N then none else some layer

/-- PR on a target row of a PJ start: the binding of the MAY form by the CURRENT read. -/
def targetPr (ctx : Ctx) (callerLayer : Layer) (normalTarget : Bool) (premise : Pat) (c : Fact) : Option Layer :=
  targetBind ctx .current false callerLayer normalTarget premise (mayForm c)

/-- PR on a target row binds only D: a sink (`NormalTarget`) of a PJ start gives the caller no report from above. -/
theorem target_pr_demand_only (ctx : Ctx) (callerLayer : Layer) (premise : Pat) (c : Fact) :
    targetPr ctx callerLayer true premise c = none ∧
      (targetPr ctx callerLayer false premise c = none ∨ targetPr ctx callerLayer false premise c = some .D) := by
  have hD : ((mayForm c).layer == .D) = true := rfl
  constructor
  · unfold targetPr targetBind
    split
    · rfl
    · split
      · rfl
      · simp only [hD, Bool.or_true, ↓reduceIte]
        rfl
  · unfold targetPr targetBind
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · simp only [hD, Bool.or_true, ↓reduceIte]
        exact Or.inr rfl

/-- PR on a target row selects the target premise exactly where the read of a saved opposite record selects it
    (`selects_pr`): strictly above the premise, with an admitted first accessor. -/
theorem target_pr_selects (ctx : Ctx) (c : Fact) (premise : Pat) (rest : Path) (htail : c.tail = .star)
    (hpath : premise.path = c.path ++ rest) (hne : rest ≠ []) (hadm : exclAdmits c.excl rest = true) :
    selects Catalog.plain ctx.run1 false .current premise (mayForm c).forget =
      selects Catalog.plain ctx.run1 true .savedOpposite premise c.forget :=
  (selects_pr Catalog.plain ctx.run1 c premise rest htail hpath hne hadm).symm

/-! ## 3c. The aligned cover of the summary store (LJ5) and the cross-layer cover (HZ, HS2)

  Single-leaf models of two store laws that decide what a caller leaf is offered (D-E2, §3.4.3). -/

/-- `specializeNormalFlow` (`AlignedFlowRelations.kt:7-22`): the N STAR conclusion of a FLOW STAR premise `src`, moved to
    the deeper FLOW STAR premise `tgt` by the shift `tgt.path - src.path`; the first accessor of the shift must pass the
    exclusions. -/
def specializeFlow (src : Pat) (flow : Fact) (tgt : Pat) : Option Fact :=
  if src.mark.isStar && src.tail == .star && tgt.tail == .star && src.base == tgt.base && flow.layer == .N &&
      flow.tail == .star && src.path.isPrefixOf tgt.path then
    let shift := tgt.path.drop src.path.length
    let excl := src.excl ++ flow.excl
    if !shift.isEmpty && !exclAdmits excl shift then none
    else some ⟨{ flow.toPat with path := flow.path ++ shift, excl := if shift.isEmpty then excl else [] }, .N⟩
  else none

/-- `removeAlignedFlowCovered` (`AlignedFlowRelations.kt:26-40`) for one provider row and one row with one leaf each: the
    row leaves the store when it is a FLOW STAR row with an N STAR conclusion and the specialized provider conclusion
    is the same leaf (`minusNode` subtracts at equal paths, `TrieOps.kt:358-365`). Every store with
    `replaceCovered = true` applies it: the publication index of a run (`RunManager.kt:76-77`), the summaries, the
    records (`RecordStore.kt:145`). -/
def alignedCovered (provider row : Row) : Bool :=
  row.premise.mark.isStar && row.premise.tail == .star && row.concl.layer == .N && row.concl.tail == .star &&
    provider.concl.base == row.concl.base && provider.concl.mark == row.concl.mark &&
    match specializeFlow provider.premise provider.concl row.premise with
    | some view => view.excl.all (fun a => (row.premise.excl ++ row.concl.excl).contains a) &&
        view.path == row.concl.path
    | none => false

/-- `crossLayerRemainingFlow` (`CrossLayerCover.kt:43-62`, HS2) for one N leaf and one D leaf of the same premise:
    the N leaf covers the D leaf at its path with the same tail (STAR, `$`) or as a must leaf; below its path only as a
    must leaf. -/
def hzCoversFlow (n d : Fact) : Bool :=
  n.layer == .N && d.layer == .D && n.base == d.base && n.excl.all (fun a => d.excl.contains a) &&
    ((n.path == d.path && (n.tail == .must || (n.tail == .exact && d.tail == .exact) ||
        (n.tail == .star && d.tail == .star))) ||
      (n.tail == .must && n.path.isPrefixOf d.path && n.path != d.path))

/-! ## 3d. The summary application at a call (spec §3.5)

  One caller leaf at one callee in a restricted run: the five row sources of §3.5 and their reads. The model takes
  the rows after the store laws (§3.4.3) and the C2 output of the call; the targets are `targetBind` and `targetPr`. -/

/-- The inputs of the application at a call for one caller leaf (at the callee base). -/
structure CallInput where
  /-- A1: the same-direction records of the callee (`records.byEntry`). -/
  directRecords : List Row
  /-- A2: the views of the opposite-direction records (`records.byExit`, `forEachReversedAt`). -/
  oppositeViews : List Row
  /-- A4: the C2 starts of the leaf (`emitRestrictedInitials`); none: no subscription. -/
  starts : List Pat
  /-- A4: the keys (after NZ1) of the starts that the PJ case made: the PR links of the leaf. -/
  pjKeys : List Pat
  /-- A5: the rows of the callee in this run (the publication index). -/
  runRows : List Row

/-- A5 and A6 for one row of the run: the CURRENT read of the leaf, and on a PR link the CURRENT read of its MAY form. -/
def readRunRow (ctx : Ctx) (c : Fact) (pjKeys : List Pat) (row : Row) : List Fact :=
  applyNew ctx .current c row ++ (if pjKeys.contains row.premise then applyNew ctx .current (mayForm c) row else [])

/-- The application at a call, option (a) of D-E2: A1 by `SAVED_DIRECT`, A2 by `SAVED_OPPOSITE`, and, when C2 gives a
    start, A5 by the CURRENT read and A6 (PR) on the PR links. -/
def applyAtCall (ctx : Ctx) (c : Fact) (inp : CallInput) : List Fact :=
  inp.directRecords.flatMap (applyNew ctx .savedDirect c) ++
    inp.oppositeViews.flatMap (applyNew ctx .savedOpposite c) ++
    (if inp.starts.isEmpty then [] else inp.runRows.flatMap (readRunRow ctx c inp.pjKeys))

/-- Option (b) of D-E2: also A1' — a same-direction record whose premise lies strictly below a STAR leaf is read as the
    MAY form of the leaf reads it (K8). -/
def applyAtCallB (ctx : Ctx) (c : Fact) (inp : CallInput) : List Fact :=
  applyAtCall ctx c inp ++
    (if c.tail == .star then
      inp.directRecords.flatMap fun row =>
        if c.path.isPrefixOf row.premise.path && c.path != row.premise.path then applyNew ctx .current (mayForm c) row
        else []
     else [])

/-- The premise of the row lies strictly below the path of the leaf. -/
def strictlyBelow (c : Fact) (row : Row) : Bool := c.path.isPrefixOf row.premise.path && c.path != row.premise.path

/-- K8 in the role form (rule D3 of `docs/design/summary-application-strategy-20261208.md` §9): a STAR leaf reads a
    same-direction record whose premise lies strictly below it as a view is read (`SAVED_OPPOSITE`); every other
    same-direction read stays `SAVED_DIRECT`. -/
def readRecordR (ctx : Ctx) (c : Fact) (row : Row) : List Fact :=
  if c.tail == .star && strictlyBelow c row then applyNew ctx .savedOpposite c row else applyNew ctx .savedDirect c row

/-- The application at a call with K8 in the role form. -/
def applyAtCallR (ctx : Ctx) (c : Fact) (inp : CallInput) : List Fact :=
  inp.directRecords.flatMap (readRecordR ctx c) ++
    inp.oppositeViews.flatMap (applyNew ctx .savedOpposite c) ++
    (if inp.starts.isEmpty then [] else inp.runRows.flatMap (readRunRow ctx c inp.pjKeys))

/-- On a row that is not a PR link, the application reads the leaf as CURRENT does: PR adds results only on the PR
    links. -/
theorem readRunRow_off (ctx : Ctx) (c : Fact) (pjKeys : List Pat) (row : Row) (h : pjKeys.contains row.premise = false) :
    readRunRow ctx c pjKeys row = applyNew ctx .current c row := by
  unfold readRunRow
  rw [h]
  exact List.append_nil _

/-- With no PR link, the application at a call is the CURRENT application (A1, A2, A5). -/
theorem applyAtCall_no_links (ctx : Ctx) (c : Fact) (inp : CallInput) (h : inp.pjKeys = []) :
    applyAtCall ctx c inp =
      inp.directRecords.flatMap (applyNew ctx .savedDirect c) ++
        inp.oppositeViews.flatMap (applyNew ctx .savedOpposite c) ++
        (if inp.starts.isEmpty then [] else inp.runRows.flatMap (applyNew ctx .current c)) := by
  unfold applyAtCall
  rw [h]
  congr 1
  split
  · rfl
  · congr 1
    funext row
    exact readRunRow_off ctx c [] row rfl

/-- The head reads nothing strictly below a STAR leaf in a same-direction record: `SAVED_DIRECT` selects no STAR leaf
    strictly above the premise. -/
theorem direct_star_above_none (ctx : Ctx) (c : Fact) (row : Row) (rest : Path) (htail : c.tail = .star)
    (hz : c.base ≠ .zero) (hpath : row.premise.path = c.path ++ rest) (hne : rest ≠ []) :
    applyNew ctx .savedDirect c row = [] := by
  have hpath' : row.premise.path = c.forget.path ++ rest := hpath
  have ht1 : c.forget.tail = .star := by simp only [Fact.forget, htail]; rfl
  have ha := applicable_above row.premise c.forget rest hpath' hne
  have hd := definite_not_must row.premise c.forget (Or.inl ht1)
  have hi : insideLeaf .savedDirect row.premise c.forget = false := by
    unfold insideLeaf leafFlag
    rw [hpath', prefix_append_true, len_lt_ne _ _ hne, drop_rest, ht1]
    rfl
  have hz' : (c.forget.base == .zero) = false := beq_false_of_ne hz
  have hsel : selects Catalog.plain ctx.run1 true .savedDirect row.premise c.forget = false := by
    unfold selects
    simp only [hz', ha, hd, hi, Bool.and_false, Bool.false_or, ite_self]
    split <;> rfl
  have r : (Role.savedDirect != Role.current) = true := rfl
  unfold applyNew applyRaw
  simp only [r, hsel, Bool.not_false, ↓reduceIte, List.map_nil]

/-- Where the role form reads a record as a view (a STAR leaf strictly above the premise, with an admitted first
    accessor), it gives the MAY-form read of the leaf (`pr_eq_may_form`). -/
theorem readRecordR_below (ctx : Ctx) (c : Fact) (row : Row) (rest : Path) (hrun : ctx.run1 = false)
    (htail : c.tail = .star) (hpath : row.premise.path = c.path ++ rest) (hne : rest ≠ [])
    (hadm : exclAdmits c.excl rest = true) :
    readRecordR ctx c row = applyNew ctx .current (mayForm c) row := by
  have h1 : c.path ≠ c.path ++ rest := fun h => hne (by simpa using h)
  have hb : strictlyBelow c row = true := by
    unfold strictlyBelow
    rw [hpath, prefix_append_true, Bool.true_and]
    exact bne_iff_ne.2 h1
  have hc : (c.tail == .star && strictlyBelow c row) = true := by rw [htail, hb]; rfl
  unfold readRecordR
  rw [if_pos hc]
  exact pr_eq_may_form ctx c row rest hrun htail hpath hne hadm

/-- Where the exclusion of the STAR leaf holds the first accessor below it, the role form reads nothing: the record
    lies outside the region of the leaf. -/
theorem readRecordR_excluded (ctx : Ctx) (c : Fact) (row : Row) (rest : Path) (htail : c.tail = .star)
    (hz : c.base ≠ .zero) (hpath : row.premise.path = c.path ++ rest) (hne : rest ≠ [])
    (hexcl : exclAdmits c.excl rest = false) :
    readRecordR ctx c row = [] := by
  have h1 : c.path ≠ c.path ++ rest := fun h => hne (by simpa using h)
  have hb : strictlyBelow c row = true := by
    unfold strictlyBelow
    rw [hpath, prefix_append_true, Bool.true_and]
    exact bne_iff_ne.2 h1
  have hpath' : row.premise.path = c.forget.path ++ rest := hpath
  have ht1 : c.forget.tail = .star := by simp only [Fact.forget, htail]; rfl
  have hexcl' : exclAdmits c.forget.excl rest = false := hexcl
  have ha := applicable_above row.premise c.forget rest hpath' hne
  have hd := definite_not_must row.premise c.forget (Or.inl ht1)
  have hi : insideLeaf .savedOpposite row.premise c.forget = false := by
    unfold insideLeaf leafFlag
    rw [hpath', prefix_append_true, len_lt_ne _ _ hne, drop_rest, ht1]
    simp only [hexcl', Bool.and_false]
    rfl
  have hz' : (c.forget.base == .zero) = false := beq_false_of_ne hz
  have hsel : selects Catalog.plain ctx.run1 true .savedOpposite row.premise c.forget = false := by
    unfold selects
    simp only [hz', ha, hd, hi, Bool.and_false, Bool.false_or, ite_self]
    split <;> rfl
  have r : (Role.savedOpposite != Role.current) = true := rfl
  have hc : (c.tail == .star && strictlyBelow c row) = true := by rw [htail, hb]; rfl
  unfold readRecordR
  rw [if_pos hc]
  unfold applyNew applyRaw
  simp only [r, hsel, Bool.not_false, ↓reduceIte, List.map_nil]

/-- Off a STAR leaf strictly above the premise, the role form is the read of a same-direction record. -/
theorem readRecordR_off (ctx : Ctx) (c : Fact) (row : Row) (h : (c.tail == .star && strictlyBelow c row) = false) :
    readRecordR ctx c row = applyNew ctx .savedDirect c row := by
  unfold readRecordR
  rw [h]
  rfl

/-- For a STAR leaf, the role form adds to option (a) exactly the MAY-form reads of the same-direction records strictly
    below the leaf whose first accessor below it the exclusion of the leaf admits. -/
theorem applyAtCallR_mem (ctx : Ctx) (c : Fact) (inp : CallInput) (x : Fact) (hrun : ctx.run1 = false)
    (htail : c.tail = .star) (hz : c.base ≠ .zero) :
    x ∈ applyAtCallR ctx c inp ↔ x ∈ applyAtCall ctx c inp ∨
      ∃ row ∈ inp.directRecords, ∃ rest, row.premise.path = c.path ++ rest ∧ rest ≠ [] ∧
        exclAdmits c.excl rest = true ∧ x ∈ applyNew ctx .current (mayForm c) row := by
  have key : ∀ row : Row, x ∈ readRecordR ctx c row ↔ x ∈ applyNew ctx .savedDirect c row ∨
      ∃ rest, row.premise.path = c.path ++ rest ∧ rest ≠ [] ∧ exclAdmits c.excl rest = true ∧
        x ∈ applyNew ctx .current (mayForm c) row := by
    intro row
    cases hb : strictlyBelow c row with
    | false =>
      rw [readRecordR_off ctx c row (by rw [hb, Bool.and_false])]
      constructor
      · exact Or.inl
      · rintro (hx | ⟨rest, hpath, hne, _, _⟩)
        · exact hx
        · have h1 : c.path ≠ c.path ++ rest := fun h => hne (by simpa using h)
          have hb' : strictlyBelow c row = true := by
            unfold strictlyBelow
            rw [hpath, prefix_append_true, Bool.true_and]
            exact bne_iff_ne.2 h1
          rw [hb] at hb'
          exact absurd hb' (by decide)
    | true =>
      have hb' := hb
      unfold strictlyBelow at hb'
      rw [Bool.and_eq_true] at hb'
      obtain ⟨rest, hrest⟩ := List.isPrefixOf_iff_prefix.1 hb'.1
      have hpath : row.premise.path = c.path ++ rest := hrest.symm
      have hne : rest ≠ [] := by
        rintro rfl
        rw [hpath, List.append_nil] at hb'
        simp at hb'
      have huniq : ∀ rest', row.premise.path = c.path ++ rest' → rest' = rest := fun rest' h =>
        List.append_cancel_left (h.symm.trans hpath)
      rw [direct_star_above_none ctx c row rest htail hz hpath hne]
      cases hadm : exclAdmits c.excl rest with
      | true =>
        rw [readRecordR_below ctx c row rest hrun htail hpath hne hadm]
        constructor
        · intro hx
          exact Or.inr ⟨rest, hpath, hne, hadm, hx⟩
        · rintro (hx | ⟨_, _, _, _, hx⟩)
          · simp at hx
          · exact hx
      | false =>
        rw [readRecordR_excluded ctx c row rest htail hz hpath hne hadm]
        constructor
        · intro hx
          simp at hx
        · rintro (hx | ⟨rest', hpath', _, hadm', _⟩)
          · exact hx
          · rw [huniq rest' hpath', hadm] at hadm'
            exact absurd hadm' (by decide)
  unfold applyAtCallR applyAtCall
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro ((⟨row, hrow, hx⟩ | hx) | hx)
    · rcases (key row).1 hx with hd | ⟨rest, h1, h2, h3, h4⟩
      · exact Or.inl (Or.inl (Or.inl ⟨row, hrow, hd⟩))
      · exact Or.inr ⟨row, hrow, rest, h1, h2, h3, h4⟩
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
  · rintro (((⟨row, hrow, hx⟩ | hx) | hx) | ⟨row, hrow, rest, h1, h2, h3, h4⟩)
    · exact Or.inl (Or.inl ⟨row, hrow, (key row).2 (Or.inl hx)⟩)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inl ⟨row, hrow, (key row).2 (Or.inr ⟨rest, h1, h2, h3, h4⟩)⟩)

/-- The role form changes only STAR leaves. -/
theorem applyAtCallR_not_star (ctx : Ctx) (c : Fact) (inp : CallInput) (h : (c.tail == .star) = false) :
    applyAtCallR ctx c inp = applyAtCall ctx c inp := by
  have hr : readRecordR ctx c = applyNew ctx .savedDirect c := by
    funext row
    exact readRecordR_off ctx c row (by rw [h, Bool.false_and])
  unfold applyAtCallR applyAtCall
  rw [hr]

/-! ## 4. The example checks -/

namespace Ex

open ApSpec.AnyKindsOps.Ex

def k : Acc := .fld 6
def n : Acc := .fld 7

/-- F run 3 with the field limit 2 (M2, the NZ5c budget). -/
def polF2 : Policy := ⟨3, 2, .F, Catalog.plain⟩

/-- `r = m(a)` seen from the caller: the result `ret` is `r`, the formal `y` is `a`. -/
def bindM : Bind := [(ret, r), (y, a)]

def cellsPj (policy : Policy) (cols : List (Pat × Kind)) (added : Fact) : List (List Fact) :=
  cols.map fun col => emitPj policy col.1 col.2 added

def callPr (ctx : Ctx) (bind : Bind) (fact : Fact) (summary : Row) : List Fact :=
  atCall (applyPr ctx · summary) bind fact

/-! ### C2: the cells (§3 of the spec) -/

/-- PJa (FLOW entries, the entry path `x.f`): the STAR added fact `x.*/{g}` N. CURRENT none, EA1 `x.*/∅` N in every
    column, PJ the at-entry cell: `x.f.$` N at `[ro-any]` (ES1), `x.f.*/∅` N at `[wo-any]` and `[rw-any]`, `x.f.$` N at
    `x.f.*/{h}` and `x.f.$`. -/
theorem pja_flow :
    cellsCur polF flowColsF (pS x [] [g]).n = List.replicate 5 [] ∧
    cellsNew polF flowColsF (pS x [] [g]).n = List.replicate 5 [(pS x []).n] ∧
    cellsPj polF flowColsF (pS x [] [g]).n =
      [[(pE x [f]).n], [(pS x [f]).n], [(pS x [f]).n], [(pE x [f]).n], [(pE x [f]).n]] := by
  decide

/-- PJb (TAINT entries `x.f(T)`): the added fact `x.*(T)/{g}` D. CURRENT none, EA1 `x.*(T)/∅` D, PJ `x.f.$(T)` D at
    `[ro-any](T)` (ES2), `x.f.*(T)/∅` D at `[wo-any](T)` and `[rw-any](T)`, `x.f.$(T)` D at the STAR and `$` entries. -/
theorem pjb_taint :
    cellsCur polF taintColsF (pS x [] [g] T).d = List.replicate 5 [] ∧
    cellsNew polF taintColsF (pS x [] [g] T).d = List.replicate 5 [(pS x [] [] T).d] ∧
    cellsPj polF taintColsF (pS x [] [g] T).d =
      [[(pE x [f] T).d], [(pS x [f] [] T).d], [(pS x [f] [] T).d], [(pE x [f] T).d], [(pE x [f] T).d]] := by
  decide

/-- PJc (EAC7): a TAINT STAR added fact above a FLOW entry: the FLOW entry binds the mark `*`. EA1 `x.*/∅` N; PJ the
    FLOW at-entry cell. -/
theorem pjc_taint_added_flow_entry :
    cellsNew polF flowColsF (pS x [] [] T).d = List.replicate 5 [(pS x []).n] ∧
    cellsPj polF flowColsF (pS x [] [] T).d =
      [[(pE x [f]).n], [(pS x [f]).n], [(pS x [f]).n], [(pE x [f]).n], [(pE x [f]).n]] := by
  decide

/-- PJd-PJf: a `$` added fact (PJd), a STAR added fact that excludes `f` (PJe), a FLOW added fact at a TAINT entry
    (PJf): none, as EA1 and CURRENT. -/
theorem pjdef_none :
    cellsPj polF flowColsF (pE x []).n = List.replicate 5 [] ∧
    cellsPj polF flowColsF (pS x [] [f]).n = List.replicate 5 [] ∧
    cellsPj polF taintColsF (pS x [] [g]).n = List.replicate 5 [] ∧
    cellsPj polF taintColsF (pE x [] T).d = List.replicate 5 [] ∧
    cellsPj polF taintColsF (pS x [] [f] T).d = List.replicate 5 [] := by
  decide

/-- Every other cell of the §4 matrices of any-kinds.md is unchanged: PJ acts only above the entry with a STAR added
    fact. -/
theorem pj_other_cells_unchanged :
    ([(pE x []).d, (pS x [] [g]).n, (pA x [] (some .ro)).d, (pA x [] (some .wo)).d, (pA x [] (some .rw)).d,
        (pM x [] [g]).n].all fun added => cellsPj polF flowCols added == cellsNew polF flowCols added) ∧
    ([(pE x [] T).n, (pE x [] T).d, (pS x [] [g] T).d, (pS x [] [g] T).n, (pA x [] (some .rw) T).d,
        (pM x [] [g] T).n].all fun added => cellsPj polF taintCols added == cellsNew polF taintCols added) ∧
    ([(pA x [] (some .rw)).d, (pM x [] [g]).n, (pS x [f, g]).n, (pS y []).n].all fun added =>
        cellsPj polF flowColsF added == cellsNew polF flowColsF added) ∧
    ([(pA x [] (some .rw) T).d, (pM x [] [g] T).n, (pS x [f, g] [] T).d, (pE x [f, g] T).n, (pS y [] [] T).d].all
        fun added => cellsPj polF taintColsF added == cellsNew polF taintColsF added) := by
  decide

/-! ### C2: the examples M1-M5, EAC, the static base -/

/-- M1 (EAE1, B run 2): the added fact `ret.*/∅` N above `m1`'s entry `ret.f.[ro-any]`: CURRENT none, EA1 `ret.*/∅` N,
    PJ `ret.f.$` N. -/
theorem m1_c2 :
    pol2.c2Cur [pair (pA ret [f]) (pS y []) .ro] (pS ret []).n = [] ∧
    pol2.c2New [pair (pA ret [f]) (pS y []) .ro] (pS ret []).n = [(pS ret []).n] ∧
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .ro] (pS ret []).n = [(pE ret [f]).n] := by
  decide

/-- M2: the entry `ret.n.[rw-any]`: EA1 `ret.*/∅` N, PJ `ret.n.*/∅` N. -/
theorem m2_c2 :
    pol2.c2New [pair (pA ret [n]) (pS y []) .rw] (pS ret []).n = [(pS ret []).n] ∧
    c2Pj pol2 [pair (pA ret [n]) (pS y []) .rw] (pS ret []).n = [(pS ret [n]).n] := by
  decide

/-- M3 (EA1g): two entries `ret.f`, `ret.g` below one added fact: EA1 one start `ret.*/∅` N, PJ one start for each
    entry. -/
theorem m3_c2 :
    pol2.c2New [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS y []) .ro] (pS ret []).n = [(pS ret []).n] ∧
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS y []) .ro] (pS ret []).n =
      [(pE ret [f]).n, (pE ret [g]).n] := by
  decide

/-- M4: the added fact `ret.*/{g}`: EA1 `ret.*/∅` N (the exclusion goes), PJ `ret.f.$` N only. -/
theorem m4_c2 :
    pol2.c2New [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS y []) .ro] (pS ret [] [g]).n =
      [(pS ret []).n] ∧
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS y []) .ro] (pS ret [] [g]).n =
      [(pE ret [f]).n] := by
  decide

/-- M5: the added fact `ret.*/{f}` holds no location of the entry `ret.f`: none (CURRENT, EA1, PJ). -/
theorem m5_c2 :
    pol2.c2Cur [pair (pA ret [f]) (pS y []) .ro] (pS ret [] [f]).n = [] ∧
    pol2.c2New [pair (pA ret [f]) (pS y []) .ro] (pS ret [] [f]).n = [] ∧
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .ro] (pS ret [] [f]).n = [] := by
  decide

/-- EA1h: an `ro` entry at `x` and an entry `x.f`: the cell at `x` (`x.$` N, ES1b) and the PJ start `x.f.*/∅` N. -/
theorem pj_h :
    polF.c2New [pair (pA x []) (pS ret []) .ro, pair (pA x [f]) (pS ret []) .rw] (pS x []).n =
      [(pE x []).n, (pS x []).n] ∧
    c2Pj polF [pair (pA x []) (pS ret []) .ro, pair (pA x [f]) (pS ret []) .rw] (pS x []).n =
      [(pE x []).n, (pS x [f]).n] := by
  decide

/-- EAC1-EAC10 with PJ (F; the callee `n(z)` has the pair (`z.g.[rw-any]`, `ret.*/∅`); EAC8 a TAINT pair; EAC9 two
    pairs; EAC10 B, `m3`'s pair). -/
theorem eac_pj :
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pS z []).n = [(pS z [g]).n] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pS z [] [h]).n = [(pS z [g]).n] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pS z [] [g]).n = [] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pE z []).n = [] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pE z [] T).d = [] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pA z [] (some .rw)).d = [(pS z [g]).n] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pS z [] [] T).d = [(pS z [g]).n] ∧
    c2Pj polF [pair (pA z [g] none T) (pS ret [] [] T) .rw] (pS z [] [] T).d = [(pS z [g] [] T).d] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw, pair (pA z [h]) (pS y []) .rw] (pS z []).n =
      [(pS z [g]).n, (pS z [h]).n] ∧
    c2Pj polB [pair (pA ret [f] (some .ro)) (pS y []) .ro] (pS ret []).n = [(pE ret [f]).n] := by
  decide

/-- PJ-S (the static base): the TAINT added fact `static.C.*(T)` D above the TAINT entry `static.C.f.[rw-any](T)`.
    EA1 gives none, since its start `static.C.*(T)` is not a legal start (`legalInitial`
    `RestrictedInitialPolicy.kt:195-198`: a TAINT static start at the class alone must be `$`); PJ gives the TAINT start
    `static.C.f.*(T)/∅` D only: the TAINT entry binds the mark `T`, so there is no FLOW start (NF1). -/
theorem pj_static :
    polF.c2New [pair (pA .static [C, f] none T) (pS ret [] [] T) .rw] (pS .static [C] [] T).d = [] ∧
    c2Pj polF [pair (pA .static [C, f] none T) (pS ret [] [] T) .rw] (pS .static [C] [] T).d =
      [(pS .static [C, f] [] T).d] := by
  decide

/-- Not a PJ-S cell: the FLOW added fact `static.C.*/∅` N above the FLOW entry `static.C.f.[rw-any]` is the ordinary
    PJa cell (a FLOW static start has no legality condition): EA1 `static.C.*/∅` N, PJ `static.C.f.*/∅` N. -/
theorem pj_static_flow :
    polF.c2New [pair (pA .static [C, f]) (pS ret []) .rw] (pS .static [C]).n = [(pS .static [C]).n] ∧
    c2Pj polF [pair (pA .static [C, f]) (pS ret []) .rw] (pS .static [C]).n = [(pS .static [C, f]).n] := by
  decide

/-- NZE6c with PJ (any-kinds.md §5.1): the FLOW D STAR added fact `z.*/∅` D above the entry `z.g.[rw-any]`: round 43
    (EA1) `z.*/∅` N, PJ `z.g.*/∅` N; the `$` added fact `z.$(T)` D gets none (EAC5). -/
theorem nze6c_pj :
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pS z []).d = [(pS z []).n] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pS z []).d = [(pS z [g]).n] ∧
    c2Pj polF [pair (pA z [g]) (pS ret []) .rw] (pE z [] T).d = [] := by
  decide

/-- E2V1 wrapped (EAE2), B run 2: `m` has the TAINT pair (`ret.[rw-any](T)`, `y.*(T)/∅`) and the FLOW pair
    (`ret.f.[ro-any]`, `y.*/∅`). The FLOW added fact `r.*/∅` N gets the PJ start `ret.f.$` N (round 43: `ret.*/∅` N);
    the TAINT added fact `r.*(T)/∅` D gets the CURRENT start `ret.*(T)/∅` D at the TAINT entry and the FLOW PJ start
    `ret.f.$` N (round 43: `ret.*/∅` N, EAD3). -/
theorem e2v1_wrapped_c2 :
    c2Pj pol2 [pair (pA ret [] none T) (pS y [] [] T) .rw, pair (pA ret [f]) (pS y []) .ro] (pS ret []).n =
      [(pE ret [f]).n] ∧
    pol2.c2New [pair (pA ret [] none T) (pS y [] [] T) .rw, pair (pA ret [f]) (pS y []) .ro] (pS ret []).n =
      [(pS ret []).n] ∧
    c2Pj pol2 [pair (pA ret [] none T) (pS y [] [] T) .rw, pair (pA ret [f]) (pS y []) .ro] (pS ret [] [] T).d =
      [(pS ret [] [] T).d, (pE ret [f]).n] ∧
    pol2.c2New [pair (pA ret [] none T) (pS y [] [] T) .rw, pair (pA ret [f]) (pS y []) .ro] (pS ret [] [] T).d =
      [(pS ret [] [] T).d, (pS ret []).n] := by
  decide

/-- M3, PR: `r.*/∅` N reads the two PJ rows `ret.f.*/∅ → y.h.*/∅` N and `ret.g.*/∅ → y.k.*/∅` N: `a.h.[ro-any]` D and
    `a.k.[ro-any]` D. -/
theorem m3_pr :
    callPr ctxB bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [(pA a [h] (some .ro)).d] ∧
    callPr ctxB bindM (pS r []).n (row (pS ret [g]) (pS y [k]).n) = [(pA a [k] (some .ro)).d] := by
  decide

/-! ### C5 without IA, and the hand-off -/

/-- No IA1: C5 stores no row of the EA1 start (PJ does not make it); it stores the row of the PJ start, as CURRENT. -/
theorem c5_pj :
    publishPj polF [pair (pA z [g]) (pS ret []) .rw] (row (pS z []) (pS ret []).n) = [] ∧
    publishPj polF [pair (pA z [g]) (pS ret []) .rw] (row (pS z [g]) (pS ret []).n) =
      [row (pS z [g]) (pS ret []).n] ∧
    polF.publishCur [pair (pA z [g]) (pS ret []) .rw] (row (pS z [g]) (pS ret []).n) =
      [row (pS z [g]) (pS ret []).n] := by
  decide

/-- M1, C5 and the hand-off: the row `ret.f.$ → y.h.$` N of the PJ start, re-keyed by NZ1, is stored as
    `ret.f.*/∅ → y.h.*/∅` N (CURRENT the same); it is N, so it hands off no pair: it is a record. -/
theorem m1_c5 :
    publishPj pol2 [pair (pA ret [f] (some .ro)) (pS y []) .ro] (row (pE ret [f]) (pE y [h]).n) =
      [row (pS ret [f]) (pS y [h]).n] ∧
    pol2.publishCur [pair (pA ret [f] (some .ro)) (pS y []) .ro] (row (pE ret [f]) (pE y [h]).n) =
      [row (pS ret [f]) (pS y [h]).n] ∧
    handoffNew .B [pS ret [f]] .N [(pS y [h]).n] = [] := by
  decide

/-- M2, C5 and the hand-off: the D row `ret.n.*/∅ → y.h.[ro-any]` of the PJ start gives the pair
    (`y.h.[any]`, `ret.n.*/∅`), kind `ro`; EA1 gives (`y.h.[any]`, `ret.*/∅`). In F run 3 (field limit 2) the PJ exit
    has the NZ5c budget 2, the EA1 exit 1: the row `y.h.*/∅ → ret.n.h.*/∅` N stays N under the PJ pair (a record) and is
    cut to `ret.n.[wo-any]` D under the EA1 pair (CT1), so `m2` runs again in runs 4 and 5. -/
theorem m2_c5_handoff :
    publishPj pol2 [pair (pA ret [n]) (pS y []) .rw] (row (pS ret [n]) (pA y [h] (some .ro)).d) =
      [row (pS ret [n]) (pA y [h] (some .ro)).d] ∧
    handoffNew .B [pS ret [n]] .D [(pA y [h] (some .ro)).d] = [hp (pA y [h]) (pS ret [n]) (some .ro)] ∧
    handoffNew .B [pS ret []] .D [(pA y [h] (some .ro)).d] = [hp (pA y [h]) (pS ret []) (some .ro)] ∧
    polF2.c5Budget (pS ret [n]) = 2 ∧ polF2.c5Budget (pS ret []) = 1 ∧
    publishPj polF2 [pair (pA y [h]) (pS ret [n]) .ro] (row (pS y [h]) (pS ret [n, h]).n) =
      [row (pS y [h]) (pS ret [n, h]).n] ∧
    polF2.publishNew [pair (pA y [h]) (pS ret []) .ro] (row (pS y [h]) (pS ret [n, h]).n) =
      [row (pS y [h]) (pA ret [n] (some .wo)).d] := by
  decide

/-! ### PR -/

/-- M1, PR (B run 2, `k1`): the caller fact `r.*/∅` N reads the row `ret.f.*/∅ → y.h.*/∅` N of the PJ start from above
    and gets `a.h.[ro-any]` D, the result of its MAY form `r.[ro-any]` D; the CURRENT read gives nothing (CA13). -/
theorem m1_pr :
    callPr ctxB bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [(pA a [h] (some .ro)).d] ∧
    callNew ctxB .current bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [] ∧
    callNew ctxB .current bindM (mayForm (pS r []).n) (row (pS ret [f]) (pS y [h]).n) =
      [(pA a [h] (some .ro)).d] := by
  decide

/-- M2, PR: the D row `ret.n.*/∅ → y.h.[ro-any]` read from above: `a.h.[ro-any]` D. -/
theorem m2_pr :
    callPr ctxB bindM (pS r []).n (row (pS ret [n]) (pA y [h] (some .ro)).d) = [(pA a [h] (some .ro)).d] := by
  decide

/-- M4, PR: `r.*/{g}` N reads the PJ row of `ret.f`: `a.h.[ro-any]` D, and no `a.k` row. EA1: the rows of `ret.*/∅`
    read at the premise with the caller exclusion `{g}`: `a.h.[rw-any]` D and `a.k.[rw-any]` D (`{g} ⊄ ∅`). -/
theorem m4_pr :
    callPr ctxB bindM (pS r [] [g]).n (row (pS ret [f]) (pS y [h]).n) = [(pA a [h] (some .ro)).d] ∧
    callNew ctxB .current bindM (pS r [] [g]).n (row (pS ret []) (pA y [h] (some .ro)).d) =
      [(pA a [h] (some .rw)).d] ∧
    callNew ctxB .current bindM (pS r [] [g]).n (row (pS ret []) (pA y [k] (some .ro)).d) =
      [(pA a [k] (some .rw)).d] := by
  decide

/-- PR at a TAINT `$` PJ start (ES2, not re-keyed): `r.*(T)/∅` D reads `ret.f.$(T) → y.h.$(T)` N from above:
    `a.h.$(T)` D, as the MAY form. -/
theorem pr_taint_dollar :
    callPr ctxB bindM (pS r [] [] T).d (row (pE ret [f] T) (pE y [h] T).n) = [(pE a [h] T).d] ∧
    callNew ctxB .current bindM (mayForm (pS r [] [] T).d) (row (pE ret [f] T) (pE y [h] T).n) =
      [(pE a [h] T).d] := by
  decide

/-- PR kinds: a `wo` row and an `rw` row give `rw` from above (`sub_read_not_wo`); a move with a row exclusion gives
    `rw` (`pr_move_excl_vector`); an excluded first accessor gives no read (M5). -/
theorem pr_kinds :
    callPr ctxB bindM (pS r []).n (row (pS ret [f]) (pA y [h] (some .wo)).d) = [(pA a [h] (some .rw)).d] ∧
    callPr ctxB bindM (pS r []).n (row (pS ret [f]) (pA y [h] (some .rw)).d) = [(pA a [h] (some .rw)).d] ∧
    callPr ctxB bindM (pS r []).n (row (pS ret [f] [g]) (pS y [h] [g]).n) = [(pA a [h] (some .rw)).d] ∧
    callPr ctxB bindM (pS r [] [f]).n (row (pS ret [f]) (pS y [h]).n) = [] := by
  decide

/-- CA13 is unchanged: the added fact `a.*/∅` at the entry `a.[rw-any]` gets the CURRENT start `a.*/∅` only, so the
    deeper start `a.r.*/∅` is no PJ start and is not read. -/
theorem ca13_pj :
    c2Pj polF [pair (pA a []) (pS ret []) .rw] (pS a []).n = [(pS a []).n] ∧
    callNew ctxF .current (callW x y) (pS x []).n (row (pS a [fr]) (pS ret [] [g]).n) = [] := by
  decide

/-! ### PR on target rows -/

/-- PR-T (B): the PJ start `ret.f.$` has a target row (a `DemandTarget`, for example a source inside `m`); the caller
    leaf `r.*/∅` N above it: CURRENT does not bind it; PR binds it as D. (The model reads the leaf at the callee base.) -/
theorem pr_target_b :
    targetBind ctxB .current false .N false (pS ret [f]) (pS ret []).n = none ∧
    targetPr ctxB .N false (pS ret [f]) (pS ret []).n = some .D := by
  decide

/-- PR-T (F): a sink row (`NormalTarget`) and a `DemandTarget` row of the TAINT PJ start `a.f.$(T)`; the caller leaf
    `a.*(T)/∅` D above it. CURRENT: neither binds. PR: the `DemandTarget` binds D, the sink does not (no report from
    above). VECTOR (the role form): with the read of `SAVED_OPPOSITE`, an N TAINT STAR leaf would bind the sink as N. -/
theorem pr_target_f :
    targetBind ctxF .current false .N true (pE a [f] T) (pS a [] [] T).d = none ∧
    targetBind ctxF .current false .N false (pE a [f] T) (pS a [] [] T).d = none ∧
    targetPr ctxF .N true (pE a [f] T) (pS a [] [] T).d = none ∧
    targetPr ctxF .N false (pE a [f] T) (pS a [] [] T).d = some .D ∧
    targetBind ctxF .savedOpposite true .N true (pE a [f] T) (pS a [] [] T).n = some .N := by
  decide

/-! ### D-E2: the opposite read on every deeper row (1) against PR on the PJ links (2) -/

/-- D-E2, NZ1: a FLOW `$` start is stored under the STAR premise of its path, so the FLOW `$` start of another added
    fact at an `[rw-any]` entry has the premise of the PJ start `x.p.*/∅`: (2) reads its rows. -/
theorem de2_nz1_key :
    (nz1 (row (pE ret [f]) (pE y [h]).n)).premise = pS ret [f] ∧
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .rw] (pS ret []).n = [(pS ret [f]).n] ∧
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .rw] (pE ret [f]).n = [(pE ret [f]).n] := by
  decide

/-- D-E2, X1 (C1, B run 2, TAINT): `m7` has the entry `ret.f.[rw-any](T)`. `k7` gives `r.*(T)/∅` D: the PJ start
    `ret.f.*(T)/∅` D. `k7b` gives `r2.f.$(T)` D: the start `ret.f.$(T)` D (not re-keyed). The rows of `ret.f = y.h`:
    `ret.f.*(T)/∅ → y.h.*(T)/∅` D and `ret.f.$(T) → y.h.$(T)` D. At `k7`: (1) reads both (`a.h.[ro-any](T)` D,
    `a.h.$(T)` D); (2) reads the PJ row only (`a.h.[ro-any](T)` D); CURRENT reads neither. -/
theorem de2_x1 :
    c2Pj pol2 [pair (pA ret [f] none T) (pS y [] [] T) .rw] (pS ret [] [] T).d = [(pS ret [f] [] T).d] ∧
    c2Pj pol2 [pair (pA ret [f] none T) (pS y [] [] T) .rw] (pE ret [f] T).d = [(pE ret [f] T).d] ∧
    callNew ctxB .savedOpposite bindM (pS r [] [] T).d (row (pS ret [f] [] T) (pS y [h] [] T).d) =
      [(pA a [h] (some .ro) T).d] ∧
    callNew ctxB .savedOpposite bindM (pS r [] [] T).d (row (pE ret [f] T) (pE y [h] T).d) = [(pE a [h] T).d] ∧
    callPr ctxB bindM (pS r [] [] T).d (row (pS ret [f] [] T) (pS y [h] [] T).d) = [(pA a [h] (some .ro) T).d] ∧
    callNew ctxB .current bindM (pS r [] [] T).d (row (pS ret [f] [] T) (pS y [h] [] T).d) = [] ∧
    callNew ctxB .current bindM (pS r [] [] T).d (row (pE ret [f] T) (pE y [h] T).d) = [] := by
  decide

/-- D-E2, C1: a concrete must start (F) below the leaf: (1) reads it from above (`y.[rw-any](T)` D). -/
theorem de2_c1_must :
    callNew ctxF .savedOpposite (callW x y) (pS x [] [] T).d (row (pM a [f] [] T) (pM ret [] [] T).n) =
      [(pA y [] (some .rw) T).d] ∧
    callNew ctxF .current (callW x y) (pS x [] [] T).d (row (pM a [f] [] T) (pM ret [] [] T).n) = [] := by
  decide

/-- D-E2, X2 (C2, B run 2, FLOW): `m8` has the entry `ret.f.[rw-any]`. `k8` gives `r.*/∅` N: the PJ start
    `ret.f.*/∅` N. `k8b` gives `r2.f.g.$` N: the first-field-end start `ret.f.g.*/∅` N and `ret.f.$` N (re-keyed to
    `ret.f.*/∅`, `de2_nz1_key`). At `k8`: (1) also reads `ret.f.g.*/∅ → y.h.g.*/∅` N (`a.h.g.[ro-any]` D); (2) reads
    the PJ row (`a.h.[ro-any]` D), which holds `a.h.g`. -/
theorem de2_x2 :
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .rw] (pS ret []).n = [(pS ret [f]).n] ∧
    c2Pj pol2 [pair (pA ret [f]) (pS y []) .rw] (pE ret [f, g]).n = [(pS ret [f, g]).n, (pE ret [f]).n] ∧
    callNew ctxB .savedOpposite bindM (pS r []).n (row (pS ret [f, g]) (pS y [h, g]).n) =
      [(pA a [h, g] (some .ro)).d] ∧
    callNew ctxB .current bindM (pS r []).n (row (pS ret [f, g]) (pS y [h, g]).n) = [] ∧
    callPr ctxB bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [(pA a [h] (some .ro)).d] := by
  decide

/-- D-E2, X3 (C3, the CA13 class, F run 3): `w` has the entry `a.[rw-any]`. `k9` gives `x.*/∅` N at the entry path:
    the start `a.*/∅` N (no PJ: no entry strictly below the leaf). `k9b` gives `z.r.$` N: the starts `a.r.*/∅` N and
    `a.$` N. The rows: `a.*/∅ → ret.*/∅` N and `a.r.*/∅ → ret.r.*/∅` N. At `k9`: CURRENT and (2) read the first
    (`y.*/∅` N). VECTOR: (1) also reads the second (`y.r.[ro-any]` D, a D fact below the N fact). -/
theorem de2_x3 :
    c2Pj polF [pair (pA a []) (pS ret []) .rw] (pS a []).n = [(pS a []).n] ∧
    c2Pj polF [pair (pA a []) (pS ret []) .rw] (pE a [fr]).n = [(pS a [fr]).n, (pE a []).n] ∧
    callNew ctxF .current (callW x y) (pS x []).n (row (pS a []) (pS ret []).n) = [(pS y []).n] ∧
    callNew ctxF .savedOpposite (callW x y) (pS x []).n (row (pS a [fr]) (pS ret [fr]).n) =
      [(pA y [fr] (some .ro)).d] ∧
    callNew ctxF .current (callW x y) (pS x []).n (row (pS a [fr]) (pS ret [fr]).n) = [] := by
  decide

/-- D-E2, X4 (C4, B run 4, M1): `k1` meets `r.*/∅` N at `r = m1(a)` again; `m1` has no entry in run 4, so C2 gives no
    start and there is no PJ link. NEW: the only record of the region is the B run-2 record `ret.f.*/∅ → y.h.*/∅` N of
    the PJ start: the read of a same-direction record (`SAVED_DIRECT`) gives nothing, (1) gives `a.h.[ro-any]` D.
    r43: `m1` ran in F run 3 (the EA1 pair) and left the F record `y.h.*/∅ → ret.f.*/∅` N; its view is the row
    `ret.f.*/∅ → y.h.*/∅` N, read from above (`SAVED_OPPOSITE`, the third conjunct): `a.h.[ro-any]` D. -/
theorem de2_x4 :
    c2Pj pol2 [] (pS ret []).n = [] ∧
    callNew ctxB .savedDirect bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [] ∧
    callNew ctxB .savedOpposite bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [(pA a [h] (some .ro)).d] ∧
    viewNew .F (pS y [h]) (pS ret [f]).n = some (row (pS ret [f]) (pS y [h]).n) := by
  decide

/-- D-E2, X4b (C4, the gap of the head): in B run 2 only `k1b` (`r2.f.$` N) starts `m1`: the at-entry start
    `ret.f.$` N, the same in r43 and NEW, with the record `ret.f.*/∅ → y.h.*/∅` N. `k1` meets `r.*/∅` first in run 4,
    with no entry in `m1`: r43 and (2) read nothing, (1) reads `a.h.[ro-any]` D. -/
theorem de2_x4b :
    pol2.c2New [pair (pA ret [f] (some .ro)) (pS y []) .ro] (pE ret [f]).n = [(pE ret [f]).n] ∧
    c2Pj pol2 [pair (pA ret [f] (some .ro)) (pS y []) .ro] (pE ret [f]).n = [(pE ret [f]).n] ∧
    nz1 (row (pE ret [f]) (pE y [h]).n) = row (pS ret [f]) (pS y [h]).n ∧
    callNew ctxB .savedDirect bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [] ∧
    callNew ctxB .savedOpposite bindM (pS r []).n (row (pS ret [f]) (pS y [h]).n) = [(pA a [h] (some .ro)).d] := by
  decide

/-- D-E2, X5 (targets, F run 3): `s` has the TAINT entry `a.f.$(T)` (the B seed of `sink(a.f)` and its B ZERO row);
    `k10` gives `x.*(T)/∅` N. r43: the EA1 start `a.*(T)/∅` D (DS1). NEW: the PJ start `a.f.$(T)` N, with the sink row
    `a.f.$(T) → sink`. (2) (the MAY form): the sink does not bind. (1) (the role): the sink binds as N, a report that
    r43 does not give (its EA1 start is D). -/
theorem de2_x5 :
    polF.c2New [pair (pE a [f] T) (pS ret [] [] T) .rw] (pS a [] [] T).n = [(pS a [] [] T).d] ∧
    c2Pj polF [pair (pE a [f] T) (pS ret [] [] T) .rw] (pS a [] [] T).n = [(pE a [f] T).n] ∧
    targetPr ctxF .N true (pE a [f] T) (pS a [] [] T).n = none ∧
    targetBind ctxF .savedOpposite true .N true (pE a [f] T) (pS a [] [] T).n = some .N := by
  decide

/-- D-E2, X1 and the store: the TAINT `$` row S2 keeps its key (NZ1 re-keys a FLOW pair only), and the aligned cover
    does not take a TAINT row; S1 and S2 stay two rows. With the mark `*` NZ1 makes the `$` row the STAR row
    (`de2_nz1_key`). -/
theorem de2_x1_store :
    nz1 (row (pE ret [f] T) (pE y [h] T).d) = row (pE ret [f] T) (pE y [h] T).d ∧
    alignedCovered (row (pS ret [f] [] T) (pS y [h] [] T).d) (row (pE ret [f] T) (pE y [h] T).d) = false ∧
    nz1 (row (pE ret [f]) (pE y [h]).n) = row (pS ret [f]) (pS y [h]).n := by
  decide

/-- D-E2, X2 and the store: S1 `ret.f.*/∅ → y.h.*/∅` N covers S2 `ret.f.g.*/∅ → y.h.g.*/∅` N (the shift `g`); S2 does
    not cover S1. -/
theorem de2_x2_store :
    alignedCovered (row (pS ret [f]) (pS y [h]).n) (row (pS ret [f, g]) (pS y [h, g]).n) = true ∧
    alignedCovered (row (pS ret [f, g]) (pS y [h, g]).n) (row (pS ret [f]) (pS y [h]).n) = false := by
  decide

/-- D-E2, X3 and the store: S1 `a.*/∅ → ret.*/∅` N covers S2 `a.r.*/∅ → ret.r.*/∅` N, and NZ1 gives the row of the
    start `a.$` the key and the row of S1. HS2: the N leaf `y.*/∅` does not cover the D leaf `y.r.[ro-any]` below it
    (only a must leaf covers below), so a D fact that (1) adds stays in the hand-off. -/
theorem de2_x3_store :
    alignedCovered (row (pS a []) (pS ret []).n) (row (pS a [fr]) (pS ret [fr]).n) = true ∧
    nz1 (row (pE a []) (pE ret []).n) = row (pS a []) (pS ret []).n ∧
    hzCoversFlow (pS y []).n (pA y [fr] (some .ro)).d = false ∧
    hzCoversFlow (pS y []).n (pS y []).d = true := by
  decide

/-- D-E2, a PJ row under the aligned cover: the PJ row `ret.f.g.*/∅ → y.h.g.*/∅` N leaves the store under the row
    `ret.f.*/∅ → y.h.*/∅` N of a start at `ret.f`; a D row (M2: `ret.n.*/∅ → y.h.[ro-any]` D) is not covered. -/
theorem de2_pj_row_covered :
    alignedCovered (row (pS ret [f]) (pS y [h]).n) (row (pS ret [f, g]) (pS y [h, g]).n) = true ∧
    alignedCovered (row (pS ret []) (pS y []).n) (row (pS ret [n]) (pA y [h] (some .ro)).d) = false := by
  decide

/-! ### The application at a call (§3.5) -/

/-- §3.5, M1 (B run 2, `k1`): the leaf `r.*/∅` N; `m1` has the entry `ret.f.[ro-any]`; C2 gives the PJ start
    `ret.f.$` N (key `ret.f.*/∅`); the run row `ret.f.*/∅ → y.h.*/∅` N. With PR: `a.h.[ro-any]` D; without the PR link
    (r43 read, CURRENT): nothing. -/
theorem call_m1 :
    atCall (applyAtCall ctxB · ⟨[], [], [pE ret [f]], [pS ret [f]], [row (pS ret [f]) (pS y [h]).n]⟩) bindM
        (pS r []).n = [(pA a [h] (some .ro)).d] ∧
    atCall (applyAtCall ctxB · ⟨[], [], [pE ret [f]], [], [row (pS ret [f]) (pS y [h]).n]⟩) bindM
        (pS r []).n = [] := by
  decide

/-- §3.5, X4 (B run 4, `k1`): no start, the record R1 `ret.f.*/∅ → y.h.*/∅` N of B run 2. (a): nothing; (b): the
    MAY-form read, `a.h.[ro-any]` D. r43: the view of its F run-3 record, read by A2: `a.h.[ro-any]` D. -/
theorem call_x4 :
    atCall (applyAtCall ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pS r []).n = [] ∧
    atCall (applyAtCallB ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pS r []).n =
      [(pA a [h] (some .ro)).d] ∧
    atCall (applyAtCall ctxB · ⟨[], [row (pS ret [f]) (pS y [h]).n], [], [], []⟩) bindM (pS r []).n =
      [(pA a [h] (some .ro)).d] := by
  decide

/-- §3.5, X3 (F run 3, `k9`): the leaf `x.*/∅` N at the entry `a.[rw-any]`; its start `a.*/∅` N; the run row
    `a.*/∅ → ret.*/∅` N (S2 left the store, LJ5). The application gives `y.*/∅` N, as CURRENT; (b) adds nothing. -/
theorem call_x3 :
    atCall (applyAtCall ctxF · ⟨[], [], [pS a []], [], [row (pS a []) (pS ret []).n]⟩) (callW x y) (pS x []).n =
      [(pS y []).n] ∧
    atCall (applyAtCallB ctxF · ⟨[], [], [pS a []], [], [row (pS a []) (pS ret []).n]⟩) (callW x y) (pS x []).n =
      [(pS y []).n] := by
  decide

/-- §3.5, A1 at the path of the leaf: the same-direction N record `ret.*/∅ → y.*/∅` is read by `SAVED_DIRECT`, with
    no start: `a.*/∅` N. -/
theorem call_record_at_path :
    atCall (applyAtCall ctxB · ⟨[row (pS ret []) (pS y []).n], [], [], [], []⟩) bindM (pS r []).n = [(pS a []).n] := by
  decide

/-! ### K8 in the role form (rule D3) -/

/-- §3.5, X4 with the role form: the leaf `r.*/∅` N reads the record R1 `ret.f.*/∅ → y.h.*/∅` N strictly below it as a
    view: `a.h.[ro-any]` D, as (b). -/
theorem call_x4_role :
    atCall (applyAtCallR ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pS r []).n =
      [(pA a [h] (some .ro)).d] ∧
    atCall (applyAtCallB ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pS r []).n =
      [(pA a [h] (some .ro)).d] := by
  decide

/-- The exclusion gap of the MAY-form model: the leaf `r.*/{f}` N holds no location of R1 (`ret.f`). The role form reads
    nothing, as (a); (b) drops the exclusion in the MAY form and reads `a.h.[ro-any]` D. -/
theorem call_excl_role :
    atCall (applyAtCallR ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pS r [] [f]).n = [] ∧
    atCall (applyAtCall ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pS r [] [f]).n = [] ∧
    atCall (applyAtCallB ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pS r [] [f]).n =
      [(pA a [h] (some .ro)).d] := by
  decide

/-- §3.5, X3 with the role form: no same-direction record, so the same result as (a): `y.*/∅` N. -/
theorem call_x3_role :
    atCall (applyAtCallR ctxF · ⟨[], [], [pS a []], [], [row (pS a []) (pS ret []).n]⟩) (callW x y) (pS x []).n =
      [(pS y []).n] := by
  decide

/-- §3.5, M1 with the role form: no same-direction record, so the same results as (a): `a.h.[ro-any]` D with the PR
    link, nothing without it. -/
theorem call_m1_role :
    atCall (applyAtCallR ctxB · ⟨[], [], [pE ret [f]], [pS ret [f]], [row (pS ret [f]) (pS y [h]).n]⟩) bindM
        (pS r []).n = [(pA a [h] (some .ro)).d] ∧
    atCall (applyAtCallR ctxB · ⟨[], [], [pE ret [f]], [], [row (pS ret [f]) (pS y [h]).n]⟩) bindM
        (pS r []).n = [] := by
  decide

/-- The role form changes only STAR leaves: the `[ro-any]` D leaf `r.[ro-any]` and the must leaf `r.[any-taint]` N read
    R1 strictly below them by `SAVED_DIRECT`, as (a): `a.h.[ro-any]` D and `a.h.[any-taint]` N. -/
theorem call_not_star_role :
    atCall (applyAtCallR ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pA r [] (some .ro)).d =
      [(pA a [h] (some .ro)).d] ∧
    atCall (applyAtCall ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pA r [] (some .ro)).d =
      [(pA a [h] (some .ro)).d] ∧
    atCall (applyAtCallR ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pM r []).n =
      [(pM a [h]).n] ∧
    atCall (applyAtCall ctxB · ⟨[row (pS ret [f]) (pS y [h]).n], [], [], [], []⟩) bindM (pM r []).n =
      [(pM a [h]).n] := by
  decide

/-! ### The engine checks of the examples -/

def pjRows : List Row :=
  [row (pS z []) (pS ret []).n, row (pS z [g]) (pS ret []).n, row (pE ret [f]) (pE y [h]).n,
   row (pS ret [f]) (pS y [h]).n, row (pS ret [n]) (pA y [h] (some .ro)).d, row (pS y [h]) (pS ret [n, h]).n,
   row (pS ret []) (pA y [h] (some .ro)).d, row (pS ret []) (pA y [k] (some .ro)).d,
   row (pE ret [f] T) (pE y [h] T).n, row (pS ret [f]) (pA y [h] (some .wo)).d,
   row (pS ret [f]) (pA y [h] (some .rw)).d, row (pS ret [f] [g]) (pS y [h] [g]).n]

def pjPairs : List Pair :=
  [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS y []) .ro, pair (pA ret [n]) (pS y []) .rw,
   pair (pA z [g]) (pS ret []) .rw, pair (pA z [h]) (pS y []) .rw, pair (pA z [g] none T) (pS ret [] [] T) .rw,
   pair (pA y [h]) (pS ret [n]) .ro, pair (pA y [h]) (pS ret []) .ro,
   pair (pA .static [C, f] none T) (pS ret [] [] T) .rw, pair (pA .static [C, f]) (pS ret []) .rw,
   pair (pA x []) (pS ret []) .ro, pair (pA x [f]) (pS ret []) .rw, pair (pA x [f]) (pS ret []) .ro,
   pair (pA x [g]) (pS ret []) .rw, pair (pA a []) (pS ret []) .rw]

theorem wf_examples_pj :
    [polF, polB, pol2, polF2].all Policy.wf ∧ pjRows.all Row.wf ∧ pjPairs.all Pair.wf := by
  decide

end Ex

end ApSpec.PjPrOps

/-! ## Axioms -/

#print axioms ApSpec.PjPrOps.emitNew_of_ea1_none
#print axioms ApSpec.PjPrOps.ea1_none_of_not_pj
#print axioms ApSpec.PjPrOps.emitPj_off
#print axioms ApSpec.PjPrOps.emitPj_on
#print axioms ApSpec.PjPrOps.canStoreInitialPj_cur
#print axioms ApSpec.PjPrOps.canStoreInitialPj_new
#print axioms ApSpec.PjPrOps.prefix_not_longer
#print axioms ApSpec.PjPrOps.prefix_append_true
#print axioms ApSpec.PjPrOps.relPos_above
#print axioms ApSpec.PjPrOps.len_lt_ne
#print axioms ApSpec.PjPrOps.drop_rest
#print axioms ApSpec.PjPrOps.applicable_above
#print axioms ApSpec.PjPrOps.definite_not_must
#print axioms ApSpec.PjPrOps.inside_above_star
#print axioms ApSpec.PjPrOps.inside_above_any
#print axioms ApSpec.PjPrOps.selects_pr
#print axioms ApSpec.PjPrOps.concatProd_pr
#print axioms ApSpec.PjPrOps.callKind_pr
#print axioms ApSpec.PjPrOps.keyFires_pr
#print axioms ApSpec.PjPrOps.pr_eq_may_form
#print axioms ApSpec.PjPrOps.pr_current_none
#print axioms ApSpec.PjPrOps.Ex.pja_flow
#print axioms ApSpec.PjPrOps.Ex.pjb_taint
#print axioms ApSpec.PjPrOps.Ex.pjc_taint_added_flow_entry
#print axioms ApSpec.PjPrOps.Ex.pjdef_none
#print axioms ApSpec.PjPrOps.Ex.pj_other_cells_unchanged
#print axioms ApSpec.PjPrOps.Ex.m1_c2
#print axioms ApSpec.PjPrOps.Ex.m2_c2
#print axioms ApSpec.PjPrOps.Ex.m3_c2
#print axioms ApSpec.PjPrOps.Ex.m4_c2
#print axioms ApSpec.PjPrOps.Ex.m5_c2
#print axioms ApSpec.PjPrOps.Ex.pj_h
#print axioms ApSpec.PjPrOps.Ex.eac_pj
#print axioms ApSpec.PjPrOps.Ex.pj_static
#print axioms ApSpec.PjPrOps.Ex.pj_static_flow
#print axioms ApSpec.PjPrOps.Ex.c5_pj
#print axioms ApSpec.PjPrOps.Ex.m1_c5
#print axioms ApSpec.PjPrOps.Ex.m2_c5_handoff
#print axioms ApSpec.PjPrOps.Ex.m1_pr
#print axioms ApSpec.PjPrOps.Ex.m3_pr
#print axioms ApSpec.PjPrOps.Ex.nze6c_pj
#print axioms ApSpec.PjPrOps.Ex.e2v1_wrapped_c2
#print axioms ApSpec.PjPrOps.Ex.m2_pr
#print axioms ApSpec.PjPrOps.Ex.m4_pr
#print axioms ApSpec.PjPrOps.Ex.pr_taint_dollar
#print axioms ApSpec.PjPrOps.Ex.pr_kinds
#print axioms ApSpec.PjPrOps.Ex.ca13_pj
#print axioms ApSpec.PjPrOps.Ex.wf_examples_pj
#print axioms ApSpec.PjPrOps.target_pr_demand_only
#print axioms ApSpec.PjPrOps.target_pr_selects
#print axioms ApSpec.PjPrOps.Ex.pr_target_b
#print axioms ApSpec.PjPrOps.Ex.pr_target_f
#print axioms ApSpec.PjPrOps.Ex.de2_nz1_key
#print axioms ApSpec.PjPrOps.Ex.de2_x1
#print axioms ApSpec.PjPrOps.Ex.de2_c1_must
#print axioms ApSpec.PjPrOps.Ex.de2_x2
#print axioms ApSpec.PjPrOps.Ex.de2_x3
#print axioms ApSpec.PjPrOps.Ex.de2_x4
#print axioms ApSpec.PjPrOps.Ex.de2_x4b
#print axioms ApSpec.PjPrOps.Ex.de2_x5
#print axioms ApSpec.PjPrOps.Ex.de2_x1_store
#print axioms ApSpec.PjPrOps.Ex.de2_x2_store
#print axioms ApSpec.PjPrOps.Ex.de2_x3_store
#print axioms ApSpec.PjPrOps.Ex.de2_pj_row_covered
#print axioms ApSpec.PjPrOps.readRunRow_off
#print axioms ApSpec.PjPrOps.applyAtCall_no_links
#print axioms ApSpec.PjPrOps.Ex.call_m1
#print axioms ApSpec.PjPrOps.Ex.call_x4
#print axioms ApSpec.PjPrOps.Ex.call_x3
#print axioms ApSpec.PjPrOps.Ex.call_record_at_path
#print axioms ApSpec.PjPrOps.direct_star_above_none
#print axioms ApSpec.PjPrOps.readRecordR_below
#print axioms ApSpec.PjPrOps.readRecordR_excluded
#print axioms ApSpec.PjPrOps.readRecordR_off
#print axioms ApSpec.PjPrOps.applyAtCallR_mem
#print axioms ApSpec.PjPrOps.applyAtCallR_not_star
#print axioms ApSpec.PjPrOps.Ex.call_x4_role
#print axioms ApSpec.PjPrOps.Ex.call_excl_role
#print axioms ApSpec.PjPrOps.Ex.call_x3_role
#print axioms ApSpec.PjPrOps.Ex.call_m1_role
#print axioms ApSpec.PjPrOps.Ex.call_not_star_role
