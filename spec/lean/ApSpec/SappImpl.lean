import ApSpec.PjPrOps
import ApSpec.SappExamples
import ApSpec.CumulativeSubscriptions

/-!
  ApSpec.SappImpl — the implementation obligations of `spec/summary-application-implementation.md` (IP1-IP6).

  The spec model (`ApSpec.PjPrOps`) reads one caller leaf at one call. The landed code differs from the model in the
  places below. Each place has a theorem here. No `sorry`; the axioms are `propext` and `Quot.sound` only.

  * IP1 (L7, K8). The spec reads a same-direction record with the role rule `readRecordR`: `SAVED_OPPOSITE` for a
    STAR leaf strictly above the premise, else `SAVED_DIRECT`. The code passes the constant role `SAVED_OPPOSITE` at
    the three record read sites. The lanes of a must-premise record (`nativeRecordLanes`) do not read the role, and
    the pending-demotion lane keeps the role `CURRENT` and gives D (`applyRec`). `readRecordL7_eq`: the two are equal
    on every leaf and every row.
  * IP2 (L4, L5). The spec gives a leaf the PR reads of its PJ links. The code keeps the links in a per-run map that
    the offer fills before the subscription, and the PR read looks up the leaves of the subscription.
    `offer_links_invariant`: the order "links, then subscribe" keeps the map complete for every accepted leaf.
    `pr_effects_offered`: with a complete map, the PR effects of the subscription are the PR effects of the offered
    leaves and their C2 links (`CumulativeSubscriptions.effects_refine`).
  * IP3 (L4). The link of a start holds its NZ1 key, the key of the rows of the start (`linkKeys_startKey`).
  * IP4. Row C11 of the spec examples (the CEX1 shape: PR on a D row) as a `decide` example.
  * IP5. Gap D-1 (user, 17 Dec: keep the code): the `has()` skip of the run-2 static search loses nothing (same mark); the PR read of one
    leaf does not replace the PR read of a leaf with another mark.
  * IP6 (L7, L8, RR1; user, 17 Dec: include). The code has no read role. A STAR leaf selects no premise strictly below
    it; a site that reads from above reads the leaf and then its MAY form (`ApOps.mayInputs`). `readRecord_rr1`: the
    rule `readRecordR` is the record read of the leaf plus, when the exclusion admits the first field below, the
    record read of its MAY form, in a role that the code does not read (`applyRec_role`). `readView_rr1_code`: the
    head view read (`SAVED_OPPOSITE`) is the view read of the leaf off-above plus the view read of its MAY form.
    Both are per leaf and row; the read of a tree is the union of the reads of its leaves (ASSUMED, checked by C7).
-/

namespace ApSpec.SappImpl

open ApSpec.AnyKindsOps
open ApSpec.PjPrOps

/-! ## IP1. K8 as a constant role (L7) -/

theorem normalize_demand (fact : Pat) (excl : Excl) : (normalize fact excl true).layer = .D := by
  unfold normalize
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem above_star_demand (c : Fact) (edge : Edge) (rest : Path) (s : Shape) (htail : c.tail = .star)
    (h : above c edge rest = some s) : s.demand = true := by
  unfold above at h
  rw [htail] at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hx
      simp at hx
    · cases h
  · simp at h
    rw [← h]

theorem prefix_both {p q : Path} (h1 : q.isPrefixOf p = true) (h2 : p.isPrefixOf q = true) : p = q :=
  List.IsPrefix.eq_of_length (List.isPrefixOf_iff_prefix.1 h2)
    (Nat.le_antisymm (List.isPrefixOf_iff_prefix.1 h2).length_le (List.isPrefixOf_iff_prefix.1 h1).length_le)

theorem prefix_longer {p q : Path} (h1 : q.isPrefixOf p = true) (hne : q ≠ p) : p.length > q.length := by
  have hle := (List.isPrefixOf_iff_prefix.1 h1).length_le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact absurd (List.IsPrefix.eq_of_length (List.isPrefixOf_iff_prefix.1 h1) heq) hne

theorem concat_above_demand (c : Fact) (edge : Edge) (ed si re r1 : Bool) (r : Fact) (htail : c.tail = .star)
    (hpre : c.path.isPrefixOf edge.frm.path = true) (hne : c.path ≠ edge.frm.path)
    (h : concat c edge ed si re r1 = .fact r) : r.layer = .D := by
  have hp : edge.frm.path.isPrefixOf c.path = false := by
    cases hx : edge.frm.path.isPrefixOf c.path with
    | false => rfl
    | true => exact absurd (prefix_both hpre hx).symm hne
  have hab : (decide (edge.frm.path.length > c.path.length) && c.path.isPrefixOf edge.frm.path) = true := by
    simp [hpre, prefix_longer hpre hne]
  unfold concat at h
  dsimp only at h
  split at h
  · cases h
  · simp only [hp, hab, Bool.false_eq_true, ↓reduceIte] at h
    cases hs : above c edge (List.drop c.path.length edge.frm.path) with
    | none => simp [hs] at h
    | some s =>
      have hd := above_star_demand c edge _ s htail hs
      simp only [hs] at h
      split at h
      · cases h
      · split at h
        · rename_i outcome hg
          subst h
          revert hg
          split
          · split
            · split <;> intro hg <;> cases hg
            · split
              · intro hg; cases hg
              · split <;> intro hg <;> cases hg
          · intro hg; cases hg
        · split at h
          · cases h
          · cases h
            simp only [hd, Bool.or_true]
            exact normalize_demand _ _

theorem concatProd_above_demand (c : Fact) (edge : Edge) (ed re r1 : Bool) (r : Fact) (htail : c.tail = .star)
    (hpre : c.path.isPrefixOf edge.frm.path = true) (hne : c.path ≠ edge.frm.path)
    (h : concatProd c edge ed re r1 = .fact r) : r.layer = .D := by
  unfold concatProd at h
  split at h
  · rename_i r0 h0
    dsimp only at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
        exact concat_above_demand c edge ed false re false r htail hpre hne h0
  · rename_i hnot
    exact absurd h (hnot r)

theorem insideLeaf_role (j : Pat) (a : Fact) (r1 r2 : Role)
    (h : a.tail = .star → a.path.isPrefixOf j.path = true → a.path.length = j.path.length) :
    insideLeaf r1 j a = insideLeaf r2 j a := by
  unfold insideLeaf
  cases hp : a.path.isPrefixOf j.path with
  | false => rfl
  | true =>
    rcases Decidable.em (a.path.length = j.path.length) with hl | hl
    · have hb : (a.path.length == j.path.length) = true := beq_iff_eq.2 hl
      simp only [hb, ↓reduceIte, Bool.true_and]
    · have hs : a.tail ≠ .star := fun hs => hl (h hs hp)
      have hlen : (a.path.length == j.path.length) = false := beq_false_of_ne hl
      simp only [hlen, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      unfold leafFlag
      cases ht : a.tail with
      | star => exact absurd ht hs
      | exact => rfl
      | any k => rfl
      | must => rfl

theorem selects_role (cat : Catalog) (run1 record : Bool) (j : Pat) (a : Fact) (r1 r2 : Role)
    (h : a.tail = .star → a.path.isPrefixOf j.path = true → a.path.length = j.path.length) :
    selects cat run1 record r1 j a = selects cat run1 record r2 j a := by
  unfold selects
  rw [insideLeaf_role j a r1 r2 h]

theorem callKind_role (ctx : Ctx) (c : Fact) (row : Row) (r1 r2 : Role)
    (h : c.tail = .star → ∀ rest, relPos row.premise.path c.path ≠ .aboveBy rest) :
    callKind ctx r1 c row = callKind ctx r2 c row := by
  rcases c with ⟨⟨cb, cp, ct, cm, ce⟩, cl⟩
  simp only at h
  unfold callKind moveKind
  simp only
  cases hrel : relPos row.premise.path cp with
  | aboveBy rest =>
    cases ct with
    | star => exact absurd hrel (h rfl rest)
    | exact => rfl
    | must => rfl
    | any k => rcases k with _ | ⟨_ | _ | _⟩ <;> rfl
  | atPos =>
    cases ct with
    | any k => rcases k with _ | ⟨_ | _ | _⟩ <;> rfl
    | _ => rfl
  | belowBy rest =>
    cases ct with
    | any k => rcases k with _ | ⟨_ | _ | _⟩ <;> rfl
    | _ => rfl
  | apart =>
    cases ct with
    | any k => rcases k with _ | ⟨_ | _ | _⟩ <;> rfl
    | _ => rfl

theorem callKind_must (ctx : Ctx) (c : Fact) (row : Row) (r1 r2 : Role) (h : row.premise.tail = .must) :
    callKind ctx r1 c row = callKind ctx r2 c row := by
  unfold callKind moveKind
  simp [h]

def pendingLane (ctx : Ctx) (c : Fact) (row : Row) : Bool :=
  row.premise.tail == .must && !selects Catalog.plain ctx.run1 false .current row.premise c.forget

def kinded (ctx : Ctx) (role : Role) (c : Fact) (row : Row) (result : Fact) : Fact :=
  if !result.tail.isMay then result
  else if keyFires ctx c row then ⟨{ result.toPat with tail := .must, excl := [] }, .N⟩
  else result.withKind (callKind ctx role c row)

theorem applyNew_kinded (ctx : Ctx) (role : Role) (c : Fact) (row : Row) :
    applyNew ctx role c row =
      (applyRaw ctx role c row).map fun r => limitNew ctx.fieldLimit ctx.start ctx.run1 (kinded ctx role c row r) :=
  rfl

def applyRec (ctx : Ctx) (role : Role) (c : Fact) (row : Row) : List Fact :=
  if !selects Catalog.plain ctx.run1 true role row.premise c.forget then []
  else
    match concatProd c.forget (summaryEdge row.premise row.concl.forget.toPat) (row.concl.layer == .D) (!ctx.run1)
        ctx.run1 with
    | .fact result =>
      if ctx.dir == .B && row.premise.base != .zero && result.base == .zero then []
      else if pendingLane ctx c row then
        [limitNew ctx.fieldLimit ctx.start ctx.run1 (kinded ctx .current c row { result with layer := .D })]
      else [limitNew ctx.fieldLimit ctx.start ctx.run1 (kinded ctx role c row result)]
    | _ => []

def readRecordL7 (ctx : Ctx) (c : Fact) (row : Row) : List Fact := applyRec ctx .savedOpposite c row

theorem forget_star (c : Fact) : c.forget.tail = .star ↔ c.tail = .star := by
  unfold Fact.forget Tail.forget
  cases c.tail <;> simp

theorem readRecordL7_eq (ctx : Ctx) (c : Fact) (row : Row) : readRecordL7 ctx c row = readRecordR ctx c row := by
  unfold readRecordL7 readRecordR
  have r1 : (Role.savedOpposite != Role.current) = true := rfl
  have r2 : (Role.savedDirect != Role.current) = true := rfl
  have r3 : (Role.savedOpposite == Role.savedDirect) = false := rfl
  have r4 : (Role.savedDirect == Role.savedDirect) = true := rfl
  rcases Decidable.em ((c.tail == .star && strictlyBelow c row) = true) with hc | hc
  · rw [if_pos hc, applyNew_kinded]
    have hs : c.tail = .star := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    have hb : strictlyBelow c row = true := by
      simp only [Bool.and_eq_true] at hc
      exact hc.2
    unfold strictlyBelow at hb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    unfold applyRec applyRaw
    simp only [r1, r3, Bool.false_and]
    rcases Decidable.em (selects Catalog.plain ctx.run1 true .savedOpposite row.premise c.forget = true) with hsel | hsel
    · simp only [hsel, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hcon : concatProd c.forget (summaryEdge row.premise row.concl.forget.toPat) (row.concl.layer == .D)
          (!ctx.run1) ctx.run1 with
      | fact result =>
        simp only
        rcases Decidable.em ((ctx.dir == .B && row.premise.base != .zero && result.base == .zero) = true) with hB | hB
        · simp only [hB, ↓reduceIte, List.map_nil]
        · simp only [hB, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
          rcases Decidable.em (pendingLane ctx c row = true) with hpend | hpend
          · have hmust : row.premise.tail = .must := by
              unfold pendingLane at hpend
              simp only [Bool.and_eq_true, beq_iff_eq] at hpend
              exact hpend.1
            have hD : result.layer = .D := by
              have hs' : c.forget.tail = .star := (forget_star c).2 hs
              exact concatProd_above_demand c.forget _ _ _ _ result hs'
                (by simpa [summaryEdge, Fact.forget] using hb.1)
                (by simpa [summaryEdge, Fact.forget] using hb.2) hcon
            have hrec : { result with layer := Layer.D } = result := by
              cases result; simp only at hD; subst hD; rfl
            simp only [hpend, ↓reduceIte, hrec]
            unfold kinded
            rw [callKind_must ctx c row .current .savedOpposite hmust]
          · simp only [hpend, Bool.false_eq_true, ↓reduceIte]
      | noFact => simp
      | request m => simp
      | positionRequest p => simp
    · simp only [hsel, Bool.not_false, ↓reduceIte, List.map_nil]
  · have hc' : (c.tail == .star && strictlyBelow c row) = false := by
      cases h : (c.tail == .star && strictlyBelow c row) with
      | false => rfl
      | true => exact absurd h hc
    have hsel : ∀ r1 r2 : Role,
        selects Catalog.plain ctx.run1 true r1 row.premise c.forget =
          selects Catalog.plain ctx.run1 true r2 row.premise c.forget := by
      intro r1 r2
      apply selects_role
      intro hs hpre
      have hs0 : c.tail = .star := (forget_star c).1 hs
      have hpre' : c.path.isPrefixOf row.premise.path = true := hpre
      rcases Decidable.em (c.path = row.premise.path) with heq | heq
      · exact congrArg List.length heq
      · have hbelow : strictlyBelow c row = true := by
          unfold strictlyBelow
          simp [hpre', heq]
        rw [hs0, hbelow] at hc'
        exact absurd hc' (by decide)
    have hkind : ∀ r1 r2 : Role, callKind ctx r1 c row = callKind ctx r2 c row := by
      intro r1 r2
      apply callKind_role
      intro hs0 rest hrel
      unfold relPos at hrel
      split at hrel
      · cases hrel
      · split at hrel
        · cases hrel
        · split at hrel
          · rename_i hne hnp hpre
            have hbelow : strictlyBelow c row = true := by
              unfold strictlyBelow
              simp only [Bool.and_eq_true]
              refine ⟨hpre, ?_⟩
              simpa using hne
            rw [hs0, hbelow] at hc'
            exact absurd hc' (by decide)
          · cases hrel
    rw [hc']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyNew_kinded]
    unfold applyRec applyRaw
    simp only [r2, r4, Bool.true_and]
    rw [hsel .savedOpposite .savedDirect]
    rcases Decidable.em (selects Catalog.plain ctx.run1 true .savedDirect row.premise c.forget = true) with hsel2 | hsel2
    · simp only [hsel2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hcon : concatProd c.forget (summaryEdge row.premise row.concl.forget.toPat) (row.concl.layer == .D)
          (!ctx.run1) ctx.run1 with
      | fact result =>
        simp only
        rcases Decidable.em ((ctx.dir == .B && row.premise.base != .zero && result.base == .zero) = true) with hB | hB
        · simp only [hB, ↓reduceIte, List.map_nil]
        · simp only [hB, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
          unfold pendingLane
          rcases Decidable.em ((row.premise.tail == Tail.must &&
              !selects Catalog.plain ctx.run1 false Role.current row.premise c.forget) = true) with hpend | hpend
          · simp only [hpend, ↓reduceIte]
            unfold kinded
            rw [hkind .current .savedDirect]
          · simp only [hpend, Bool.false_eq_true, ↓reduceIte]
            unfold kinded
            rw [hkind .savedOpposite .savedDirect]
      | noFact => simp
      | request m => simp
      | positionRequest p => simp
    · simp only [hsel2, Bool.not_false, ↓reduceIte, List.map_nil]

/-! ## IP2. The PR links before the subscription (L4, L5) -/

section Links

open ApSpec.CumulativeSubscriptions

variable {Key Leaf Link Effect : Type}

/-- The link map of one run: for a subscription key (callee, caller reference) and a caller leaf, the keys of the PJ
    starts that C2 made for the leaf (`RunMethodCallServices.pjLinks`). -/
abbrev Links (Key Leaf Link : Type) := Key → Leaf → List Link

/-- One offer at a call (A4, `enterCallees`): C2 writes the links of each offered leaf; `c2` is a function of the key
    and the leaf, because the entries of the callee are frozen in a run. Then the subscription accepts the leaves
    (`grow`, `CallerInputValues.add`). -/
def offer [DecidableEq Key] [DecidableEq Leaf] (c2 : Key → Leaf → List Link)
    (state : Links Key Leaf Link × Rows Key Leaf) (key : Key) (incoming : List Leaf) :
    Links Key Leaf Link × Rows Key Leaf :=
  (fun k l => if k = key ∧ l ∈ incoming then c2 k l else state.1 k l, grow state.2 key incoming)

/-- The link map holds the C2 links of every accepted leaf. -/
def LinksComplete (c2 : Key → Leaf → List Link) (state : Links Key Leaf Link × Rows Key Leaf) : Prop :=
  ∀ k l, state.2 k l = true → state.1 k l = c2 k l

theorem empty_complete (c2 : Key → Leaf → List Link) :
    LinksComplete c2 (((fun _ _ => []), (fun _ _ => false)) : Links Key Leaf Link × Rows Key Leaf) := by
  intro k l h
  cases h

/-- The order of `enterCallees` (the links first, then `subscribe`) keeps the link map complete. A repeated offer of
    a leaf writes the same links. -/
theorem offer_links_invariant [DecidableEq Key] [DecidableEq Leaf] (c2 : Key → Leaf → List Link)
    (state : Links Key Leaf Link × Rows Key Leaf) (h : LinksComplete c2 state) (key : Key) (incoming : List Leaf) :
    LinksComplete c2 (offer c2 state key incoming) := by
  intro k l hl
  unfold offer at hl ⊢
  simp only at hl ⊢
  rcases Decidable.em (k = key ∧ l ∈ incoming) with hk | hk
  · rw [if_pos hk]
  · rw [if_neg hk]
    have hold : state.2 k l = true := by
      unfold grow at hl
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hl
      rcases hl with hl | hl
      · exact hl
      · exact absurd hl hk
    exact h k l hold

/-- The PR selection of a leaf (`projectedParts`): the leaf is linked to the premise key `j`. -/
def prSelects (links : Links Key Leaf Link) (key : Key) (j : Link) (l : Leaf) : Prop :=
  j ∈ links key l

/-- IP2: with a complete link map, the PR effects of the accepted leaves of a subscription key are the PR effects of
    the offered leaves with their C2 links (the spec rule A6). -/
theorem pr_effects_offered {rows : Rows Key Leaf} {history : List (Key × Leaf)}
    (c2 : Key → Leaf → List Link) (links : Links Key Leaf Link) (hrows : Encodes rows history)
    (hlinks : LinksComplete c2 (links, rows)) (transfer : Leaf → Effect → Prop) (key : Key) (j : Link)
    (effect : Effect) :
    EffectAt rows (prSelects links key j) transfer key effect ↔
      ∃ leaf, (key, leaf) ∈ history ∧ j ∈ c2 key leaf ∧ transfer leaf effect := by
  rw [effects_refine hrows]
  have hl : ∀ leaf, (key, leaf) ∈ history → links key leaf = c2 key leaf := fun leaf hh =>
    hlinks key leaf ((hrows key leaf).2 hh)
  constructor
  · rintro ⟨leaf, hh, hm, ht⟩
    refine ⟨leaf, hh, ?_, ht⟩
    unfold prSelects at hm
    rw [hl leaf hh] at hm
    exact hm
  · rintro ⟨leaf, hh, hm, ht⟩
    refine ⟨leaf, hh, ?_, ht⟩
    unfold prSelects
    rw [hl leaf hh]
    exact hm

end Links

/-! ## IP3. The NZ1 key of a link (L4) -/

/-- `nz1Key` (`RunMethodCallServices.kt`): a FLOW `$` start has the STAR key of its path; every other start is its
    own key. -/
def nz1Key (start : Pat) : Pat :=
  if start.mark.isStar && start.tail == .exact then { start with tail := .star } else start

/-- The keys that a PJ start adds to the link of its leaf (`C2Links.start`). -/
def linkKeys (start : Pat) : List Pat := [start, nz1Key start]

/-- IP3: the link keys hold the key of the spec model (`SappExamples.startKey`, the NZ1 key). -/
theorem linkKeys_startKey (start : Pat) : ApSpec.SappExamples.startKey start ∈ linkKeys start := by
  unfold linkKeys nz1Key ApSpec.SappExamples.startKey
  simp

/-- IP3: a start that is not a FLOW `$` start adds only its own key. -/
theorem linkKeys_plain (start : Pat) (h : (start.mark.isStar && start.tail == .exact) = false) :
    ∀ k ∈ linkKeys start, k = start := by
  intro k hk
  unfold linkKeys nz1Key at hk
  simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    at hk
  rcases hk with hk | hk <;> exact hk

/-! ## IP4. Row C11 (spec §4): PR on a D row of a PJ start (the CEX1 shape) -/

section C11

open ApSpec.SappExamples
open ApSpec.AnyKindsOps.Ex
open ApSpec.PjPrOps.Ex (bindM)

/-- C11 (B, M1 entry). Leaf `r.*/∅` N; `m1` has the entry `ret.f.[ro-any]`. Row `ret.f.*/∅ → y.[ro-any]` D of the
    PJ start `ret.f.$`, BELOW. CURRENT: none (CA13; the EA1 start `ret.*/∅` has no such row). -/
theorem sapp_c11_cur :
    sappCur pol2 ctxB bindM m1Pairs [] [] [row (pS ret [f]) (pA y [] (some .ro)).d] (pS r []).n = [] := by
  decide

/-- C11, NEW: start `ret.f.$` N (PJ), link `ret.f.*/∅`; `a.[ro-any]` D. Why: PR reads a D row of a PJ start as it
    reads an N row (§5.2). -/
theorem sapp_c11_new :
    c2Pj pol2 m1Pairs (pS ret []).n = [(pE ret [f]).n] ∧ pjLinks pol2 m1Pairs (pS ret []).n = [pS ret [f]] ∧
    sappNew pol2 ctxB bindM m1Pairs [] [] [row (pS ret [f]) (pA y [] (some .ro)).d] (pS r []).n =
      [(pA a [] (some .ro)).d] := by
  decide

end C11

/-! ## IP5. Gap D-1: which missing link can lose a PR result -/

section D1

open ApSpec.AnyKindsOps.Ex

/-- A D row of a PJ start `ret.f.g.$` (B, the C11 shape one level deeper). -/
def rowD1 : Row := row (pS ret [f, g]) (pA y [] (some .ro)).d

/-- Two linked leaves with the same mark at different paths above the premise give the same PR result. So the `has()`
    skip of D-1 (the skipped leaf has the mark of the leaf that made the start) loses nothing. -/
theorem d1_same_mark :
    applyNew ctxB .current (mayForm (pS ret [] [] (.conc 1)).n) rowD1 =
      applyNew ctxB .current (mayForm (pS ret [f] [] (.conc 1)).n) rowD1 := by
  decide

/-- Two leaves with different marks give different PR results: the read of one leaf does not replace the read of the
    other (the example of D-1, where the leaf after the `covered()` stop has another mark). -/
theorem d1_other_mark :
    applyNew ctxB .current (mayForm (pS ret [] [] (.conc 1)).n) rowD1 = [(pA y [] (some .ro) (.conc 1)).d] ∧
    applyNew ctxB .current (mayForm (pS ret [] [] (.conc 2)).n) rowD1 = [(pA y [] (some .ro) (.conc 2)).d] := by
  decide

end D1

/-! ## IP6. RR1: one form of the read from above, no read role (L8) -/

section RR1

/-- RR1 (`aboveInputs`): the leaf `c` gives the premise of `row` a MAY-form input: `c` is STAR, strictly above the
    premise, and its exclusion admits the first field below it. -/
def aboveAdmits (c : Fact) (row : Row) : Bool :=
  c.tail == .star && strictlyBelow c row && exclAdmits c.excl (row.premise.path.drop c.path.length)

/-- A leaf that is not a STAR leaf strictly above the premise. Every role reads such a leaf in the same way. -/
def offAbove (c : Fact) (row : Row) : Bool := !(c.tail == .star && strictlyBelow c row)

theorem mayForm_forget_tail (c : Fact) : (mayForm c).forget.tail = .any none := rfl

theorem selects_record (cat : Catalog) (run1 rec1 rec2 : Bool) (r : Role) (j : Pat) (a : Fact)
    (h : applicableLeaf j a = false) : selects cat run1 rec1 r j a = selects cat run1 rec2 r j a := by
  unfold selects
  simp only [h, Bool.and_false, Bool.false_or]

/-- The rest of the premise path below a leaf strictly above it. -/
theorem below_rest (c : Fact) (row : Row) (hb : strictlyBelow c row = true) :
    ∃ rest, row.premise.path = c.path ++ rest ∧ rest ≠ [] := by
  unfold strictlyBelow at hb
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  obtain ⟨rest, hr⟩ := List.isPrefixOf_iff_prefix.1 hb.1
  refine ⟨rest, hr.symm, ?_⟩
  intro hn
  apply hb.2
  rw [← hr, hn, List.append_nil]

/-- No role but `SAVED_OPPOSITE` selects a STAR leaf strictly above the premise; `SAVED_OPPOSITE` selects it only
    when its exclusion admits the first field below it. -/
theorem selects_star_above (cat : Catalog) (run1 record : Bool) (r : Role) (c : Fact) (j : Pat) (rest : Path)
    (hs : c.tail = .star) (hz : c.base ≠ .zero) (hpath : j.path = c.path ++ rest) (hne : rest ≠ [])
    (hr : (r == .savedOpposite && exclAdmits c.excl rest) = false) :
    selects cat run1 record r j c.forget = false := by
  have hpath' : j.path = c.forget.path ++ rest := hpath
  have ht1 : c.forget.tail = .star := (forget_star c).2 hs
  have ha := applicable_above j c.forget rest hpath' hne
  have hd := definite_not_must j c.forget (Or.inl ht1)
  have hi : insideLeaf r j c.forget = false := by
    unfold insideLeaf leafFlag
    rw [hpath', prefix_append_true, len_lt_ne _ _ hne, drop_rest, ht1]
    simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    exact hr
  have hz' : (c.forget.base == .zero) = false := beq_false_of_ne hz
  unfold selects
  simp only [hz', ha, hd, hi, Bool.and_false, Bool.false_or, ite_self]
  split <;> rfl

/-- An off-above leaf: the record read `applyRec` does not read the role (selection, lanes and kind). -/
theorem applyRec_role (ctx : Ctx) (c : Fact) (row : Row) (r1 r2 : Role) (hc : offAbove c row = true) :
    applyRec ctx r1 c row = applyRec ctx r2 c row := by
  have hc' : (c.tail == .star && strictlyBelow c row) = false := by
    unfold offAbove at hc
    cases h : (c.tail == .star && strictlyBelow c row) with
    | false => rfl
    | true => rw [h] at hc; exact absurd hc (by decide)
  have hsel : ∀ r1 r2 : Role,
      selects Catalog.plain ctx.run1 true r1 row.premise c.forget =
        selects Catalog.plain ctx.run1 true r2 row.premise c.forget := by
    intro r1 r2
    apply selects_role
    intro hs hpre
    have hs0 : c.tail = .star := (forget_star c).1 hs
    have hpre' : c.path.isPrefixOf row.premise.path = true := hpre
    rcases Decidable.em (c.path = row.premise.path) with heq | heq
    · exact congrArg List.length heq
    · have hbelow : strictlyBelow c row = true := by
        unfold strictlyBelow
        simp [hpre', heq]
      rw [hs0, hbelow] at hc'
      exact absurd hc' (by decide)
  have hkind : ∀ r1 r2 : Role, callKind ctx r1 c row = callKind ctx r2 c row := by
    intro r1 r2
    apply callKind_role
    intro hs0 rest hrel
    unfold relPos at hrel
    split at hrel
    · cases hrel
    · split at hrel
      · cases hrel
      · split at hrel
        · rename_i hne hnp hpre
          have hbelow : strictlyBelow c row = true := by
            unfold strictlyBelow
            simp only [Bool.and_eq_true]
            refine ⟨hpre, ?_⟩
            simpa using hne
          rw [hs0, hbelow] at hc'
          exact absurd hc' (by decide)
        · cases hrel
  unfold applyRec kinded
  rw [hsel r1 r2]
  simp only [hkind r1 r2]

/-- The MAY form is off-above. -/
theorem offAbove_may (c : Fact) (row : Row) : offAbove (mayForm c) row = true := by
  unfold offAbove
  have : ((mayForm c).tail == .star) = false := rfl
  simp [this]

/-- RR1, the main step at a record: for a STAR leaf strictly above the premise, the `SAVED_OPPOSITE` record read of
    the leaf is the record read of its MAY form when the leaf admits the first field below it, and nothing otherwise. -/
theorem applyRec_above (ctx : Ctx) (c : Fact) (row : Row) (hrun : ctx.run1 = false) (hz : c.base ≠ .zero)
    (hs : c.tail = .star) (hb : strictlyBelow c row = true) :
    applyRec ctx .savedOpposite c row =
      if exclAdmits c.excl (row.premise.path.drop c.path.length) then applyRec ctx .savedOpposite (mayForm c) row
      else [] := by
  obtain ⟨rest, hpath, hne⟩ := below_rest c row hb
  have hdrop : row.premise.path.drop c.path.length = rest := by rw [hpath]; exact drop_rest _ _
  rw [hdrop]
  have hz' : c.base ≠ .zero := hz
  rcases Decidable.em (exclAdmits c.excl rest = true) with hadm | hadm
  · rw [if_pos hadm]
    have hsel1 := selects_pr Catalog.plain ctx.run1 c row.premise rest hs hpath hne hadm
    have ha2 : applicableLeaf row.premise (mayForm c).forget = false :=
      applicable_above row.premise (mayForm c).forget rest hpath hne
    have hsel2 : selects Catalog.plain ctx.run1 true .savedOpposite row.premise (mayForm c).forget =
        selects Catalog.plain ctx.run1 false .current row.premise (mayForm c).forget := by
      rw [selects_record Catalog.plain ctx.run1 true false .savedOpposite row.premise (mayForm c).forget ha2]
      apply selects_role
      intro h
      rw [mayForm_forget_tail] at h
      cases h
    have hcur : selects Catalog.plain ctx.run1 false .current row.premise c.forget = false :=
      selects_star_above Catalog.plain ctx.run1 false .current c row.premise rest hs hz hpath hne rfl
    have hcon := concatProd_pr c (summaryEdge row.premise row.concl.forget.toPat) rest hs
      (by simp [summaryEdge, hpath]) hne hadm (row.concl.layer == .D) true
    obtain ⟨hk1, hk2⟩ := keyFires_pr ctx c row hs
    have hkind1 := callKind_pr ctx c row rest hrun hs hpath hne hadm
    have hkind2 : callKind ctx .current (mayForm c) row = callKind ctx .savedOpposite (mayForm c) row := by
      apply callKind_role
      intro h
      cases h
    have hcon' : concatProd c.forget (summaryEdge row.premise row.concl.forget.toPat) (row.concl.layer == .D)
        (!ctx.run1) ctx.run1 =
        concatProd (mayForm c).forget (summaryEdge row.premise row.concl.forget.toPat) (row.concl.layer == .D)
          (!ctx.run1) ctx.run1 := by
      rw [hrun]; exact hcon
    unfold applyRec
    rw [hsel1, hsel2]
    rcases Decidable.em (selects Catalog.plain ctx.run1 false .current row.premise (mayForm c).forget = true) with hS | hS
    · simp only [hS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hcon']
      cases hres : concatProd (mayForm c).forget (summaryEdge row.premise row.concl.forget.toPat)
          (row.concl.layer == .D) (!ctx.run1) ctx.run1 with
      | fact result =>
        simp only
        have hres' : concatProd c.forget (summaryEdge row.premise row.concl.forget.toPat)
            (row.concl.layer == .D) (!ctx.run1) ctx.run1 = .fact result := by rw [hcon']; exact hres
        have hD : result.layer = .D := by
          have hs' : c.forget.tail = .star := (forget_star c).2 hs
          exact concatProd_above_demand c.forget _ _ _ _ result hs'
            (by simp [summaryEdge, Fact.forget, hpath, prefix_append_true])
            (by
              simp only [summaryEdge, Fact.forget, hpath]
              intro h
              apply hne
              simpa using h) hres'
        have hrec : { result with layer := Layer.D } = result := by
          cases result; simp only at hD; subst hD; rfl
        rcases Decidable.em ((ctx.dir == .B && row.premise.base != .zero && result.base == .zero) = true) with hB | hB
        · simp only [hB, ↓reduceIte]
        · simp only [hB, Bool.false_eq_true, ↓reduceIte]
          unfold pendingLane
          simp only [hcur, hS, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          unfold kinded
          rcases Decidable.em ((row.premise.tail == Tail.must) = true) with hm | hm
          · have hmust : row.premise.tail = .must := by simpa using hm
            simp only [hm, ↓reduceIte, hrec, hk1, hk2]
            rw [callKind_must ctx c row .current .savedOpposite hmust, hkind1, hkind2]
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, hk1, hk2]
            rw [hkind1, hkind2]
      | noFact => simp
      | request m => simp
      | positionRequest p => simp
    · have hS' : selects Catalog.plain ctx.run1 false .current row.premise (mayForm c).forget = false := by
        cases h : selects Catalog.plain ctx.run1 false .current row.premise (mayForm c).forget with
        | false => rfl
        | true => exact absurd h hS
      simp only [hS', Bool.not_false, ↓reduceIte]
  · rw [if_neg hadm]
    have hadm' : exclAdmits c.excl rest = false := by
      cases h : exclAdmits c.excl rest with
      | false => rfl
      | true => exact absurd h hadm
    have hsel : selects Catalog.plain ctx.run1 true .savedOpposite row.premise c.forget = false :=
      selects_star_above Catalog.plain ctx.run1 true .savedOpposite c row.premise rest hs hz hpath hne
        (by simp [hadm'])
    unfold applyRec
    simp only [hsel, Bool.not_false, ↓reduceIte]

/-- RR1 at a same-direction record (the call replay, the loop replay, the loop observation; IP6). The K8 read of
    IP1 (`readRecordR`) is the role-free record read of the leaf and, when the leaf admits it, the role-free record
    read of its MAY form. Both inputs are off-above, so the role is not read (`applyRec_role`); `SAVED_DIRECT` stands
    for "no role". The role-free read of a STAR leaf strictly above the premise gives nothing. -/
theorem readRecord_rr1 (ctx : Ctx) (c : Fact) (row : Row) (hrun : ctx.run1 = false) (hz : c.base ≠ .zero) :
    readRecordR ctx c row =
      applyRec ctx .savedDirect c row ++
        (if aboveAdmits c row then applyRec ctx .savedDirect (mayForm c) row else []) := by
  rw [← readRecordL7_eq]
  unfold readRecordL7
  rcases Decidable.em ((c.tail == .star && strictlyBelow c row) = true) with hc | hc
  · have hs : c.tail = .star := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    have hb : strictlyBelow c row = true := by
      simp only [Bool.and_eq_true] at hc
      exact hc.2
    obtain ⟨rest, hpath, hne⟩ := below_rest c row hb
    have hplain : applyRec ctx .savedDirect c row = [] := by
      have hsel : selects Catalog.plain ctx.run1 true .savedDirect row.premise c.forget = false :=
        selects_star_above Catalog.plain ctx.run1 true .savedDirect c row.premise rest hs hz hpath hne rfl
      unfold applyRec
      simp only [hsel, Bool.not_false, ↓reduceIte]
    rw [hplain, List.nil_append, applyRec_above ctx c row hrun hz hs hb]
    unfold aboveAdmits
    simp only [hc, Bool.true_and]
    split
    · exact applyRec_role ctx (mayForm c) row _ _ (offAbove_may c row)
    · rfl
  · have hoff : offAbove c row = true := by
      unfold offAbove
      cases h : (c.tail == .star && strictlyBelow c row) with
      | false => rfl
      | true => exact absurd h hc
    have habove : aboveAdmits c row = false := by
      unfold aboveAdmits
      cases h : (c.tail == .star && strictlyBelow c row) with
      | false => simp
      | true => exact absurd h hc
    rw [habove, applyRec_role ctx c row .savedOpposite .savedDirect hoff]
    simp

/-- RR1 at a view (no lanes): the `SAVED_OPPOSITE` view read is the off-above read of the leaf and the CURRENT read
    of its MAY form (`pr_eq_may_form`). On an off-above input the role is not read (`selects_role`, `callKind_role`). -/
theorem readView_rr1 (ctx : Ctx) (c : Fact) (row : Row) (hrun : ctx.run1 = false) (hz : c.base ≠ .zero) :
    applyNew ctx .savedOpposite c row =
      (if offAbove c row then applyNew ctx .savedOpposite c row else []) ++
        (if aboveAdmits c row then applyNew ctx .current (mayForm c) row else []) := by
  rcases Decidable.em ((c.tail == .star && strictlyBelow c row) = true) with hc | hc
  · have hs : c.tail = .star := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    have hb : strictlyBelow c row = true := by
      simp only [Bool.and_eq_true] at hc
      exact hc.2
    obtain ⟨rest, hpath, hne⟩ := below_rest c row hb
    have hoff : offAbove c row = false := by unfold offAbove; simp [hc]
    have hdrop : row.premise.path.drop c.path.length = rest := by rw [hpath]; exact drop_rest _ _
    rw [hoff]
    unfold aboveAdmits
    simp only [hc, Bool.true_and, hdrop, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rcases Decidable.em (exclAdmits c.excl rest = true) with hadm | hadm
    · rw [if_pos hadm]
      exact pr_eq_may_form ctx c row rest hrun hs hpath hne hadm
    · rw [if_neg hadm]
      have hadm' : exclAdmits c.excl rest = false := by
        cases h : exclAdmits c.excl rest with
        | false => rfl
        | true => exact absurd h hadm
      have hsel : selects Catalog.plain ctx.run1 true .savedOpposite row.premise c.forget = false :=
        selects_star_above Catalog.plain ctx.run1 true .savedOpposite c row.premise rest hs hz hpath hne
          (by simp [hadm'])
      have r1 : (Role.savedOpposite != Role.current) = true := rfl
      unfold applyNew applyRaw
      simp only [r1, hsel, Bool.not_false, ↓reduceIte, List.map_nil]
  · have hoff : offAbove c row = true := by
      unfold offAbove
      cases h : (c.tail == .star && strictlyBelow c row) with
      | false => rfl
      | true => exact absurd h hc
    have habove : aboveAdmits c row = false := by
      unfold aboveAdmits
      cases h : (c.tail == .star && strictlyBelow c row) with
      | false => simp
      | true => exact absurd h hc
    rw [hoff, habove]
    simp

/-- The read of a MAY-form input does not read the role or the record flag: the input is off-above
    (`selects_role`, `callKind_role`) and no MAY leaf strictly above the premise is in `applicablePart`
    (`selects_record`). So the RR1 view read of the MAY form (the record flag, no role) is its CURRENT read. -/
theorem applyNew_may_role (ctx : Ctx) (c : Fact) (row : Row) (rest : Path) (hpath : row.premise.path = c.path ++ rest)
    (hne : rest ≠ []) :
    applyNew ctx .savedOpposite (mayForm c) row = applyNew ctx .current (mayForm c) row := by
  have ha : applicableLeaf row.premise (mayForm c).forget = false :=
    applicable_above row.premise (mayForm c).forget rest hpath hne
  have hsel : selects Catalog.plain ctx.run1 true .savedOpposite row.premise (mayForm c).forget =
      selects Catalog.plain ctx.run1 false .current row.premise (mayForm c).forget := by
    rw [selects_record Catalog.plain ctx.run1 true false .savedOpposite row.premise (mayForm c).forget ha]
    apply selects_role
    intro h
    rw [mayForm_forget_tail] at h
    cases h
  have hkind : callKind ctx .savedOpposite (mayForm c) row = callKind ctx .current (mayForm c) row := by
    apply callKind_role
    intro h
    cases h
  have r1 : (Role.savedOpposite != Role.current) = true := rfl
  have r2 : (Role.current != Role.current) = false := rfl
  have r3 : (Role.savedOpposite == Role.savedDirect) = false := rfl
  have r4 : (Role.current == Role.savedDirect) = false := rfl
  unfold applyNew applyRaw
  simp only [r1, r2, r3, r4, hsel, hkind, Bool.false_and]

/-- RR1 at a view, in the code form: the view read without a role (`.savedOpposite` on an off-above input reads no
    role: `selects_role`, `callKind_role`) of the leaf, and the same read of its MAY form. -/
theorem readView_rr1_code (ctx : Ctx) (c : Fact) (row : Row) (hrun : ctx.run1 = false) (hz : c.base ≠ .zero) :
    applyNew ctx .savedOpposite c row =
      (if offAbove c row then applyNew ctx .savedOpposite c row else []) ++
        (if aboveAdmits c row then applyNew ctx .savedOpposite (mayForm c) row else []) := by
  conv => lhs; rw [readView_rr1 ctx c row hrun hz]
  congr 1
  rcases Decidable.em (aboveAdmits c row = true) with h | h
  · rw [if_pos h, if_pos h]
    have h' := h
    unfold aboveAdmits at h'
    simp only [Bool.and_eq_true] at h'
    obtain ⟨rest, hpath, hne⟩ := below_rest c row h'.1.2
    rw [applyNew_may_role ctx c row rest hpath hne]
  · rw [if_neg h, if_neg h]

end RR1

end ApSpec.SappImpl

#print axioms ApSpec.SappImpl.insideLeaf_role
#print axioms ApSpec.SappImpl.selects_role
#print axioms ApSpec.SappImpl.callKind_role
#print axioms ApSpec.SappImpl.callKind_must
#print axioms ApSpec.SappImpl.concat_above_demand
#print axioms ApSpec.SappImpl.concatProd_above_demand
#print axioms ApSpec.SappImpl.readRecordL7_eq
#print axioms ApSpec.SappImpl.offer_links_invariant
#print axioms ApSpec.SappImpl.pr_effects_offered
#print axioms ApSpec.SappImpl.linkKeys_startKey
#print axioms ApSpec.SappImpl.linkKeys_plain
#print axioms ApSpec.SappImpl.sapp_c11_cur
#print axioms ApSpec.SappImpl.sapp_c11_new
#print axioms ApSpec.SappImpl.d1_same_mark
#print axioms ApSpec.SappImpl.d1_other_mark
#print axioms ApSpec.SappImpl.selects_record
#print axioms ApSpec.SappImpl.below_rest
#print axioms ApSpec.SappImpl.selects_star_above
#print axioms ApSpec.SappImpl.applyRec_role
#print axioms ApSpec.SappImpl.offAbove_may
#print axioms ApSpec.SappImpl.applyRec_above
#print axioms ApSpec.SappImpl.readRecord_rr1
#print axioms ApSpec.SappImpl.readView_rr1
#print axioms ApSpec.SappImpl.applyNew_may_role
#print axioms ApSpec.SappImpl.readView_rr1_code
