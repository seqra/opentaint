/-
  ApSpec.FocusedTaintGroup — rule Q2 of docs/design/bidirectional-next-iteration-sapp-20261218.md:
  focused lane canonicalization in `TaintGroup.addAll` (core/.../bidi/ap/Groups.kt:275-352).
  Prototype: `TrieOps.subtractFocused` and `canonicalize(list, focus)` on commit d8b5a48d4.

  Model. A lane is a list of rows. A row is (id, header, atoms). An atom is a pair (path, a): the
  mark `a` (exact or any) in the leaf at `path` of the production `TaintNode` trie
  (`TaintLeaves(exact, any)`, ap/Trie.kt:19-27). The id stands for the list slot. Five functions
  of the production code are parameters (`Cfg`):
    * `covAt hs q a ht p b`: the stored atom (q, a) of a row with header `hs` covers the atom
      (p, b) of a row with header `ht` (`subtractSubsumed`, Groups.kt:432-452, through
      `LeafAlgebra.subtract`, TrieOps.kt:427-469: the `at` leaf when q = p, the `below` leaf of
      a strict prefix q through an admitted first step);
    * `dom h q a p b`: the self-compaction `subtract(T, T)` of an `[any]` RW or `[any-taint]` row
      (Groups.kt:333-342);
    * `elig h`: the row is compacted (C2T, Groups.kt:334);
    * `norm h ps`: the header that `packet(header, root)` gives (`admittedTree`, Groups.kt:246-255);
    * `rules L`: the first rule step that fires (`mergeEqualHeaders`, `kindJoin`,
      `mergeSpanExclusions`, `fillMustHole`, Groups.kt:329, 354-430), or none.
  `Laws` lists the seven properties of the parameters that the proofs use.

  The focus of a packet P (`focusOf`): the paths that are a prefix of a path of P (the nodes of
  the packet trie), and the paths strictly below an atom of P with an any mark (the prototype
  `focusChild`: below a packet node whose leaf `hasAny`, the focus is every node).
  The focused pass tests only atoms on focus paths; an atom off the focus stays. This is
  `subtractFocused`: a node off the focus is returned unchanged with its subtree.

  Theorems.
    * `inv_shrink`: the invariant `Inv` (no atom off the focus is covered) holds after rows lose
      atoms, also when a row loses its last any atom and `norm` changes its header.
    * `inv_merge`: on a canonical stored lane, the merge of a packet gives `Inv` for its focus.
    * `subStep_eq`, `compactAll_eq`, `pass_eq`: under `Inv`, the focused pass equals the full pass.
    * `canon_eq` (with `canon_widen`): under `Inv`, the focused loop equals the full loop; after a
      rule step both run the full form.
    * `call_eq`: on a canonical stored lane, the focused call gives the full lane AND the full
      fresh parts.
    * `exit_fixpoint`, `fixpoint_canonical`, `call_fixpoint`, `call_nodup`: invariant F, the
      stored lane is a fixpoint between calls.
    * `run_eq`: from the empty lane, every sequence of calls gives the same lanes and the same
      fresh parts in both forms.
    * `tested_le`: the focused pass tests at most as many atoms as the full pass.
    * Concrete instance `K` (the Kotlin rules on exact/any atoms, `laws_K`) and examples by
      `decide`: E1 exact packet below an old `[any]` leaf, E2 `[any]` packet above old exact
      leaves, E3 a rule step (widening), E4 the gap: a stored lane that is not a fixpoint
      (`restoreCurrent` in `DiagonalRelations.addAll`) gives another lane in the focused form.

  Constructive: no `sorry`, no `axiom`, no `Classical`; `#print axioms` at the end.
-/

namespace ApSpec.FocusedTaintGroup

set_option linter.unusedSectionVars false

abbrev Path := List Nat

/-- One tree of a lane: slot identity, header, atoms (leaf path, mark). -/
structure Row (A H : Type) where
  id  : Nat
  hdr : H
  pos : List (Path × A)
deriving DecidableEq, Repr

/-- The production functions that the lane uses (see the header comment). -/
structure Cfg (A H : Type) where
  isAny : A → Bool
  covAt : H → Path → A → H → Path → A → Bool
  dom   : H → Path → A → Path → A → Bool
  elig  : H → Bool
  norm  : H → List (Path × A) → H
  sameH : H → H → Bool
  rules : List (Row A H) → Option (List (Row A H))

variable {A H : Type} [DecidableEq A] [DecidableEq H]

/-- The laws of the parameters (spec §Q2.6 checks each one against the code). -/
structure Laws (c : Cfg A H) : Prop where
  /-- L1: a cover goes down only (the trie walk follows the target path). -/
  cov_prefix : ∀ hs q a ht p b, c.covAt hs q a ht p b = true → q <+: p
  /-- L2: only an any mark covers a strictly deeper atom (`below` reads `leaf.any` only). -/
  cov_below_any : ∀ hs q a ht p b, c.covAt hs q a ht p b = true → q ≠ p → c.isAny a = true
  /-- L3: the compaction goes down only. -/
  dom_prefix : ∀ h q a p b, c.dom h q a p b = true → q <+: p
  /-- L4: only an any mark compacts (`at` and `below` of the compaction read `leaf.any` only). -/
  dom_any : ∀ h q a p b, c.dom h q a p b = true → c.isAny a = true
  /-- L5: the cover of an exact stored atom does not read the stored header. -/
  cov_stored_hdr : ∀ hs hs' q a ht p b, c.isAny a = false →
    c.covAt hs q a ht p b = c.covAt hs' q a ht p b
  /-- L6: the cover of an exact target atom does not read the target header. -/
  cov_target_hdr : ∀ hs q a ht ht' p b, c.isAny b = false →
    c.covAt hs q a ht p b = c.covAt hs q a ht' p b
  /-- L7: `packet` keeps the header while the root keeps an any mark. -/
  norm_keep : ∀ h ps, ps.any (fun x => c.isAny x.2) = true → c.norm h ps = h

/-- The full form: every path is in the focus (`Ki1FocusFull`). -/
def full : Path → Bool := fun _ => true

/-- The focus of a packet with atoms `P`. -/
def focusOf (c : Cfg A H) (P : List (Path × A)) (p : Path) : Bool :=
  P.any (fun x => p.isPrefixOf x.1) || P.any (fun x => c.isAny x.2 && x.1.isPrefixOf p && decide (x.1 ≠ p))

/-- Some row of `others` covers the atom `x` of `r`. -/
def coveredBy (c : Cfg A H) (others : List (Row A H)) (r : Row A H) (x : Path × A) : Bool :=
  others.any (fun s => s.pos.any (fun y => c.covAt s.hdr y.1 y.2 r.hdr x.1 x.2))

/-- Another atom of `r` compacts the atom `x`. -/
def selfDom (c : Cfg A H) (r : Row A H) (x : Path × A) : Bool :=
  r.pos.any (fun y => c.dom r.hdr y.1 y.2 x.1 x.2)

/-- `packet(r, root)`: the same slot, the normalized header, the new atoms. -/
def rebuild (c : Cfg A H) (r : Row A H) (ps : List (Path × A)) : Row A H := ⟨r.id, c.norm r.hdr ps, ps⟩

/-- The compaction of one row (Groups.kt:331-343), with focus `F`. -/
def compactRow (c : Cfg A H) (F : Path → Bool) (r : Row A H) : Row A H × Bool :=
  if c.elig r.hdr then
    let ps := r.pos.filter (fun x => !(F x.1 && selfDom c r x))
    if ps = r.pos then (r, false) else (rebuild c r ps, true)
  else (r, false)

def compactAll (c : Cfg A H) (F : Path → Bool) (L : List (Row A H)) : List (Row A H) × Bool :=
  (L.map (fun r => (compactRow c F r).1), L.any (fun r => (compactRow c F r).2))

/-- One step of the subsumption sweep (Groups.kt:344-349): the row in slot `i` loses the atoms that
    the other rows of the current lane cover; an empty row goes. -/
def subStep (c : Cfg A H) (F : Path → Bool) (L : List (Row A H)) (i : Nat) : List (Row A H) × Bool :=
  match L.find? (fun r => r.id == i) with
  | none => (L, false)
  | some r =>
    let others := L.filter (fun s => s.id != i)
    let ps := r.pos.filter (fun x => !(F x.1 && coveredBy c others r x))
    if ps = r.pos then (L, false)
    else if ps = [] then (L.filter (fun s => s.id != i), true)
    else (L.map (fun s => if s.id == i then rebuild c r ps else s), true)

/-- The sweep over the slots (the production order is the reversed slot order). -/
def sweep (c : Cfg A H) (F : Path → Bool) : List (Row A H) → List Nat → List (Row A H) × Bool
  | L, [] => (L, false)
  | L, i :: is =>
    let s1 := subStep c F L i
    let s2 := sweep c F s1.1 is
    (s2.1, s1.2 || s2.2)

/-- One pass: compaction of every row, then the sweep; the flag is `changed`. -/
def pass (c : Cfg A H) (F : Path → Bool) (L : List (Row A H)) : List (Row A H) × Bool :=
  let a := compactAll c F L
  let b := sweep c F a.1 (a.1.map (·.id)).reverse
  (b.1, a.2 || b.2)

/-- `canonicalize` (Groups.kt:326-352). With `F = full` it is CURRENT; with `F = focusOf P` it is
    the prototype. A rule step widens the focus to `full` for the rest of the call. `fuel` bounds
    the model only. -/
def canon (c : Cfg A H) (F : Path → Bool) : Nat → List (Row A H) → List (Row A H)
  | 0, L => L
  | n + 1, L =>
    match c.rules L with
    | some L' => canon c full n L'
    | none =>
      let r := pass c F L
      if r.2 then canon c F n r.1 else r.1

/-- `mergeHeader` (Groups.kt:309-318): merge into the row with the same header, or append. -/
def mergeIn (c : Cfg A H) (L : List (Row A H)) (P : Row A H) : Option (List (Row A H)) :=
  match L.find? (fun r => c.sameH r.hdr P.hdr) with
  | some r =>
    let nw := P.pos.filter (fun x => !(decide (x ∈ r.pos)))
    if nw = [] then none
    else some (L.map (fun s => if s.id == r.id then rebuild c r (r.pos ++ nw) else s))
  | none => some (L ++ [P])

/-- A slot number that the lane does not use. -/
def freshId (L : List (Row A H)) : Nat := (L.map (·.id)).foldr max 0 + 1

/-- The fresh parts that `addAll` returns (Groups.kt:287-292): each row minus the old row with the
    same header. -/
def fresh (c : Cfg A H) (before L : List (Row A H)) : List (Row A H) :=
  L.filterMap (fun r =>
    match before.find? (fun o => c.sameH o.hdr r.hdr) with
    | none => some r
    | some o =>
      let ps := r.pos.filter (fun x => !(decide (x ∈ o.pos)))
      if ps = [] then none else if ps = r.pos then some r else some (rebuild c r ps))

/-- One call for one membership packet (Groups.kt:278-293): (stored lane, fresh parts).
    `focused = false` is CURRENT, `focused = true` the prototype. -/
def call (c : Cfg A H) (focused : Bool) (n : Nat) (L0 : List (Row A H)) (P : Row A H) :
    List (Row A H) × List (Row A H) :=
  match mergeIn c L0 { P with id := freshId L0 } with
  | none => (L0, [])
  | some M =>
    let L := canon c (if focused then focusOf c P.pos else full) n M
    (L, fresh c L0 L)

/-! ### The invariant -/

/-- `Inv c F L`: no atom off the focus `F` is covered by another row or compacted in its row. -/
def Inv (c : Cfg A H) (F : Path → Bool) (L : List (Row A H)) : Prop :=
  (∀ r ∈ L, ∀ s ∈ L, s.id ≠ r.id → ∀ x ∈ r.pos, F x.1 = false →
      ∀ y ∈ s.pos, c.covAt s.hdr y.1 y.2 r.hdr x.1 x.2 = false) ∧
  (∀ r ∈ L, c.elig r.hdr = true → ∀ x ∈ r.pos, F x.1 = false →
      ∀ y ∈ r.pos, c.dom r.hdr y.1 y.2 x.1 x.2 = false)

/-- A canonical lane: no atom is covered or compacted. -/
def Canonical (c : Cfg A H) (L : List (Row A H)) : Prop := Inv c (fun _ => false) L

theorem inv_of_canonical {c : Cfg A H} {L : List (Row A H)} (F : Path → Bool) (h : Canonical c L) :
    Inv c F L :=
  ⟨fun r hr s hs hne x hx _ y hy => h.1 r hr s hs hne x hx rfl y hy,
   fun r hr he x hx _ y hy => h.2 r hr he x hx rfl y hy⟩

/-- Every row of `L'` is a row of `L` with fewer atoms; its header is the old one, or the row has
    no any atom. -/
def Shrink (c : Cfg A H) (L L' : List (Row A H)) : Prop :=
  ∀ r' ∈ L', ∃ r ∈ L, r.id = r'.id ∧ (∀ x ∈ r'.pos, x ∈ r.pos) ∧
    (r'.hdr = r.hdr ∨ ∀ x ∈ r'.pos, c.isAny x.2 = false)

theorem shrink_refl (c : Cfg A H) (L : List (Row A H)) : Shrink c L L :=
  fun r hr => ⟨r, hr, rfl, fun _ hx => hx, Or.inl rfl⟩

theorem shrink_trans {c : Cfg A H} {L1 L2 L3 : List (Row A H)} (h12 : Shrink c L1 L2)
    (h23 : Shrink c L2 L3) : Shrink c L1 L3 := by
  intro r3 hr3
  obtain ⟨r2, hr2, id2, pos2, hdr2⟩ := h23 r3 hr3
  obtain ⟨r1, hr1, id1, pos1, hdr1⟩ := h12 r2 hr2
  refine ⟨r1, hr1, id1.trans id2, fun x hx => pos1 x (pos2 x hx), ?_⟩
  rcases hdr2 with e2 | n2
  · rcases hdr1 with e1 | n1
    · exact Or.inl (e2.trans e1)
    · exact Or.inr (fun x hx => n1 x (pos2 x hx))
  · exact Or.inr n2

/-- `rebuild` with a subset of the atoms is a shrink of the row. -/
theorem rebuild_hdr {c : Cfg A H} (hl : Laws c) (r : Row A H) (ps : List (Path × A)) :
    (rebuild c r ps).hdr = r.hdr ∨ ∀ x ∈ (rebuild c r ps).pos, c.isAny x.2 = false := by
  cases h : ps.any (fun x => c.isAny x.2)
  · right
    intro x hx
    have := List.any_eq_false.mp h x hx
    simpa using this
  · left
    exact hl.norm_keep r.hdr ps h

/-- The main shrink lemma: `Inv` survives the loss of atoms and the header normalization. -/
theorem inv_shrink {c : Cfg A H} (hl : Laws c) {F : Path → Bool} {L L' : List (Row A H)}
    (hI : Inv c F L) (hS : Shrink c L L') : Inv c F L' := by
  constructor
  · intro r' hr' s' hs' hne x hx hF y hy
    obtain ⟨r, hr, rid, rpos, rhdr⟩ := hS r' hr'
    obtain ⟨s, hs, sid, spos, shdr⟩ := hS s' hs'
    have hne' : s.id ≠ r.id := by rw [sid, rid]; exact hne
    have base := hI.1 r hr s hs hne' x (rpos x hx) hF y (spos y hy)
    have h1 : c.covAt s'.hdr y.1 y.2 r'.hdr x.1 x.2 = c.covAt s.hdr y.1 y.2 r'.hdr x.1 x.2 := by
      rcases shdr with e | na
      · rw [e]
      · exact hl.cov_stored_hdr _ _ _ _ _ _ _ (na y hy)
    have h2 : c.covAt s.hdr y.1 y.2 r'.hdr x.1 x.2 = c.covAt s.hdr y.1 y.2 r.hdr x.1 x.2 := by
      rcases rhdr with e | na
      · rw [e]
      · exact hl.cov_target_hdr _ _ _ _ _ _ _ (na x hx)
    rw [h1, h2]
    exact base
  · intro r' hr' hel x hx hF y hy
    obtain ⟨r, hr, _, rpos, rhdr⟩ := hS r' hr'
    rcases rhdr with e | na
    · rw [e] at hel ⊢
      exact hI.2 r hr hel x (rpos x hx) hF y (rpos y hy)
    · cases hd : c.dom r'.hdr y.1 y.2 x.1 x.2
      · rfl
      · have := hl.dom_any _ _ _ _ _ hd
        rw [na y hy] at this
        cases this

/-! ### The steps shrink the lane -/

theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem compactRow_shrink {c : Cfg A H} (hl : Laws c) (F : Path → Bool) (r : Row A H) :
    (compactRow c F r).1.id = r.id ∧ (∀ x ∈ (compactRow c F r).1.pos, x ∈ r.pos) ∧
    ((compactRow c F r).1.hdr = r.hdr ∨ ∀ x ∈ (compactRow c F r).1.pos, c.isAny x.2 = false) := by
  unfold compactRow
  split
  · dsimp only
    split
    · exact ⟨rfl, fun _ hx => hx, Or.inl rfl⟩
    · refine ⟨rfl, ?_, rebuild_hdr hl r _⟩
      intro x hx
      exact (List.mem_filter.mp hx).1
  · exact ⟨rfl, fun _ hx => hx, Or.inl rfl⟩

theorem compactAll_shrink {c : Cfg A H} (hl : Laws c) (F : Path → Bool) (L : List (Row A H)) :
    Shrink c L (compactAll c F L).1 := by
  intro r' hr'
  simp only [compactAll, List.mem_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨hid, hpos, hhdr⟩ := compactRow_shrink hl F r
  exact ⟨r, hr, hid.symm, hpos, hhdr⟩

theorem subStep_shrink {c : Cfg A H} (hl : Laws c) (F : Path → Bool) (L : List (Row A H)) (i : Nat) :
    Shrink c L (subStep c F L i).1 := by
  unfold subStep
  split
  · exact shrink_refl c L
  · rename_i r hfind
    have hrL : r ∈ L := List.mem_of_find?_eq_some hfind
    have hri : r.id = i := by simpa using List.find?_some hfind
    simp only
    split
    · exact shrink_refl c L
    · split
      · intro r' hr'
        exact ⟨r', (List.mem_filter.mp hr').1, rfl, fun _ hx => hx, Or.inl rfl⟩
      · intro r' hr'
        simp only [List.mem_map] at hr'
        obtain ⟨s, hs, hsr⟩ := hr'
        by_cases hsi : s.id = i
        · rw [if_pos (beq_iff_eq.mpr hsi)] at hsr
          subst hsr
          refine ⟨r, hrL, rfl, ?_, rebuild_hdr hl r _⟩
          intro x hx
          exact (List.mem_filter.mp hx).1
        · rw [if_neg (fun h => hsi (beq_iff_eq.mp h))] at hsr
          subst hsr
          exact ⟨s, hs, rfl, fun _ hx => hx, Or.inl rfl⟩

theorem sweep_shrink {c : Cfg A H} (hl : Laws c) (F : Path → Bool) :
    ∀ (is : List Nat) (L : List (Row A H)), Shrink c L (sweep c F L is).1
  | [], L => shrink_refl c L
  | i :: is, L => shrink_trans (subStep_shrink hl F L i) (sweep_shrink hl F is _)

theorem pass_shrink {c : Cfg A H} (hl : Laws c) (F : Path → Bool) (L : List (Row A H)) :
    Shrink c L (pass c F L).1 :=
  shrink_trans (compactAll_shrink hl F L) (sweep_shrink hl F _ _)

/-! ### Under `Inv`, the focused steps equal the full steps -/

theorem compactRow_eq {c : Cfg A H} {F : Path → Bool} {L : List (Row A H)} (hI : Inv c F L)
    {r : Row A H} (hr : r ∈ L) : compactRow c F r = compactRow c full r := by
  unfold compactRow
  split
  · rename_i hel
    have hf : r.pos.filter (fun x => !(F x.1 && selfDom c r x))
        = r.pos.filter (fun x => !(full x.1 && selfDom c r x)) := by
      apply List.filter_congr
      intro x hx
      cases hF : F x.1
      · have hsd : selfDom c r x = false := by
          unfold selfDom
          rw [List.any_eq_false]
          intro y hy
          simp [hI.2 r hr hel x hx hF y hy]
        simp [hsd, full]
      · simp [full]
    rw [hf]
  · rfl

theorem compactAll_eq {c : Cfg A H} {F : Path → Bool} {L : List (Row A H)} (hI : Inv c F L) :
    compactAll c F L = compactAll c full L := by
  unfold compactAll
  have h1 : L.map (fun r => (compactRow c F r).1) = L.map (fun r => (compactRow c full r).1) :=
    List.map_congr_left (fun r hr => by rw [compactRow_eq hI hr])
  have h2 : L.any (fun r => (compactRow c F r).2) = L.any (fun r => (compactRow c full r).2) :=
    any_congr_mem (fun r hr => by rw [compactRow_eq hI hr])
  rw [h1, h2]

theorem subStep_eq {c : Cfg A H} {F : Path → Bool} {L : List (Row A H)} (hI : Inv c F L) (i : Nat) :
    subStep c F L i = subStep c full L i := by
  unfold subStep
  split
  · rfl
  · rename_i r hfind
    have hrL : r ∈ L := List.mem_of_find?_eq_some hfind
    have hri : r.id = i := by simpa using List.find?_some hfind
    have hf : r.pos.filter (fun x => !(F x.1 && coveredBy c (L.filter (fun s => s.id != i)) r x))
        = r.pos.filter (fun x => !(full x.1 && coveredBy c (L.filter (fun s => s.id != i)) r x)) := by
      apply List.filter_congr
      intro x hx
      cases hF : F x.1
      · have hcov : coveredBy c (L.filter (fun s => s.id != i)) r x = false := by
          unfold coveredBy
          rw [List.any_eq_false]
          intro s hs
          have hsL := (List.mem_filter.mp hs).1
          have hsi : s.id ≠ i := by simpa using (List.mem_filter.mp hs).2
          have hne : s.id ≠ r.id := by rw [hri]; exact hsi
          have hs0 : s.pos.any (fun y => c.covAt s.hdr y.1 y.2 r.hdr x.1 x.2) = false := by
            rw [List.any_eq_false]
            intro y hy
            simp [hI.1 r hrL s hsL hne x hx hF y hy]
          simp [hs0]
        simp [hcov, full]
      · simp [full]
    simp only [hf]

theorem sweep_eq {c : Cfg A H} (hl : Laws c) {F : Path → Bool} :
    ∀ (is : List Nat) (L : List (Row A H)), Inv c F L → sweep c F L is = sweep c full L is
  | [], _, _ => rfl
  | i :: is, L, hI => by
    have hstep := subStep_eq hI i
    have hI' : Inv c F (subStep c full L i).1 := inv_shrink hl hI (subStep_shrink hl full L i)
    simp only [sweep, hstep, sweep_eq hl is _ hI']

theorem pass_eq {c : Cfg A H} (hl : Laws c) {F : Path → Bool} {L : List (Row A H)} (hI : Inv c F L) :
    pass c F L = pass c full L := by
  have hc := compactAll_eq hI
  have hI' : Inv c F (compactAll c full L).1 := inv_shrink hl hI (compactAll_shrink hl full L)
  simp only [pass, hc, sweep_eq hl _ _ hI']

theorem pass_inv {c : Cfg A H} (hl : Laws c) {F : Path → Bool} {L : List (Row A H)} (hI : Inv c F L) :
    Inv c F (pass c full L).1 :=
  inv_shrink hl hI (pass_shrink hl full L)

/-- Rule-step widening: after a rule step both forms continue in the full form. -/
theorem canon_widen (c : Cfg A H) (F : Path → Bool) (n : Nat) (L L' : List (Row A H))
    (h : c.rules L = some L') : canon c F (n + 1) L = canon c full n L' := by
  simp [canon, h]

/-- Theorem (ii), loop form: under `Inv`, the focused `canonicalize` equals the full one. -/
theorem canon_eq {c : Cfg A H} (hl : Laws c) {F : Path → Bool} :
    ∀ (n : Nat) (L : List (Row A H)), Inv c F L → canon c F n L = canon c full n L
  | 0, _, _ => rfl
  | n + 1, L, hI => by
    simp only [canon]
    split
    · rfl
    · rw [pass_eq hl hI]
      split
      · exact canon_eq hl n _ (pass_inv hl hI)
      · rfl

/-! ### The merge of a packet gives `Inv` for the packet focus -/

/-- Every row of `M` has only packet atoms, or it is a row of `L0` plus packet atoms (header
    kept, or no any atom). -/
def Grow (c : Cfg A H) (P : List (Path × A)) (L0 M : List (Row A H)) : Prop :=
  ∀ m ∈ M, (∀ x ∈ m.pos, x ∈ P) ∨
    ∃ s ∈ L0, s.id = m.id ∧ (∀ x ∈ m.pos, x ∈ s.pos ∨ x ∈ P) ∧
      (m.hdr = s.hdr ∨ ∀ x ∈ m.pos, c.isAny x.2 = false)

theorem merge_grow {c : Cfg A H} (hl : Laws c) {L0 M : List (Row A H)} {P : Row A H}
    (h : mergeIn c L0 P = some M) : Grow c P.pos L0 M := by
  unfold mergeIn at h
  split at h
  · rename_i r hfind
    have hrL : r ∈ L0 := List.mem_of_find?_eq_some hfind
    simp only at h
    split at h
    · cases h
    · cases h
      intro m hm
      simp only [List.mem_map] at hm
      obtain ⟨s, hs, hsm⟩ := hm
      right
      by_cases hsi : s.id = r.id
      · rw [if_pos (beq_iff_eq.mpr hsi)] at hsm
        subst hsm
        refine ⟨r, hrL, rfl, ?_, rebuild_hdr hl r _⟩
        intro x hx
        simp only [rebuild, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (List.mem_filter.mp hx).1
      · rw [if_neg (fun h => hsi (beq_iff_eq.mp h))] at hsm
        subst hsm
        exact ⟨s, hs, rfl, fun x hx => Or.inl hx, Or.inl rfl⟩
  · cases h
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inr ⟨m, hm, rfl, fun x hx => Or.inl hx, Or.inl rfl⟩
    · simp only [List.mem_singleton] at hm
      subst hm
      exact Or.inl (fun x hx => hx)

theorem focus_of_mem (c : Cfg A H) {P : List (Path × A)} {x : Path × A} (hx : x ∈ P) :
    focusOf c P x.1 = true := by
  unfold focusOf
  have : P.any (fun y => x.1.isPrefixOf y.1) = true :=
    List.any_eq_true.mpr ⟨x, hx, List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)⟩
  simp [this]

/-- The focus is closed downward: a path below a path off the focus is off the focus. So the
    prototype may return a node off the focus with its whole subtree (`subtractFocused`), and the
    atom-level skip of `compactRow` / `subStep` is the same thing. -/
theorem focus_up (c : Cfg A H) (P : List (Path × A)) (p s : Path)
    (h : focusOf c P (p ++ s) = true) : focusOf c P p = true := by
  unfold focusOf at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · obtain ⟨y, hy, hp⟩ := List.any_eq_true.mp h1
    have hpre : p ++ s <+: y.1 := List.isPrefixOf_iff_prefix.mp hp
    have : P.any (fun x => p.isPrefixOf x.1) = true :=
      List.any_eq_true.mpr ⟨y, hy, List.isPrefixOf_iff_prefix.mpr ((List.prefix_append p s).trans hpre)⟩
    rw [this, Bool.true_or]
  · obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hany, hp⟩, hne⟩ := hc
    have hyp : y.1 <+: p ++ s := List.isPrefixOf_iff_prefix.mp hp
    rcases List.prefix_or_prefix_of_prefix hyp (List.prefix_append p s) with hyp' | hpy
    · by_cases he : y.1 = p
      · have : P.any (fun x => p.isPrefixOf x.1) = true :=
          List.any_eq_true.mpr ⟨y, hy, List.isPrefixOf_iff_prefix.mpr (he ▸ List.prefix_refl _)⟩
        rw [this, Bool.true_or]
      · have : P.any (fun x => c.isAny x.2 && x.1.isPrefixOf p && decide (x.1 ≠ p)) = true := by
          apply List.any_eq_true.mpr
          refine ⟨y, hy, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hany, List.isPrefixOf_iff_prefix.mpr hyp'⟩, he⟩
        rw [this, Bool.or_true]
    · have : P.any (fun x => p.isPrefixOf x.1) = true :=
        List.any_eq_true.mpr ⟨y, hy, List.isPrefixOf_iff_prefix.mpr hpy⟩
      rw [this, Bool.true_or]

/-- A packet atom that covers or compacts an atom puts that atom in the focus. -/
theorem focus_of_cover (c : Cfg A H) {P : List (Path × A)} {y x : Path × A} (hy : y ∈ P)
    (hpre : y.1 <+: x.1) (hany : y.1 ≠ x.1 → c.isAny y.2 = true) : focusOf c P x.1 = true := by
  by_cases he : y.1 = x.1
  · have : P.any (fun z => x.1.isPrefixOf z.1) = true :=
      List.any_eq_true.mpr ⟨y, hy, List.isPrefixOf_iff_prefix.mpr (he ▸ List.prefix_refl _)⟩
    unfold focusOf
    simp [this]
  · have : P.any (fun z => c.isAny z.2 && z.1.isPrefixOf x.1 && decide (z.1 ≠ x.1)) = true := by
      apply List.any_eq_true.mpr
      refine ⟨y, hy, ?_⟩
      simp [hany he, List.isPrefixOf_iff_prefix.mpr hpre, he]
    unfold focusOf
    rw [this, Bool.or_true]

theorem inv_grow {c : Cfg A H} (hl : Laws c) {P : List (Path × A)} {L0 M : List (Row A H)}
    (hC : Canonical c L0) (hG : Grow c P L0 M) : Inv c (focusOf c P) M := by
  constructor
  · intro r' hr' s' hs' hne x hx hF y hy
    have hxP : x ∉ P := fun h => by rw [focus_of_mem c h] at hF; cases hF
    cases hc : c.covAt s'.hdr y.1 y.2 r'.hdr x.1 x.2
    · rfl
    · exfalso
      have hyP : y ∉ P := fun h => by
        rw [focus_of_cover c h (hl.cov_prefix _ _ _ _ _ _ hc)
          (fun hne => hl.cov_below_any _ _ _ _ _ _ hc hne)] at hF
        cases hF
      rcases hG r' hr' with hall | ⟨r0, hr0, rid, rpos, rhdr⟩
      · exact hxP (hall x hx)
      rcases hG s' hs' with hall | ⟨s0, hs0, sid, spos, shdr⟩
      · exact hyP (hall y hy)
      have hx0 : x ∈ r0.pos := (rpos x hx).resolve_right hxP
      have hy0 : y ∈ s0.pos := (spos y hy).resolve_right hyP
      have hne0 : s0.id ≠ r0.id := by rw [sid, rid]; exact hne
      have base := hC.1 r0 hr0 s0 hs0 hne0 x hx0 rfl y hy0
      have h1 : c.covAt s'.hdr y.1 y.2 r'.hdr x.1 x.2 = c.covAt s0.hdr y.1 y.2 r'.hdr x.1 x.2 := by
        rcases shdr with e | na
        · rw [e]
        · exact hl.cov_stored_hdr _ _ _ _ _ _ _ (na y hy)
      have h2 : c.covAt s0.hdr y.1 y.2 r'.hdr x.1 x.2 = c.covAt s0.hdr y.1 y.2 r0.hdr x.1 x.2 := by
        rcases rhdr with e | na
        · rw [e]
        · exact hl.cov_target_hdr _ _ _ _ _ _ _ (na x hx)
      rw [h1, h2, base] at hc
      cases hc
  · intro r' hr' hel x hx hF y hy
    have hxP : x ∉ P := fun h => by rw [focus_of_mem c h] at hF; cases hF
    cases hd : c.dom r'.hdr y.1 y.2 x.1 x.2
    · rfl
    · exfalso
      have hany := hl.dom_any _ _ _ _ _ hd
      have hyP : y ∉ P := fun h => by
        rw [focus_of_cover c h (hl.dom_prefix _ _ _ _ _ hd) (fun _ => hany)] at hF
        cases hF
      rcases hG r' hr' with hall | ⟨r0, hr0, _, rpos, rhdr⟩
      · exact hxP (hall x hx)
      have hx0 : x ∈ r0.pos := (rpos x hx).resolve_right hxP
      have hy0 : y ∈ r0.pos := (rpos y hy).resolve_right hyP
      rcases rhdr with e | na
      · rw [e] at hel hd
        rw [hC.2 r0 hr0 hel x hx0 rfl y hy0] at hd
        cases hd
      · rw [na y hy] at hany
        cases hany

theorem inv_merge {c : Cfg A H} (hl : Laws c) {L0 M : List (Row A H)} {P : Row A H}
    (hC : Canonical c L0) (h : mergeIn c L0 P = some M) : Inv c (focusOf c P.pos) M :=
  inv_grow hl hC (merge_grow hl h)

/-- Theorem (ii): on a canonical stored lane, the focused call gives the full stored lane and the
    full fresh parts. -/
theorem call_eq {c : Cfg A H} (hl : Laws c) (n : Nat) {L0 : List (Row A H)} (P : Row A H)
    (hC : Canonical c L0) : call c true n L0 P = call c false n L0 P := by
  unfold call
  split
  · rfl
  · rename_i M hM
    have hI : Inv c (focusOf c P.pos) M := inv_merge (P := { P with id := freshId L0 }) hl hC hM
    simp only [if_true]
    rw [canon_eq hl n M hI]
    rfl

/-! ### Invariant F: the stored lane is a fixpoint between calls -/

/-- The loop exit condition of `canonicalize`: no rule step and an unchanged pass. -/
def Fixpoint (c : Cfg A H) (L : List (Row A H)) : Prop :=
  c.rules L = none ∧ (pass c full L).2 = false

/-- The production loop ends within `n` rounds (production has no fuel). -/
def exits (c : Cfg A H) : Nat → List (Row A H) → Prop
  | 0, _ => False
  | n + 1, L =>
    match c.rules L with
    | some L' => exits c n L'
    | none => (pass c full L).2 = true → exits c n (pass c full L).1

theorem compactRow_unchanged {c : Cfg A H} {F : Path → Bool} {r : Row A H}
    (h : (compactRow c F r).2 = false) : (compactRow c F r).1 = r := by
  unfold compactRow at h ⊢
  by_cases hel : c.elig r.hdr = true
  · rw [if_pos hel] at h ⊢
    dsimp only at h ⊢
    by_cases hne : r.pos.filter (fun x => !(F x.1 && selfDom c r x)) = r.pos
    · rw [if_pos hne]
    · rw [if_neg hne] at h
      cases h
  · rw [if_neg hel]

theorem compactAll_unchanged {c : Cfg A H} {F : Path → Bool} {L : List (Row A H)}
    (h : (compactAll c F L).2 = false) : (compactAll c F L).1 = L := by
  unfold compactAll at h ⊢
  have hall : ∀ r ∈ L, (compactRow c F r).2 = false := fun r hr => by
    have := List.any_eq_false.mp h r hr
    simpa using this
  dsimp only
  conv => rhs; rw [← List.map_id L]
  exact List.map_congr_left (fun r hr => compactRow_unchanged (hall r hr))

theorem subStep_unchanged {c : Cfg A H} {F : Path → Bool} {L : List (Row A H)} {i : Nat}
    (h : (subStep c F L i).2 = false) : (subStep c F L i).1 = L := by
  unfold subStep at h ⊢
  split
  · rfl
  · rename_i r hfind
    rw [hfind] at h
    dsimp only at h ⊢
    split
    · rfl
    · rename_i hne
      simp only [hne, if_false] at h
      split at h <;> cases h

theorem sweep_unchanged {c : Cfg A H} {F : Path → Bool} :
    ∀ (is : List Nat) (L : List (Row A H)), (sweep c F L is).2 = false →
      (sweep c F L is).1 = L ∧ ∀ i ∈ is, (subStep c F L i).2 = false
  | [], _, _ => ⟨rfl, fun _ h => by cases h⟩
  | i :: is, L, h => by
    simp only [sweep, Bool.or_eq_false_iff] at h
    have h1 := subStep_unchanged h.1
    rw [h1] at h
    obtain ⟨ih1, ih2⟩ := sweep_unchanged is L h.2
    refine ⟨?_, ?_⟩
    · simp only [sweep, h1, ih1]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · exact ih2 j hj

theorem pass_unchanged {c : Cfg A H} {F : Path → Bool} {L : List (Row A H)}
    (h : (pass c F L).2 = false) : (pass c F L).1 = L := by
  simp only [pass, Bool.or_eq_false_iff] at h ⊢
  have h1 := compactAll_unchanged h.1
  rw [h1] at h ⊢
  exact (sweep_unchanged _ _ h.2).1

/-- Theorem (i), loop form: the list that the loop stores is a fixpoint. -/
theorem exit_fixpoint (c : Cfg A H) :
    ∀ (n : Nat) (L : List (Row A H)), exits c n L → Fixpoint c (canon c full n L)
  | 0, _, h => absurd h id
  | n + 1, L, h => by
    simp only [exits] at h
    simp only [canon]
    split
    · rename_i L' hr
      rw [hr] at h
      exact exit_fixpoint c n L' h
    · rename_i hr
      rw [hr] at h
      simp only at h
      split
      · rename_i hch
        exact exit_fixpoint c n _ (h hch)
      · rename_i hch
        have hu : (pass c full L).2 = false := by simpa using hch
        rw [pass_unchanged hu]
        exact ⟨hr, hu⟩

theorem find_id {L : List (Row A H)} (hnd : (L.map (·.id)).Nodup) {r : Row A H} (hr : r ∈ L) :
    L.find? (fun s => s.id == r.id) = some r := by
  induction L with
  | nil => cases hr
  | cons t L ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact List.find?_cons_of_pos (beq_iff_eq.mpr rfl)
    · have hne : t.id ≠ r.id := fun he => hnd.1 (he ▸ List.mem_map_of_mem hr')
      rw [List.find?_cons_of_neg (p := fun s => s.id == r.id) (a := t) (l := L)
        (fun h => hne (beq_iff_eq.mp h))]
      exact ih hnd.2 hr'

/-- A fixpoint with one row per slot is canonical: no atom is covered or compacted. -/
theorem bfalse {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

theorem fixpoint_canonical {c : Cfg A H} {L : List (Row A H)} (hF : Fixpoint c L)
    (hnd : (L.map (·.id)).Nodup) : Canonical c L := by
  have hp := hF.2
  simp only [pass, Bool.or_eq_false_iff] at hp
  have hca := compactAll_unchanged hp.1
  rw [hca] at hp
  have hsw := (sweep_unchanged _ _ hp.2).2
  constructor
  · intro r hr s hs hne x hx _ y hy
    have hi : r.id ∈ (L.map (·.id)).reverse := by
      rw [List.mem_reverse]; exact List.mem_map_of_mem hr
    have hst := hsw r.id hi
    unfold subStep at hst
    rw [find_id hnd hr] at hst
    dsimp only at hst
    split at hst
    · rename_i heq
      have hk : x ∈ r.pos.filter (fun x => !(full x.1 &&
          coveredBy c (L.filter (fun s => s.id != r.id)) r x)) := by rw [heq]; exact hx
      have hk2 := (List.mem_filter.mp hk).2
      simp only [full, Bool.true_and, Bool.not_eq_true'] at hk2
      unfold coveredBy at hk2
      have hsO : s ∈ L.filter (fun t => t.id != r.id) :=
        List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr hne⟩
      have := List.any_eq_false.mp hk2 s hsO
      have h3 : s.pos.any (fun y => c.covAt s.hdr y.1 y.2 r.hdr x.1 x.2) = false := bfalse this
      exact bfalse (List.any_eq_false.mp h3 y hy)
    · split at hst <;> cases hst
  · intro r hr hel x hx _ y hy
    have hr0 : (compactRow c full r).2 = false := bfalse (List.any_eq_false.mp hp.1 r hr)
    unfold compactRow at hr0
    rw [if_pos hel] at hr0
    dsimp only at hr0
    split at hr0
    · rename_i heq
      have hk : x ∈ r.pos.filter (fun x => !(full x.1 && selfDom c r x)) := by rw [heq]; exact hx
      have hk2 := (List.mem_filter.mp hk).2
      simp only [full, Bool.true_and, Bool.not_eq_true'] at hk2
      unfold selfDom at hk2
      exact bfalse (List.any_eq_false.mp hk2 y hy)
    · cases hr0

/-! ### One row per slot, invariant F after each call, runs -/

/-- The rule steps keep one row per slot, and the empty lane has no rule step. -/
structure RulesOk (c : Cfg A H) : Prop where
  nodup : ∀ L L', (L.map Row.id).Nodup → c.rules L = some L' → (L'.map Row.id).Nodup
  nil : c.rules [] = none

theorem compactAll_ids (c : Cfg A H) (F : Path → Bool) (L : List (Row A H)) :
    (compactAll c F L).1.map (·.id) = L.map (·.id) := by
  simp only [compactAll, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp]
  unfold compactRow
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem subStep_ids (c : Cfg A H) (F : Path → Bool) (L : List (Row A H)) (i : Nat) :
    ((subStep c F L i).1.map (·.id)).Sublist (L.map (·.id)) := by
  unfold subStep
  split
  · exact List.Sublist.refl _
  · rename_i r hfind
    have hri : r.id = i := by simpa using List.find?_some hfind
    dsimp only
    split
    · exact List.Sublist.refl _
    · split
      · exact List.Sublist.map _ List.filter_sublist
      · have : (L.map (fun s => if s.id == i then rebuild c r
            (r.pos.filter (fun x => !(F x.1 && coveredBy c (L.filter (fun s => s.id != i)) r x)))
            else s)).map (·.id) = L.map (·.id) := by
          simp only [List.map_map]
          apply List.map_congr_left
          intro s _
          simp only [Function.comp]
          split
          · rename_i h
            show r.id = s.id
            rw [hri, beq_iff_eq.mp h]
          · rfl
        rw [this]
        exact List.Sublist.refl _

theorem sweep_ids (c : Cfg A H) (F : Path → Bool) :
    ∀ (is : List Nat) (L : List (Row A H)), ((sweep c F L is).1.map (·.id)).Sublist (L.map (·.id))
  | [], _ => List.Sublist.refl _
  | i :: is, L => (sweep_ids c F is _).trans (subStep_ids c F L i)

theorem pass_ids (c : Cfg A H) (F : Path → Bool) (L : List (Row A H)) :
    ((pass c F L).1.map (·.id)).Sublist (L.map (·.id)) := by
  have h := sweep_ids c F ((compactAll c F L).1.map (·.id)).reverse (compactAll c F L).1
  have e := compactAll_ids c F L
  exact h.trans (e ▸ List.Sublist.refl _)

theorem canon_nodup {c : Cfg A H} (hr : RulesOk c) (F : Path → Bool) :
    ∀ (n : Nat) (L : List (Row A H)), (L.map (·.id)).Nodup → ((canon c F n L).map (·.id)).Nodup
  | 0, _, h => h
  | n + 1, L, h => by
    simp only [canon]
    split
    · rename_i L' hL
      exact canon_nodup hr full n L' (hr.nodup L L' h hL)
    · have hp := (pass_ids c F L).nodup h
      split
      · exact canon_nodup hr F n _ hp
      · exact hp

theorem le_foldr_max (l : List Nat) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x hx) (Nat.le_max_right _ _)

theorem freshId_not_mem (L : List (Row A H)) : freshId L ∉ L.map (·.id) := by
  intro h
  have := le_foldr_max _ _ h
  unfold freshId at this
  omega

theorem mergeIn_nodup {c : Cfg A H} {L M : List (Row A H)} {P : Row A H}
    (hnd : (L.map (·.id)).Nodup) (hP : P.id ∉ L.map (·.id)) (h : mergeIn c L P = some M) :
    (M.map (·.id)).Nodup := by
  unfold mergeIn at h
  split at h
  · rename_i r _
    simp only at h
    split at h
    · cases h
    · cases h
      have : (L.map (fun s => if s.id == r.id then rebuild c r
          (r.pos ++ P.pos.filter (fun x => !(decide (x ∈ r.pos)))) else s)).map (·.id)
          = L.map (·.id) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro s _
        simp only [Function.comp]
        split
        · rename_i h
          show r.id = s.id
          rw [beq_iff_eq.mp h]
        · rfl
      rw [this]
      exact hnd
  · cases h
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    intro he
    subst he
    exact hP ha

theorem call_nodup {c : Cfg A H} (hr : RulesOk c) (focused : Bool) (n : Nat) {L0 : List (Row A H)}
    (P : Row A H) (hnd : (L0.map (·.id)).Nodup) : ((call c focused n L0 P).1.map (·.id)).Nodup := by
  unfold call
  split
  · exact hnd
  · rename_i M hM
    exact canon_nodup hr _ n M (mergeIn_nodup (P := { P with id := freshId L0 }) hnd
      (freshId_not_mem L0) hM)

/-- Theorem (i), CURRENT form: a call keeps invariant F. -/
theorem call_fixpoint_full {c : Cfg A H} (n : Nat) {L0 : List (Row A H)} (P : Row A H)
    (hF : Fixpoint c L0) (hx : ∀ M, exits c n M) : Fixpoint c (call c false n L0 P).1 := by
  unfold call
  split
  · exact hF
  · rename_i M _
    exact exit_fixpoint c n M (hx M)

/-- Theorem (i), focused form: a call keeps invariant F (and one row per slot). -/
theorem call_fixpoint {c : Cfg A H} (hl : Laws c) (n : Nat) {L0 : List (Row A H)} (P : Row A H)
    (hF : Fixpoint c L0) (hnd : (L0.map (·.id)).Nodup) (hx : ∀ M, exits c n M) :
    Fixpoint c (call c true n L0 P).1 := by
  rw [call_eq hl n P (fixpoint_canonical hF hnd)]
  exact call_fixpoint_full n P hF hx

/-- A run of calls: the final lane and the fresh parts of each call. -/
def run (c : Cfg A H) (focused : Bool) (n : Nat) :
    List (Row A H) → List (Row A H) → List (Row A H) × List (List (Row A H))
  | L, [] => (L, [])
  | L, P :: Ps =>
    let r := call c focused n L P
    let rest := run c focused n r.1 Ps
    (rest.1, r.2 :: rest.2)

theorem empty_fixpoint {c : Cfg A H} (hr : RulesOk c) : Fixpoint c [] :=
  ⟨hr.nil, rfl⟩

theorem run_eq_from {c : Cfg A H} (hl : Laws c) (hr : RulesOk c) (n : Nat) (hx : ∀ M, exits c n M) :
    ∀ (Ps : List (Row A H)) (L : List (Row A H)), Fixpoint c L → (L.map (·.id)).Nodup →
      run c true n L Ps = run c false n L Ps
  | [], _, _, _ => rfl
  | P :: Ps, L, hF, hnd => by
    have heq := call_eq hl n P (fixpoint_canonical hF hnd)
    have hF' := call_fixpoint_full n P hF hx
    have hnd' := call_nodup hr false n P hnd
    simp only [run, heq, run_eq_from hl hr n hx Ps _ hF' hnd']

/-- From the empty lane, every sequence of packets gives the same lanes and fresh parts. -/
theorem run_eq {c : Cfg A H} (hl : Laws c) (hr : RulesOk c) (n : Nat) (hx : ∀ M, exits c n M)
    (Ps : List (Row A H)) : run c true n [] Ps = run c false n [] Ps :=
  run_eq_from hl hr n hx Ps [] (empty_fixpoint hr) List.nodup_nil

/-! ### Work: the focused pass tests fewer atoms -/

/-- The atoms that one pass tests (one subtraction per tested atom and stored row). -/
def tested (F : Path → Bool) (L : List (Row A H)) : Nat :=
  (L.map (fun r => (r.pos.filter (fun x => F x.1)).length)).sum

theorem tested_le (F : Path → Bool) (L : List (Row A H)) : tested F L ≤ tested full L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons r L ih =>
    simp only [tested, List.map_cons, List.sum_cons] at ih ⊢
    have h1 : (r.pos.filter (fun x => F x.1)).length ≤ (r.pos.filter (fun x => full x.1)).length := by
      have : r.pos.filter (fun x => full x.1) = r.pos := List.filter_eq_self.mpr (fun _ _ => rfl)
      rw [this]
      exact List.length_filter_le _ _
    exact Nat.add_le_add h1 ih

instance (c : Cfg A H) (L : List (Row A H)) : Decidable (Fixpoint c L) := by
  unfold Fixpoint; infer_instance

/-! ### The concrete instance `K`: the Kotlin rules on exact and any marks

  A mark of a `TaintLeaves` leaf is `.ex m` (in `exact`) or `.an m` (in `any`). A header is the
  `sameHeader` triple (tail, kind, exclusion; Groups.kt:298-299); `[]` is `ExclusionSet.Empty`. -/

inductive Atom where
  | ex (m : Nat)
  | an (m : Nat)
deriving DecidableEq, Repr

inductive Tl where
  | star | any | anyTaint
deriving DecidableEq, Repr

inductive Kd where
  | ro | wo | rw
deriving DecidableEq, Repr

structure Hdr where
  tail : Tl
  kind : Kd
  excl : List Nat
deriving DecidableEq, Repr

def Atom.isAny : Atom → Bool
  | .an _ => true
  | .ex _ => false

/-- `ExclusionSet.admits(first)` (Facts.kt:76, :89). -/
def admitsE (e : List Nat) (f : Nat) : Bool := !(e.contains f)
/-- `ExclusionSet.isSubsetOf` (Facts.kt:79, :94-95). -/
def subsetE (a b : List Nat) : Bool := a.all (fun x => b.contains x)
/-- The cover of a stored node reaches a strict descendant through its first step only
    (`subtract`, TrieOps.kt:450-457: `if (admits(accessor)) next else key.above`). -/
def stepBelow (e : List Nat) (q p : Path) : Bool := q.isPrefixOf p && admitsE e (p.getD q.length 0)

def kMay (h : Hdr) : Bool := decide (h.tail = .any) && decide (h.kind = .rw)
def kKinded (h : Hdr) : Bool := decide (h.tail = .any) && !decide (h.kind = .rw)
def kStar (h : Hdr) : Bool := decide (h.tail = .star)
def kCoversAny (hs ht : Hdr) : Bool := kMay hs || (decide (hs.tail = ht.tail) && decide (hs.kind = ht.kind))
def kAtAny (hs ht : Hdr) : Bool := kCoversAny hs ht && (kMay hs || subsetE hs.excl ht.excl)

/-- `at` of `subtractSubsumed` (Groups.kt:445-446). -/
def kAt (hs ht : Hdr) : Atom → Atom → Bool
  | .ex m, .ex k => decide (m = k)
  | .an m, .ex k => kMay hs && decide (m = k)
  | .an m, .an k => kAtAny hs ht && decide (m = k)
  | .ex _, .an _ => false

/-- `below` of `subtractSubsumed` (Groups.kt:447-448). -/
def kBelow (hs ht : Hdr) : Atom → Atom → Bool
  | .an m, .ex k => kMay hs && decide (m = k)
  | .an m, .an k => kCoversAny hs ht && !kStar hs && !kKinded hs && decide (m = k)
  | .ex _, _ => false

def kCov (hs : Hdr) (q : Path) (a : Atom) (ht : Hdr) (p : Path) (b : Atom) : Bool :=
  if q = p then kAt hs ht a b else if stepBelow hs.excl q p then kBelow hs ht a b else false

/-- The compaction `subtract(T, T)` (Groups.kt:334-339); `may` is the ANY tail. -/
def kDomAt (h : Hdr) : Atom → Atom → Bool
  | .an m, .ex k => decide (h.tail = .any) && decide (m = k)
  | _, _ => false

def kDomBelow (h : Hdr) : Atom → Atom → Bool
  | .an m, .ex k => decide (h.tail = .any) && decide (m = k)
  | .an m, .an k => decide (m = k)
  | .ex _, _ => false

def kDom (h : Hdr) (q : Path) (a : Atom) (p : Path) (b : Atom) : Bool :=
  if q = p then kDomAt h a b else if stepBelow h.excl q p then kDomBelow h a b else false

/-- C2T (Groups.kt:334). -/
def kElig (h : Hdr) : Bool := (decide (h.tail = .any) && decide (h.kind = .rw)) || decide (h.tail = .anyTaint)

/-- The header of a tree without any marks (`admittedTree`, Groups.kt:251-254). -/
def hNone : Hdr := ⟨.anyTaint, .rw, []⟩

def kNorm (h : Hdr) (ps : List (Path × Atom)) : Hdr := if ps.any (fun x => x.2.isAny) then h else hNone

/-- `mergeEqualHeaders` (Groups.kt:354-362), the only rule step of the examples. -/
def kRules : List (Row Atom Hdr) → Option (List (Row Atom Hdr))
  | [] => none
  | r :: rest =>
    match rest.find? (fun s => decide (s.hdr = r.hdr)) with
    | some s => some (⟨r.id, r.hdr, r.pos ++ s.pos.filter (fun x => !(decide (x ∈ r.pos)))⟩ ::
        rest.filter (fun t => t.id != s.id))
    | none => (kRules rest).map (r :: ·)

def K : Cfg Atom Hdr := ⟨Atom.isAny, kCov, kDom, kElig, kNorm, fun a b => decide (a = b), kRules⟩

theorem stepBelow_prefix {e : List Nat} {q p : Path} (h : stepBelow e q p = true) : q <+: p := by
  unfold stepBelow at h
  simp only [Bool.and_eq_true] at h
  exact List.isPrefixOf_iff_prefix.mp h.1

/-- The Kotlin rules satisfy the seven laws. -/
theorem laws_K : Laws K where
  cov_prefix := by
    intro hs q a ht p b h
    simp only [K, kCov] at h
    split at h
    · rename_i he; subst he; exact List.prefix_refl _
    · split at h
      · rename_i hs'; exact stepBelow_prefix hs'
      · cases h
  cov_below_any := by
    intro hs q a ht p b h hne
    simp only [K, kCov, if_neg hne] at h
    split at h
    · cases a with
      | ex m => cases b <;> simp [kBelow] at h
      | an m => rfl
    · cases h
  dom_prefix := by
    intro hd q a p b h
    simp only [K, kDom] at h
    split at h
    · rename_i he; subst he; exact List.prefix_refl _
    · split at h
      · rename_i hs'; exact stepBelow_prefix hs'
      · cases h
  dom_any := by
    intro hd q a p b h
    simp only [K, kDom] at h
    cases a with
    | an m => rfl
    | ex m =>
      split at h
      · cases b <;> simp [kDomAt] at h
      · split at h
        · cases b <;> simp [kDomBelow] at h
        · cases h
  cov_stored_hdr := by
    intro hs hs' q a ht p b ha
    cases a with
    | an m => simp [K, Atom.isAny] at ha
    | ex m =>
      simp only [K, kCov]
      cases b <;> simp [kAt, kBelow]
  cov_target_hdr := by
    intro hs q a ht ht' p b hb
    cases b with
    | an k => simp [K, Atom.isAny] at hb
    | ex k =>
      simp only [K, kCov]
      cases a <;> simp [kAt, kBelow]
  norm_keep := by
    intro h ps hp
    simp only [K, kNorm] at hp ⊢
    rw [if_pos hp]

/-! ### Principal examples (fields f = 1, g = 2, h = 3, k = 4; marks 7, 8, 9) -/

def hRW : Hdr := ⟨.any, .rw, []⟩
def hRO : Hdr := ⟨.any, .ro, []⟩

/-- E1. An exact packet `x.f.g` (mark 7) below an old `[any]` leaf `x.f.*` (mark 7). -/
def e1L0 : List (Row Atom Hdr) := [⟨1, hRW, [([1], .an 7), ([3, 4], .an 8)]⟩]
def e1P : Row Atom Hdr := ⟨0, hNone, [([1, 2], .ex 7)]⟩
example : Fixpoint K e1L0 := by decide
example : call K false 4 e1L0 e1P = (e1L0, []) := by decide
example : call K true 4 e1L0 e1P = (e1L0, []) := by decide
/-- The first pass tests 3 atoms in CURRENT and 2 in the focused form (`x.h.k` is off the focus). -/
example : tested full (e1L0 ++ [⟨2, hNone, e1P.pos⟩]) = 3 ∧
    tested (focusOf K e1P.pos) (e1L0 ++ [⟨2, hNone, e1P.pos⟩]) = 2 := by decide

/-- E2. An `[any]` packet `x.f.*` (mark 7) above old exact leaves `x.f.g` (7) and `x.h` (8). -/
def e2L0 : List (Row Atom Hdr) := [⟨1, hNone, [([1, 2], .ex 7), ([3], .ex 8)]⟩]
def e2P : Row Atom Hdr := ⟨0, hRW, [([1], .an 7)]⟩
example : Fixpoint K e2L0 := by decide
example : call K false 4 e2L0 e2P =
    ([⟨1, hNone, [([3], .ex 8)]⟩, ⟨2, hRW, [([1], .an 7)]⟩], [⟨2, hRW, [([1], .an 7)]⟩]) := by decide
example : call K true 4 e2L0 e2P = call K false 4 e2L0 e2P := by decide
/-- Below the `[any]` leaf the focus is the full subtree; `x.h` stays off it. -/
example : focusOf K e2P.pos [1, 2, 5] = true ∧ focusOf K e2P.pos [3] = false := by decide
/-- The first pass tests 3 atoms in CURRENT and 2 in the focused form (`x.h` is off the focus). -/
example : tested full (e2L0 ++ [⟨2, hRW, e2P.pos⟩]) = 3 ∧
    tested (focusOf K e2P.pos) (e2L0 ++ [⟨2, hRW, e2P.pos⟩]) = 2 := by decide

/-- E3. A rule step. The `[any]` RW packet `x.f.*` (7) removes the only any mark of the RO row; the
    RO row gets the header of an exact row; `mergeEqualHeaders` fires; the focus widens. -/
def e3L0 : List (Row Atom Hdr) := [⟨1, hNone, [([3], .ex 9)]⟩, ⟨2, hRO, [([1], .an 7), ([2], .ex 8)]⟩]
def e3P : Row Atom Hdr := ⟨0, hRW, [([1], .an 7)]⟩
example : Fixpoint K e3L0 := by decide
/-- After the first focused pass a rule step applies (the widening). -/
example : (K.rules (pass K (focusOf K e3P.pos) (e3L0 ++ [⟨3, hRW, e3P.pos⟩])).1).isSome = true := by decide
example : call K false 4 e3L0 e3P =
    ([⟨1, hNone, [([3], .ex 9), ([2], .ex 8)]⟩, ⟨3, hRW, [([1], .an 7)]⟩],
     [⟨1, hNone, [([2], .ex 8)]⟩, ⟨3, hRW, [([1], .an 7)]⟩]) := by decide
example : call K true 4 e3L0 e3P = call K false 4 e3L0 e3P := by decide
/-- The first pass tests 4 atoms in CURRENT and 2 in the focused form. -/
example : tested full (e3L0 ++ [⟨3, hRW, e3P.pos⟩]) = 4 ∧
    tested (focusOf K e3P.pos) (e3L0 ++ [⟨3, hRW, e3P.pos⟩]) = 2 := by decide

/-- E4 (the gap). A stored lane that is not a fixpoint: `x.f.*` and `x.f.g.*` (both mark 7) in one
    RW `[any]` row. This is the state that `DiagonalRelations.addAll` can restore through
    `restoreCurrent` when `addDiagonal` stored a geometry that is not compact. The packet `x.h.*`
    merges into the row. CURRENT compacts `x.f.g.*` away; the focused form keeps it. The fresh
    parts are equal. -/
def e4L0 : List (Row Atom Hdr) := [⟨1, hRW, [([1], .an 7), ([1, 2], .an 7)]⟩]
def e4P : Row Atom Hdr := ⟨0, hRW, [([3], .an 7)]⟩
example : ¬ Fixpoint K e4L0 := by decide
example : call K false 4 e4L0 e4P =
    ([⟨1, hRW, [([1], .an 7), ([3], .an 7)]⟩], [⟨1, hRW, [([3], .an 7)]⟩]) := by decide
example : call K true 4 e4L0 e4P =
    ([⟨1, hRW, [([1], .an 7), ([1, 2], .an 7), ([3], .an 7)]⟩], [⟨1, hRW, [([3], .an 7)]⟩]) := by decide
/-- The first pass tests 3 atoms in CURRENT and 1 in the focused form. -/
example : tested full ([⟨1, hRW, [([1], .an 7), ([1, 2], .an 7), ([3], .an 7)]⟩] : List (Row Atom Hdr)) = 3 ∧
    tested (focusOf K e4P.pos) ([⟨1, hRW, [([1], .an 7), ([1, 2], .an 7), ([3], .an 7)]⟩] : List (Row Atom Hdr)) = 1 := by decide
theorem e4_gap : (call K true 4 e4L0 e4P).1 ≠ (call K false 4 e4L0 e4P).1 ∧
    (call K true 4 e4L0 e4P).2 = (call K false 4 e4L0 e4P).2 ∧
    ¬ Fixpoint K (call K true 4 e4L0 e4P).1 := by decide

/-- A run from the empty lane (E2 then E1 then E3 packets): both forms agree at every call. -/
example : run K true 6 [] [e2P, e1P, e3P, ⟨0, hRO, [([2], .an 8)]⟩] =
    run K false 6 [] [e2P, e1P, e3P, ⟨0, hRO, [([2], .an 8)]⟩] := by decide

/-! ### Axioms -/

#print axioms inv_shrink
#print axioms inv_merge
#print axioms pass_eq
#print axioms canon_eq
#print axioms canon_widen
#print axioms call_eq
#print axioms exit_fixpoint
#print axioms fixpoint_canonical
#print axioms call_fixpoint
#print axioms call_nodup
#print axioms run_eq
#print axioms tested_le
#print axioms laws_K
#print axioms focus_up
#print axioms e4_gap

end ApSpec.FocusedTaintGroup
