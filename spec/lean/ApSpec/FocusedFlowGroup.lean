/-
  ApSpec.FocusedFlowGroup — Q4 of docs/design/bidirectional-next-iteration-sapp-20261218.md: the focused
  `FlowGroup.addAll` (ap/Groups.kt). An exact optimization of the P3 form (ApSpec.FlowGroupIncremental,
  ApSpec.FlowGroupIncrementalImpl). NOT BUILT; this module is the design proof.

  Model. The row model of `ApSpec.FlowGroupInc`: a row is (id, header, positions). A FLOW trie with a
  Boolean leaf is the set of its leaf paths (`TrieNode` equality is structural, `ap/Trie.kt:79-101`), so a
  row is its header and its set of positions. `covAt` (`subtractSubsumed`) and `dom` (`compactPacket`) are
  the pointwise relations of the P3 model.

  The stored list `S` satisfies invariant F (`Stored`): `pass S = S`, the MUST merge, the kind join and the
  promotion find nothing, the headers are unique and the row objects are distinct (`WF`).

  New part. For a list `L` of the call, a position `p` of a row `x` is OLD when a row of `S` with the
  header of `x` has `p`; else `p` is NEW. NEW is by header, not by position: a position that moves to
  another header in `insert` (`Groups.kt:39-56`) or in `kindJoin` is NEW under its new header.

  Focus. `Focus.fresh` holds (a superset of) the NEW positions of every row; `Focus.wide` holds (a superset
  of) the NEW positions of the rows with a header that covers below (`widen`: an `rw` `[any]` row or an
  `[any-taint]` row). The call collects both from the return values of `insert` (`addF`). A position `p`
  is VISIBLE (`vis`) when it is in `fresh` or strictly below a position of `wide`.

  Theorems.
    * `vis_sound`: under F and `Inv`, an invisible position is not dominated in its row and no other row
      covers it. So the focused compaction and subsumption equal the full ones (`passFoc_eq`), also for
      a walk that visits a superset of the visible positions (`passFoc_superset`).
    * `claimA_stored_pair`: two objects of the stored list have no common position (claim (a)).
    * `kj_sound`, `commonFoc_eq`: under F and `Inv`, a common position of two rows that `kindJoin` pairs
      is in `fresh` (claim (b): the NEW part of one row against the whole other row). So the focused
      kind join finds the same pair and the same common part (`kjFind_foc_eq`).
    * `loopFoc_eq`: the focused loop gives the P3 list (`loopInc`), and `Inv` holds for its focus.
    * `deltaFoc_eq`: the new parts read on the focus equal the P3 new parts (`delta`).
    * `callFoc_eq`, `callFoc_native`: the focused call gives the P3 call and the native call (stored list
      and returned new parts) on every stored list that satisfies F.
    * `callFoc_stored`, `stored_empty`, `runFoc_eq`: F is kept; from the empty store every call of a
      sequence gives the native result.
    * `insertFirst_eq` (I1, optional): `insert` can remove the positions of the row with its header before
      the cover scan; the rest is equal.
    * Concrete headers (`Concrete`): the laws `covLaw`, `domLaw`, `covRefl` of the Groups.kt relations;
      the principal examples E1-E6 (`decide`), with the refuted readings `focus_must_widen_cover`,
      `focus_must_widen_compact`, `claimA_p3_clean_refuted`, `claimB_both_new_refuted`,
      `claimB_last_iteration_refuted`, `header_change_is_new`, `claimC_anyTaint_widens`.

  Constructive: no `sorry`, no axiom, no `Classical`; only `propext` and `Quot.sound` occur.
-/
import ApSpec.FlowGroupIncrementalImpl

namespace ApSpec.FocusedFlowGroup

open ApSpec.FlowGroupInc ApSpec.FlowGroupImpl

set_option linter.unusedSectionVars false

/-! ## 1. Notation: focus, new part, invariants -/

section Generic

variable {Pos H G : Type} [DecidableEq Pos] [DecidableEq H] [DecidableEq G]
variable (covAt : H → Pos → H → Pos → Bool) (dom : H → Pos → Pos → Bool)
-- `below q p`: `q` is a strict prefix of `p`.
variable (below : Pos → Pos → Bool)
-- `widen h`: a row with header `h` covers positions below its leaves (`rw` `[any]` or `[any-taint]`).
variable (widen : H → Bool)

/-- The focus of one call. -/
structure Focus (Pos : Type) where
  fresh : List Pos
  wide : List Pos

/-- A visible position: in `fresh`, or strictly below a position of `wide`. -/
def vis (F : Focus Pos) (p : Pos) : Bool := decide (p ∈ F.fresh) || F.wide.any (fun w => below w p)

/-- `p` is OLD under header `h`: the row of `S` with header `h` has `p`. -/
def Old (S : List (Row Pos H)) (h : H) (p : Pos) : Prop := ∃ y ∈ S, y.hdr = h ∧ p ∈ y.pos

/-- Every NEW position of a row of `L` is in the focus. -/
def Inv (S L : List (Row Pos H)) (F : Focus Pos) : Prop :=
  ∀ x ∈ L, ∀ p ∈ x.pos, Old S x.hdr p ∨ (p ∈ F.fresh ∧ (widen x.hdr = true → p ∈ F.wide))

/-- Unique headers (rule U: `insert` merges equal headers, Groups.kt:25-37) and distinct row objects. -/
def WF (L : List (Row Pos H)) : Prop := (L.map (·.hdr)).Nodup ∧ (L.map (·.id)).Nodup

/-- Add the deltas `D` that `insert` returned to the focus. -/
def addF (F : Focus Pos) (D : List (Row Pos H)) : Focus Pos :=
  ⟨F.fresh ++ D.flatMap (·.pos), F.wide ++ (D.filter (fun d => widen d.hdr)).flatMap (·.pos)⟩

/-- The empty focus. -/
def F0 : Focus Pos := ⟨[], []⟩

/-- A list transition: each position of `L'` is at its header in `L` or in a delta with its header. -/
def Step (L L' D : List (Row Pos H)) : Prop :=
  ∀ x ∈ L', ∀ p ∈ x.pos, (∃ y ∈ L, y.hdr = x.hdr ∧ p ∈ y.pos) ∨ (∃ d ∈ D, d.hdr = x.hdr ∧ p ∈ d.pos)

/-! ### List helpers -/

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, hn, a, b, ha, hb, hf => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hx, hn⟩ := hn
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b, hb', hf.symm⟩) hx
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (List.mem_map.mpr ⟨a, ha', hf⟩) hx
      · exact nodup_map_inj f hn ha' hb' hf

theorem nodup_idx {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ (i j : Nat) (a b : α), l[i]? = some a → l[j]? = some b →
      f a = f b → i = j
  | [], _, i, _, a, _, ha, _, _ => by simp at ha
  | x :: xs, hn, i, j, a, b, ha, hb, hf => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hx, hn⟩ := hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        rw [List.getElem?_cons_succ] at hb
        subst ha
        exact hx (List.mem_map.mpr ⟨b, List.mem_of_getElem? hb, hf.symm⟩)
    | succ i =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        rw [List.getElem?_cons_succ] at ha
        subst hb
        exact hx (List.mem_map.mpr ⟨a, List.mem_of_getElem? ha, hf⟩)
      | succ j =>
        rw [List.getElem?_cons_succ] at ha hb
        rw [nodup_idx f xs hn i j a b ha hb hf]

theorem findSome_congr {α β : Type} (f g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h x (List.mem_cons_self ..),
      findSome_congr f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A `filterMap` that keeps a key gives a sub-list of the keys. -/
theorem filterMap_keys_sublist {α κ : Type} (f : α → Option α) (k : α → κ)
    (hf : ∀ a a', f a = some a' → k a' = k a) :
    ∀ (l : List α), ((l.filterMap f).map k).Sublist (l.map k)
  | [] => List.nil_sublist _
  | x :: xs => by
    rw [List.filterMap_cons]
    have ih := filterMap_keys_sublist f k hf xs
    cases hx : f x with
    | none => exact List.Sublist.cons _ ih
    | some y =>
      simp only [List.map_cons]
      rw [hf x y hx]
      exact List.Sublist.cons_cons _ ih

/-! ### Invariant F of the stored list -/

/-- A row of a pass fixpoint is clean. -/
theorem clean_of_fix {S : List (Row Pos H)} (hS : pass covAt dom S = S) {r : Row Pos H} (hr : r ∈ S) :
    Clean covAt dom S r := by
  have h : r ∈ pass covAt dom S := by rw [hS]; exact hr
  have hc := pass_out_clean covAt dom h
  rw [hS] at hc
  exact hc

/-- Inv holds for the stored list itself, with the empty focus. -/
theorem inv_self (S : List (Row Pos H)) : Inv widen S S F0 :=
  fun x hx _ hp => Or.inl ⟨x, hx, rfl, hp⟩

/-- A transition keeps Inv when the focus gets its deltas. -/
theorem inv_step {S L L' D : List (Row Pos H)} {F : Focus Pos} (hI : Inv widen S L F)
    (hs : Step L L' D) : Inv widen S L' (addF widen F D) := by
  intro x hx p hp
  rcases hs x hx p hp with ⟨y, hy, hyh, hpy⟩ | ⟨d, hd, hdh, hpd⟩
  · rcases hI y hy p hpy with ⟨y0, hy0, hy0h, hp0⟩ | ⟨hf, hw⟩
    · exact Or.inl ⟨y0, hy0, by rw [hy0h, hyh], hp0⟩
    · refine Or.inr ⟨List.mem_append_left _ hf, fun hwx => List.mem_append_left _ (hw ?_)⟩
      rw [hyh]; exact hwx
  · refine Or.inr ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, hpd⟩), fun hwx => ?_⟩
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, ?_, hpd⟩)
    exact List.mem_filter.mpr ⟨hd, by rw [hdh]; exact hwx⟩

/-- Composition of a transition without deltas and a transition with deltas. -/
theorem step_trans {A B C D : List (Row Pos H)} (h1 : Step A B []) (h2 : Step B C D) : Step A C D := by
  intro x hx p hp
  rcases h2 x hx p hp with ⟨y, hy, hyh, hpy⟩ | hd
  · rcases h1 y hy p hpy with ⟨z, hz, hzh, hpz⟩ | ⟨d, hd, _⟩
    · exact Or.inl ⟨z, hz, by rw [hzh, hyh], hpz⟩
    · exact absurd hd List.not_mem_nil
  · exact Or.inr hd

/-! ## 2. Focus soundness: an invisible position cannot change -/

/-- The law of `subtractSubsumed` (Groups.kt:218-241): a stored leaf covers the equal position, or a
    position strictly below it, and the second only for a header that covers below. -/
def CovLaw : Prop := ∀ hs q ht p, covAt hs q ht p = true → q = p ∨ (below q p = true ∧ widen hs = true)

/-- The law of `compactPacket` (Groups.kt:197-216): a leaf of the row dominates only positions strictly
    below it, and only in an `rw` `[any]` row or an `[any-taint]` row. -/
def DomLaw : Prop := ∀ h q p, dom h q p = true → below q p = true ∧ widen h = true

/-- Focus soundness. Under F (`pass S = S`, `WF S`), `WF L` and `Inv`, an invisible position of a row of
    `L` is not dominated in its row, and no other row of `L` covers it. -/
theorem vis_sound (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen)
    {S L : List (Row Pos H)} {F : Focus Pos}
    (hS : pass covAt dom S = S) (hWS : WF S) (hWL : WF L) (hI : Inv widen S L F)
    {r : Row Pos H} (hr : r ∈ L) {p : Pos} (hp : p ∈ r.pos) (hv : vis below F p = false) :
    r.pos.any (fun q => dom r.hdr q p) = false ∧ coveredBy covAt L r p = false := by
  simp only [vis, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hv
  obtain ⟨hpf, hpw⟩ := hv
  -- p is OLD in r
  obtain ⟨r0, hr0, hr0h, hp0⟩ : Old S r.hdr p := by
    rcases hI r hr p hp with h | ⟨h, _⟩
    · exact h
    · exact absurd h hpf
  obtain ⟨hcomp, hcov⟩ := clean_of_fix covAt dom hS hr0
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hdq
    obtain ⟨hbq, hwr⟩ := hD _ _ _ hdq
    rcases hI r hr q hq with ⟨r1, hr1, hr1h, hq1⟩ | ⟨_, hw⟩
    · have he : r1 = r0 := nodup_map_inj (·.hdr) hWS.1 hr1 hr0 (by show r1.hdr = r0.hdr; rw [hr1h, hr0h])
      subst he
      have hpc : p ∈ (compact dom r1).pos := by rw [hcomp]; exact hp0
      simp only [compact, List.mem_filter, Bool.not_eq_true', List.any_eq_false] at hpc
      exact hpc.2 q hq1 (by rw [hr1h]; exact hdq)
    · exact hpw q (hw hwr) hbq
  · unfold coveredBy
    rw [List.any_eq_false]
    intro s hs hsc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsc
    obtain ⟨hid, hcs⟩ := hsc
    unfold covers at hcs
    rw [List.any_eq_true] at hcs
    obtain ⟨q, hq, hcq⟩ := hcs
    rcases hI s hs q hq with ⟨s0, hs0, hs0h, hq0⟩ | ⟨hqf, hqw⟩
    · -- both OLD: S would not be clean
      have hne : s.hdr ≠ r.hdr := fun he =>
        hid (by rw [nodup_map_inj (·.hdr) hWL.1 hs hr he])
      have hne0 : s0.id ≠ r0.id := fun he => by
        have := nodup_map_inj (·.id) hWS.2 hs0 hr0 he
        subst this
        exact hne (by rw [← hs0h, ← hr0h])
      have hc := hcov p hp0
      unfold coveredBy at hc
      rw [List.any_eq_false] at hc
      apply hc s0 hs0
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨hne0, ?_⟩
      unfold covers
      rw [List.any_eq_true]
      exact ⟨q, hq0, by rw [hs0h, hr0h]; exact hcq⟩
    · rcases hC _ _ _ _ hcq with he | ⟨hbq, hws⟩
      · subst he; exact hpf hqf
      · exact hpw q (hqw hws) hbq

/-! ## 3. The focused pass -/

/-- One row of the focused pass with the guard `g` (the positions that the walk visits). A clean row (P3)
    loses the guarded positions that a dirty row covers; a dirty row loses the guarded positions that its
    own leaves dominate (`compactPacket`) or that another row covers. A position outside the guard stays
    without a walk. The design uses `g = vis F`; the trie walk visits a superset (`passFoc_superset`). -/
def passRowFoc (g : Pos → Bool) (L : List (Row Pos H)) (clean : Row Pos H → Bool) (r : Row Pos H) :
    Option (Row Pos H) :=
  if clean r then
    let ps := r.pos.filter (fun p => !(g p && (L.filter (fun s => !clean s)).any
      (fun s => s.id != r.id && covers covAt s r.hdr p)))
    if ps.isEmpty then none else some ⟨r.id, r.hdr, ps⟩
  else
    let ps := (r.pos.filter (fun p => !(g p && r.pos.any (fun q => dom r.hdr q p)))).filter
      (fun p => !(g p && coveredBy covAt L r p))
    if ps.isEmpty then none else some ⟨r.id, r.hdr, ps⟩

def passFoc (g : Pos → Bool) (L : List (Row Pos H)) (clean : Row Pos H → Bool) : List (Row Pos H) :=
  L.filterMap (passRowFoc covAt dom g L clean)

/-- The positions of `r` outside the guard cannot change. -/
def Stable (g : Pos → Bool) (L : List (Row Pos H)) (r : Row Pos H) : Prop :=
  ∀ p ∈ r.pos, g p = false →
    r.pos.any (fun q => dom r.hdr q p) = false ∧ coveredBy covAt L r p = false

theorem passRowFoc_eq (g : Pos → Bool) (L : List (Row Pos H)) (clean : Row Pos H → Bool) (r : Row Pos H)
    (hst : Stable covAt dom g L r) :
    passRowFoc covAt dom g L clean r = passRowInc covAt dom L clean r := by
  unfold passRowFoc passRowInc
  split
  · have hf : r.pos.filter (fun p => !(g p && (L.filter (fun s => !clean s)).any
          (fun s => s.id != r.id && covers covAt s r.hdr p)))
        = r.pos.filter (fun p => !((L.filter (fun s => !clean s)).any
          (fun s => s.id != r.id && covers covAt s r.hdr p))) := by
      apply List.filter_congr
      intro p hp
      cases hv : g p
      · have hc := (hst p hp hv).2
        have hsub : (L.filter (fun s => !clean s)).any (fun s => s.id != r.id && covers covAt s r.hdr p)
            = false := by
          cases h2 : (L.filter (fun s => !clean s)).any (fun s => s.id != r.id && covers covAt s r.hdr p)
          · rfl
          · have := any_mono _ _ _ (fun x hx => (List.mem_filter.mp hx).1) h2
            unfold coveredBy at hc
            rw [hc] at this; cases this
        rw [hsub]; rfl
      · rfl
    simp only []
    rw [hf]
  · unfold passRow compact
    simp only []
    have h1 : r.pos.filter (fun p => !(g p && r.pos.any (fun q => dom r.hdr q p)))
        = r.pos.filter (fun p => !(r.pos.any (fun q => dom r.hdr q p))) := by
      apply List.filter_congr
      intro p hp
      cases hv : g p
      · rw [(hst p hp hv).1]; rfl
      · rfl
    rw [h1]
    have h2 : (r.pos.filter (fun p => !(r.pos.any (fun q => dom r.hdr q p)))).filter
          (fun p => !(g p && coveredBy covAt L r p))
        = (r.pos.filter (fun p => !(r.pos.any (fun q => dom r.hdr q p)))).filter
          (fun p => !(coveredBy covAt L r p)) := by
      apply List.filter_congr
      intro p hp
      have hp' : p ∈ r.pos := (List.mem_filter.mp hp).1
      cases hv : g p
      · rw [(hst p hp' hv).2]; rfl
      · rfl
    rw [h2]

/-- The focused pass equals the P3 pass when every row is stable. -/
theorem passFoc_eq (g : Pos → Bool) (L : List (Row Pos H)) (clean : Row Pos H → Bool)
    (hst : ∀ r ∈ L, Stable covAt dom g L r) :
    passFoc covAt dom g L clean = passInc covAt dom L clean := by
  unfold passFoc passInc
  exact filterMap_congr' _ _ L (fun r hr => passRowFoc_eq covAt dom g L clean r (hst r hr))

/-- What a row of the P3 pass is made of. -/
theorem mem_passInc {L : List (Row Pos H)} {clean : Row Pos H → Bool} {r' : Row Pos H}
    (h : r' ∈ passInc covAt dom L clean) :
    ∃ r ∈ L, r'.id = r.id ∧ r'.hdr = r.hdr ∧ ∀ p ∈ r'.pos, p ∈ r.pos := by
  unfold passInc at h
  rw [List.mem_filterMap] at h
  obtain ⟨r, hr, hf⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold passRowInc at hf
  split at hf
  · simp only [] at hf
    split at hf
    · cases hf
    · cases hf
      exact ⟨rfl, rfl, fun p hp => (List.mem_filter.mp hp).1⟩
  · unfold passRow compact at hf
    simp only [] at hf
    split at hf
    · cases hf
    · cases hf
      exact ⟨rfl, rfl, fun p hp => (List.mem_filter.mp (List.mem_filter.mp hp).1).1⟩

theorem passRowInc_keys {L : List (Row Pos H)} {clean : Row Pos H → Bool} (r r' : Row Pos H)
    (h : passRowInc covAt dom L clean r = some r') : r'.id = r.id ∧ r'.hdr = r.hdr := by
  unfold passRowInc at h
  split at h
  · simp only [] at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  · unfold passRow compact at h
    simp only [] at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

theorem step_passInc (L : List (Row Pos H)) (clean : Row Pos H → Bool) :
    Step L (passInc covAt dom L clean) [] := by
  intro x hx p hp
  obtain ⟨r, hr, _, hh, hpos⟩ := mem_passInc covAt dom hx
  exact Or.inl ⟨r, hr, hh.symm, hpos p hp⟩

theorem wf_passInc {L : List (Row Pos H)} (clean : Row Pos H → Bool) (hW : WF L) :
    WF (passInc covAt dom L clean) := by
  unfold WF passInc
  refine ⟨List.Nodup.sublist (filterMap_keys_sublist _ (·.hdr)
      (fun a a' h => (passRowInc_keys covAt dom a a' h).2) L) hW.1,
    List.Nodup.sublist (filterMap_keys_sublist _ (·.id)
      (fun a a' h => (passRowInc_keys covAt dom a a' h).1) L) hW.2⟩

/-! ## 4. The kind join -/

-- `kj ha hb`: `kindJoin` pairs two rows with these headers (Groups.kt:156-157: both `[any]`, not both `rw`).
variable (kj : H → H → Bool)
-- `jh ha hb`: the header of the joined row (Groups.kt:160-161: `[any]`, E = ∅, the intersection of the mark
-- exclusions, the join of the kinds).
variable (jh : H → H → H)

/-- The common part of two rows (Groups.kt:158-159: `a.root − (a.root − b.root)`). -/
def common (a b : Row Pos H) : List Pos := a.pos.filter (fun p => decide (p ∈ b.pos))

/-- NEW: the common part on the focus only (a walk of `fresh`, `a` and `b` together). -/
def commonFoc (F : Focus Pos) (a b : Row Pos H) : List Pos :=
  a.pos.filter (fun p => decide (p ∈ F.fresh) && decide (p ∈ b.pos))

/-- The pairs of `kindJoin` in its order (Groups.kt:153: `for i, for j`). -/
def pairs (n : Nat) : List (Nat × Nat) := (List.range n).flatMap (fun i => (List.range n).map (fun j => (i, j)))

/-- A pair that `kindJoin` found: the indices, the rows and the common part. -/
structure Hit (Pos H : Type) where
  i : Nat
  j : Nat
  a : Row Pos H
  b : Row Pos H
  c : List Pos
deriving DecidableEq

/-- One pair of `kindJoin` (Groups.kt:154-159). -/
def kjAt (comm : Row Pos H → Row Pos H → List Pos) (L : List (Row Pos H)) (ij : Nat × Nat) :
    Option (Hit Pos H) :=
  if ij.1 = ij.2 then none else
  match L[ij.1]?, L[ij.2]? with
  | some a, some b =>
    if kj a.hdr b.hdr then
      (let c := comm a b
       if c.isEmpty then none else some ⟨ij.1, ij.2, a, b, c⟩)
    else none
  | _, _ => none

/-- The first pair with a common part. -/
def kjFind (comm : Row Pos H → Row Pos H → List Pos) (L : List (Row Pos H)) :
    Option (Hit Pos H) :=
  (pairs L.length).findSome? (kjAt kj comm L)

/-- A row loses the common part; an empty row goes (Groups.kt:162-170). -/
def shrinkRow (c : List Pos) (r : Row Pos H) : Option (Row Pos H) :=
  let ps := r.pos.filter (fun p => decide (p ∉ c))
  if ps.isEmpty then none else some ⟨r.id, r.hdr, ps⟩

/-- Rows `i` and `j` lose the common part; the other rows stay in their order. -/
def shrinkAt (c : List Pos) (i j : Nat) : Nat → List (Row Pos H) → List (Row Pos H)
  | _, [] => []
  | k, r :: rs =>
    if k = i ∨ k = j then
      (match shrinkRow c r with
       | some r' => r' :: shrinkAt c i j (k + 1) rs
       | none => shrinkAt c i j (k + 1) rs)
    else r :: shrinkAt c i j (k + 1) rs

/-- The joined row (Groups.kt:160-161). Its id is not read: `insert` makes the stored object. -/
def joinRow (a b : Row Pos H) (c : List Pos) : Row Pos H := ⟨a.id, jh a.hdr b.hdr, c⟩

-- The production `insert` (Groups.kt:20-62) with its return value: the list after the insert and the
-- deltas that it returned (at most one row: the new part under its final header).
variable (insD : List (Row Pos H) → Row Pos H → List (Row Pos H) × List (Row Pos H))
-- `mergeMustOverlap` (Groups.kt:176-195) with the deltas of its `insert`; `none`: no merge. Not changed by Q4.
variable (mrgD : List (Row Pos H) → Option (List (Row Pos H) × List (Row Pos H)))
-- The promotion scan (Groups.kt:112-136). Not changed by Q4.
variable (promote : List (Row Pos H) → Option (Row Pos H))

/-- `kindJoin` followed by `insert(joined)` (Groups.kt:104-105). -/
def kjStep (comm : Row Pos H → Row Pos H → List Pos) (L : List (Row Pos H)) :
    Option (List (Row Pos H) × List (Row Pos H)) :=
  match kjFind kj comm L with
  | some h => some (insD (shrinkAt h.c h.i h.j 0 L) (joinRow jh h.a h.b h.c))
  | none => none

theorem mem_shrinkAt {c : List Pos} {i j : Nat} :
    ∀ {k : Nat} {L : List (Row Pos H)} {x : Row Pos H}, x ∈ shrinkAt c i j k L →
      ∃ r ∈ L, x.id = r.id ∧ x.hdr = r.hdr ∧ ∀ p ∈ x.pos, p ∈ r.pos
  | _, [], _, h => absurd h List.not_mem_nil
  | k, r :: rs, x, h => by
    unfold shrinkAt at h
    split at h
    · split at h
      · rename_i r' hr'
        rcases List.mem_cons.mp h with rfl | h'
        · refine ⟨r, List.mem_cons_self .., ?_⟩
          unfold shrinkRow at hr'
          simp only [] at hr'
          split at hr'
          · cases hr'
          · cases hr'
            exact ⟨rfl, rfl, fun p hp => (List.mem_filter.mp hp).1⟩
        · obtain ⟨y, hy, h1, h2, h3⟩ := mem_shrinkAt h'
          exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩
      · obtain ⟨y, hy, h1, h2, h3⟩ := mem_shrinkAt h
        exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨x, List.mem_cons_self .., rfl, rfl, fun _ hp => hp⟩
      · obtain ⟨y, hy, h1, h2, h3⟩ := mem_shrinkAt h'
        exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩

theorem shrinkAt_keys_sublist {κ : Type} (key : Row Pos H → κ)
    (c : List Pos) (i j : Nat) (hkey : ∀ r r', shrinkRow c r = some r' → key r' = key r) :
    ∀ (k : Nat) (L : List (Row Pos H)), ((shrinkAt c i j k L).map key).Sublist (L.map key)
  | _, [] => List.nil_sublist _
  | k, r :: rs => by
    unfold shrinkAt
    have ih := shrinkAt_keys_sublist key c i j hkey (k + 1) rs
    split
    · split
      · rename_i r' hr'
        simp only [List.map_cons]
        rw [hkey r r' hr']
        exact List.Sublist.cons_cons _ ih
      · exact List.Sublist.cons _ ih
    · simp only [List.map_cons]
      exact List.Sublist.cons_cons _ ih

theorem shrinkRow_keys (c : List Pos) (r r' : Row Pos H) (h : shrinkRow c r = some r') :
    r'.id = r.id ∧ r'.hdr = r.hdr := by
  unfold shrinkRow at h
  simp only [] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem wf_shrinkAt {L : List (Row Pos H)} (c : List Pos) (i j k : Nat) (hW : WF L) :
    WF (shrinkAt c i j k L) :=
  ⟨List.Nodup.sublist (shrinkAt_keys_sublist (·.hdr) c i j
      (fun r r' h => (shrinkRow_keys c r r' h).2) k L) hW.1,
   List.Nodup.sublist (shrinkAt_keys_sublist (·.id) c i j
      (fun r r' h => (shrinkRow_keys c r r' h).1) k L) hW.2⟩

theorem step_shrinkAt (L : List (Row Pos H)) (c : List Pos) (i j k : Nat) :
    Step L (shrinkAt c i j k L) [] := by
  intro x hx p hp
  obtain ⟨r, hr, _, hh, hpos⟩ := mem_shrinkAt hx
  exact Or.inl ⟨r, hr, hh.symm, hpos p hp⟩

/-- The stored list has no pair for `kindJoin`. -/
def KJFree (S : List (Row Pos H)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a.hdr ≠ b.hdr → kj a.hdr b.hdr = true → ∀ p ∈ a.pos, p ∉ b.pos

/-- Claim (a), exact form: two objects of the stored list (P3 clean rows of the first pass) that
    `kindJoin` pairs have no common position. So `kindJoin` can skip such a pair without a walk. -/
theorem claimA_stored_pair {S : List (Row Pos H)} (hKJ : KJFree kj S) {a b : Row Pos H} (ha : a ∈ S)
    (hb : b ∈ S) (hne : a.hdr ≠ b.hdr) (hk : kj a.hdr b.hdr = true) : common a b = [] := by
  unfold common
  exact filter_nil_of _ a.pos (fun p hp => decide_eq_false (hKJ a ha b hb hne hk p hp))

/-- Claim (a), corrected: under F and Inv, a common position of two rows that `kindJoin` pairs is NEW in
    one of them, so it is in `fresh`. Two rows without NEW positions (for example two objects of the
    stored list) have no common position. -/
theorem kj_sound {S L : List (Row Pos H)} {F : Focus Pos} (hKJ : KJFree kj S) (hI : Inv widen S L F)
    {a b : Row Pos H} (ha : a ∈ L) (hb : b ∈ L) (hne : a.hdr ≠ b.hdr) (hk : kj a.hdr b.hdr = true)
    {p : Pos} (hpa : p ∈ a.pos) (hpb : p ∈ b.pos) : p ∈ F.fresh := by
  rcases hI a ha p hpa with ⟨a0, ha0, ha0h, hp0⟩ | ⟨hf, _⟩
  · rcases hI b hb p hpb with ⟨b0, hb0, hb0h, hq0⟩ | ⟨hf, _⟩
    · exact absurd hq0 (hKJ a0 ha0 b0 hb0 (by rw [ha0h, hb0h]; exact hne) (by rw [ha0h, hb0h]; exact hk) p hp0)
    · exact hf
  · exact hf

/-- Claim (b), corrected: the common part is the common part on the focus. -/
theorem commonFoc_eq {S L : List (Row Pos H)} {F : Focus Pos} (hKJ : KJFree kj S) (hI : Inv widen S L F)
    {a b : Row Pos H} (ha : a ∈ L) (hb : b ∈ L) (hne : a.hdr ≠ b.hdr) (hk : kj a.hdr b.hdr = true) :
    commonFoc F a b = common a b := by
  unfold commonFoc common
  apply List.filter_congr
  intro p hp
  by_cases hpb : p ∈ b.pos
  · have hf := kj_sound widen kj hKJ hI ha hb hne hk hp hpb
    simp [hf, hpb]
  · simp [hpb]

theorem lt_of_getElem? {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, _⟩ := h
  exact hi

theorem mem_pairs {n i j : Nat} (hi : i < n) (hj : j < n) : (i, j) ∈ pairs n := by
  unfold pairs
  rw [List.mem_flatMap]
  exact ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- The focused kind join finds the same pair and the same common part. -/
theorem kjFind_foc_eq {S L : List (Row Pos H)} {F : Focus Pos} (hKJ : KJFree kj S) (hW : WF L)
    (hI : Inv widen S L F) : kjFind kj (commonFoc F) L = kjFind kj common L := by
  unfold kjFind
  apply findSome_congr
  intro ij _
  obtain ⟨i, j⟩ := ij
  unfold kjAt
  simp only []
  split
  · rfl
  · rename_i hij
    split
    · rename_i a b ha hb
      split
      · rename_i hk
        have hne : a.hdr ≠ b.hdr := fun he => hij (nodup_idx (·.hdr) L hW.1 i j a b ha hb he)
        rw [commonFoc_eq widen kj hKJ hI (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) hne hk]
      · rfl
    · rfl

/-- A stored list without a `kindJoin` pair is `KJFree`. -/
theorem kjFree_of_none {S : List (Row Pos H)} (h : kjFind kj common S = none) : KJFree kj S := by
  intro a ha b hb hne hk p hpa hpb
  unfold kjFind at h
  rw [List.findSome?_eq_none_iff] at h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  have hij : i ≠ j := fun he => by
    subst he
    rw [hi] at hj
    cases hj
    exact hne rfl
  have h0 := h (i, j) (mem_pairs (lt_of_getElem? hi) (lt_of_getElem? hj))
  unfold kjAt at h0
  simp only [hij, if_false, hi, hj, hk, if_true] at h0
  split at h0
  · rename_i hc
    rw [List.isEmpty_iff] at hc
    have : p ∈ common a b := List.mem_filter.mpr ⟨hpa, decide_eq_true hpb⟩
    rw [hc] at this
    exact absurd this List.not_mem_nil
  · cases h0

/-! ## 5. The loop and the call -/

/-- The production `insert` as a list function (P3 model). -/
def insN (L : List (Row Pos H)) (t : Row Pos H) : List (Row Pos H) := (insD L t).1

/-- The steps after a pass (Groups.kt:103-106): the MUST merge, else `kindJoin` + `insert`. The P3 model
    takes them as its `merge`. -/
def mergeN (L : List (Row Pos H)) : Option (List (Row Pos H)) :=
  match mrgD L with
  | some (L2, _) => some L2
  | none =>
    match kjStep kj jh insD common L with
    | some (L2, _) => some L2
    | none => none

/-- NEW: the focused loop. It returns the stored list and the final focus. -/
def loopFoc : Nat → (Row Pos H → Bool) → Focus Pos → List (Row Pos H) → List (Row Pos H) × Focus Pos
  | 0, c, F, L => (passFoc covAt dom (vis below F) L c, F)
  | n + 1, c, F, L =>
    let L1 := passFoc covAt dom (vis below F) L c
    let c1 := fun r => decide (r ∈ L1)
    match mrgD L1 with
    | some (L2, D) => loopFoc n c1 (addF widen F D) L2
    | none =>
      match kjStep kj jh insD (commonFoc F) L1 with
      | some (L2, D) => loopFoc n c1 (addF widen F D) L2
      | none =>
        match promote L1 with
        | some t => loopFoc n c1 (addF widen F (insD L1 t).2) (insD L1 t).1
        | none => (L1, F)

/-- The laws of the production steps (code arguments in the spec section): each step moves a position
    only to its header in the old list or to a delta that it returns, and keeps unique headers and
    distinct objects. -/
structure Laws : Prop where
  ins_step : ∀ L t, Step L (insD L t).1 (insD L t).2
  ins_wf : ∀ L t, WF L → WF (insD L t).1
  mrg_step : ∀ L L2 D, mrgD L = some (L2, D) → Step L L2 D
  mrg_wf : ∀ L L2 D, mrgD L = some (L2, D) → WF L → WF L2

/-- The list invariant of the call. -/
def Good (S L : List (Row Pos H)) (F : Focus Pos) : Prop := WF L ∧ Inv widen S L F

theorem good_pass (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen)
    {S L : List (Row Pos H)} {F : Focus Pos} (c : Row Pos H → Bool)
    (hS : pass covAt dom S = S) (hWS : WF S) (hG : Good widen S L F) :
    passFoc covAt dom (vis below F) L c = passInc covAt dom L c ∧ Good widen S (passInc covAt dom L c) F := by
  refine ⟨passFoc_eq covAt dom (vis below F) L c
    (fun r hr p hp hv => vis_sound covAt dom below widen hC hD hS hWS hG.1 hG.2 hr hp hv), ?_⟩
  refine ⟨wf_passInc covAt dom c hG.1, ?_⟩
  have h := inv_step widen hG.2 (step_passInc covAt dom L c)
  intro x hx p hp
  rcases h x hx p hp with h1 | ⟨hf, hw⟩
  · exact Or.inl h1
  · refine Or.inr ⟨?_, fun hx' => ?_⟩
    · simpa [addF] using hf
    · simpa [addF] using hw hx'

/-- The trie walk visits a superset of the visible positions (every node on a path to a `fresh`
    position, and every node strictly below a `wide` position). Any such guard gives the P3 pass. -/
theorem passFoc_superset (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen)
    {S L : List (Row Pos H)} {F : Focus Pos} (c : Row Pos H → Bool) (g : Pos → Bool)
    (hg : ∀ p, vis below F p = true → g p = true)
    (hS : pass covAt dom S = S) (hWS : WF S) (hG : Good widen S L F) :
    passFoc covAt dom g L c = passInc covAt dom L c := by
  apply passFoc_eq covAt dom g L c
  intro r hr p hp hgp
  have hv : vis below F p = false := by
    cases h : vis below F p
    · rfl
    · rw [hg p h] at hgp; cases hgp
  exact vis_sound covAt dom below widen hC hD hS hWS hG.1 hG.2 hr hp hv

theorem good_kjStep (hL : Laws insD mrgD) {S L L2 D : List (Row Pos H)} {F : Focus Pos}
    (comm : Row Pos H → Row Pos H → List Pos)
    (hG : Good widen S L F) (h : kjStep kj jh insD comm L = some (L2, D)) : Good widen S L2 (addF widen F D) := by
  unfold kjStep at h
  split at h
  · rename_i x _
    have h' := Option.some.inj h
    have e1 : L2 = (insD (shrinkAt x.c x.i x.j 0 L) (joinRow jh x.a x.b x.c)).1 := by rw [h']
    have e2 : D = (insD (shrinkAt x.c x.i x.j 0 L) (joinRow jh x.a x.b x.c)).2 := by rw [h']
    subst e1; subst e2
    exact ⟨hL.ins_wf _ _ (wf_shrinkAt x.c x.i x.j 0 hG.1),
      inv_step widen hG.2 (step_trans (step_shrinkAt L x.c x.i x.j 0) (hL.ins_step _ _))⟩
  · cases h

/-- The focused loop gives the P3 loop, and its focus keeps Inv. -/
theorem loopFoc_eq (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen) (hL : Laws insD mrgD)
    {S : List (Row Pos H)} (hS : pass covAt dom S = S) (hWS : WF S) (hKJ : KJFree kj S) :
    ∀ (n : Nat) (c : Row Pos H → Bool) (F : Focus Pos) (L : List (Row Pos H)), Good widen S L F →
      (loopFoc covAt dom below widen kj jh insD mrgD promote n c F L).1
        = loopInc covAt dom (mergeN kj jh insD mrgD) promote (insOpt (insN insD)) n c L ∧
      Good widen S (loopFoc covAt dom below widen kj jh insD mrgD promote n c F L).1
        (loopFoc covAt dom below widen kj jh insD mrgD promote n c F L).2 := by
  intro n
  induction n with
  | zero =>
    intro c F L hG
    obtain ⟨hp, hg⟩ := good_pass covAt dom below widen hC hD c hS hWS hG
    simp only [loopFoc, loopInc]
    exact ⟨hp, by rw [hp]; exact hg⟩
  | succ n ih =>
    intro c F L hG
    obtain ⟨hp, hg⟩ := good_pass covAt dom below widen hC hD c hS hWS hG
    simp only [loopFoc, loopInc, hp, mergeN]
    cases hm : mrgD (passInc covAt dom L c) with
    | some r =>
      obtain ⟨L2, D⟩ := r
      simp only []
      exact ih _ _ L2 ⟨hL.mrg_wf _ _ _ hm hg.1, inv_step widen hg.2 (hL.mrg_step _ _ _ hm)⟩
    | none =>
      simp only []
      rw [kjFind_foc_eq widen kj hKJ hg.1 hg.2 |> fun h => (show kjStep kj jh insD (commonFoc F)
          (passInc covAt dom L c) = kjStep kj jh insD common (passInc covAt dom L c) by
            unfold kjStep; rw [h])]
      cases hk : kjStep kj jh insD common (passInc covAt dom L c) with
      | some r =>
        obtain ⟨L2, D⟩ := r
        simp only []
        exact ih _ _ L2 (good_kjStep widen kj jh insD mrgD hL common hg hk)
      | none =>
        simp only []
        cases hpr : promote (passInc covAt dom L c) with
        | some t =>
          simp only [insOpt, insN, Option.getD_some]
          exact ih _ _ _ ⟨hL.ins_wf _ _ hg.1, inv_step widen hg.2 (hL.ins_step _ _)⟩
        | none =>
          exact ⟨rfl, hg⟩

/-! ### The returned new parts -/

-- `groupKey` of a header (Groups.kt:142).
variable (gk : H → G)

/-- NEW (optional, NP): one row of the new parts, read on the focus only. -/
def deltaRowFoc (F : Focus Pos) (before : List (Row Pos H)) (r : Row Pos H) : Option (Row Pos H) :=
  let ps := r.pos.filter (fun p => decide (p ∈ F.fresh) &&
    !((before.filter (fun o => decide (gk o.hdr = gk r.hdr))).any (fun o => decide (p ∈ o.pos))))
  if ps.isEmpty then none else some ⟨r.id, r.hdr, ps⟩

def deltaFoc (F : Focus Pos) (before L : List (Row Pos H)) : List (Row Pos H) :=
  L.filterMap (deltaRowFoc gk F before)

/-- The focused new parts equal the P3 new parts (`delta`, Groups.kt:76, 139-147). -/
theorem deltaFoc_eq {S L : List (Row Pos H)} {F : Focus Pos} (hI : Inv widen S L F) :
    deltaFoc gk F S L = delta gk S L := by
  unfold deltaFoc delta
  apply filterMap_congr'
  intro r hr
  unfold deltaRowFoc deltaRow
  have hf : r.pos.filter (fun p => decide (p ∈ F.fresh) &&
        !((S.filter (fun o => decide (gk o.hdr = gk r.hdr))).any (fun o => decide (p ∈ o.pos))))
      = r.pos.filter (fun p =>
        !((S.filter (fun o => decide (gk o.hdr = gk r.hdr))).any (fun o => decide (p ∈ o.pos)))) := by
    apply List.filter_congr
    intro p hp
    cases ho : (S.filter (fun o => decide (gk o.hdr = gk r.hdr))).any (fun o => decide (p ∈ o.pos))
    · rcases hI r hr p hp with ⟨y, hy, hyh, hpy⟩ | ⟨hfr, _⟩
      · exfalso
        have : (S.filter (fun o => decide (gk o.hdr = gk r.hdr))).any (fun o => decide (p ∈ o.pos)) = true :=
          List.any_eq_true.mpr ⟨y, List.mem_filter.mpr ⟨hy, by rw [hyh]; exact decide_eq_true rfl⟩,
            decide_eq_true hpy⟩
        rw [ho] at this; cases this
      · simp [hfr]
    · simp
  simp only []
  rw [hf]

/-! ### One call -/

/-- The stored invariant F (Groups.kt:7-13, extended by `kindJoin`): a fixpoint of the pass, the MUST
    merge with `kindJoin`, and the promotion; unique headers; distinct objects. -/
def Stored (S : List (Row Pos H)) : Prop :=
  Fixpoint covAt dom (mergeN kj jh insD mrgD) promote S ∧ WF S

/-- NEW: the focused call (stored list, returned new parts). The first focus is the return value of the
    first `insert`. -/
def callFoc (n : Nat) (S : List (Row Pos H)) (t : Row Pos H) : List (Row Pos H) × List (Row Pos H) :=
  if (insD S t).1 = S then (S, [])
  else
    let R := loopFoc covAt dom below widen kj jh insD mrgD promote n (fun r => decide (r ∈ S))
      (addF widen F0 (insD S t).2) (insD S t).1
    (R.1, deltaFoc gk R.2 S R.1)

theorem kjFree_of_stored {S : List (Row Pos H)}
    (hS : Stored covAt dom kj jh insD mrgD promote S) : KJFree kj S := by
  obtain ⟨⟨_, hm, _⟩, _⟩ := hS
  apply kjFree_of_none kj
  unfold mergeN at hm
  cases h1 : mrgD S with
  | some r => rw [h1] at hm; cases hm
  | none =>
    rw [h1] at hm
    simp only [] at hm
    cases h2 : kjFind kj common S with
    | none => rfl
    | some r =>
      exfalso
      have : kjStep kj jh insD common S = some (insD (shrinkAt r.c r.i r.j 0 S) (joinRow jh r.a r.b r.c)) := by
        unfold kjStep; rw [h2]
      rw [this] at hm
      cases hm

/-- Q4 is exact: on every stored list with invariant F, the focused call gives the P3 call. -/
theorem callFoc_eq (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen) (hL : Laws insD mrgD)
    (n : Nat) (S : List (Row Pos H)) (t : Row Pos H) (hS : Stored covAt dom kj jh insD mrgD promote S) :
    callFoc covAt dom below widen kj jh insD mrgD promote gk n S t
      = callImpl covAt dom (mergeN kj jh insD mrgD) promote (insN insD) gk n S t := by
  have hKJ := kjFree_of_stored covAt dom kj jh insD mrgD promote hS
  obtain ⟨⟨hp, _, _⟩, hW⟩ := hS
  unfold callFoc callImpl
  by_cases hc : (insD S t).1 = S
  · rw [if_pos hc, if_pos (show insN insD S t = S from hc)]
  · rw [if_neg hc, if_neg (show ¬ insN insD S t = S from hc)]
    have hG : Good widen S (insD S t).1 (addF widen F0 (insD S t).2) :=
      ⟨hL.ins_wf _ _ hW, inv_step widen (inv_self widen S) (hL.ins_step _ _)⟩
    obtain ⟨h1, h2⟩ := loopFoc_eq covAt dom below widen kj jh insD mrgD promote hC hD hL hp hW hKJ n
      (fun r => decide (r ∈ S)) _ _ hG
    simp only []
    rw [deltaFoc_eq widen gk h2.2]
    exact Prod.ext h1 (by rw [h1]; rfl)

/-- Q4 is exact against the native `addAll` (with the final pass). -/
theorem callFoc_native (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen) (hL : Laws insD mrgD)
    (n : Nat) (S : List (Row Pos H)) (t : Row Pos H) (hS : Stored covAt dom kj jh insD mrgD promote S) :
    callFoc covAt dom below widen kj jh insD mrgD promote gk n S t
      = callNative covAt dom (mergeN kj jh insD mrgD) promote (insN insD) gk n S t := by
  rw [callFoc_eq covAt dom below widen kj jh insD mrgD promote gk hC hD hL n S t hS]
  exact callImpl_eq covAt dom _ promote _ gk n S t hS.1

/-- F is kept: the focused call stores a list with invariant F (when its loop exits within the fuel). -/
theorem callFoc_stored (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen) (hL : Laws insD mrgD)
    (n : Nat) (S : List (Row Pos H)) (t : Row Pos H) (hS : Stored covAt dom kj jh insD mrgD promote S)
    (hx : exits covAt dom (mergeN kj jh insD mrgD) promote (insOpt (insN insD)) n (insN insD S t)) :
    Stored covAt dom kj jh insD mrgD promote (callFoc covAt dom below widen kj jh insD mrgD promote gk n S t).1 := by
  refine ⟨?_, ?_⟩
  · rw [callFoc_native covAt dom below widen kj jh insD mrgD promote gk hC hD hL n S t hS]
    exact callNative_fixpoint covAt dom _ promote _ gk n S t hx
  · have hKJ := kjFree_of_stored covAt dom kj jh insD mrgD promote hS
    obtain ⟨⟨hp, _, _⟩, hW⟩ := hS
    unfold callFoc
    split
    · exact hW
    · have hG : Good widen S (insD S t).1 (addF widen F0 (insD S t).2) :=
        ⟨hL.ins_wf _ _ hW, inv_step widen (inv_self widen S) (hL.ins_step _ _)⟩
      exact (loopFoc_eq covAt dom below widen kj jh insD mrgD promote hC hD hL hp hW hKJ n
        (fun r => decide (r ∈ S)) _ _ hG).2.1

/-- The empty store has invariant F. -/
theorem stored_empty (hm : mrgD [] = none) (hp : promote [] = none) :
    Stored covAt dom kj jh insD mrgD promote ([] : List (Row Pos H)) := by
  refine ⟨⟨rfl, ?_, hp⟩, ⟨List.nodup_nil, List.nodup_nil⟩⟩
  unfold mergeN
  rw [hm]
  rfl

/-- The results of a sequence of focused calls. -/
def runFoc (n : Nat) : List (Row Pos H) → List (Row Pos H) → List (List (Row Pos H) × List (Row Pos H))
  | [], _ => []
  | t :: ts, S => callFoc covAt dom below widen kj jh insD mrgD promote gk n S t ::
      runFoc n ts (callFoc covAt dom below widen kj jh insD mrgD promote gk n S t).1

/-- From a store with invariant F (for example the empty store), every focused call of a sequence gives
    the native stored list and the native new parts. -/
theorem runFoc_eq (hC : CovLaw covAt below widen) (hD : DomLaw dom below widen) (hL : Laws insD mrgD)
    (n : Nat) (ts S : List (Row Pos H)) (hS : Stored covAt dom kj jh insD mrgD promote S)
    (hx : AllExit covAt dom (mergeN kj jh insD mrgD) promote (insN insD) gk n ts S) :
    runFoc covAt dom below widen kj jh insD mrgD promote gk n ts S
      = runNative covAt dom (mergeN kj jh insD mrgD) promote (insN insD) gk n ts S := by
  induction ts generalizing S with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hx1, hxs⟩ := hx
    have hc := callFoc_native covAt dom below widen kj jh insD mrgD promote gk hC hD hL n S t hS
    have hst := callFoc_stored covAt dom below widen kj jh insD mrgD promote gk hC hD hL n S t hS hx1
    simp only [runFoc, runNative]
    rw [hc]
    rw [hc] at hst
    rw [ih _ hst hxs]

/-! ## 6. I1 (optional): `insert` removes the positions of its own row first -/

/-- `insert` (Groups.kt:31) subtracts the covers of every row of the list from the pending tree. The row
    with the pending header covers its own positions (`CovRefl`), so removing them first (one `minusNode`
    against that row) gives the same rest. -/
def CovRefl : Prop := ∀ h p, covAt h p h p = true

theorem insertFirst_eq (hR : CovRefl covAt) (L : List (Row Pos H)) (t y : Row Pos H) (hy : y ∈ L)
    (hyh : y.hdr = t.hdr) :
    (t.pos.filter (fun p => decide (p ∉ y.pos))).filter (fun p => !(L.any (fun s => covers covAt s t.hdr p)))
      = t.pos.filter (fun p => !(L.any (fun s => covers covAt s t.hdr p))) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  by_cases hp : p ∈ y.pos
  · have hc : L.any (fun s => covers covAt s t.hdr p) = true :=
      List.any_eq_true.mpr ⟨y, hy, List.any_eq_true.mpr ⟨p, hp, by rw [← hyh]; exact hR _ _⟩⟩
    simp [hc]
  · simp [hp]

end Generic

/-! ## 7. Concrete headers (Groups.kt) and the principal examples -/

namespace Concrete

inductive Tl | star | exact | any | anyTaint
deriving DecidableEq, Repr

inductive Kd | ro | wo | rw
deriving DecidableEq, Repr

/-- A FLOW header (`FlowTree`, ap/Conclusions.kt:27-50): tail, kind, mark exclusion, field exclusion E. -/
structure Hd where
  tail : Tl
  kind : Kd
  marks : List Nat
  excl : List Nat
deriving DecidableEq, Repr

/-- A position: the field path of a leaf. Fields: f = 1, g = 2, h = 3, k = 4. -/
abbrev P := List Nat

def sub (a b : List Nat) : Bool := a.all (fun x => decide (x ∈ b))
def admits (e : List Nat) (x : Nat) : Bool := !(decide (x ∈ e))
def below (q p : P) : Bool := decide (q.length < p.length) && decide (p.take q.length = q)
def stepOf (q p : P) : Nat := p.getD q.length 0
def rwAny (h : Hd) : Bool := h.tail == .any && h.kind == .rw
def widen (h : Hd) : Bool := rwAny h || h.tail == .anyTaint

/-- `FlowGroup.subtractSubsumed` (Groups.kt:218-241) with `LeafAlgebra.subtract` (TrieOps.kt:427-469), pointwise. -/
def covAt (hs : Hd) (q : P) (ht : Hd) (p : P) : Bool :=
  let marks := sub hs.marks ht.marks
  let ownKind := hs.tail == .any && ht.tail == .any && hs.kind == ht.kind
  let atOk := marks && (match hs.tail with
    | .any => rwAny hs || ownKind
    | .star => ht.tail == .star && sub hs.excl ht.excl
    | .exact => ht.tail == .exact && sub hs.excl ht.excl
    | .anyTaint => ht.tail == .anyTaint && sub hs.excl ht.excl)
  let belowOk := marks && (rwAny hs || (hs.tail == .anyTaint && ht.tail == .anyTaint))
  (decide (q = p) && atOk) || (below q p && belowOk && admits hs.excl (stepOf q p))

/-- `compactPacket` (Groups.kt:197-216), pointwise. -/
def dom (h : Hd) (q p : P) : Bool := widen h && below q p && (h.tail == .any || admits h.excl (stepOf q p))

def kj (a b : Hd) : Bool := a.tail == .any && b.tail == .any && !(a.kind == .rw && b.kind == .rw)
def joinK (a b : Kd) : Kd := if a = b then a else .rw
def jh (a b : Hd) : Hd := ⟨.any, joinK a.kind b.kind, a.marks.filter (fun x => decide (x ∈ b.marks)), []⟩

theorem covLaw : CovLaw covAt below widen := by
  intro hs q ht p h
  unfold covAt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hq, _⟩ | ⟨⟨⟨hb, _, hw⟩, _⟩⟩
  · exact Or.inl hq
  · refine Or.inr ⟨hb, ?_⟩
    unfold widen
    simp only [Bool.or_eq_true]
    rcases hw with hw | ⟨hw, _⟩
    · exact Or.inl hw
    · exact Or.inr hw

theorem domLaw : DomLaw dom below widen := by
  intro h q p hd
  unfold dom at hd
  simp only [Bool.and_eq_true] at hd
  exact ⟨hd.1.2, hd.1.1⟩

theorem sub_refl (a : List Nat) : sub a a = true := by
  unfold sub
  rw [List.all_eq_true]
  intro x hx
  exact decide_eq_true hx

theorem covRefl : CovRefl covAt := by
  intro h p
  unfold covAt
  cases ht : h.tail <;> simp [ht, sub_refl, rwAny]

abbrev R := Row P Hd
def ro (m : List Nat) : Hd := ⟨.any, .ro, m, []⟩
def wo (m : List Nat) : Hd := ⟨.any, .wo, m, []⟩
def rw (m : List Nat) : Hd := ⟨.any, .rw, m, []⟩

def passC (L : List R) : List R := pass covAt dom L
def passFocC (F : Focus P) (S L : List R) : List R := passFoc covAt dom (vis below F) L (fun r => decide (r ∈ S))
def kjFindC (comm : R → R → List P) (L : List R) := kjFind kj comm L

/-- The NEW part of a row by header (for the refuted reading of claim (b)). -/
def newPos (S : List R) (x : R) : List P :=
  x.pos.filter (fun p => !(S.any (fun y => decide (y.hdr = x.hdr) && decide (p ∈ y.pos))))

/-- Reading R-b1 of claim (b): the common part of the NEW parts of both rows. -/
def commonNew (S : List R) (a b : R) : List P := (newPos S a).filter (fun p => decide (p ∈ newPos S b))

/-- `Inv` as a Boolean check. -/
def invB (S L : List R) (F : Focus P) : Bool :=
  L.all (fun x => x.pos.all (fun p => S.any (fun y => decide (y.hdr = x.hdr) && decide (p ∈ y.pos)) ||
    (decide (p ∈ F.fresh) && (!(widen x.hdr) || decide (p ∈ F.wide)))))

theorem invB_sound (S L : List R) (F : Focus P) (h : invB S L F = true) : Inv widen S L F := by
  intro x hx p hp
  unfold invB at h
  rw [List.all_eq_true] at h
  have h1 := h x hx
  rw [List.all_eq_true] at h1
  have h2 := h1 p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true'] at h2
  rcases h2 with ⟨y, hy, hyh, hpy⟩ | ⟨hf, hw⟩
  · exact Or.inl ⟨y, hy, hyh, hpy⟩
  · refine Or.inr ⟨hf, fun hwx => ?_⟩
    rcases hw with hw | hw
    · rw [hwx] at hw; cases hw
    · exact hw

/-! ### E1. A new `rw` `[any]` leaf `f` above the old leaf `f.g` of a clean `ro` row (the focus widens) -/

def S1 : List R := [⟨1, ro [1], [[1, 2], [3]]⟩, ⟨2, rw [], [[4]]⟩]
/-- After `insert(rw/∅ {f})`: the T1 merge into row 2 (Groups.kt:30-37). -/
def L1 : List R := [⟨1, ro [1], [[1, 2], [3]]⟩, ⟨2, rw [], [[4], [1]]⟩]
def F1 : Focus P := ⟨[[1]], [[1]]⟩

theorem e1_stored : passC S1 = S1 ∧ kjFindC common S1 = none := by decide
theorem e1_inv : invB S1 L1 F1 = true := by decide
/-- The full pass removes `f.g` from the clean row (an `rw` leaf covers below), and keeps `h`. -/
theorem e1_full : passC L1 = [⟨1, ro [1], [[3]]⟩, ⟨2, rw [], [[4], [1]]⟩] := by decide
theorem e1_focused : passFocC F1 S1 L1 = passC L1 := by decide
/-- A focus that does not widen below a new `rw` leaf keeps `f.g`: wrong. -/
theorem focus_must_widen_cover : passFocC ⟨[[1]], []⟩ S1 L1 ≠ passC L1 := by decide

/-! ### E2. Two `[any]` rows with other kinds: `ro` (clean) and `wo` (dirty) -/

def S2 : List R := [⟨1, ro [], [[1]]⟩, ⟨2, wo [], [[2]]⟩]
/-- After `insert(wo/∅ {f})`: the T1 merge into row 2. -/
def L2 : List R := [⟨1, ro [], [[1]]⟩, ⟨2, wo [], [[2], [1]]⟩]
def F2 : Focus P := ⟨[[1]], []⟩

theorem e2_stored : passC S2 = S2 ∧ kjFindC common S2 = none := by decide
theorem e2_inv : invB S2 L2 F2 = true := by decide
/-- The pass changes nothing (an `ro` or `wo` row covers only its own kind, C1). -/
theorem e2_pass : passC L2 = L2 ∧ passFocC F2 S2 L2 = L2 := by decide
/-- `kindJoin` pairs rows 0 and 1 on `f`; the focused form gives the same; the joined row is `rw/∅`. -/
theorem e2_join : kjFindC common L2 = some ⟨0, 1, ⟨1, ro [], [[1]]⟩, ⟨2, wo [], [[2], [1]]⟩, [[1]]⟩ ∧
    kjFindC (commonFoc F2) L2 = kjFindC common L2 ∧ jh (ro []) (wo []) = rw [] := by decide
/-- Claim (a) read with the P3 clean rows (the objects of the last pass output) is false: after the
    pass both rows are clean in that sense, and they have the common leaf `f`. Read with the objects of
    the stored list it holds (`kj_sound`): row 2 is not an object of `S2`. -/
theorem claimA_p3_clean_refuted :
    passC L2 = L2 ∧ kjFindC common (passC L2) ≠ none ∧
    decide ((⟨2, wo [], [[2], [1]]⟩ : R) ∈ S2) = false := by decide
/-- Claim (b) read as "the NEW part of both rows" is false: the `ro` row has no NEW part, and the join
    still happens on its OLD leaf `f`. The design reads the NEW part of one row against the whole other
    row (`commonFoc`). -/
theorem claimB_both_new_refuted : kjFindC (commonNew S2) L2 = none ∧ kjFindC common L2 ≠ none := by decide

/-! ### E3. A new `rw` leaf `f` above an old leaf `f.g` of the same row (compaction widens) -/

def S3 : List R := [⟨1, rw [], [[1, 2]]⟩]
def L3 : List R := [⟨1, rw [], [[1, 2], [1]]⟩]
def F3 : Focus P := ⟨[[1]], [[1]]⟩

theorem e3_inv : invB S3 L3 F3 = true := by decide
theorem e3_full : passC L3 = [⟨1, rw [], [[1]]⟩] ∧ passFocC F3 S3 L3 = passC L3 := by decide
theorem focus_must_widen_compact : passFocC ⟨[[1]], []⟩ S3 L3 ≠ passC L3 := by decide

/-! ### E4. The NEW part is relative to the stored list, not to the last loop iteration -/

def S5 : List R := [⟨1, ro [1], [[3]]⟩, ⟨2, wo [1], [[1]]⟩, ⟨3, wo [2], [[2]]⟩]
/-- After `insert(ro/{1} {f, g})`: the T1 merge into row 1. -/
def L5 : List R := [⟨1, ro [1], [[3], [1], [2]]⟩, ⟨2, wo [1], [[1]]⟩, ⟨3, wo [2], [[2]]⟩]
def F5 : Focus P := ⟨[[1], [2]], []⟩
/-- After the first `kindJoin` (rows 0, 1 on `f`) and `insert(rw/{1} {f})` (a fresh row). -/
def L5b : List R := [⟨1, ro [1], [[3], [2]]⟩, ⟨3, wo [2], [[2]]⟩, ⟨4, rw [1], [[1]]⟩]

theorem e4_stored : passC S5 = S5 ∧ kjFindC common S5 = none := by decide
theorem e4_first : passC L5 = L5 ∧ kjFindC common L5 = some ⟨0, 1, ⟨1, ro [1], [[3], [1], [2]]⟩,
    ⟨2, wo [1], [[1]]⟩, [[1]]⟩ := by decide
/-- The second iteration: the focus with every NEW position since the call began (`addF`) finds the
    second join on `g`; a focus with only the last delta (`f`) misses it. -/
theorem claimB_last_iteration_refuted :
    passC L5b = L5b ∧ invB S5 L5b (addF widen F5 [⟨4, rw [1], [[1]]⟩]) = true ∧
    kjFindC (commonFoc (addF widen F5 [⟨4, rw [1], [[1]]⟩])) L5b = kjFindC common L5b ∧
    kjFindC common L5b ≠ none ∧
    kjFindC (commonFoc (⟨[[1]], [[1]]⟩ : Focus P)) L5b = none := by decide

/-! ### E5. A header change in `insert` (T2, Groups.kt:39-56): the moved leaf is NEW under its new header -/

def S7 : List R := [⟨1, rw [1], [[1]]⟩, ⟨2, rw [2], [[1]]⟩, ⟨3, ro [3], [[1, 2]]⟩]
/-- `insert(rw/{3} {f})`: no row has the header `rw/{3}`; rows 1 and 2 have the same root `{f}`, so T2
    merges the headers twice (the intersection of the mark exclusions: `rw/∅`) and removes both rows; the
    root comes back as a fresh row `rw/∅ {f}`, and `insert` returns it. -/
def L7 : List R := [⟨3, ro [3], [[1, 2]]⟩, ⟨4, rw [], [[1]]⟩]
def F7 : Focus P := addF widen F0 [⟨4, rw [], [[1]]⟩]

/-- A focus by position (a position that some stored row has is OLD, whatever the header). -/
def byPosition (S L : List R) : Focus P :=
  ⟨(L.flatMap (·.pos)).filter (fun p => !(S.any (fun y => decide (p ∈ y.pos)))), []⟩

/-- The leaf `f` is OLD by position but NEW under `rw/∅`. Under its new header it covers the OLD leaf
    `f.g` of the clean row 3 (`rw` covers below; mark exclusion `∅ ⊆ {3}`). The focus of the design
    (the return value of `insert`) sees it; a focus by position does not. -/
theorem header_change_is_new :
    passC S7 = S7 ∧ kjFindC common S7 = none ∧
    invB S7 L7 F7 = true ∧ invB S7 L7 F0 = false ∧
    passC L7 = [⟨4, rw [], [[1]]⟩] ∧ passFocC F7 S7 L7 = passC L7 ∧
    passFocC (byPosition S7 L7) S7 L7 ≠ passC L7 := by decide

/-! ### E6. Claim (c): the focus widens below a NEW `[any-taint]` leaf too -/

def at0 : Hd := ⟨.anyTaint, .rw, [], []⟩
def S8 : List R := [⟨1, at0, [[1, 2]]⟩]
def L8 : List R := [⟨1, at0, [[1, 2], [1]]⟩]

/-- An `[any-taint]` row is compacted (Groups.kt:198, 205): the NEW leaf `f` dominates the OLD leaf `f.g`.
    A focus that widens only below `[any]` leaves misses it. -/
theorem claimC_anyTaint_widens :
    invB S8 L8 (addF widen F0 [⟨1, at0, [[1]]⟩]) = true ∧
    passC L8 = [⟨1, at0, [[1]]⟩] ∧
    passFocC (addF widen F0 [⟨1, at0, [[1]]⟩]) S8 L8 = passC L8 ∧
    passFocC ⟨[[1]], []⟩ S8 L8 ≠ passC L8 := by decide

end Concrete

/-! ## 8. Axiom audit -/

#print axioms vis_sound
#print axioms passFoc_eq
#print axioms passFoc_superset
#print axioms claimA_stored_pair
#print axioms kj_sound
#print axioms commonFoc_eq
#print axioms kjFind_foc_eq
#print axioms kjFree_of_none
#print axioms loopFoc_eq
#print axioms deltaFoc_eq
#print axioms callFoc_eq
#print axioms callFoc_native
#print axioms callFoc_stored
#print axioms stored_empty
#print axioms runFoc_eq
#print axioms insertFirst_eq
#print axioms Concrete.covLaw
#print axioms Concrete.domLaw
#print axioms Concrete.covRefl
#print axioms Concrete.e1_stored
#print axioms Concrete.e1_inv
#print axioms Concrete.e1_full
#print axioms Concrete.e1_focused
#print axioms Concrete.focus_must_widen_cover
#print axioms Concrete.e2_stored
#print axioms Concrete.e2_inv
#print axioms Concrete.e2_pass
#print axioms Concrete.e2_join
#print axioms Concrete.claimA_p3_clean_refuted
#print axioms Concrete.claimB_both_new_refuted
#print axioms Concrete.e3_inv
#print axioms Concrete.e3_full
#print axioms Concrete.focus_must_widen_compact
#print axioms Concrete.e4_stored
#print axioms Concrete.e4_first
#print axioms Concrete.claimB_last_iteration_refuted
#print axioms Concrete.header_change_is_new
#print axioms Concrete.claimC_anyTaint_widens

end ApSpec.FocusedFlowGroup
