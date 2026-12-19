/-
  ApSpec.FocusImpl

  Implementation-level proofs for the proposed implementation of Q2 and Q4 (focused canonicalization of
  TaintGroup lanes and FlowGroup lists). Spec: spec/next-iteration-q1-q2-q4.md §3, §4.
  Proposal: spec/focused-canonicalization-implementation.md.

  The spec-level models are `ApSpec.FocusedTaintGroup` (Q2) and `ApSpec.FocusedFlowGroup` (Q4).
  This module proves the facts that the proposed code adds on top of them.

  Parts.
    * A. One predicate `coversBelow` for the FLOW headers that cover below. The compaction guard of
      `compactPacket` and the `belowOk` of `FlowGroup.subtractSubsumed` (Groups.kt) are rewritten
      with it (`compactGuard_eq`, `belowOk_eq`).
    * B. The focused trie walk `subOn` equals the plain walk `sub` (`LeafAlgebra.subtract`,
      TrieOps.kt) when the plain walk keeps every child that the focus skips (`subOn_eq`). A walk
      that loses nothing returns the input (`sub_keep`), so `AgreeNL` is enough
      (`subOn_eq_of_noLoss`). Examples show the equality and the failure of a too-small focus.
    * C. The compaction on the focus equals `compactPacket` when the focus holds every covered
      position (`compactOn_eq`, `compactOn_full`, examples). The covered test is the pointwise
      `compactPacket` relation `Concrete.dom` of the Q4 spec model (`dom_eq_coveredIn`), so the
      hypothesis can be read in the terms of `vis_sound` (`compactOn_eq_of_dom`).
    * D. N5: a per-lane flag that `restoreCurrent` sets makes the next storing call of the lane
      use the FULL focus. Then the focused form equals CURRENT for every sequence of restores and
      calls (`runN5_eq`). The E4 example shows that the flag is necessary.
    * E. `#print axioms` for each main theorem.

  Constructive: no `sorry`, no `axiom`, no `Classical`; `#print axioms` at the end.
-/
import ApSpec.FocusedTaintGroup
import ApSpec.FocusedFlowGroup

namespace ApSpec.FocusImpl

set_option linter.unusedSectionVars false

/-! ## Part A. One predicate for "covers below" (FLOW headers) -/

/-- The tail of a FLOW row (`Tail`). -/
inductive FTail where
  | exact | star | any | anyTaint
deriving DecidableEq, Repr

/-- The kind of an `[any]` FLOW row (`AnyKind`). -/
inductive FKind where
  | ro | wo | rw
deriving DecidableEq, Repr

/-- The row covers the positions below its leaves: an RW `[any]` row or an `[any-taint]` row. -/
def coversBelow (t : FTail) (k : FKind) : Bool := (t == .any && k == .rw) || t == .anyTaint

/-- CURRENT guard of `compactPacket`. The value `true` means that the row is compacted. -/
def compactCur (t : FTail) (k : FKind) : Bool :=
  !((t != .any && t != .anyTaint) || (t == .any && k != .rw))

/-- NEW guard of `compactPacket`. -/
def compactNew (t : FTail) (k : FKind) : Bool := coversBelow t k

/-- CURRENT `belowOk` of `FlowGroup.subtractSubsumed` without the marks conjunct.
    The stored row has the tail `ts` and the kind `ks`. The target row has the tail `tt`. -/
def belowCur (ts : FTail) (ks : FKind) (tt : FTail) : Bool :=
  (ts == .any && ks == .rw) || (ts == .anyTaint && tt == .anyTaint)

/-- NEW `belowOk` without the marks conjunct. -/
def belowNew (ts : FTail) (ks : FKind) (tt : FTail) : Bool :=
  coversBelow ts ks && (ts == .any || tt == .anyTaint)

/-- A1. The NEW compaction guard equals the CURRENT guard. -/
theorem compactGuard_eq (t : FTail) (k : FKind) : compactCur t k = compactNew t k := by
  cases t <;> cases k <;> rfl

/-- A2. The NEW `belowOk` equals the CURRENT `belowOk`. -/
theorem belowOk_eq (ts : FTail) (ks : FKind) (tt : FTail) : belowCur ts ks tt = belowNew ts ks tt := by
  cases ts <;> cases ks <;> cases tt <;> rfl

/-! ## Part B. The focused trie walk equals the plain walk -/

/-- A trie node: a leaf and the children by accessor, in the production order. -/
inductive Tr (L : Type) where
  | node (leaf : L) (kids : List (Nat × Tr L))

variable {L : Type}

/-- The leaf of a node. -/
def Tr.leaf : Tr L → L
  | .node l _ => l

/-- The children of a node. -/
def Tr.kids : Tr L → List (Nat × Tr L)
  | .node _ k => k

/-- The parameters of the walk. The leaf algebra gives `minus`, `union` and `isE` (the empty
    leaf). The walk reads the stored leaf through `atF` (the `at` function) and `belowF` (the
    `below` function). `admits` is the exclusion test of the stored row. `mkNode` models
    `mapChildren` with "null if empty": it builds a node from a new leaf and the results for the
    children, in the same order. `keep` models `takeIf { !isEmpty }`. -/
structure Alg (L : Type) where
  minus  : L → L → L
  union  : L → L → L
  isE    : L → Bool
  atF    : L → L
  belowF : L → L
  admits : Nat → Bool
  mkNode : L → List (Nat × Option (Tr L)) → Option (Tr L)
  keep   : Tr L → Option (Tr L)

/-- The first child with the accessor `a`. The value is `none` for `none`. -/
def child : Option (Tr L) → Nat → Option (Tr L)
  | none, _ => none
  | some (.node _ kids), a => (kids.find? (fun p => p.1 == a)).map (·.2)

/-- The cover for the children (`next` in `subtract`). -/
def nextOf (g : Alg L) (s : Option (Tr L)) (above : L) : L :=
  match s with
  | some st => g.union above (g.belowF st.leaf)
  | none => above

/-- The cover for the node leaf (`cover` in `subtract`). -/
def coverOf (g : Alg L) (s : Option (Tr L)) (above : L) : L :=
  match s with
  | some st => g.union above (g.atF st.leaf)
  | none => above

/-- The cover that the child with accessor `a` gets. -/
def stepAbove (g : Alg L) (nx above : L) (a : Nat) : L := if g.admits a then nx else above

/-- The walk stops: no stored node and no cover from above. -/
def stop (g : Alg L) (s : Option (Tr L)) (above : L) : Bool := s.isNone && g.isE above

mutual
/-- The plain walk (production `LeafAlgebra.subtract`, TrieOps.kt). -/
def sub (g : Alg L) : Tr L → Option (Tr L) → L → Option (Tr L)
  | .node leaf kids, s, above =>
    if stop g s above then g.keep (.node leaf kids)
    else g.mkNode (g.minus leaf (coverOf g s above)) (subKids g kids s (nextOf g s above) above)
/-- The plain walk on the children of a node. -/
def subKids (g : Alg L) : List (Nat × Tr L) → Option (Tr L) → L → L → List (Nat × Option (Tr L))
  | [], _, _, _ => []
  | (a, c) :: rest, s, nx, above =>
    (a, sub g c (child s a) (stepAbove g nx above a)) :: subKids g rest s nx above
end

theorem subKids_eq_map (g : Alg L) :
    ∀ (kids : List (Nat × Tr L)) (s : Option (Tr L)) (nx above : L),
      subKids g kids s nx above = kids.map (fun p => (p.1, sub g p.2 (child s p.1) (stepAbove g nx above p.1)))
  | [], _, _, _ => rfl
  | (a, c) :: rest, s, nx, above => by
    simp only [subKids, List.map_cons, subKids_eq_map g rest s nx above]

/-- The plain walk in the form of the spec. -/
theorem sub_eq_spec (g : Alg L) (n : Tr L) (s : Option (Tr L)) (above : L) :
    sub g n s above =
      if s.isNone && g.isE above then g.keep n
      else g.mkNode (g.minus n.leaf (coverOf g s above))
        (n.kids.map fun p => (p.1, sub g p.2 (child s p.1)
          (if g.admits p.1 then nextOf g s above else above))) := by
  cases n with
  | node leaf kids =>
    simp only [sub, subKids_eq_map, stop, stepAbove, Tr.leaf, Tr.kids]

/-- The focus. `full` tests every node. `on t w` follows the packet trie `t`; `w` is the wide
    node at the same place, or `none`. -/
inductive Foc (L : Type) where
  | full
  | on (t : Tr L) (w : Option (Tr L))

/-- The focus of a child. The value `none` means that the child is off the focus (skip). The
    parameter `wb t w` means that the focus widens to FULL below this node. Q2 uses "the focus
    node's leaf has an any mark". Q4 uses "the wide node has a non-empty leaf". -/
def childFoc (wb : Tr L → Option (Tr L) → Bool) : Foc L → Nat → Option (Foc L)
  | .full, _ => some .full
  | .on t w, a => if wb t w then some .full else (child (some t) a).map (fun t' => .on t' (child w a))

mutual
/-- The focused walk. A child off the focus is kept as it is. -/
def subOn (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) :
    Tr L → Option (Tr L) → L → Foc L → Option (Tr L)
  | n, s, above, .full => sub g n s above
  | .node leaf kids, s, above, .on t w =>
    if stop g s above then g.keep (.node leaf kids)
    else g.mkNode (g.minus leaf (coverOf g s above))
      (subOnKids g wb kids s (nextOf g s above) above (.on t w))
/-- The focused walk on the children of a node. -/
def subOnKids (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) :
    List (Nat × Tr L) → Option (Tr L) → L → L → Foc L → List (Nat × Option (Tr L))
  | [], _, _, _, _ => []
  | (a, c) :: rest, s, nx, above, f =>
    (a, match childFoc wb f a with
        | none => g.keep c
        | some f' => subOn g wb c (child s a) (stepAbove g nx above a) f') ::
      subOnKids g wb rest s nx above f
end

theorem subOnKids_eq_map (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (f : Foc L) :
    ∀ (kids : List (Nat × Tr L)) (s : Option (Tr L)) (nx above : L),
      subOnKids g wb kids s nx above f = kids.map (fun p => (p.1,
        match childFoc wb f p.1 with
        | none => g.keep p.2
        | some f' => subOn g wb p.2 (child s p.1) (stepAbove g nx above p.1) f'))
  | [], _, _, _ => rfl
  | (a, c) :: rest, s, nx, above => by
    simp only [subOnKids, List.map_cons, subOnKids_eq_map g wb f rest s nx above]

/-- The focused walk on a node of the focus, in the form of the spec. -/
theorem subOn_on_eq_spec (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (n : Tr L)
    (s : Option (Tr L)) (above : L) (t : Tr L) (w : Option (Tr L)) :
    subOn g wb n s above (.on t w) =
      if s.isNone && g.isE above then g.keep n
      else g.mkNode (g.minus n.leaf (coverOf g s above))
        (n.kids.map fun p => (p.1,
          match childFoc wb (.on t w) p.1 with
          | none => g.keep p.2
          | some f' => subOn g wb p.2 (child s p.1)
              (if g.admits p.1 then nextOf g s above else above) f')) := by
  cases n with
  | node leaf kids =>
    simp only [subOn, subOnKids_eq_map, stop, stepAbove, Tr.leaf, Tr.kids]

/-- B1. The focused walk with the FULL focus is the plain walk. -/
theorem subOn_full (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (n : Tr L) (s : Option (Tr L))
    (above : L) : subOn g wb n s above .full = sub g n s above := by
  cases n; rfl

/-! ### Induction on the trie -/

theorem Tr.sizeOf_kid {leaf : L} {kids : List (Nat × Tr L)} {p : Nat × Tr L} (hp : p ∈ kids) :
    sizeOf p.2 < sizeOf (Tr.node leaf kids) := by
  have h1 := List.sizeOf_lt_of_mem hp
  obtain ⟨a, c⟩ := p
  simp only [Tr.node.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
  omega

/-- Induction on the trie: a property of every child gives the property of the node. -/
theorem Tr.ind {motive : Tr L → Prop}
    (h : ∀ leaf kids, (∀ p ∈ kids, motive p.2) → motive (.node leaf kids)) (n : Tr L) : motive n := by
  suffices H : ∀ k (n : Tr L), sizeOf n < k → motive n from H _ n (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero _)
  | succ k ih =>
    intro n hn
    cases n with
    | node leaf kids =>
      exact h leaf kids (fun p hp =>
        ih p.2 (Nat.lt_of_lt_of_le (Tr.sizeOf_kid hp) (Nat.le_of_lt_succ hn)))

/-! ### Agreement -/

mutual
/-- `AgreeBy skip`: at each node on the focus, the walk stops, or each child satisfies `skip`
    when the focus skips it and `AgreeBy skip` when the focus follows it. -/
def AgreeBy (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (skip : Tr L → Option (Tr L) → L → Prop) :
    Tr L → Option (Tr L) → L → Foc L → Prop
  | _, _, _, .full => True
  | .node _ kids, s, above, .on t w =>
    stop g s above = true ∨ AgreeKids g wb skip kids s (nextOf g s above) above (.on t w)
/-- `AgreeBy` on the children of a node. -/
def AgreeKids (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (skip : Tr L → Option (Tr L) → L → Prop) :
    List (Nat × Tr L) → Option (Tr L) → L → L → Foc L → Prop
  | [], _, _, _, _ => True
  | (a, c) :: rest, s, nx, above, f =>
    (match childFoc wb f a with
     | none => skip c (child s a) (stepAbove g nx above a)
     | some f' => AgreeBy g wb skip c (child s a) (stepAbove g nx above a) f') ∧
      AgreeKids g wb skip rest s nx above f
end

/-- The skip condition of `Agree`: the plain walk keeps the skipped child. -/
def SkipSub (g : Alg L) (c : Tr L) (s : Option (Tr L)) (above : L) : Prop := sub g c s above = g.keep c

/-- `Agree`: the plain walk keeps every child that the focus skips. -/
def Agree (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) : Tr L → Option (Tr L) → L → Foc L → Prop :=
  AgreeBy g wb (SkipSub g)

theorem agreeKids_iff (g : Alg L) (wb : Tr L → Option (Tr L) → Bool)
    (skip : Tr L → Option (Tr L) → L → Prop) (f : Foc L) :
    ∀ (kids : List (Nat × Tr L)) (s : Option (Tr L)) (nx above : L),
      AgreeKids g wb skip kids s nx above f ↔
        ∀ p ∈ kids, (match childFoc wb f p.1 with
          | none => skip p.2 (child s p.1) (stepAbove g nx above p.1)
          | some f' => AgreeBy g wb skip p.2 (child s p.1) (stepAbove g nx above p.1) f')
  | [], _, _, _ => by simp [AgreeKids]
  | (a, c) :: rest, s, nx, above => by
    simp only [AgreeKids, List.mem_cons, forall_eq_or_imp, agreeKids_iff g wb skip f rest s nx above]

/-- `Agree` in the form of the spec. -/
theorem agree_on_iff (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (n : Tr L) (s : Option (Tr L))
    (above : L) (t : Tr L) (w : Option (Tr L)) :
    Agree g wb n s above (.on t w) ↔
      (s.isNone && g.isE above) = true ∨
        ∀ p ∈ n.kids, (match childFoc wb (.on t w) p.1 with
          | none => sub g p.2 (child s p.1) (if g.admits p.1 then nextOf g s above else above) = g.keep p.2
          | some f' => Agree g wb p.2 (child s p.1) (if g.admits p.1 then nextOf g s above else above) f') := by
  cases n with
  | node leaf kids =>
    simp only [Agree, AgreeBy, stop, Tr.kids]
    rw [agreeKids_iff]
    rfl

theorem subOnKids_eq (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (f : Foc L) :
    ∀ (kids : List (Nat × Tr L)) (s : Option (Tr L)) (nx above : L),
      (∀ p ∈ kids, ∀ s' above' f', Agree g wb p.2 s' above' f' →
        subOn g wb p.2 s' above' f' = sub g p.2 s' above') →
      AgreeKids g wb (SkipSub g) kids s nx above f →
      subOnKids g wb kids s nx above f = subKids g kids s nx above
  | [], _, _, _, _, _ => rfl
  | (a, c) :: rest, s, nx, above, ih, hA => by
    simp only [AgreeKids] at hA
    obtain ⟨h1, h2⟩ := hA
    have hr := subOnKids_eq g wb f rest s nx above (fun p hp => ih p (List.mem_cons_of_mem _ hp)) h2
    simp only [subOnKids, subKids, hr]
    cases hc : childFoc wb f a with
    | none =>
      simp only [hc] at h1
      simp only [SkipSub] at h1
      rw [h1]
    | some f' =>
      simp only [hc] at h1
      have hc' : subOn g wb c (child s a) (stepAbove g nx above a) f' =
          sub g c (child s a) (stepAbove g nx above a) :=
        ih (a, c) (List.mem_cons_self ..) _ _ _ h1
      dsimp only
      rw [hc']

/-- B2 (main theorem). The focused walk equals the plain walk when the plain walk keeps every
    child that the focus skips. -/
theorem subOn_eq (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (n : Tr L) :
    ∀ (s : Option (Tr L)) (above : L) (f : Foc L), Agree g wb n s above f →
      subOn g wb n s above f = sub g n s above := by
  induction n using Tr.ind with
  | h leaf kids ih =>
    intro s above f hA
    cases f with
    | full => exact subOn_full g wb _ s above
    | on t w =>
      simp only [subOn, sub]
      by_cases hs : stop g s above = true
      · simp only [hs, if_true]
      · simp only [hs]
        have hk : AgreeKids g wb (SkipSub g) kids s (nextOf g s above) above (.on t w) := by
          simp only [Agree, AgreeBy] at hA
          exact hA.resolve_left hs
        rw [subOnKids_eq g wb _ kids s _ above ih hk]

/-! ### No loss means no change -/

/-- The law of `mapChildren`: it returns the input node when the leaf and every child are
    unchanged. -/
def MkId (g : Alg L) : Prop :=
  ∀ n : Tr L, g.mkNode n.leaf (n.kids.map fun p => (p.1, g.keep p.2)) = g.keep n

mutual
/-- `NoLoss`: the walk stops, or the node leaf loses nothing and no child loses anything. -/
def NoLoss (g : Alg L) : Tr L → Option (Tr L) → L → Prop
  | .node leaf kids, s, above =>
    stop g s above = true ∨
      (g.minus leaf (coverOf g s above) = leaf ∧ NoLossKids g kids s (nextOf g s above) above)
/-- `NoLoss` on the children of a node. -/
def NoLossKids (g : Alg L) : List (Nat × Tr L) → Option (Tr L) → L → L → Prop
  | [], _, _, _ => True
  | (a, c) :: rest, s, nx, above =>
    NoLoss g c (child s a) (stepAbove g nx above a) ∧ NoLossKids g rest s nx above
end

theorem noLossKids_iff (g : Alg L) :
    ∀ (kids : List (Nat × Tr L)) (s : Option (Tr L)) (nx above : L),
      NoLossKids g kids s nx above ↔ ∀ p ∈ kids, NoLoss g p.2 (child s p.1) (stepAbove g nx above p.1)
  | [], _, _, _ => by simp [NoLossKids]
  | (a, c) :: rest, s, nx, above => by
    simp only [NoLossKids, List.mem_cons, forall_eq_or_imp, noLossKids_iff g rest s nx above]

/-- `NoLoss` in the form of the spec. -/
theorem noLoss_iff (g : Alg L) (n : Tr L) (s : Option (Tr L)) (above : L) :
    NoLoss g n s above ↔
      (s.isNone && g.isE above) = true ∨
        (g.minus n.leaf (coverOf g s above) = n.leaf ∧
          ∀ p ∈ n.kids, NoLoss g p.2 (child s p.1)
            (if g.admits p.1 then nextOf g s above else above)) := by
  cases n with
  | node leaf kids =>
    simp only [NoLoss, stop, Tr.leaf, Tr.kids]
    rw [noLossKids_iff]
    rfl

theorem subKids_keep (g : Alg L) :
    ∀ (kids : List (Nat × Tr L)) (s : Option (Tr L)) (nx above : L),
      (∀ p ∈ kids, ∀ s' above', NoLoss g p.2 s' above' → sub g p.2 s' above' = g.keep p.2) →
      NoLossKids g kids s nx above →
      subKids g kids s nx above = kids.map (fun p => (p.1, g.keep p.2))
  | [], _, _, _, _, _ => rfl
  | (a, c) :: rest, s, nx, above, ih, hN => by
    simp only [NoLossKids] at hN
    simp only [subKids, List.map_cons,
      ih (a, c) (List.mem_cons_self ..) _ _ hN.1,
      subKids_keep g rest s nx above (fun p hp => ih p (List.mem_cons_of_mem _ hp)) hN.2]

/-- B3. A walk that loses nothing returns the input node. -/
theorem sub_keep (g : Alg L) (hm : MkId g) (n : Tr L) :
    ∀ (s : Option (Tr L)) (above : L), NoLoss g n s above → sub g n s above = g.keep n := by
  induction n using Tr.ind with
  | h leaf kids ih =>
    intro s above hN
    simp only [sub]
    by_cases hs : stop g s above = true
    · simp only [hs, if_true]
    · simp only [hs]
      simp only [NoLoss] at hN
      obtain ⟨hl, hk⟩ := hN.resolve_left hs
      rw [hl, subKids_keep g kids s _ above ih hk]
      exact hm (.node leaf kids)

/-- `AgreeNL`: `Agree` with `NoLoss` for the skipped children. -/
def AgreeNL (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) : Tr L → Option (Tr L) → L → Foc L → Prop :=
  AgreeBy g wb (NoLoss g)

theorem agreeBy_mono (g : Alg L) (wb : Tr L → Option (Tr L) → Bool)
    {skip1 skip2 : Tr L → Option (Tr L) → L → Prop} (hsk : ∀ c s a, skip1 c s a → skip2 c s a)
    (n : Tr L) : ∀ (s : Option (Tr L)) (above : L) (f : Foc L),
      AgreeBy g wb skip1 n s above f → AgreeBy g wb skip2 n s above f := by
  induction n using Tr.ind with
  | h leaf kids ih =>
    intro s above f hA
    cases f with
    | full => trivial
    | on t w =>
      simp only [AgreeBy] at hA ⊢
      rcases hA with hs | hk
      · exact Or.inl hs
      · right
        rw [agreeKids_iff] at hk ⊢
        intro p hp
        have h1 := hk p hp
        revert h1
        cases childFoc wb (.on t w) p.1 with
        | none => exact hsk _ _ _
        | some f' => exact ih p hp _ _ _

/-- B4. Under `MkId`, the focused walk equals the plain walk when the plain walk loses nothing
    in every child that the focus skips. -/
theorem subOn_eq_of_noLoss (g : Alg L) (wb : Tr L → Option (Tr L) → Bool) (hm : MkId g)
    (n : Tr L) (s : Option (Tr L)) (above : L) (f : Foc L) (h : AgreeNL g wb n s above f) :
    subOn g wb n s above f = sub g n s above :=
  subOn_eq g wb n s above f
    (agreeBy_mono g wb (fun c s' a' hn => sub_keep g hm c s' a' hn) n s above f h)

/-! ### B5. Examples on Boolean leaves

  A leaf is `true` (a position) or `false` (no position). The stored trie covers its own
  positions and every position below them. `bMk` and `bKeep` drop empty nodes. -/

/-- Build a node and drop it when it has no leaf and no child. -/
def bMk (leaf : Bool) (ks : List (Nat × Option (Tr Bool))) : Option (Tr Bool) :=
  let kids := ks.filterMap (fun p => p.2.map (fun t => (p.1, t)))
  if !leaf && kids.isEmpty then none else some (.node leaf kids)

/-- Keep a node unless it has no leaf and no child. -/
def bKeep (n : Tr Bool) : Option (Tr Bool) := if !n.leaf && n.kids.isEmpty then none else some n

/-- The Boolean instance of the walk. -/
def bAlg : Alg Bool := ⟨fun a b => a && !b, (· || ·), not, id, id, fun _ => true, bMk, bKeep⟩

/-- The focus never widens. -/
def bNoWiden : Tr Bool → Option (Tr Bool) → Bool := fun _ _ => false

/-- The target `x.f`, `x.g` (fields f = 1, g = 2). -/
def bN : Tr Bool := .node false [(1, .node true []), (2, .node true [])]
/-- The stored trie `x.f`. -/
def bS : Option (Tr Bool) := some (.node false [(1, .node true [])])
/-- The packet `x.f`: the focus follows `f` and skips `g`. -/
def bFocF : Foc Bool := .on (.node false [(1, .node true [])]) none
/-- The packet `x.g`: a too-small focus. It skips `f`, which the stored trie covers. -/
def bFocG : Foc Bool := .on (.node false [(2, .node true [])]) none

/-- The plain walk removes `x.f`. -/
example : sub bAlg bN bS false = some (.node false [(2, .node true [])]) := rfl

/-- The focus skips `x.g` and gives the plain result. -/
example : subOn bAlg bNoWiden bN bS false bFocF = sub bAlg bN bS false := rfl

/-- The same result through B2: `Agree` holds. -/
example : subOn bAlg bNoWiden bN bS false bFocF = sub bAlg bN bS false :=
  subOn_eq bAlg bNoWiden bN bS false bFocF (Or.inr ⟨Or.inr trivial, rfl, trivial⟩)

/-- The too-small focus skips `x.f`, which the plain walk removes. The results differ. -/
theorem bFocG_differs : subOn bAlg bNoWiden bN bS false bFocG ≠ sub bAlg bN bS false := by
  intro h; cases h

/-- `Agree` fails for the too-small focus. -/
theorem bFocG_not_agree : ¬ Agree bAlg bNoWiden bN bS false bFocG := by
  intro h
  exact bFocG_differs (subOn_eq bAlg bNoWiden bN bS false bFocG h)

/-! ## Part C. Compaction on the focus equals compactPacket (Q4, landing item L-1)

  One FLOW row is the list of its leaf positions. -/

/-- `q` is a proper prefix of `p`. -/
def isProperPrefix (q p : List Nat) : Bool := decide (q.length < p.length) && q.isPrefixOf p

/-- The test of `compactPacket` for the leaf position `p`. A node on a proper prefix `q` has a
    leaf, and the tail is ANY or the exclusion admits the next field of `p` after `q`. The test
    reads the original row, so the order of the removals does not matter. -/
def coveredIn (anyTail : Bool) (adm : Nat → Bool) (ps : List (List Nat)) (p : List Nat) : Bool :=
  ps.any fun q => isProperPrefix q p && (anyTail || adm (p.getD q.length 0))

/-- CURRENT `compactPacket`: remove every covered position. -/
def compactPacket (anyTail : Bool) (adm : Nat → Bool) (ps : List (List Nat)) : List (List Nat) :=
  ps.filter fun p => !coveredIn anyTail adm ps p

/-- NEW compaction on the focus: remove the covered positions that the focus shows. -/
def compactOn (vis : List Nat → Bool) (anyTail : Bool) (adm : Nat → Bool) (ps : List (List Nat)) :
    List (List Nat) :=
  ps.filter fun p => !(vis p && coveredIn anyTail adm ps p)

/-- C1. The compaction on the focus equals `compactPacket` when the focus shows every covered
    position. -/
theorem compactOn_eq (vis : List Nat → Bool) (anyTail : Bool) (adm : Nat → Bool)
    (ps : List (List Nat)) (h : ∀ p ∈ ps, coveredIn anyTail adm ps p = true → vis p = true) :
    compactOn vis anyTail adm ps = compactPacket anyTail adm ps := by
  unfold compactOn compactPacket
  apply List.filter_congr
  intro p hp
  cases hc : coveredIn anyTail adm ps p
  · simp
  · simp [h p hp hc]

/-- C2. The compaction on the FULL focus is `compactPacket`. -/
theorem compactOn_full (anyTail : Bool) (adm : Nat → Bool) (ps : List (List Nat)) :
    compactOn (fun _ => true) anyTail adm ps = compactPacket anyTail adm ps :=
  compactOn_eq _ anyTail adm ps (fun _ _ _ => rfl)

/-- C3. The ANY RW row `{f, f.g, h}` (f = 1, g = 2, h = 3). The fresh positions are `{f, f.g}`.
    Both forms remove `f.g`. -/
example : compactPacket true (fun _ => true) [[1], [1, 2], [3]] = [[1], [3]] := by decide
example : compactOn (fun p => [[1], [1, 2]].contains p) true (fun _ => true) [[1], [1, 2], [3]] =
    [[1], [3]] := by decide

/-- C3. A focus that misses the covered position `f.g` keeps it: the hypothesis of C1 is
    necessary. -/
theorem compactOn_small_differs :
    compactOn (fun p => [[1]].contains p) true (fun _ => true) [[1], [1, 2], [3]] ≠
      compactPacket true (fun _ => true) [[1], [1, 2], [3]] := by decide

/-- C3. An `[any-taint]` row with the exclusion `{g}` keeps `f.g`: the exclusion does not admit
    `g`. -/
example : compactPacket false (fun x => x != 2) [[1], [1, 2], [3]] = [[1], [1, 2], [3]] := by decide

/-- C4. `isPrefixOf` is the `take` test of the spec model (`Concrete.below`). -/
theorem isPrefixOf_eq_take (q p : List Nat) : q.isPrefixOf p = decide (p.take q.length = q) := by
  by_cases h : q.isPrefixOf p = true
  · have h1 := List.isPrefixOf_iff_prefix.mp h
    have h2 := List.prefix_iff_eq_take.mp h1
    simp [h, ← h2]
  · have h' : q.isPrefixOf p = false := by
      cases hq : q.isPrefixOf p
      · rfl
      · exact absurd hq h
    rw [h']
    symm
    apply decide_eq_false
    intro he
    apply h
    apply List.isPrefixOf_iff_prefix.mpr
    exact List.prefix_iff_eq_take.mpr he.symm

/-- C4. For a widening header, "some position of the row compacts `p`" in the Q4 spec model
    (`Concrete.dom`, the pointwise `compactPacket` that `vis_sound` reads) is `coveredIn`. -/
theorem dom_eq_coveredIn (h : ApSpec.FocusedFlowGroup.Concrete.Hd)
    (hw : ApSpec.FocusedFlowGroup.Concrete.widen h = true) (ps : List (List Nat)) (p : List Nat) :
    ps.any (fun q => ApSpec.FocusedFlowGroup.Concrete.dom h q p) =
      coveredIn (h.tail == .any) (ApSpec.FocusedFlowGroup.Concrete.admits h.excl) ps p := by
  unfold coveredIn
  congr 1
  funext q
  simp only [ApSpec.FocusedFlowGroup.Concrete.dom, hw, Bool.true_and,
    ApSpec.FocusedFlowGroup.Concrete.below, isProperPrefix, isPrefixOf_eq_take,
    ApSpec.FocusedFlowGroup.Concrete.stepOf]

/-- C5. `compactOn_eq` with its hypothesis in the terms of the spec model: if every position that
    another position of the row compacts (`Concrete.dom`) is in `vis`, the compaction on `vis` is
    `compactPacket`. `vis_sound` gives this hypothesis for the visible positions under F. -/
theorem compactOn_eq_of_dom (h : ApSpec.FocusedFlowGroup.Concrete.Hd)
    (hw : ApSpec.FocusedFlowGroup.Concrete.widen h = true) (vis : List Nat → Bool)
    (ps : List (List Nat))
    (hv : ∀ p ∈ ps, ps.any (fun q => ApSpec.FocusedFlowGroup.Concrete.dom h q p) = true →
      vis p = true) :
    compactOn vis (h.tail == .any) (ApSpec.FocusedFlowGroup.Concrete.admits h.excl) ps =
      compactPacket (h.tail == .any) (ApSpec.FocusedFlowGroup.Concrete.admits h.excl) ps :=
  compactOn_eq vis _ _ ps (fun p hp hc => hv p hp (by rw [dom_eq_coveredIn h hw]; exact hc))

/-! ## Part D. N5: the restored-lane flag keeps Q2 exact for every sequence of operations -/

section N5

open ApSpec.FocusedTaintGroup

variable {A H : Type} [DecidableEq A] [DecidableEq H]

/-- An operation on one lane: `restoreCurrent` of a tree, or one storing call (`addAll`). -/
inductive Op (A H : Type) where
  | restore (r : Row A H)
  | add (P : Row A H)

/-- `restoreCurrent`: append the tree in a fresh slot, with no canonicalization. -/
def restoreIn (L : List (Row A H)) (r : Row A H) : List (Row A H) := L ++ [{ r with id := freshId L }]

/-- CURRENT: every call uses the FULL focus. -/
def stepCur (c : Cfg A H) (n : Nat) (L : List (Row A H)) : Op A H → List (Row A H) × List (Row A H)
  | .restore r => (restoreIn L r, [])
  | .add P => call c false n L P

/-- NEW: the state is the lane and the restored-lane flag. `restoreCurrent` sets the flag. A call
    on a flagged lane uses the FULL focus. A call that stores clears the flag. A call where
    `mergeHeader` changes nothing stores nothing and keeps the flag. -/
def stepNew (c : Cfg A H) (n : Nat) (st : List (Row A H) × Bool) :
    Op A H → (List (Row A H) × Bool) × List (Row A H)
  | .restore r => ((restoreIn st.1 r, true), [])
  | .add P =>
    let res := call c (!st.2) n st.1 P
    ((res.1, st.2 && (mergeIn c st.1 { P with id := freshId st.1 }).isNone), res.2)

/-- The variant with no flag: every call uses the focus (the gap E4). -/
def stepAlways (c : Cfg A H) (n : Nat) (L : List (Row A H)) : Op A H → List (Row A H) × List (Row A H)
  | .restore r => (restoreIn L r, [])
  | .add P => call c true n L P

/-- A run of operations: the final state and the fresh parts of each operation. -/
def runWith {S : Type} (step : S → Op A H → S × List (Row A H)) :
    S → List (Op A H) → S × List (List (Row A H))
  | st, [] => (st, [])
  | st, o :: os =>
    let r := step st o
    let rest := runWith step r.1 os
    (rest.1, r.2 :: rest.2)

/-- CURRENT run from the empty lane. -/
def runCur (c : Cfg A H) (n : Nat) (ops : List (Op A H)) : List (Row A H) × List (List (Row A H)) :=
  runWith (stepCur c n) [] ops

/-- NEW run from the empty lane with the flag clear. -/
def runNew (c : Cfg A H) (n : Nat) (ops : List (Op A H)) :
    (List (Row A H) × Bool) × List (List (Row A H)) :=
  runWith (stepNew c n) ([], false) ops

/-- The run of the variant with no flag. -/
def runAlways (c : Cfg A H) (n : Nat) (ops : List (Op A H)) : List (Row A H) × List (List (Row A H)) :=
  runWith (stepAlways c n) [] ops

theorem restoreIn_nodup {L : List (Row A H)} (r : Row A H) (hnd : (L.map (·.id)).Nodup) :
    ((restoreIn L r).map (·.id)).Nodup := by
  unfold restoreIn
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, by simp, ?_⟩
  intro a ha b hb
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst hb
  intro he
  subst he
  exact freshId_not_mem L ha

/-- A call that stores (`mergeHeader` changed the list) leaves a fixpoint. -/
theorem call_store_fixpoint {c : Cfg A H} {n : Nat} (hx : ∀ M, exits c n M) (L : List (Row A H))
    (P : Row A H) (h : (mergeIn c L { P with id := freshId L }).isNone = false) :
    Fixpoint c (call c false n L P).1 := by
  unfold call
  split
  · rename_i hm
    rw [hm] at h
    cases h
  · rename_i M _
    exact exit_fixpoint c n M (hx M)

theorem runN5_from {c : Cfg A H} (hl : Laws c) (hr : RulesOk c) {n : Nat} (hx : ∀ M, exits c n M) :
    ∀ (ops : List (Op A H)) (L : List (Row A H)) (fl : Bool),
      (fl = false → Fixpoint c L) → (L.map (·.id)).Nodup →
      (runWith (stepNew c n) (L, fl) ops).1.1 = (runWith (stepCur c n) L ops).1 ∧
        (runWith (stepNew c n) (L, fl) ops).2 = (runWith (stepCur c n) L ops).2
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | .restore r :: ops, L, _, _, hnd => by
    have ih := runN5_from hl hr hx ops (restoreIn L r) true (fun h => by cases h)
      (restoreIn_nodup r hnd)
    simp only [runWith, stepNew, stepCur]
    exact ⟨ih.1, by rw [ih.2]⟩
  | .add P :: ops, L, false, hF, hnd => by
    have heq := call_eq hl n P (fixpoint_canonical (hF rfl) hnd)
    have ih := runN5_from hl hr hx ops (call c false n L P).1 false
      (fun _ => call_fixpoint_full n P (hF rfl) hx) (call_nodup hr false n P hnd)
    simp only [runWith, stepNew, stepCur, Bool.not_false, Bool.false_and, heq]
    exact ⟨ih.1, by rw [ih.2]⟩
  | .add P :: ops, L, true, _, hnd => by
    have ih := runN5_from hl hr hx ops (call c false n L P).1
      (mergeIn c L { P with id := freshId L }).isNone
      (fun h => call_store_fixpoint hx L P h) (call_nodup hr false n P hnd)
    simp only [runWith, stepNew, stepCur, Bool.not_true, Bool.true_and]
    exact ⟨ih.1, by rw [ih.2]⟩

/-- D1 (N5). With the restored-lane flag, every sequence of restores and calls from the empty
    lane gives the CURRENT final lane and the CURRENT fresh parts. -/
theorem runN5_eq {c : Cfg A H} (hl : Laws c) (hr : RulesOk c) {n : Nat} (hx : ∀ M, exits c n M)
    (ops : List (Op A H)) :
    (runNew c n ops).1.1 = (runCur c n ops).1 ∧ (runNew c n ops).2 = (runCur c n ops).2 :=
  runN5_from hl hr hx ops [] false (fun _ => empty_fixpoint hr) List.nodup_nil

/-! ### D2. The E4 example

  `restoreCurrent` puts the E4 slice (`x.f.*` and `x.f.g.*` in one RW `[any]` row) into an empty
  lane. Then the E4 packet `x.h.*` comes. -/

/-- The E4 slice as a tree to restore. It lands in slot 1, so the lane is `e4L0`. -/
def e4Slice : Row Atom Hdr := ⟨0, hRW, [([1], .an 7), ([1, 2], .an 7)]⟩

/-- Restore the E4 slice, then add the E4 packet. -/
def e4Ops : List (Op Atom Hdr) := [.restore e4Slice, .add e4P]

example : restoreIn [] e4Slice = e4L0 := by decide

/-- With the flag, NEW gives the CURRENT lane and fresh parts. The storing call clears the
    flag. -/
theorem e4_flag_eq : (runNew K 4 e4Ops).1.1 = (runCur K 4 e4Ops).1 ∧
    (runNew K 4 e4Ops).2 = (runCur K 4 e4Ops).2 ∧ (runNew K 4 e4Ops).1.2 = false := by decide

/-- CURRENT compacts `x.f.g.*` away. -/
example : runCur K 4 e4Ops = ([⟨1, hRW, [([1], .an 7), ([3], .an 7)]⟩], [[], [⟨1, hRW, [([3], .an 7)]⟩]]) := by
  decide

/-- Without the flag, the focused call keeps `x.f.g.*`: the final lane differs. -/
theorem e4_noflag_differs : (runAlways K 4 e4Ops).1 ≠ (runCur K 4 e4Ops).1 := by decide

end N5

/-! ## Part E. Axioms -/

#print axioms compactGuard_eq
#print axioms belowOk_eq
#print axioms sub_eq_spec
#print axioms subOn_full
#print axioms subOn_on_eq_spec
#print axioms agree_on_iff
#print axioms subOn_eq
#print axioms noLoss_iff
#print axioms sub_keep
#print axioms subOn_eq_of_noLoss
#print axioms bFocG_differs
#print axioms bFocG_not_agree
#print axioms compactOn_eq
#print axioms compactOn_full
#print axioms compactOn_small_differs
#print axioms isPrefixOf_eq_take
#print axioms dom_eq_coveredIn
#print axioms compactOn_eq_of_dom
#print axioms runN5_eq
#print axioms e4_flag_eq
#print axioms e4_noflag_differs

end ApSpec.FocusImpl
