import ApSpec.RoAny

/-!
  ApSpec.AnyKinds — the `[any]` kinds `[ro-any](requirement)`, `[wo-any]`, `[rw-any]` (spec/any-kinds.md).

  The kinds replace CURRENT `[any]`: `forget` maps each kind to `[any]`. Requirement R0 (spec §1): for every operation,
  the `forget` image of the NEW result is the CURRENT result, or a part of it; the number of facts, rows and starts does
  not grow. The only NEW rule is the key rule (spec §9): it drops the D reply of an `[ro-any]` row read by a NORMAL must
  actual when the TWIN (a CURRENT must start of the same demand, spec §3) has an N result that covers the row target.

  Model.
  * §1 Kinds, their meaning per premise instance (`ApSpec.RoAny.Rel`), the claim (the start exclusions for which the
    key rule acts), `forget`.
  * §2 The join: a semilattice up to `Kind.Same`, claim-decreasing; the D replies of a caller do not depend on the
    arrival order (`dreply_perm`). The precise join (U-K1 option b) only adds claims and is order-dependent (vector).
  * §3 The store: one row per position, kinds joined; the `forget` image equals the CURRENT store (`insert_forget`).
    VECTOR: the step-1 prototype law (V1) keeps two rows and depends on the order.
  * §4 Transfer inside a STAR start and the twin view: if the STAR start gives a MAY row whose kind claims the start
    exclusion, the twin gives `[any-taint]/∅` N at the same point (`view_run`, `ro_run_twin_normal`). `forget` commutes
    with each step (`step_forget`). VECTORS: a write keep, a cleaner or a D row must drop ro.
  * §5 The twin: C2 gives a must premise only at or above the entry (`twin_at_or_above`). The covering twin: a must
    start at a prefix of the STAR premise (`coverExclusion`); its sub-instance is the ASSUMED engine property A1
    (`SubInstance`, spec §3.3); under A1 the covering twin covers every ro row target (`ro_run_cover_twin`).
  * §6 Demand intersection of the exit: ro survives only where the twin keeps `[any-taint]/∅`.
  * §7 The key rule: NEW results are CURRENT results (`key_rule_R0`), no more results (`key_rule_fewer_demand`), and each
    dropped D reply is covered by a twin result (`key_rule_covered`). VECTOR: the step-1 rule (V2) adds a fact.
  * §8 Hand-off and emission read only `forget`.
  * §9 Normalization (`ApSpec.RoAny.normalize_iff`) and the VECTORS of proposal N2.

  Model differences (spec §23): one premise instance and one target position per row; one exit point; a callee row
  stands for a callee whose own twin behaves as this theorem says (induction over the call depth, not mechanized);
  marks are not modeled; a cleaner and a cut keep only the `[any]` residual; exclusion lists stand for sets (`SameSet`);
  A1 is assumed.
-/

namespace ApSpec.AnyKinds
open ApSpec.RoAny

/-! ## §1 Kinds, meaning, claim, forget -/

/-- The NEW `[any]` kinds. -/
inductive Kind where
  | ro (requirement : Req)
  | wo
  | rw

instance Req.decAdmitsE (requirement : Req) (exclusion : List Nat) : Decidable (requirement.AdmitsE exclusion) :=
  match requirement with
  | .all => inferInstanceAs (Decidable (exclusion = []))
  | .first accessors => inferInstanceAs (Decidable (∀ accessor, accessor ∈ accessors → accessor ∉ exclusion))

/-- The claim: the key rule acts for a must actual whose start exclusion is `exclusion`. -/
def Kind.Claims : Kind → List Nat → Prop
  | .ro requirement, exclusion => requirement.AdmitsE exclusion
  | .wo, _ => False
  | .rw, _ => False

instance Kind.decClaims (kind : Kind) (exclusion : List Nat) : Decidable (kind.Claims exclusion) :=
  match kind with
  | .ro requirement => Req.decAdmitsE requirement exclusion
  | .wo => inferInstanceAs (Decidable False)
  | .rw => inferInstanceAs (Decidable False)

/-- The meaning of a row of each kind under one premise instance (`ApSpec.RoAny`). -/
def Kind.Den : Kind → Rel → Prop
  | .ro requirement, rowRelation => Ro requirement rowRelation
  | .wo, rowRelation => Wo rowRelation
  | .rw, rowRelation => May rowRelation

/-- Each kind refines the CURRENT `[any]` meaning (a MAY flow exists). -/
theorem den_forget (kind : Kind) (rowRelation : Rel) (hmeaning : kind.Den rowRelation) : May rowRelation := by
  cases kind with
  | ro requirement =>
    obtain ⟨source, hflow, _⟩ := hmeaning []
    exact ⟨[], source, hflow⟩
  | wo =>
    obtain ⟨target, hflow⟩ := hmeaning []
    exact ⟨target, [], hflow⟩
  | rw => exact hmeaning

/-- Soundness of the claim: a row whose kind claims the exclusion of a must instance taints every target location. -/
theorem claim_sound (kind : Kind) (rowRelation : Rel) (taint : Path → Prop) (exclusion : List Nat)
    (hmeaning : kind.Den rowRelation) (hclaim : kind.Claims exclusion) (hmust : MustInst taint exclusion) :
    ∀ target, Image rowRelation taint target := by
  cases kind with
  | ro requirement => exact key_rule_sound requirement rowRelation taint exclusion hmeaning hclaim hmust
  | wo => exact False.elim hclaim
  | rw => exact False.elim hclaim

/-- CURRENT tails. -/
inductive CTail where
  | star
  | exact
  | anyTaint
  | any
  deriving DecidableEq

/-- NEW tails: `[any]` carries a kind. -/
inductive NTail where
  | star
  | exact
  | anyTaint
  | any (kind : Kind)

def NTail.forget : NTail → CTail
  | .star => .star
  | .exact => .exact
  | .anyTaint => .anyTaint
  | .any _ => .any

theorem forget_any (kind : Kind) : (NTail.any kind).forget = CTail.any := rfl

theorem Req.admits_nil (requirement : Req) : requirement.AdmitsE [] := by
  cases requirement with
  | all => rfl
  | first accessors => intro accessor _ hmem; nomatch hmem

/-! ## §2 The join -/

def Req.join : Req → Req → Req
  | .all, _ => .all
  | .first _, .all => .all
  | .first accessors1, .first accessors2 => .first (accessors1 ++ accessors2)

/-- The conservative join: the claim of the join is the intersection of the claims (`Kind.join_claims`). -/
def Kind.join : Kind → Kind → Kind
  | .ro requirement1, .ro requirement2 => .ro (Req.join requirement1 requirement2)
  | .wo, .wo => .wo
  | .ro _, .wo => .rw
  | .ro _, .rw => .rw
  | .wo, .ro _ => .rw
  | .wo, .rw => .rw
  | .rw, _ => .rw

/-- The same meaning: the same class and the same accessor set. -/
def Req.Same : Req → Req → Prop
  | .all, .all => True
  | .first accessors1, .first accessors2 => ∀ accessor, accessor ∈ accessors1 ↔ accessor ∈ accessors2
  | .all, .first _ => False
  | .first _, .all => False

def Kind.Same : Kind → Kind → Prop
  | .ro requirement1, .ro requirement2 => Req.Same requirement1 requirement2
  | .wo, .wo => True
  | .rw, .rw => True
  | .ro _, .wo => False
  | .ro _, .rw => False
  | .wo, .ro _ => False
  | .wo, .rw => False
  | .rw, .ro _ => False
  | .rw, .wo => False

theorem Req.same_refl (requirement : Req) : Req.Same requirement requirement := by
  cases requirement with
  | all => trivial
  | first accessors => intro accessor; exact Iff.rfl

theorem Req.same_symm {requirement1 requirement2 : Req} (hsame : Req.Same requirement1 requirement2) :
    Req.Same requirement2 requirement1 := by
  cases requirement1 <;> cases requirement2 <;> simp only [Req.Same] at hsame ⊢
  intro accessor; exact (hsame accessor).symm

theorem Req.same_trans {requirement1 requirement2 requirement3 : Req} (hsame12 : Req.Same requirement1 requirement2)
    (hsame23 : Req.Same requirement2 requirement3) : Req.Same requirement1 requirement3 := by
  cases requirement1 <;> cases requirement2 <;> cases requirement3 <;> simp only [Req.Same] at hsame12 hsame23 ⊢
  intro accessor; exact (hsame12 accessor).trans (hsame23 accessor)

theorem Kind.same_refl (kind : Kind) : Kind.Same kind kind := by
  cases kind with
  | ro requirement => exact Req.same_refl requirement
  | wo => trivial
  | rw => trivial

theorem Kind.same_symm {kind1 kind2 : Kind} (hsame : Kind.Same kind1 kind2) : Kind.Same kind2 kind1 := by
  cases kind1 <;> cases kind2 <;> simp only [Kind.Same] at hsame ⊢
  exact Req.same_symm hsame

theorem Kind.same_trans {kind1 kind2 kind3 : Kind} (hsame12 : Kind.Same kind1 kind2) (hsame23 : Kind.Same kind2 kind3) :
    Kind.Same kind1 kind3 := by
  cases kind1 <;> cases kind2 <;> cases kind3 <;> simp only [Kind.Same] at hsame12 hsame23 ⊢
  exact Req.same_trans hsame12 hsame23

theorem Req.join_comm (requirement1 requirement2 : Req) :
    Req.Same (Req.join requirement1 requirement2) (Req.join requirement2 requirement1) := by
  cases requirement1 <;> cases requirement2 <;> simp only [Req.join, Req.Same]
  intro accessor; simp only [List.mem_append]; exact Or.comm

theorem Req.join_assoc (requirement1 requirement2 requirement3 : Req) :
    Req.Same (Req.join (Req.join requirement1 requirement2) requirement3)
      (Req.join requirement1 (Req.join requirement2 requirement3)) := by
  cases requirement1 <;> cases requirement2 <;> cases requirement3 <;> simp only [Req.join, Req.Same]
  intro accessor; simp only [List.append_assoc]

theorem Req.join_idem (requirement : Req) : Req.Same (Req.join requirement requirement) requirement := by
  cases requirement <;> simp only [Req.join, Req.Same]
  intro accessor; simp only [List.mem_append, or_self]

theorem Req.join_congr {requirement1 requirement1' requirement2 requirement2' : Req}
    (hsame1 : Req.Same requirement1 requirement1') (hsame2 : Req.Same requirement2 requirement2') :
    Req.Same (Req.join requirement1 requirement2) (Req.join requirement1' requirement2') := by
  cases requirement1 <;> cases requirement1' <;> cases requirement2 <;> cases requirement2' <;>
    simp only [Req.Same, Req.join] at hsame1 hsame2 ⊢
  intro accessor; simp only [List.mem_append]; exact or_congr (hsame1 accessor) (hsame2 accessor)

theorem Kind.join_comm (kind1 kind2 : Kind) : Kind.Same (kind1.join kind2) (kind2.join kind1) := by
  cases kind1 <;> cases kind2 <;> simp only [Kind.join, Kind.Same]
  exact Req.join_comm _ _

theorem Kind.join_assoc (kind1 kind2 kind3 : Kind) :
    Kind.Same ((kind1.join kind2).join kind3) (kind1.join (kind2.join kind3)) := by
  cases kind1 <;> cases kind2 <;> cases kind3 <;> simp only [Kind.join, Kind.Same]
  exact Req.join_assoc _ _ _

theorem Kind.join_idem (kind : Kind) : Kind.Same (kind.join kind) kind := by
  cases kind <;> simp only [Kind.join, Kind.Same]
  exact Req.join_idem _

theorem Kind.join_congr {kind1 kind1' kind2 kind2' : Kind} (hsame1 : Kind.Same kind1 kind1')
    (hsame2 : Kind.Same kind2 kind2') : Kind.Same (kind1.join kind2) (kind1'.join kind2') := by
  cases kind1 <;> cases kind1' <;> cases kind2 <;> cases kind2' <;> simp only [Kind.Same, Kind.join] at hsame1 hsame2 ⊢
  exact Req.join_congr hsame1 hsame2

/-- Kinds with the same meaning have the same claim. -/
theorem Kind.claims_same {kind1 kind2 : Kind} (hsame : Kind.Same kind1 kind2) (exclusion : List Nat) :
    kind1.Claims exclusion ↔ kind2.Claims exclusion := by
  cases kind1 <;> cases kind2 <;> simp only [Kind.Same] at hsame <;> simp only [Kind.Claims]
  rename_i requirement1 requirement2
  cases requirement1 <;> cases requirement2 <;> simp only [Req.Same] at hsame <;> simp only [Req.AdmitsE]
  exact ⟨fun hadmits accessor hmem => hadmits accessor ((hsame accessor).2 hmem),
    fun hadmits accessor hmem => hadmits accessor ((hsame accessor).1 hmem)⟩

/-- The join is conservative: its claim is part of each claim. -/
theorem Kind.join_claims (kind1 kind2 : Kind) (exclusion : List Nat) (hclaim : (kind1.join kind2).Claims exclusion) :
    kind1.Claims exclusion ∧ kind2.Claims exclusion := by
  cases kind1 <;> cases kind2 <;> simp only [Kind.join, Kind.Claims] at hclaim ⊢
  rename_i requirement1 requirement2
  cases requirement1 <;> cases requirement2 <;> simp only [Req.join, Req.AdmitsE] at hclaim ⊢
  · exact ⟨hclaim, hclaim⟩
  · subst hclaim; exact ⟨rfl, Req.admits_nil (.first _)⟩
  · subst hclaim; exact ⟨Req.admits_nil (.first _), rfl⟩
  · exact ⟨fun accessor hmem => hclaim accessor (List.mem_append_left _ hmem),
      fun accessor hmem => hclaim accessor (List.mem_append_right _ hmem)⟩

/-- If one derivation is `ro(requirement1)`, the union of the two flows is `ro(requirement1 ⊔ requirement2)`. -/
theorem Kind.join_den_left (requirement1 requirement2 : Req) (relation1 relation2 : Rel)
    (hro : Ro requirement1 relation1) :
    Ro (Req.join requirement1 requirement2) (fun target source => relation1 target source ∨ relation2 target source) := by
  intro target
  obtain ⟨source, hflow, hshape⟩ := hro target
  refine ⟨source, Or.inl hflow, ?_⟩
  cases requirement1 <;> cases requirement2 <;> simp only [Req.join, Req.Src] at hshape ⊢
  obtain ⟨accessor, rest, hsource, hmem⟩ := hshape
  exact ⟨accessor, rest, hsource, List.mem_append_left _ hmem⟩

theorem fold_claims (exclusion : List Nat) :
    ∀ (rows : List Kind) (kind : Kind), (rows.foldl Kind.join kind).Claims exclusion → kind.Claims exclusion := by
  intro rows
  induction rows with
  | nil => intro kind h; exact h
  | cons row rest ih =>
    intro kind h
    exact (Kind.join_claims kind row exclusion (ih (kind.join row) h)).1

theorem fold_congr : ∀ (rows : List Kind) {kind1 kind2 : Kind}, Kind.Same kind1 kind2 →
    Kind.Same (rows.foldl Kind.join kind1) (rows.foldl Kind.join kind2) := by
  intro rows
  induction rows with
  | nil => intro k k' h; exact h
  | cons row rest ih => intro k k' h; exact ih (Kind.join_congr h (Kind.same_refl row))

theorem join_swap (kind kind1 kind2 : Kind) : Kind.Same ((kind.join kind1).join kind2) ((kind.join kind2).join kind1) := by
  refine Kind.same_trans (Kind.join_assoc kind kind1 kind2) ?_
  refine Kind.same_trans (Kind.join_congr (Kind.same_refl kind) (Kind.join_comm kind1 kind2)) ?_
  exact Kind.same_symm (Kind.join_assoc kind kind2 kind1)

/-- Order independence of the joined kind. -/
theorem fold_perm {rows reordered : List Kind} (hperm : rows.Perm reordered) :
    ∀ kind, Kind.Same (rows.foldl Kind.join kind) (reordered.foldl Kind.join kind) := by
  induction hperm with
  | nil => intro kind; exact Kind.same_refl kind
  | cons row _ ih => intro kind; exact ih (kind.join row)
  | swap first second rest => intro kind; exact fold_congr rest (join_swap kind second first)
  | trans _ _ ih1 ih2 => intro kind; exact Kind.same_trans (ih1 kind) (ih2 kind)

/-- A monotone caller: the rows of one position arrive in the order `rows`; a D reply appears as soon as the current
    kind does not claim the start exclusion, and it is never taken back. Generic in the kind representation. -/
def DReply {KindT : Type} (claims : KindT → List Nat → Prop) (join : KindT → KindT → KindT) (exclusion : List Nat) :
    KindT → List KindT → Prop
  | kind, [] => ¬ claims kind exclusion
  | kind, row :: rest => ¬ claims kind exclusion ∨ DReply claims join exclusion (join kind row) rest

/-- With the conservative join, a D reply appears exactly when the final kind does not claim. -/
theorem dreply_final (exclusion : List Nat) :
    ∀ (rows : List Kind) (kind : Kind),
      DReply Kind.Claims Kind.join exclusion kind rows ↔ ¬ (rows.foldl Kind.join kind).Claims exclusion := by
  intro rows
  induction rows with
  | nil => intro kind; exact Iff.rfl
  | cons row rest ih =>
    intro kind
    constructor
    · intro h
      cases h with
      | inl hn =>
        intro hc
        exact hn (Kind.join_claims kind row exclusion (fold_claims exclusion rest (kind.join row) hc)).1
      | inr h' => exact (ih (kind.join row)).1 h'
    · intro h
      exact Or.inr ((ih (kind.join row)).2 h)

/-- The D replies do not depend on the arrival order. -/
theorem dreply_perm (exclusion : List Nat) {rows reordered : List Kind} (hperm : rows.Perm reordered) (kind : Kind) :
    DReply Kind.Claims Kind.join exclusion kind rows ↔ DReply Kind.Claims Kind.join exclusion kind reordered := by
  rw [dreply_final, dreply_final]
  exact not_congr (Kind.claims_same (fold_perm hperm kind) exclusion)

/-- The first-wins approximation of the precise join: the first ro wins over a later plain row (also the step-1
    prototype store law). -/
def Kind.joinFirstRo : Kind → Kind → Kind
  | .ro requirement, _ => .ro requirement
  | .wo, .ro requirement => .ro requirement
  | .rw, .ro requirement => .ro requirement
  | .wo, .wo => .wo
  | .wo, .rw => .rw
  | .rw, .wo => .rw
  | .rw, .rw => .rw

/-- VECTOR: with a claim-increasing join the D reply depends on the arrival order. -/
theorem claim_increasing_join_order_dependent :
    DReply Kind.Claims Kind.joinFirstRo [] .rw [.ro (.first [1])] ∧
      ¬ DReply Kind.Claims Kind.joinFirstRo [] (.ro (.first [1])) [.rw] := by
  have hclaim : (Kind.ro (.first [1])).Claims [] := Req.admits_nil (.first [1])
  refine ⟨Or.inl (fun h => h), ?_⟩
  intro h
  cases h with
  | inl h => exact h hclaim
  | inr h => exact h hclaim

/-- U-K1 option (b), the precise join: the requirements of the ro derivations at one position; the claim is their
    disjunction; a plain derivation adds nothing. -/
def preciseClaims (requirements : List Req) (exclusion : List Nat) : Prop :=
  ∃ requirement, requirement ∈ requirements ∧ requirement.AdmitsE exclusion

def preciseJoin (requirements1 requirements2 : List Req) : List Req := requirements1 ++ requirements2

/-- The precise join only adds claims: a stored row never needs a re-delivery. -/
theorem precise_join_mono (requirements1 requirements2 : List Req) (exclusion : List Nat)
    (hclaim : preciseClaims requirements1 exclusion) :
    preciseClaims (preciseJoin requirements1 requirements2) exclusion := by
  obtain ⟨requirement, hmem, hadmits⟩ := hclaim
  exact ⟨requirement, List.mem_append_left _ hmem, hadmits⟩

/-- Soundness of the precise claim: one ro derivation that admits the exclusion taints every target location of the
    union of the derivations (∀ target ∃ source survives a union). -/
theorem precise_claim_sound (requirement : Req) (derivation other : Rel) (taint : Path → Prop) (exclusion : List Nat)
    (hro : Ro requirement derivation) (hadmits : requirement.AdmitsE exclusion) (hmust : MustInst taint exclusion) :
    ∀ target, Image (fun target source => derivation target source ∨ other target source) taint target := by
  intro target
  obtain ⟨source, hflow, htaint⟩ := key_rule_sound requirement derivation taint exclusion hro hadmits hmust target
  exact ⟨source, Or.inl hflow, htaint⟩

/-- VECTOR: with the precise join the D reply depends on the arrival order: a plain derivation first gives a D reply that
    a later ro derivation does not take back. -/
theorem precise_join_order_dependent :
    DReply preciseClaims preciseJoin [] [] [[.first [1]]] ∧ ¬ DReply preciseClaims preciseJoin [] [.first [1]] [[]] := by
  have hclaim : preciseClaims [.first [1]] [] := ⟨.first [1], List.mem_singleton_self _, Req.admits_nil (.first [1])⟩
  refine ⟨Or.inl ?_, ?_⟩
  · intro h
    obtain ⟨_, hmem, _⟩ := h
    nomatch hmem
  · intro h
    cases h with
    | inl h => exact h hclaim
    | inr h => exact h hclaim

/-! ## §3 The store: one row per position -/

structure Row (Pos : Type) where
  position : Pos
  kind : Kind

/-- CURRENT insertion (FlowGroup law, abstract cover relation): a covered new row is dropped; a new row removes the
    rows that it covers. `covers` is reflexive: an equal row is a duplicate. -/
def insertCurrent {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (store : List Pos) (newPosition : Pos) :
    List Pos :=
  if store.any (fun stored => covers stored newPosition) then store
  else newPosition :: store.filter (fun stored => !covers newPosition stored)

/-- NEW insertion: the same decisions on positions; at an equal position the kinds join. -/
def insertNew {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (store : List (Row Pos)) (newRow : Row Pos) :
    List (Row Pos) :=
  if store.any (fun stored => decide (stored.position = newRow.position)) then
    store.map (fun stored =>
      if stored.position = newRow.position then { stored with kind := stored.kind.join newRow.kind } else stored)
  else if store.any (fun stored => covers stored.position newRow.position) then store
  else newRow :: store.filter (fun stored => !covers newRow.position stored.position)

/-- R0 for the store: the `forget` image (the positions) of the NEW store is the CURRENT store. -/
theorem insert_forget {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool)
    (hreflexive : ∀ position, covers position position = true) (store : List (Row Pos)) (newRow : Row Pos) :
    (insertNew covers store newRow).map Row.position =
      insertCurrent covers (store.map Row.position) newRow.position := by
  unfold insertNew insertCurrent
  by_cases h1 : store.any (fun stored => decide (stored.position = newRow.position)) = true
  · have hc : (store.map Row.position).any (fun stored => covers stored newRow.position) = true := by
      rw [List.any_eq_true] at h1 ⊢
      obtain ⟨stored, hmem, heq⟩ := h1
      refine ⟨stored.position, List.mem_map_of_mem hmem, ?_⟩
      rw [of_decide_eq_true heq]; exact hreflexive _
    rw [if_pos h1, if_pos hc, List.map_map]
    apply List.map_congr_left
    intro stored _
    simp only [Function.comp]
    split <;> rfl
  · rw [if_neg h1]
    have hany : (store.map Row.position).any (fun stored => covers stored newRow.position) =
        store.any (fun stored => covers stored.position newRow.position) := by
      rw [List.any_map]; rfl
    by_cases h2 : store.any (fun stored => covers stored.position newRow.position) = true
    · rw [if_pos h2, if_pos (hany.trans h2)]
    · rw [if_neg h2, if_neg (by rw [hany]; exact h2), List.map_cons, List.filter_map]
      rfl

/-- R0 for the store: the row count is the CURRENT row count. -/
theorem insert_count {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool)
    (hreflexive : ∀ position, covers position position = true) (store : List (Row Pos)) (newRow : Row Pos) :
    (insertNew covers store newRow).length = (insertCurrent covers (store.map Row.position) newRow.position).length := by
  rw [← insert_forget covers hreflexive store newRow, List.length_map]

def Kind.isRo : Kind → Bool
  | .ro _ => true
  | .wo => false
  | .rw => false

/-- The step-1 prototype law (RO1 + RO5): rows are keyed by the ro bit, and a plain row never covers an ro row. -/
def insertProto {Pos : Type} [DecidableEq Pos] (store : List (Row Pos)) (newRow : Row Pos) : List (Row Pos) :=
  if store.any (fun stored => decide (stored.position = newRow.position) && (!newRow.kind.isRo || stored.kind.isRo))
  then store
  else newRow :: store

/-- VECTOR (V1): the prototype keeps two rows at one position where CURRENT keeps one. -/
theorem proto_store_grows :
    (insertProto [(⟨0, .rw⟩ : Row Nat)] ⟨0, .ro (.first [1])⟩).length = 2 ∧
      (insertCurrent (fun position1 position2 => decide (position1 = position2)) [0] 0).length = 1 := by
  constructor <;> rfl

/-- VECTOR (V1): the prototype row count depends on the arrival order. -/
theorem proto_store_order_dependent :
    (insertProto [(⟨0, .ro (.first [1])⟩ : Row Nat)] ⟨0, .rw⟩).length = 1 := rfl

/-! ## §4 Transfer inside a STAR start, and the twin view -/

/-- A fact of a STAR start (FLOW, forward restricted run): a STAR image of the premise root with its exclusion and
    layer (`normal`), or a MAY fact (always D) with its kind. -/
inductive StarRunFact where
  | star (exclusion : List Nat) (normal : Bool)
  | may (kind : Kind)

/-- A fact of the twin (the CURRENT must start) at the same point. -/
inductive TwinFact where
  | must (exclusion : List Nat)
  | may
  | none

/-- Where a STAR-start fact meets the premise of a callee row. -/
inductive CallPos where
  | atPremise
  | above (first : Nat)

/-- FLOW steps (ap.md §4.1, §4.4, §4.7, §4.3). -/
inductive Step where
  /-- below, rest = [], STAR target; the keep edge of a strong write has the edge exclusion `{field}` -/
  | move (edgeExclusion : List Nat)
  /-- below, rest ≠ [], STAR target, admitted -/
  | moveDeep
  /-- above: a read whose hidden path starts with `first`; STAR target -/
  | read (first : Nat) (edgeExclusion : List Nat)
  /-- a may edge: `[any]` target (W6) -/
  | mayEdge
  /-- the field-limit cut -/
  | cut
  /-- an all-marks cleaner strictly below the fact; it cleans `accessor` -/
  | clean (accessor : Nat)
  /-- a D STAR row (the layer becomes D) -/
  | demandRow
  /-- a callee `[any]` row of kind `rowKind`; `calleeTwin`: the callee twin exists (§5) -/
  | callRow (rowKind : Kind) (position : CallPos) (calleeTwin : Bool)

/-- The kind of a read below a STAR fact (creation). -/
def createKind (normal : Bool) (first : Nat) (edgeExclusion : List Nat) : Kind :=
  if normal = true ∧ edgeExclusion = [] then .ro (.first [first]) else .rw

/-- A read from a MAY value. -/
def readKind : Kind → Kind
  | .ro requirement => .ro requirement
  | .wo => .rw
  | .rw => .rw

/-- The cut of a MAY value. -/
def cutKind : Kind → Kind
  | .ro _ => .rw
  | .wo => .wo
  | .rw => .rw

/-- A callee ro row applied to a STAR fact. -/
def callKindStar (rowKind : Kind) (position : CallPos) (calleeTwin normal : Bool) (exclusion : List Nat) : Kind :=
  match rowKind, position with
  | .ro requirement, .atPremise =>
    if normal = true ∧ calleeTwin = true ∧ requirement.AdmitsE exclusion then .ro requirement else .rw
  | .ro _, .above first => if normal = true ∧ calleeTwin = true then .ro (.first [first]) else .rw
  | .wo, _ => .rw
  | .rw, _ => .rw

/-- A callee ro row applied to a MAY value. -/
def callKindMay (rowKind : Kind) (calleeTwin : Bool) (inputKind : Kind) : Kind :=
  match rowKind, inputKind with
  | .ro _, .ro inputRequirement => if calleeTwin = true then .ro inputRequirement else .rw
  | _, _ => .rw

/-- CURRENT transfer with the NEW kind annotation (`none`: no fact). -/
def stepStar : Step → StarRunFact → Option StarRunFact
  | .move edgeExclusion, .star exclusion normal => some (.star (exclusion ++ edgeExclusion) normal)
  | .moveDeep, .star exclusion normal => some (.star exclusion normal)
  | .read first edgeExclusion, .star exclusion normal =>
    if first ∈ exclusion then none else some (.may (createKind normal first edgeExclusion))
  | .mayEdge, .star _ _ => some (.may .rw)
  | .cut, .star exclusion normal => some (.may (if normal = true ∧ exclusion = [] then .wo else .rw))
  | .clean _, .star _ _ => some (.may .rw)
  | .demandRow, .star exclusion _ => some (.star exclusion false)
  | .callRow rowKind .atPremise calleeTwin, .star exclusion normal =>
    some (.may (callKindStar rowKind .atPremise calleeTwin normal exclusion))
  | .callRow rowKind (.above first) calleeTwin, .star exclusion normal =>
    if first ∈ exclusion then none else some (.may (callKindStar rowKind (.above first) calleeTwin normal exclusion))
  | .move edgeExclusion, .may kind => some (.may (if edgeExclusion = [] then kind else .rw))
  | .moveDeep, .may kind => some (.may kind)
  | .read _ edgeExclusion, .may kind => some (.may (if edgeExclusion = [] then readKind kind else .rw))
  | .mayEdge, .may _ => some (.may .rw)
  | .cut, .may kind => some (.may (cutKind kind))
  | .clean _, .may _ => some (.may .rw)
  | .demandRow, .may _ => some (.may .rw)
  | .callRow rowKind _ calleeTwin, .may kind => some (.may (callKindMay rowKind calleeTwin kind))

/-- CURRENT transfer of the twin fact (ap.md §4.1 must rows, §4.4 cut, §4.7 `wholeFlowClean`, `normalize` for a D
    row; a callee row: the callee twin gives `[any-taint]/∅` when the row claims the emitted exclusion). -/
def stepTwin : Step → TwinFact → TwinFact
  | .move edgeExclusion, .must exclusion => .must (exclusion ++ edgeExclusion)
  | .moveDeep, .must exclusion => .must exclusion
  | .read first edgeExclusion, .must exclusion => if first ∈ exclusion then .none else .must edgeExclusion
  | .mayEdge, .must _ => .may
  | .cut, .must _ => .may
  | .clean accessor, .must exclusion => .must (exclusion ++ [accessor])
  | .demandRow, .must _ => .may
  | .callRow rowKind .atPremise calleeTwin, .must exclusion =>
    if calleeTwin = true ∧ rowKind.Claims exclusion then .must [] else .may
  | .callRow rowKind (.above first) calleeTwin, .must exclusion =>
    if first ∈ exclusion then .none else if calleeTwin = true ∧ rowKind.Claims [] then .must [] else .may
  | _, .may => .may
  | _, .none => .none

def SameSet (set1 set2 : List Nat) : Prop := ∀ accessor, accessor ∈ set1 ↔ accessor ∈ set2

/-- The twin view under the start exclusion of the twin. -/
def View (startExclusion : List Nat) : StarRunFact → TwinFact → Prop
  | .star exclusion true, twinFact =>
    ∃ twinExclusion, twinFact = .must twinExclusion ∧ SameSet twinExclusion (exclusion ++ startExclusion)
  | .star _ false, _ => True
  | .may kind, twinFact => kind.Claims startExclusion → twinFact = .must []

/-- The STAR start `starPath.*/∅` and its twin `starPath.[any-taint]/startExclusion`. -/
theorem view_start (startExclusion : List Nat) : View startExclusion (.star [] true) (.must startExclusion) :=
  ⟨startExclusion, rfl, fun _ => by simp⟩

theorem Req.admits_sameSet (requirement : Req) {exclusion startExclusion twinExclusion : List Nat}
    (hsame : SameSet twinExclusion (exclusion ++ startExclusion))
    (hadmits1 : requirement.AdmitsE exclusion) (hadmits2 : requirement.AdmitsE startExclusion) :
    requirement.AdmitsE twinExclusion := by
  cases requirement with
  | all =>
    simp only [Req.AdmitsE] at hadmits1 hadmits2 ⊢
    subst hadmits1; subst hadmits2
    cases twinExclusion with
    | nil => rfl
    | cons accessor _ => exact absurd ((hsame accessor).1 (List.mem_cons_self ..)) (by simp)
  | first accessors =>
    intro accessor hmem hexcluded
    rcases List.mem_append.1 ((hsame accessor).1 hexcluded) with h | h
    · exact hadmits1 accessor hmem h
    · exact hadmits2 accessor hmem h

theorem not_mem_sameSet {exclusion startExclusion twinExclusion : List Nat} {accessor : Nat}
    (hsame : SameSet twinExclusion (exclusion ++ startExclusion)) (hnot1 : accessor ∉ exclusion)
    (hnot2 : accessor ∉ startExclusion) : accessor ∉ twinExclusion := by
  intro h
  rcases List.mem_append.1 ((hsame accessor).1 h) with h' | h'
  · exact hnot1 h'
  · exact hnot2 h'

theorem Kind.claims_nil_of_ro (requirement : Req) : (Kind.ro requirement).Claims [] := Req.admits_nil requirement

/-- THE SIMULATION: one step keeps the twin view. -/
theorem view_step (startExclusion : List Nat) (step : Step) (starFact : StarRunFact) (twinFact : TwinFact)
    (nextFact : StarRunFact) (hview : View startExclusion starFact twinFact)
    (hstep : stepStar step starFact = some nextFact) :
    View startExclusion nextFact (stepTwin step twinFact) := by
  cases starFact with
  | star E n =>
    cases n with
    | false =>
      cases step with
      | move e => cases hstep; trivial
      | moveDeep => cases hstep; trivial
      | read b e =>
        simp only [stepStar] at hstep
        split at hstep
        · cases hstep
        · cases hstep; intro h; simp only [createKind] at h; exact False.elim (by simp at h; exact h)
      | mayEdge => cases hstep; intro h; exact False.elim h
      | cut => cases hstep; intro h; split at h <;> exact False.elim h
      | clean c => cases hstep; intro h; exact False.elim h
      | demandRow => cases hstep; trivial
      | callRow rk pos tw =>
        cases pos with
        | atPremise =>
          cases hstep; intro h
          cases rk <;> simp [callKindStar, Kind.Claims] at h
        | above d =>
          simp only [stepStar] at hstep
          split at hstep
          · cases hstep
          · cases hstep; intro h
            cases rk <;> simp [callKindStar, Kind.Claims] at h
    | true =>
      obtain ⟨E', rfl, hsame⟩ := hview
      cases step with
      | move e =>
        cases hstep
        refine ⟨E' ++ e, rfl, fun x => ?_⟩
        have := hsame x
        simp only [List.mem_append] at this ⊢
        constructor
        · rintro (h | h)
          · rcases this.1 h with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr h'
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inl (this.2 (Or.inl h))
          · exact Or.inr h
          · exact Or.inl (this.2 (Or.inr h))
      | moveDeep => cases hstep; exact ⟨E', rfl, hsame⟩
      | read b e =>
        simp only [stepStar] at hstep
        split at hstep
        · cases hstep
        · rename_i hbE
          cases hstep
          intro hclaim
          simp only [createKind] at hclaim
          split at hclaim
          · rename_i hcond
            obtain ⟨_, he⟩ := hcond
            subst he
            have hb0 : b ∉ startExclusion := hclaim b (List.mem_singleton_self b)
            have hb' : b ∉ E' := not_mem_sameSet hsame hbE hb0
            simp only [stepTwin, if_neg hb']
          · exact False.elim hclaim
      | mayEdge => cases hstep; intro h; exact False.elim h
      | cut => cases hstep; intro h; split at h <;> exact False.elim h
      | clean c => cases hstep; intro h; exact False.elim h
      | demandRow => cases hstep; trivial
      | callRow rk pos tw =>
        cases pos with
        | atPremise =>
          cases hstep
          intro hclaim
          cases rk with
          | ro r =>
            simp only [callKindStar] at hclaim
            split at hclaim
            · rename_i hcond
              obtain ⟨_, htw, hE⟩ := hcond
              have hE' : r.AdmitsE E' := Req.admits_sameSet r hsame hE hclaim
              simp only [stepTwin]
              rw [if_pos ⟨htw, hE'⟩]
            · exact False.elim hclaim
          | wo => exact False.elim hclaim
          | rw => exact False.elim hclaim
        | above d =>
          simp only [stepStar] at hstep
          split at hstep
          · cases hstep
          · rename_i hdE
            cases hstep
            intro hclaim
            cases rk with
            | ro r =>
              simp only [callKindStar] at hclaim
              split at hclaim
              · rename_i hcond
                obtain ⟨_, htw⟩ := hcond
                have hd0 : d ∉ startExclusion := hclaim d (List.mem_singleton_self d)
                have hd' : d ∉ E' := not_mem_sameSet hsame hdE hd0
                simp only [stepTwin]
                rw [if_neg hd', if_pos ⟨htw, Kind.claims_nil_of_ro r⟩]
              · exact False.elim hclaim
            | wo => exact False.elim hclaim
            | rw => exact False.elim hclaim
  | may k =>
    cases step with
    | move e =>
      cases hstep
      intro hclaim
      split at hclaim
      · rename_i he
        subst he
        rw [hview hclaim]; rfl
      · exact False.elim hclaim
    | moveDeep => cases hstep; intro hclaim; rw [hview hclaim]; rfl
    | read b e =>
      cases hstep
      intro hclaim
      split at hclaim
      · rename_i he
        subst he
        cases k with
        | ro r => rw [hview hclaim]; simp [stepTwin]
        | wo => exact False.elim hclaim
        | rw => exact False.elim hclaim
      · exact False.elim hclaim
    | mayEdge => cases hstep; intro h; exact False.elim h
    | cut =>
      cases hstep; intro h
      cases k <;> exact False.elim h
    | clean c => cases hstep; intro h; exact False.elim h
    | demandRow => cases hstep; intro h; exact False.elim h
    | callRow rk pos tw =>
      have hnext : nextFact = .may (callKindMay rk tw k) := by
        cases pos <;> (simp only [stepStar] at hstep; exact (Option.some.inj hstep).symm)
      subst hnext
      intro hclaim
      cases rk with
      | ro rr =>
        cases k with
        | ro r =>
          simp only [callKindMay] at hclaim
          split at hclaim
          · rename_i htw
            have ht := hview hclaim
            subst ht
            cases pos with
            | atPremise =>
              simp only [stepTwin]
              rw [if_pos ⟨htw, Kind.claims_nil_of_ro rr⟩]
            | above d =>
              simp only [stepTwin]
              rw [if_neg (by simp), if_pos ⟨htw, Kind.claims_nil_of_ro rr⟩]
          · exact False.elim hclaim
        | wo => exact False.elim hclaim
        | rw => exact False.elim hclaim
      | wo => cases k <;> exact False.elim hclaim
      | rw => cases k <;> exact False.elim hclaim

def runStar : List Step → StarRunFact → Option StarRunFact
  | [], starFact => some starFact
  | step :: rest, starFact => (stepStar step starFact).bind (runStar rest)

def runTwin : List Step → TwinFact → TwinFact
  | [], twinFact => twinFact
  | step :: rest, twinFact => runTwin rest (stepTwin step twinFact)

theorem view_run (startExclusion : List Nat) :
    ∀ (steps : List Step) (starFact : StarRunFact) (twinFact : TwinFact) (nextFact : StarRunFact),
      View startExclusion starFact twinFact → runStar steps starFact = some nextFact →
        View startExclusion nextFact (runTwin steps twinFact) := by
  intro steps
  induction steps with
  | nil => intro s t s' hv hs; cases hs; exact hv
  | cons st rest ih =>
    intro s t s' hv hs
    simp only [runStar] at hs
    cases hstep : stepStar st s with
    | none => rw [hstep] at hs; cases hs
    | some s1 =>
      rw [hstep] at hs
      exact ih s1 (stepTwin st t) s' (view_step startExclusion st s t s1 hv hstep) hs

/-- THE TWIN RESULT: when a STAR start gives a MAY row whose kind claims the start exclusion of the twin, the twin
    gives `[any-taint]/∅` N at the same point. -/
theorem ro_run_twin_normal (startExclusion : List Nat) (steps : List Step) (kind : Kind)
    (hrun : runStar steps (.star [] true) = some (.may kind)) (hclaim : kind.Claims startExclusion) :
    runTwin steps (.must startExclusion) = .must [] :=
  view_run startExclusion steps _ _ _ (view_start startExclusion) hrun hclaim

/-- The CURRENT fact without the kind. -/
inductive CurFact where
  | star (exclusion : List Nat) (normal : Bool)
  | may

def StarRunFact.forget : StarRunFact → CurFact
  | .star exclusion normal => .star exclusion normal
  | .may _ => .may

/-- CURRENT transfer (no kinds). -/
def stepCur : Step → CurFact → Option CurFact
  | .move edgeExclusion, .star exclusion normal => some (.star (exclusion ++ edgeExclusion) normal)
  | .moveDeep, .star exclusion normal => some (.star exclusion normal)
  | .read first _, .star exclusion _ => if first ∈ exclusion then none else some .may
  | .mayEdge, .star _ _ => some .may
  | .cut, .star _ _ => some .may
  | .clean _, .star _ _ => some .may
  | .demandRow, .star exclusion _ => some (.star exclusion false)
  | .callRow _ .atPremise _, .star _ _ => some .may
  | .callRow _ (.above first) _, .star exclusion _ => if first ∈ exclusion then none else some .may
  | _, .may => some .may

/-- R0 for transfer: `forget` commutes with each step; the kinds never add or remove a fact. -/
theorem step_forget (step : Step) (starFact : StarRunFact) :
    (stepStar step starFact).map StarRunFact.forget = stepCur step starFact.forget := by
  cases starFact with
  | star exclusion normal =>
    cases step with
    | read first edgeExclusion =>
      simp only [stepStar, stepCur, StarRunFact.forget]
      split <;> rfl
    | callRow rowKind position calleeTwin =>
      cases position with
      | atPremise => rfl
      | above first =>
        simp only [stepStar, stepCur, StarRunFact.forget]
        split <;> rfl
    | _ => rfl
  | may kind =>
    cases step with
    | callRow rowKind position calleeTwin => cases position <;> rfl
    | _ => rfl

/-- VECTOR: keeping ro through the keep edge of a strong write breaks the twin view (`RoAny.write_breaks_ro`). -/
theorem write_keep_vector : ¬ View [] (.may (.ro (.first [1]))) (stepTwin (.move [5]) (.must [])) := by
  intro h
  have := h (Req.admits_nil (.first [1]))
  simp [stepTwin] at this

/-- VECTOR: keeping ro under an all-marks cleaner below the value breaks the twin view. -/
theorem cleaner_vector : ¬ View [] (.may (.ro (.first [1]))) (stepTwin (.clean 5) (.must [])) := by
  intro h
  have := h (Req.admits_nil (.first [1]))
  simp [stepTwin] at this

/-- VECTOR: keeping ro through a D row breaks the twin view (the twin becomes `[any]` D). -/
theorem demand_row_vector : ¬ View [] (.may (.ro (.first [1]))) (stepTwin .demandRow (.must [])) := by
  intro h
  have := h (Req.admits_nil (.first [1]))
  simp [stepTwin] at this

/-- VECTOR: an ro row of a callee without a callee twin gives a D twin, so the result must be rw. -/
theorem callee_without_twin_vector :
    stepTwin (.callRow (.ro (.first [1])) .atPremise false) (.must []) = .may ∧
      stepStar (.callRow (.ro (.first [1])) .atPremise false) (.may (.ro (.first [2]))) = some (.may .rw) := by
  constructor <;> rfl

/-! ## §5 The twin: the C2 must premise of an actual; the covering twin -/

/-- `prefixB path1 path2`: the path `path1` is a prefix of the path `path2`. -/
def prefixB : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | accessor1 :: rest1, accessor2 :: rest2 => decide (accessor1 = accessor2) && prefixB rest1 rest2

theorem prefixB_refl (path : List Nat) : prefixB path path = true := by
  induction path with
  | nil => rfl
  | cons accessor rest ih =>
    show (decide (accessor = accessor) && prefixB rest rest) = true
    rw [ih, decide_eq_true rfl]; rfl

/-- C2 (ap.md §6.3, `RestrictedInitialPolicy.emit`) for a NORMAL must actual at `actualPath` with `actualExclusion`
    against an `[any]` entry with the mark `*` at `entryPath`: `some exclusion` is the must premise
    `entryPath.[any-taint]/exclusion`. -/
def mustEmission (entryPath actualPath actualExclusion : List Nat) : Option (List Nat) :=
  if actualPath = entryPath then some actualExclusion
  else if prefixB actualPath entryPath = true then
    match entryPath.drop actualPath.length with
    | first :: _ => if first ∈ actualExclusion then none else some []
    | [] => none
  else none

/-- The twin exists only for an actual at or above the entry. -/
theorem twin_at_or_above (entryPath actualPath actualExclusion startExclusion : List Nat)
    (hemission : mustEmission entryPath actualPath actualExclusion = some startExclusion) :
    prefixB actualPath entryPath = true := by
  unfold mustEmission at hemission
  by_cases hsame : actualPath = entryPath
  · subst hsame; exact prefixB_refl _
  · rw [if_neg hsame] at hemission
    by_cases hprefix : prefixB actualPath entryPath = true
    · exact hprefix
    · rw [if_neg hprefix] at hemission; cases hemission

/-- At the entry path, the start exclusion is the actual exclusion. -/
theorem twin_at (path actualExclusion : List Nat) :
    mustEmission path path actualExclusion = some actualExclusion := by
  simp [mustEmission]

/-- Above the entry path, the start exclusion is empty. -/
theorem twin_above_empty (entryPath actualPath actualExclusion startExclusion : List Nat)
    (hdiffer : actualPath ≠ entryPath)
    (hemission : mustEmission entryPath actualPath actualExclusion = some startExclusion) :
    startExclusion = [] := by
  unfold mustEmission at hemission
  rw [if_neg hdiffer] at hemission
  split at hemission
  · split at hemission
    · split at hemission
      · cases hemission
      · cases hemission; rfl
    · cases hemission
  · cases hemission

/-- VECTOR: an actual below the entry has no twin (C2 gives a STAR start at the first field below the entry). -/
theorem twin_below_none : mustEmission [1] [1, 2] [] = none := by decide

/-- The covering twin (spec §3.2): the C2 must start `mustPath.[any-taint]/mustExclusion` of an actual and a STAR start
    at `starPath` of the same demand. `some startExclusion`: the must start covers the STAR instance; the rule is the
    C2 rule (an exclusion constrains only the first accessor below a path). -/
def coverExclusion (mustPath starPath mustExclusion : List Nat) : Option (List Nat) :=
  mustEmission starPath mustPath mustExclusion

/-- At the STAR premise path, the covering twin is the twin of §3.1. -/
theorem cover_same (path mustExclusion : List Nat) : coverExclusion path path mustExclusion = some mustExclusion :=
  twin_at path mustExclusion

/-- A strictly covering twin gives the STAR instance the empty start exclusion. -/
theorem cover_strict_empty (mustPath starPath mustExclusion startExclusion : List Nat) (hdiffer : mustPath ≠ starPath)
    (hcover : coverExclusion mustPath starPath mustExclusion = some startExclusion) : startExclusion = [] :=
  twin_above_empty starPath mustPath mustExclusion startExclusion hdiffer hcover

/-- The covering must path is a prefix of the STAR premise path. -/
theorem cover_prefix (mustPath starPath mustExclusion startExclusion : List Nat)
    (hcover : coverExclusion mustPath starPath mustExclusion = some startExclusion) :
    prefixB mustPath starPath = true :=
  twin_at_or_above starPath mustPath mustExclusion startExclusion hcover

/-- VECTOR: a must start whose exclusion has the first accessor of the STAR premise does not cover it. -/
theorem cover_excluded_none : coverExclusion [] [1] [1] = none := by decide

/-- Every ro row claims the start exclusion of a strictly covering twin. -/
theorem ro_claims_cover (requirement : Req) (mustPath starPath mustExclusion startExclusion : List Nat)
    (hdiffer : mustPath ≠ starPath) (hcover : coverExclusion mustPath starPath mustExclusion = some startExclusion) :
    (Kind.ro requirement).Claims startExclusion := by
  rw [cover_strict_empty mustPath starPath mustExclusion startExclusion hdiffer hcover]
  exact Req.admits_nil requirement

/-- ASSUMED engine property A1 (spec §3.3, sub-instance transfer): restricted to the locations below `starPath`, the
    covering must start has a covering N result at every point where the must start `starPath.[any-taint]/startExclusion`
    has `[any-taint]/∅`. `coverResult steps`: the covering must start has such a result after `steps`. -/
def SubInstance (coverResult : List Step → Prop) (startExclusion : List Nat) : Prop :=
  ∀ steps, runTwin steps (.must startExclusion) = .must [] → coverResult steps

/-- A1 holds trivially for the twin at the STAR premise path. -/
theorem sub_instance_same (startExclusion : List Nat) :
    SubInstance (fun steps => runTwin steps (.must startExclusion) = .must []) startExclusion :=
  fun _ hresult => hresult

/-- The STAR start and the sub-instance start of a covering twin are in View. -/
theorem view_start_cover (mustPath starPath mustExclusion startExclusion : List Nat)
    (_hcover : coverExclusion mustPath starPath mustExclusion = some startExclusion) :
    View startExclusion (.star [] true) (.must startExclusion) :=
  view_start startExclusion

/-- THE COVERING TWIN RESULT: under A1, a STAR-start MAY row whose kind claims the start exclusion has a covering N
    result of the covering twin. -/
theorem ro_run_cover_twin (mustPath starPath mustExclusion startExclusion : List Nat) (steps : List Step)
    (kind : Kind) (coverResult : List Step → Prop)
    (hcover : coverExclusion mustPath starPath mustExclusion = some startExclusion)
    (hrun : runStar steps (.star [] true) = some (.may kind)) (hclaim : kind.Claims startExclusion)
    (hsub : SubInstance coverResult startExclusion) : coverResult steps :=
  hsub steps (view_run startExclusion steps _ _ _
    (view_start_cover mustPath starPath mustExclusion startExclusion hcover) hrun hclaim)

/-! ## §6 Demand intersection of the exit (ap.md §6.4, `restrictConclusionOnly`) -/

/-- The exit demand tail after `normalizeDemandFieldExclusion`. -/
inductive ExitTail where
  | exact
  | any
  | star (exitExclusion : List Nat)

inductive ExitPos where
  | atExit
  | belowExit
  | aboveExit

/-- CURRENT restriction of an `[any]` conclusion with the NEW kind: `some kind` when the result keeps the `[any]` tail,
    `none` when it becomes `$`. -/
def restrictMay (kind : Kind) : ExitPos → ExitTail → Option Kind
  | .belowExit, _ => some kind
  | .atExit, .exact => none
  | .aboveExit, .exact => none
  | .atExit, .any => some kind
  | .aboveExit, .any => some kind
  | .atExit, .star exitExclusion => some (if exitExclusion = [] then kind else .rw)
  | .aboveExit, .star exitExclusion => some (if exitExclusion = [] then kind else .rw)

inductive MustOut where
  | must (exclusion : List Nat)
  | exact

/-- CURRENT restriction of the twin conclusion `[any-taint]/∅`. -/
def restrictMust : ExitPos → ExitTail → MustOut
  | .belowExit, _ => .must []
  | .atExit, .exact => .exact
  | .aboveExit, .exact => .exact
  | .atExit, .any => .must []
  | .aboveExit, .any => .must []
  | .atExit, .star exitExclusion => .must exitExclusion
  | .aboveExit, .star exitExclusion => .must exitExclusion

/-- R0 for the restriction: the tail of the result does not depend on the kind. -/
theorem restrict_forget (kind : Kind) (position : ExitPos) (tail : ExitTail) :
    (restrictMay kind position tail).isSome = (restrictMay .rw position tail).isSome := by
  cases position <;> cases tail <;> rfl

/-- The restricted ro row and the restricted twin agree: where ro survives, the twin result is `[any-taint]/∅`. -/
theorem restrict_twin (rowRequirement restrictedRequirement : Req) (position : ExitPos) (tail : ExitTail)
    (hrestrict : restrictMay (.ro rowRequirement) position tail = some (.ro restrictedRequirement)) :
    restrictMust position tail = .must [] := by
  cases position <;> cases tail <;> simp only [restrictMay, restrictMust] at hrestrict ⊢
  all_goals first
    | rfl
    | cases hrestrict
    | (rename_i exitExclusion
       split at hrestrict
       · rename_i hempty; subst hempty; rfl
       · cases hrestrict)

/-- VECTOR: keeping ro at a `*/{f}` exit would give `[any-taint]/∅` where the twin gives `[any-taint]/{f}`. -/
theorem restrict_star_vector : restrictMust .atExit (.star [5]) ≠ .must [] := by
  intro h; cases h

/-! ## §7 The key rule (summary application) -/

/-- Results at the caller: an N `[any-taint]/exclusion` result at a path, or a D `[any]` reply at a path. -/
inductive Out where
  | normalMust (path exclusion : List Nat)
  | demandMay (path : List Nat)
  deriving DecidableEq

/-- A STAR-start row read by a NORMAL must actual: its kind and its target at the caller. -/
structure KeyRow where
  kind : Kind
  callerDst : List Nat

/-- `Covers result callerDst`: an N result covers every location below `callerDst` (`Reference.kt` `subsumes`,
    `[any-taint]` case, against `callerDst.[any-taint]/∅`). -/
def Covers : Out → List Nat → Prop
  | .normalMust path exclusion, callerDst =>
    prefixB path callerDst = true ∧ (path = callerDst → exclusion = []) ∧
      ∀ first, (callerDst.drop path.length).head? = some first → first ∉ exclusion
  | .demandMay _, _ => False

/-- The T1 twin result `callerDst.[any-taint]/∅` covers its own target. -/
theorem covers_same (callerDst : List Nat) : Covers (.normalMust callerDst []) callerDst := by
  refine ⟨prefixB_refl callerDst, fun _ => rfl, ?_⟩
  intro first _ hmem
  nomatch hmem

/-- CURRENT: each `[any]` row gives a D reply; the twin adds its results `twinResults`. -/
def applyCurrent (rows : List KeyRow) (twinResults : List Out) : List Out :=
  rows.map (fun row => Out.demandMay row.callerDst) ++ twinResults

/-- The key rule fires when the twin exists and the row kind claims the start exclusion. -/
def keyFires (twinExists : Bool) (startExclusion : List Nat) (kind : Kind) : Bool :=
  twinExists && decide (kind.Claims startExclusion)

/-- NEW: a firing row gives no D reply; the twin result stands for it. -/
def applyNew (twinExists : Bool) (startExclusion : List Nat) (rows : List KeyRow) (twinResults : List Out) :
    List Out :=
  (rows.filter (fun row => !keyFires twinExists startExclusion row.kind)).map (fun row => Out.demandMay row.callerDst) ++
    twinResults

/-- R0 for the summary application: every NEW result is a CURRENT result. -/
theorem key_rule_R0 (twinExists : Bool) (startExclusion : List Nat) (rows : List KeyRow) (twinResults : List Out) :
    ∀ result ∈ applyNew twinExists startExclusion rows twinResults, result ∈ applyCurrent rows twinResults := by
  intro result hresult
  simp only [applyNew, applyCurrent, List.mem_append, List.mem_map, List.mem_filter] at hresult ⊢
  rcases hresult with ⟨row, ⟨hrow, _⟩, hvalue⟩ | hresult
  · exact Or.inl ⟨row, hrow, hvalue⟩
  · exact Or.inr hresult

/-- R0 for the summary application: no more results than CURRENT (only D replies go away). -/
theorem key_rule_fewer_demand (twinExists : Bool) (startExclusion : List Nat) (rows : List KeyRow)
    (twinResults : List Out) :
    (applyNew twinExists startExclusion rows twinResults).length ≤ (applyCurrent rows twinResults).length := by
  simp only [applyNew, applyCurrent, List.length_append, List.length_map]
  exact Nat.add_le_add_right (List.length_filter_le _ _) _

/-- Each dropped D reply is covered by a twin result. The hypothesis is the twin result: `ro_run_twin_normal` with
    `covers_same` (T1), or `ro_run_cover_twin` under A1 (covering twin), after `restrict_twin`. -/
theorem key_rule_covered (twinExists : Bool) (startExclusion : List Nat) (rows : List KeyRow) (twinResults : List Out)
    (htwin : ∀ row ∈ rows, keyFires twinExists startExclusion row.kind = true →
      ∃ result ∈ twinResults, Covers result row.callerDst) :
    ∀ row ∈ rows, Out.demandMay row.callerDst ∈ applyNew twinExists startExclusion rows twinResults ∨
      ∃ result ∈ applyNew twinExists startExclusion rows twinResults, Covers result row.callerDst := by
  intro row hrow
  by_cases hfire : keyFires twinExists startExclusion row.kind = true
  · obtain ⟨result, hmem, hcovers⟩ := htwin row hrow hfire
    exact Or.inr ⟨result, List.mem_append_right _ hmem, hcovers⟩
  · have hfalse : keyFires twinExists startExclusion row.kind = false := by
      cases h : keyFires twinExists startExclusion row.kind
      · rfl
      · exact absurd h hfire
    have hkeep : (!keyFires twinExists startExclusion row.kind) = true := by rw [hfalse]; rfl
    exact Or.inl (List.mem_append_left _ (List.mem_map.2 ⟨row, List.mem_filter.2 ⟨hrow, hkeep⟩, rfl⟩))

/-- The step-1 prototype rule (V2): every ro row read by an N must actual gives `callerDst.[any-taint]/∅`, with no twin
    check and no exclusion check. -/
def applyProto (rows : List KeyRow) (twinResults : List Out) : List Out :=
  rows.map (fun row => if row.kind.isRo then Out.normalMust row.callerDst [] else Out.demandMay row.callerDst) ++
    twinResults

/-- VECTOR (V2): the prototype rule gives an N result that CURRENT does not compute. -/
theorem unguarded_key_adds_fact :
    Out.normalMust [7] [] ∈ applyProto [⟨.ro (.first [1]), [7]⟩] [] ∧
      Out.normalMust [7] [] ∉ applyCurrent [⟨.ro (.first [1]), [7]⟩] [] := by
  constructor
  · simp [applyProto, Kind.isRo]
  · simp [applyCurrent]

/-- VECTOR: a D reply dropped without a twin result leaves its target uncovered (the key rule needs the twin). -/
theorem drop_without_twin_uncovered :
    ¬ ∃ result ∈ applyNew true [] [⟨.ro (.first [1]), [7]⟩] [], Covers result [7] := by
  have hempty : applyNew true [] [⟨.ro (.first [1]), [7]⟩] [] = [] := by decide
  rw [hempty]
  intro h
  obtain ⟨_, hmem, _⟩ := h
  nomatch hmem

/-- VECTOR (`RoAny.excluded_first_no_image`): the exclusion check is needed; `ro(firstOf{1})` does not claim `{1}`. -/
theorem key_needs_exclusion_check : keyFires true [1] (.ro (.first [1])) = false := by
  simp [keyFires, Kind.Claims, Req.AdmitsE]

/-! ## §8 Hand-off and emission read only `forget` -/

/-- A summary row for the hand-off: its layer, the size of its premise set, its tail. -/
structure HandoffRow (TailT : Type) where
  demand : Bool
  premiseSize : Nat
  tail : TailT

/-- F77 selection (ap.md §8.5, forward): D rows and multi-premise rows. -/
def selectedCurrent (row : HandoffRow CTail) : Bool := row.demand || decide (row.premiseSize > 1)
def selectedNew (row : HandoffRow NTail) : Bool := row.demand || decide (row.premiseSize > 1)

def HandoffRow.forget (row : HandoffRow NTail) : HandoffRow CTail := ⟨row.demand, row.premiseSize, row.tail.forget⟩

/-- R0 for the hand-off: the selection and the handed-off pattern tail read only `forget`. -/
theorem handoff_forget (row : HandoffRow NTail) :
    selectedNew row = selectedCurrent row.forget ∧ row.forget.tail = row.tail.forget := ⟨rfl, rfl⟩

/-- C2 at the entry path for an `[any]` entry with the mark `*` (ap.md §6.3, `RestrictedInitialPolicy.emit`, row
    `q == p`): the tail of the initial fact. -/
def emitAtCurrent : CTail → CTail
  | .star => .star
  | .any => .star
  | .anyTaint => .anyTaint
  | .exact => .exact

/-- NEW: the same rule on NEW tails; every kind emits the FLOW form. -/
def emitAtNew : NTail → CTail
  | .star => .star
  | .any _ => .star
  | .anyTaint => .anyTaint
  | .exact => .exact

/-- R0 for the emission: the emitted initial fact depends only on `forget`; no initial fact has a kind. -/
theorem emission_forget (tail : NTail) : emitAtNew tail = emitAtCurrent tail.forget := by
  cases tail <;> rfl

/-! ## §9 Normalization and proposal N2 -/

/-- The must FLOW record with empty exclusions, applied to a must instance with empty exclusion, taints every target
    location, exactly as the `ro(all)` row (`RoAny.normalize_iff`). -/
theorem normalized_record_key (rowRelation : Rel) (taint : Path → Prop) (hmust : MustInst taint [])
    (hrecord : MustRec [] [] rowRelation) : ∀ target, Image rowRelation taint target :=
  key_rule_sound .all rowRelation taint [] ((normalize_iff rowRelation).1 hrecord) rfl hmust

/-- VECTOR (N2a): a write after a read. The twin gives `[any-taint]/{f}` N; the STAR start gives rw, so without a must
    start the caller gets D where CURRENT gets N. -/
theorem n2_loses_normal_exclusion :
    stepStar (.move [5]) (.may (.ro (.first [1]))) = some (.may .rw) ∧
      stepTwin (.move [5]) (.must []) = .must [5] := by
  constructor <;> rfl

/-- VECTOR (N2b): two derivations at one position; the second claims `{1}`, the conservative join does not. CURRENT
    has the N result of the second derivation in the twin. -/
theorem n2_join_loses_disjunction :
    ¬ (Kind.join (.ro (.first [1])) (.ro (.first [2]))).Claims [1] ∧ (Kind.ro (.first [2])).Claims [1] := by
  refine ⟨?_, ?_⟩
  · simp [Kind.join, Req.join, Kind.Claims, Req.AdmitsE]
  · simp [Kind.Claims, Req.AdmitsE]

/-- VECTOR (N2c): a STAR start has a fact (the read of an excluded accessor) that the must start does not have. -/
theorem n2_star_run_extra_fact :
    runStar [.read 1 []] (.star [] true) = some (.may (.ro (.first [1]))) ∧
      runTwin [.read 1 []] (.must [1]) = .none := by
  constructor
  · simp [runStar, stepStar, createKind]
  · simp [runTwin, stepTwin]

/-- Reversal (ap.md §9.1, F76 views): `ro(all)` reversed is `wo` (`RoAny.ro_rev_wo`). -/
theorem ro_all_reversed_wo (rowRelation : Rel) :
    Ro .all rowRelation ↔ Wo (fun source target => rowRelation target source) :=
  ro_rev_wo rowRelation

end ApSpec.AnyKinds

#print axioms ApSpec.AnyKinds.den_forget
#print axioms ApSpec.AnyKinds.claim_sound
#print axioms ApSpec.AnyKinds.Kind.join_claims
#print axioms ApSpec.AnyKinds.Kind.join_den_left
#print axioms ApSpec.AnyKinds.fold_perm
#print axioms ApSpec.AnyKinds.dreply_final
#print axioms ApSpec.AnyKinds.dreply_perm
#print axioms ApSpec.AnyKinds.claim_increasing_join_order_dependent
#print axioms ApSpec.AnyKinds.precise_join_mono
#print axioms ApSpec.AnyKinds.precise_claim_sound
#print axioms ApSpec.AnyKinds.precise_join_order_dependent
#print axioms ApSpec.AnyKinds.insert_forget
#print axioms ApSpec.AnyKinds.insert_count
#print axioms ApSpec.AnyKinds.proto_store_grows
#print axioms ApSpec.AnyKinds.proto_store_order_dependent
#print axioms ApSpec.AnyKinds.view_step
#print axioms ApSpec.AnyKinds.view_run
#print axioms ApSpec.AnyKinds.ro_run_twin_normal
#print axioms ApSpec.AnyKinds.step_forget
#print axioms ApSpec.AnyKinds.write_keep_vector
#print axioms ApSpec.AnyKinds.cleaner_vector
#print axioms ApSpec.AnyKinds.demand_row_vector
#print axioms ApSpec.AnyKinds.callee_without_twin_vector
#print axioms ApSpec.AnyKinds.prefixB_refl
#print axioms ApSpec.AnyKinds.twin_at_or_above
#print axioms ApSpec.AnyKinds.twin_at
#print axioms ApSpec.AnyKinds.twin_above_empty
#print axioms ApSpec.AnyKinds.twin_below_none
#print axioms ApSpec.AnyKinds.cover_same
#print axioms ApSpec.AnyKinds.cover_strict_empty
#print axioms ApSpec.AnyKinds.cover_prefix
#print axioms ApSpec.AnyKinds.cover_excluded_none
#print axioms ApSpec.AnyKinds.ro_claims_cover
#print axioms ApSpec.AnyKinds.sub_instance_same
#print axioms ApSpec.AnyKinds.view_start_cover
#print axioms ApSpec.AnyKinds.ro_run_cover_twin
#print axioms ApSpec.AnyKinds.restrict_forget
#print axioms ApSpec.AnyKinds.restrict_twin
#print axioms ApSpec.AnyKinds.restrict_star_vector
#print axioms ApSpec.AnyKinds.covers_same
#print axioms ApSpec.AnyKinds.key_rule_R0
#print axioms ApSpec.AnyKinds.key_rule_fewer_demand
#print axioms ApSpec.AnyKinds.key_rule_covered
#print axioms ApSpec.AnyKinds.unguarded_key_adds_fact
#print axioms ApSpec.AnyKinds.drop_without_twin_uncovered
#print axioms ApSpec.AnyKinds.key_needs_exclusion_check
#print axioms ApSpec.AnyKinds.handoff_forget
#print axioms ApSpec.AnyKinds.emission_forget
#print axioms ApSpec.AnyKinds.normalized_record_key
#print axioms ApSpec.AnyKinds.n2_loses_normal_exclusion
#print axioms ApSpec.AnyKinds.n2_join_loses_disjunction
#print axioms ApSpec.AnyKinds.n2_star_run_extra_fact
#print axioms ApSpec.AnyKinds.ro_all_reversed_wo
