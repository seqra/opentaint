import ApSpec.RoAny

/-!
  ApSpec.AnyKinds — the `[any]` kinds `[ro-any]`, `[wo-any]`, `[rw-any]` (spec/any-kinds.md).

  The kinds replace CURRENT `[any]`: `forget` maps each kind to `[any]`. Each `[any]` gets the MAXIMAL SOUND kind of its
  flows (rw only where ro and wo both fail; each rw site has a VECTOR). The only NEW rule of summary application is the
  key rule (spec §2.3, the produce form): a NORMAL must added fact that contains the premise instance of an `[ro-any]`
  row gives `callerDst.[any-taint]/∅` N INSTEAD OF the D reply `callerDst.[any]`. No engine flag; no other start is
  read. The C2 emission and the C5 image of the NEW rules: `ApSpec.AnyKindsEmission`.

  Model.
  * §1 Meaning. A row relates its premise INSTANCE (the premise locations that the premise exclusion admits) and its
    target region by the flow relation of its run (`Conn`; forward: the target value came from the premise location;
    backward: the target value flows into the premise location). ro: every target location is connected to the
    instance; wo: every instance location is connected to a target location; rw: no claim (CURRENT `[any]`).
  * §2 Reversal swaps ro and wo (`Kind.reverse_sound`).
  * §3 The lattice ro, wo < rw; the conservative join; at most one kind change per stored row (`changes_le_one`); the
    joined kind does not depend on the arrival order (`fold_perm`).
  * §4 Kind sources: each creation site gives its kind by its flows (`promotion_ro`, `cut_star_wo`, `call_ro`, ...),
    and VECTORS show where ro and wo fail.
  * §5 The key claim with the premise exclusion (`key_claim`, `key_sound_at`, `key_sound_above`); the lost precision
    of the requirement-free design (`e12_*`, `c1_*`).
  * §6 The NEW transfer in a forward STAR start (`stepKind`, R0 `step_forget`); ANALYSIS: the must-start view
    (`view_run`, `ro_run_must_start_normal`) and the order `covered_ro_kind_ro`.
  * §7 The must start of the added fact (`mustEmission`), the instance condition (`instanceCovers`,
    `instance_covers_sound`), THE KEY SOUNDNESS `key_produce_sound`; ANALYSIS: `produce_where_must_start_covers`, A1.
  * §8 Demand intersection: ro is kept (`restrict_ro_kept`); ANALYSIS: the restricted must-start result.
  * §9 The key rule in the produce form: one fact replaces one fact (`key_rule_count`, `key_rule_paths`); the produced
    fact is subsumed where the must start covers it (`key_rule_subsumed`); otherwise a layer change
    (`key_rule_layer_change`, DV-N); the rejected drop form (`drop_form_uncovered`).
  * §10 The store: one row per position, kinds joined (`insert_forget`, `insert_count`); prototype VECTORS (V1).
  * §11 Transports and hand-off; normalization; N2 VECTORS.
  * §12 Demand kinds: no kind narrows a start (`every_kind_allows_full_conn`); the pair kind under a wider instance or
    region (`ro_inst_widen`, `wo_inst_widen_vector`, `ro_region_widen_vector`); P-K5 (NOT ADOPTED, spec §5 RF1), the
    pair kind refines an rw row at its exit (`refine_sound`) and its VECTORS.
  * §13 Cover lift (round 8, replaced by §13a in round 40): a covered row below gives wo or rw to the covering row
    (`liftBelow_sound`, `liftBelow_ro_vector`, `cover_join_sound`); positions as CURRENT (`insertLift_forget`).
  * §13a The round-40 store law: equal positions join (Q-A); only an `rw` row drops another row, else both rows stay
    (Q-B); the per-pair permission is sound (`permitted_cover_sound`) but order dependent (`permitted_order_vector`);
    the round-40 law is order independent (`insertRw_order_triples`) and CURRENT for `rw` rows (`insertKeep_rw`).
  * §14 The `$` start at an `[ro-any]` entry (ES1): a `$` start serves a moved leaf
    (`dollar_serves_moved`); a read below a STAR fact and a join are moved (`read_star_moved`, `moved_join`); `ro` alone
    is not moved (`ro_not_moved_vector`).

  Model differences (spec §11): one premise instance and one target position per row; regions are path sets without
  types; the step machine is the forward restricted STAR start (run 1 and the other starts use the relation-level
  theorems of §4); a callee row stands for a callee whose rows follow this model (induction over the call depth, not
  mechanized); marks are not modeled; exclusion lists stand for sets; A1 (analysis only) is assumed.
-/

namespace ApSpec.AnyKinds

open ApSpec.RoAny

/-! ## §1 Meaning -/

/-- A set of locations, as paths relative to a fact path or a premise path. -/
abbrev Region := Path → Prop

/-- The flow relation of one run, `conn target source`. Forward: the value at the target location came from the premise
    location `source`. Backward: the value at the target location flows into the premise location `source`. -/
abbrev Conn := Path → Path → Prop

/-- The premise instance: the locations below the premise path that the premise exclusion admits. -/
def Inst (premiseExclusion : List Nat) : Region := fun location => Admits premiseExclusion location

/-- The region of an `[any]` fact: every location below its path. -/
def Whole : Region := fun _ => True

/-- ro: every target location is connected to the premise instance. -/
def RoOn (region inst : Region) (conn : Conn) : Prop :=
  ∀ target, region target → ∃ source, inst source ∧ conn target source

/-- wo: every location of the premise instance is connected to some target location. -/
def WoOn (region inst : Region) (conn : Conn) : Prop :=
  ∀ source, inst source → ∃ target, region target ∧ conn target source

/-- The NEW `[any]` kinds. -/
inductive Kind where
  | ro
  | wo
  | rw
  deriving DecidableEq, Repr

/-- The meaning of a row `premise → target.[kind]`; `rw` is the CURRENT `[any]` (a MAY flow, no claim). -/
def Kind.Holds : Kind → Region → Region → Conn → Prop
  | .ro, region, inst, conn => RoOn region inst conn
  | .wo, region, inst, conn => WoOn region inst conn
  | .rw, _, _, _ => True

/-- `rw` is always sound: it is the CURRENT meaning. -/
theorem rw_holds (region inst : Region) (conn : Conn) : Kind.rw.Holds region inst conn := trivial

/-- The must record of ap.md (`RoAny.MustRec`) is ro from the admitted premise to the admitted target. -/
theorem mustRec_iff_ro (fromExclusion toExclusion : List Nat) (conn : Conn) :
    MustRec fromExclusion toExclusion conn ↔ RoOn (Inst toExclusion) (Inst fromExclusion) conn := by
  constructor
  · intro h target htarget
    obtain ⟨source, hconn, hadmits⟩ := h target htarget
    exact ⟨source, hadmits, hconn⟩
  · intro h target htarget
    obtain ⟨source, hadmits, hconn⟩ := h target htarget
    exact ⟨source, hconn, hadmits⟩

/-! ## §2 Reversal -/

/-- The relation of the same flow read in the other direction. -/
def flip (conn : Conn) : Conn := fun target source => conn source target

def Kind.reverse : Kind → Kind
  | .ro => .wo
  | .wo => .ro
  | .rw => .rw

/-- ro of a row is wo of the reversed row: its premise instance becomes the target region and back. -/
theorem reverse_ro_iff (region inst : Region) (conn : Conn) : RoOn region inst conn ↔ WoOn inst region (flip conn) :=
  Iff.rfl

theorem reverse_wo_iff (region inst : Region) (conn : Conn) : WoOn region inst conn ↔ RoOn inst region (flip conn) :=
  Iff.rfl

/-- THE REVERSAL SWAP: a row of kind `kind` is a reversed row of kind `kind.reverse`. -/
theorem Kind.reverse_sound (kind : Kind) (region inst : Region) (conn : Conn) (hkind : kind.Holds region inst conn) :
    kind.reverse.Holds inst region (flip conn) := by
  cases kind with
  | ro => exact (reverse_ro_iff region inst conn).1 hkind
  | wo => exact (reverse_wo_iff region inst conn).1 hkind
  | rw => trivial

theorem Kind.reverse_complete (kind : Kind) (region inst : Region) (conn : Conn)
    (hreverse : kind.reverse.Holds inst region (flip conn)) : kind.Holds region inst conn := by
  cases kind with
  | ro => exact (reverse_ro_iff region inst conn).2 hreverse
  | wo => exact (reverse_wo_iff region inst conn).2 hreverse
  | rw => trivial

theorem Kind.reverse_reverse (kind : Kind) : kind.reverse.reverse = kind := by cases kind <;> rfl

theorem flip_flip (conn : Conn) : flip (flip conn) = conn := rfl

/-- A wider target region keeps wo. -/
theorem wo_widen {region wider inst : Region} {conn : Conn} (hwo : WoOn region inst conn)
    (hwide : ∀ target, region target → wider target) : WoOn wider inst conn := by
  intro source hsource
  obtain ⟨target, hregion, hconn⟩ := hwo source hsource
  exact ⟨target, hwide target hregion, hconn⟩

/-- A smaller target region keeps ro. -/
theorem ro_narrow {region smaller inst : Region} {conn : Conn} (hro : RoOn region inst conn)
    (hsmall : ∀ target, smaller target → region target) : RoOn smaller inst conn :=
  fun target htarget => hro target (hsmall target htarget)

/-! ## §3 The lattice, the conservative join, the re-delivery bound -/

/-- The conservative join (U-K1 (a), DECIDED 2 Dec 2026): ro, wo < rw. -/
def Kind.join : Kind → Kind → Kind
  | .ro, .ro => .ro
  | .wo, .wo => .wo
  | _, _ => .rw

theorem Kind.join_comm (kind1 kind2 : Kind) : kind1.join kind2 = kind2.join kind1 := by
  cases kind1 <;> cases kind2 <;> rfl

theorem Kind.join_assoc (kind1 kind2 kind3 : Kind) : (kind1.join kind2).join kind3 = kind1.join (kind2.join kind3) := by
  cases kind1 <;> cases kind2 <;> cases kind3 <;> rfl

theorem Kind.join_idem (kind : Kind) : kind.join kind = kind := by cases kind <;> rfl

theorem Kind.join_rw (kind : Kind) : kind.join .rw = .rw := by cases kind <;> rfl

theorem Kind.reverse_join (kind1 kind2 : Kind) : (kind1.join kind2).reverse = kind1.reverse.join kind2.reverse := by
  cases kind1 <;> cases kind2 <;> rfl

/-- The join is conservative: it holds for each derivation that it joins. -/
theorem Kind.join_holds_left (kind1 kind2 : Kind) (region inst : Region) (conn : Conn)
    (hkind : kind1.Holds region inst conn) : (kind1.join kind2).Holds region inst conn := by
  cases kind1 <;> cases kind2 <;> first | exact hkind | trivial

theorem Kind.join_holds_right (kind1 kind2 : Kind) (region inst : Region) (conn : Conn)
    (hkind : kind2.Holds region inst conn) : (kind1.join kind2).Holds region inst conn := by
  rw [Kind.join_comm]; exact Kind.join_holds_left kind2 kind1 region inst conn hkind

/-- A change of a stored kind goes to `rw`. -/
theorem Kind.join_change_rw (kind next : Kind) (hchange : kind.join next ≠ kind) : kind.join next = .rw := by
  cases kind <;> cases next <;> first | rfl | exact absurd rfl hchange

/-- The number of kind changes of a stored row while the kinds of later derivations arrive. -/
def changes : Kind → List Kind → Nat
  | _, [] => 0
  | kind, next :: rest => (if kind.join next = kind then 0 else 1) + changes (kind.join next) rest

theorem changes_rw : ∀ rest : List Kind, changes .rw rest = 0
  | [] => rfl
  | next :: rest => by
    show (if Kind.rw.join next = .rw then 0 else 1) + changes (Kind.rw.join next) rest = 0
    rw [Kind.join_comm, Kind.join_rw, if_pos rfl, changes_rw rest]

/-- THE RE-DELIVERY BOUND (DV1): a stored row changes its kind at most once (ro → rw or wo → rw). -/
theorem changes_le_one : ∀ (rest : List Kind) (kind : Kind), changes kind rest ≤ 1
  | [], _ => Nat.zero_le 1
  | next :: rest, kind => by
    show (if kind.join next = kind then 0 else 1) + changes (kind.join next) rest ≤ 1
    by_cases hsame : kind.join next = kind
    · rw [if_pos hsame, hsame, Nat.zero_add]; exact changes_le_one rest kind
    · rw [if_neg hsame, Kind.join_change_rw kind next hsame, changes_rw rest]; exact Nat.le_refl 1

theorem join_swap (kind kind1 kind2 : Kind) : (kind.join kind1).join kind2 = (kind.join kind2).join kind1 := by
  cases kind <;> cases kind1 <;> cases kind2 <;> rfl

/-- The joined kind does not depend on the arrival order (so neither do the D replies after re-delivery). -/
theorem fold_perm {rows reordered : List Kind} (hperm : rows.Perm reordered) :
    ∀ kind, rows.foldl Kind.join kind = reordered.foldl Kind.join kind := by
  induction hperm with
  | nil => intro kind; rfl
  | cons row _ ih => intro kind; exact ih (kind.join row)
  | swap first second rest =>
    intro kind
    show rest.foldl Kind.join ((kind.join second).join first) = rest.foldl Kind.join ((kind.join first).join second)
    rw [join_swap]
  | trans _ _ ih1 ih2 => intro kind; exact (ih1 kind).trans (ih2 kind)

/-- The final kind is ro exactly when every derivation is ro. -/
theorem fold_ro_iff : ∀ (rows : List Kind) (kind : Kind),
    rows.foldl Kind.join kind = .ro ↔ kind = .ro ∧ ∀ row, row ∈ rows → row = .ro
  | [], kind => ⟨fun h => ⟨h, fun _ hmem => nomatch hmem⟩, fun h => h.1⟩
  | row :: rest, kind => by
    show rest.foldl Kind.join (kind.join row) = .ro ↔ _
    rw [fold_ro_iff rest (kind.join row)]
    constructor
    · intro ⟨hjoin, hrest⟩
      have hboth : kind = .ro ∧ row = .ro := by
        cases kind <;> cases row <;> first | exact ⟨rfl, rfl⟩ | exact absurd hjoin (by intro h; cases h)
      refine ⟨hboth.1, fun other hmem => ?_⟩
      cases hmem with
      | head => exact hboth.2
      | tail _ hmem' => exact hrest other hmem'
    · intro ⟨hkind, hall⟩
      have hrow : row = .ro := hall row (List.Mem.head _)
      subst hkind; subst hrow
      exact ⟨rfl, fun other hmem => hall other (List.Mem.tail _ hmem)⟩

/-! ## §4 Kind sources: each creation site gives the kind of its flows -/

/-- A STAR fact `factPath.*/factExclusion` (layer N): the location `factPath·location` holds the premise location
    `location` (identity), for the locations that the fact exclusion admits. -/
def starConn (factExclusion : List Nat) : Conn := fun target source => source = target ∧ Admits factExclusion target

/-- A read of the part `readPath` of a value: the target `target` is the location `readPath ++ target` of the value. -/
def readConn (inner : Conn) (readPath : Path) : Conn := fun target source => inner (readPath ++ target) source

/-- The value moves below `prefixPath` of the target (a cut to a shorter path, or a caller fact below a callee premise). -/
def shiftConn (inner : Conn) (prefixPath : Path) : Conn :=
  fun target source => ∃ innerTarget, target = prefixPath ++ innerTarget ∧ inner innerTarget source

/-- A write keep (`x.g = z`) or a cleaner below the value: the locations below `killed` lose the connection. -/
def killConn (inner : Conn) (killed : Nat) : Conn := fun target source => inner target source ∧ Admits [killed] target

/-- The composition of a callee row with the caller fact at the callee premise. -/
def compose (row caller : Conn) : Conn := fun target source => ∃ middle, row target middle ∧ caller middle source

def Sub (set1 set2 : List Nat) : Prop := ∀ accessor, accessor ∈ set1 → accessor ∈ set2

theorem sub_refl (set : List Nat) : Sub set set := fun _ h => h

theorem sub_trans {set1 set2 set3 : List Nat} (h12 : Sub set1 set2) (h23 : Sub set2 set3) : Sub set1 set3 :=
  fun accessor hmem => h23 accessor (h12 accessor hmem)

theorem sub_nil (set : List Nat) : Sub [] set := fun _ hmem => nomatch hmem

/-- A smaller exclusion admits more: the instance grows. -/
theorem inst_mono {smaller larger : List Nat} (hsub : Sub smaller larger) :
    ∀ location, Inst larger location → Inst smaller location := by
  intro location hadmits accessor hhead hmem
  exact hadmits accessor hhead (hsub accessor hmem)

/-- A path whose first accessor is not excluded is admitted. -/
theorem admits_cons {exclusion : List Nat} {first : Nat} (rest : Path) (hfirst : first ∉ exclusion) :
    Admits exclusion (first :: rest) := by
  intro accessor hhead
  cases hhead
  exact hfirst

theorem admits_nil_path (exclusion : List Nat) : Admits exclusion [] := by
  intro accessor hhead
  cases hhead

/-- SITE `above()` (`Reference.kt:308-310`, the `*` promotion): a STAR fact read through an identity edge (STAR target,
    empty edge exclusion) at an admitted first accessor gives ro. `hgrow`: a STAR fact excludes at least the premise
    exclusion (it starts as the premise and only grows). Direction-neutral: forward a read `y = x.f`, backward a
    reversed write. -/
theorem promotion_ro (premiseExclusion factExclusion : List Nat) (first : Nat) (rest : Path)
    (hgrow : Sub premiseExclusion factExclusion) (hfirst : first ∉ factExclusion) :
    Kind.ro.Holds Whole (Inst premiseExclusion) (readConn (starConn factExclusion) (first :: rest)) := by
  intro target _
  refine ⟨first :: rest ++ target, ?_, rfl, admits_cons (rest ++ target) hfirst⟩
  exact admits_cons (rest ++ target) (fun hmem => hfirst (hgrow first hmem))

/-- VECTOR: an edge with an exclusion leaves target locations without a source (not ro). -/
theorem promotion_edge_exclusion_not_ro :
    ¬ Kind.ro.Holds Whole (Inst []) (fun target source => Admits [2] target ∧ source = 1 :: target) := by
  intro h
  obtain ⟨_, _, hadmits, _⟩ := h [2] trivial
  exact hadmits 2 rfl (List.Mem.head _)

/-- VECTOR: a D STAR fact that stands for `x.*/{g}` (the run-1 cover in `concat`) read at `g`: no source (not ro). -/
theorem demand_star_read_not_ro : ¬ Kind.ro.Holds Whole (Inst []) (readConn (starConn [2]) [2]) := by
  intro h
  obtain ⟨_, _, _, hadmits⟩ := h [] trivial
  exact hadmits 2 rfl (List.Mem.head _)

/-- VECTOR: an edge to `$` (normalized to `[any]`): only the root of the target is connected (not ro). -/
theorem exact_target_not_ro : ¬ Kind.ro.Holds Whole (Inst []) (fun target source => target = [] ∧ source = [1]) := by
  intro h
  obtain ⟨_, _, hroot, _⟩ := h [1] trivial
  cases hroot

/-- SITE propagation (an `[any]` fact read at a part): ro stays ro. -/
theorem sub_read_ro (inst : Region) (conn : Conn) (readPath : Path) (hro : Kind.ro.Holds Whole inst conn) :
    Kind.ro.Holds Whole inst (readConn conn readPath) :=
  fun target _ => hro (readPath ++ target) trivial

/-- VECTOR: a read of a part of a wo value is not wo. -/
theorem sub_read_not_wo :
    Kind.wo.Holds Whole (Inst []) (fun target source => source = target) ∧
      ¬ Kind.wo.Holds Whole (Inst []) (readConn (fun target source => source = target) [1]) := by
  constructor
  · intro source _; exact ⟨source, trivial, rfl⟩
  · intro h
    obtain ⟨_, _, hsource⟩ := h [2] (by intro a _ hmem; nomatch hmem)
    cases hsource

/-- SITE propagation (an identity move, below or at an edge without exclusion): the relation is the same. -/
theorem move_keeps (kind : Kind) (region inst : Region) (conn : Conn) (hkind : kind.Holds region inst conn) :
    kind.Holds region inst (fun target source => conn target source) := hkind

/-- VECTOR: a write keep or a cleaner below an identity value: not ro. -/
theorem kill_not_ro : ¬ Kind.ro.Holds Whole (Inst []) (killConn (fun target source => source = target) 5) := by
  intro h
  obtain ⟨_, _, _, hadmits⟩ := h [5] trivial
  exact hadmits 5 rfl (List.Mem.head _)

/-- VECTOR: a write keep or a cleaner below an identity value: not wo. -/
theorem kill_not_wo : ¬ Kind.wo.Holds Whole (Inst []) (killConn (fun target source => source = target) 5) := by
  intro h
  obtain ⟨target, _, hsame, hadmits⟩ := h [5] (by intro a _ hmem; nomatch hmem)
  subst hsame
  exact hadmits 5 rfl (List.Mem.head _)

/-- An all-marks cleaner strictly below a STAR fact: the cleaned locations lose the connection. -/
def cleanBelowConn (inner : Conn) (cleaned : Path → Prop) : Conn := fun target source => inner target source ∧ ¬ cleaned target

/-- SITE U-K11 (b) (spec CL10): an all-marks cleaner strictly below a TAINT STAR fact cleans only locations below its
    first accessor `cleanedFirst`; the kept fact `x.*/(factExclusion ∪ {cleanedFirst})` keeps the identity claim, so a
    read below it at an admitted accessor is ro. The residual `x.cleanedFirst.[rw-any]` is `kill_not_ro`, `kill_not_wo`. -/
theorem taint_clean_kept_ro (premiseExclusion factExclusion : List Nat) (cleanedFirst first : Nat) (rest : Path)
    (cleaned : Path → Prop) (hcleaned : ∀ location, cleaned location → location.head? = some cleanedFirst)
    (hgrow : Sub premiseExclusion factExclusion) (hfirst : first ∉ cleanedFirst :: factExclusion) :
    Kind.ro.Holds Whole (Inst premiseExclusion)
      (readConn (cleanBelowConn (starConn factExclusion) cleaned) (first :: rest)) := by
  have hne : first ≠ cleanedFirst := by
    intro h
    subst h
    exact hfirst (List.Mem.head _)
  have hnot : first ∉ factExclusion := fun hmem => hfirst (List.Mem.tail _ hmem)
  intro target _
  refine ⟨first :: rest ++ target, ?_, ⟨rfl, admits_cons (rest ++ target) hnot⟩, ?_⟩
  · exact admits_cons (rest ++ target) (fun hmem => hnot (hgrow first hmem))
  · intro hclean
    exact hne (Option.some.inj (hcleaned _ hclean))

/-- SITE `limit` (`Reference.kt:396-401`, truncation) of a STAR fact that maps the whole premise instance: wo. -/
theorem cut_star_wo (premiseExclusion factExclusion : List Nat) (dropped : Path)
    (hsub : Sub factExclusion premiseExclusion) :
    Kind.wo.Holds Whole (Inst premiseExclusion) (shiftConn (starConn factExclusion) dropped) := by
  intro source hsource
  exact ⟨dropped ++ source, trivial, source, rfl, rfl, inst_mono hsub source hsource⟩

/-- VECTOR: the cut gives target locations outside the moved value (not ro). -/
theorem cut_not_ro : ¬ Kind.ro.Holds Whole (Inst []) (shiftConn (starConn []) [7]) := by
  intro h
  obtain ⟨_, _, _, hpath, _⟩ := h [] trivial
  cases hpath

/-- VECTOR: a cut STAR fact with an exclusion outside the premise exclusion does not map every instance location. -/
theorem cut_star_exclusion_not_wo : ¬ Kind.wo.Holds Whole (Inst []) (shiftConn (starConn [2]) [7]) := by
  intro h
  obtain ⟨_, _, _, _, hsame, hadmits⟩ := h [2] (by intro a _ hmem; nomatch hmem)
  subst hsame
  exact hadmits 2 rfl (List.Mem.head _)

/-- SITE `limit` of an `[any]` value: wo stays wo. -/
theorem cut_keeps_wo (inst : Region) (conn : Conn) (dropped : Path) (hwo : Kind.wo.Holds Whole inst conn) :
    Kind.wo.Holds Whole inst (shiftConn conn dropped) := by
  intro source hsource
  obtain ⟨target, _, hconn⟩ := hwo source hsource
  exact ⟨dropped ++ target, trivial, target, rfl, hconn⟩

/-- VECTOR: a D STAR fact that stands for `x.*/{g}` read at `g`: no premise location reaches the target either (not
    wo). With `demand_star_read_not_ro`: a widened D STAR fact read at an excluded accessor is rw. -/
theorem demand_star_read_not_wo : ¬ Kind.wo.Holds Whole (Inst []) (readConn (starConn [2]) [2]) := by
  intro h
  obtain ⟨_, _, _, hadmits⟩ := h [] (by intro a _ hmem; nomatch hmem)
  exact hadmits 2 rfl (List.Mem.head _)

/-- VECTOR: a read through an edge with an exclusion: a premise location outside the read part has no target (not wo). -/
theorem promotion_edge_exclusion_not_wo :
    ¬ Kind.wo.Holds Whole (Inst []) (fun target source => Admits [2] target ∧ source = 1 :: target) := by
  intro h
  obtain ⟨_, _, _, hsource⟩ := h [] (by intro a _ hmem; nomatch hmem)
  cases hsource

/-- VECTOR: an edge to `$` (normalized to `[any]`): a premise location other than the read one has no target (not wo). -/
theorem exact_target_not_wo : ¬ Kind.wo.Holds Whole (Inst []) (fun target source => target = [] ∧ source = [1]) := by
  intro h
  obtain ⟨_, _, _, hsource⟩ := h [] (by intro a _ hmem; nomatch hmem)
  cases hsource

/-- VECTOR: no flow from the premise to the target (a source value, a static reply, the part of a `$` start below its
    root): neither ro nor wo. -/
theorem empty_conn_rw :
    ¬ Kind.ro.Holds Whole (Inst []) (fun _ _ => False) ∧ ¬ Kind.wo.Holds Whole (Inst []) (fun _ _ => False) := by
  constructor
  · intro h
    obtain ⟨_, _, hfalse⟩ := h [] trivial
    exact hfalse
  · intro h
    obtain ⟨_, _, hfalse⟩ := h [] (by intro a _ hmem; nomatch hmem)
    exact hfalse

/-- VECTOR (a cleaner of one mark at the root, CS3): the root loses the mark: neither ro nor wo. -/
theorem root_clean_rw :
    ¬ Kind.ro.Holds Whole (Inst []) (fun target source => source = target ∧ target ≠ []) ∧
      ¬ Kind.wo.Holds Whole (Inst []) (fun target source => source = target ∧ target ≠ []) := by
  constructor
  · intro h
    obtain ⟨_, _, _, hne⟩ := h [] trivial
    exact hne rfl
  · intro h
    obtain ⟨_, _, hsame, hne⟩ := h [] (by intro a _ hmem; nomatch hmem)
    exact hne hsame.symm

/-- VECTOR (a rule `[any]` edge, PG4): a library that moves `f` to `g` matches the rule: neither ro nor wo. -/
theorem field_move_rw :
    ¬ Kind.ro.Holds Whole (Inst []) (fun target source => ∃ rest, target = 2 :: rest ∧ source = 1 :: rest) ∧
      ¬ Kind.wo.Holds Whole (Inst []) (fun target source => ∃ rest, target = 2 :: rest ∧ source = 1 :: rest) := by
  constructor
  · intro h
    obtain ⟨_, _, _, htarget, _⟩ := h [] trivial
    cases htarget
  · intro h
    obtain ⟨_, _, _, _, hsource⟩ := h [] (by intro a _ hmem; nomatch hmem)
    cases hsource

/-- VECTOR (PG3 and the restriction above the exit, wo input): a part of a cut value; the part `h` of `b.f` has no
    source (not ro). -/
theorem sub_read_cut_not_ro : ¬ Kind.ro.Holds Whole (Inst []) (readConn (shiftConn (starConn []) [7]) [8]) := by
  intro h
  obtain ⟨_, _, _, hpath, _⟩ := h [] trivial
  simp at hpath

/-- The instance of a `$` premise: its root only. -/
def Root : Region := fun location => location = []

/-- SITE: a `$` fact of a `$` start moved or cut to `[any]` (X4 `$`, LD1 `$`): the root reaches one target location, so
    the row is wo. -/
theorem exact_start_wo (dropped : Path) :
    Kind.wo.Holds Whole Root (shiftConn (fun target source => target = [] ∧ source = []) dropped) := by
  intro source hsource
  exact ⟨dropped, trivial, [], (List.append_nil dropped).symm, rfl, hsource⟩

/-- VECTOR: the same row is not ro (a location below the root has no source). -/
theorem exact_start_not_ro : ¬ Kind.ro.Holds Whole Root (shiftConn (fun target source => target = [] ∧ source = []) []) := by
  intro h
  obtain ⟨_, _, inner, hpath, hinner, _⟩ := h [1] trivial
  subst hinner
  cases hpath

/-- SITE: the initial fact of an `[any]` premise (`startFact`, `Reference.kt:389`) is the identity of its own instance:
    ro and wo; the kind is ro (spec §4, S1). -/
theorem start_identity :
    Kind.ro.Holds Whole Whole (fun target source => source = target) ∧
      Kind.wo.Holds Whole Whole (fun target source => source = target) :=
  ⟨fun target _ => ⟨target, trivial, rfl⟩, fun source _ => ⟨source, trivial, rfl⟩⟩

/-- SITE C1 (calls, ro): an ro callee row and a caller fact that covers the callee premise instance give ro. -/
theorem call_ro (rowInst callerInst : Region) (row caller : Conn) (hrow : Kind.ro.Holds Whole rowInst row)
    (hcover : ∀ middle, rowInst middle → ∃ source, callerInst source ∧ caller middle source) :
    Kind.ro.Holds Whole callerInst (compose row caller) := by
  intro target _
  obtain ⟨middle, hmiddle, hrowConn⟩ := hrow target trivial
  obtain ⟨source, hsource, hcallerConn⟩ := hcover middle hmiddle
  exact ⟨source, hsource, middle, hrowConn, hcallerConn⟩

/-- SITE C1 (calls, wo): a wo callee row and a caller fact that maps the caller instance into the callee instance. -/
theorem call_wo (rowInst callerInst : Region) (row caller : Conn) (hrow : Kind.wo.Holds Whole rowInst row)
    (hinto : ∀ source, callerInst source → ∃ middle, rowInst middle ∧ caller middle source) :
    Kind.wo.Holds Whole callerInst (compose row caller) := by
  intro source hsource
  obtain ⟨middle, hmiddle, hcallerConn⟩ := hinto source hsource
  obtain ⟨target, _, hrowConn⟩ := hrow middle hmiddle
  exact ⟨target, trivial, middle, hrowConn, hcallerConn⟩

/-- C1 cover, at the premise: a STAR caller fact `src.*/callerExclusion` covers the callee instance `src.*/rowExclusion`
    when `callerExclusion ⊆ rowExclusion`. -/
theorem cover_at (callerPremiseExclusion callerExclusion rowExclusion : List Nat)
    (hgrow : Sub callerPremiseExclusion callerExclusion) (hsub : Sub callerExclusion rowExclusion) :
    ∀ middle, Inst rowExclusion middle →
      ∃ source, Inst callerPremiseExclusion source ∧ starConn callerExclusion middle source := by
  intro middle hmiddle
  exact ⟨middle, inst_mono (sub_trans hgrow hsub) middle hmiddle, rfl, inst_mono hsub middle hmiddle⟩

/-- C1 cover, above the premise: a STAR caller fact above the callee premise with an admitted first accessor. -/
theorem cover_above (callerPremiseExclusion callerExclusion : List Nat) (first : Nat) (rest : Path)
    (hgrow : Sub callerPremiseExclusion callerExclusion) (hfirst : first ∉ callerExclusion) :
    ∀ middle, ∃ source, Inst callerPremiseExclusion source ∧
      readConn (starConn callerExclusion) (first :: rest) middle source := by
  intro middle
  obtain ⟨source, hsource, hconn⟩ :=
    promotion_ro callerPremiseExclusion callerExclusion first rest hgrow hfirst middle trivial
  exact ⟨source, hsource, hconn⟩

/-- C1 cover by an ro caller value at or above the callee premise. -/
theorem cover_may (callerInst : Region) (callerConn : Conn) (readPath : Path)
    (hro : Kind.ro.Holds Whole callerInst callerConn) :
    ∀ middle, ∃ source, callerInst source ∧ readConn callerConn readPath middle source :=
  fun middle => hro (readPath ++ middle) trivial

/-- C1 for wo below the premise: a STAR caller fact that maps the whole caller instance, below the callee premise through
    an admitted first accessor. -/
theorem into_below (callerPremiseExclusion factExclusion rowExclusion : List Nat) (first : Nat) (rest : Path)
    (hsub : Sub factExclusion callerPremiseExclusion) (hfirst : first ∉ rowExclusion) :
    ∀ source, Inst callerPremiseExclusion source →
      ∃ middle, Inst rowExclusion middle ∧ shiftConn (starConn factExclusion) (first :: rest) middle source := by
  intro source hsource
  exact ⟨first :: rest ++ source, admits_cons (rest ++ source) hfirst, source, rfl, rfl,
    inst_mono hsub source hsource⟩

/-- C1 for wo at the premise: a STAR caller fact that maps the whole caller instance into the callee instance
    (`callerExclusion ⊆ callerPremiseExclusion`, `rowExclusion ⊆ callerPremiseExclusion`). -/
theorem into_at (callerPremiseExclusion factExclusion rowExclusion : List Nat)
    (hfact : Sub factExclusion callerPremiseExclusion) (hrow : Sub rowExclusion callerPremiseExclusion) :
    ∀ source, Inst callerPremiseExclusion source →
      ∃ middle, Inst rowExclusion middle ∧ starConn factExclusion middle source :=
  fun source hsource => ⟨source, inst_mono hrow source hsource, rfl, inst_mono hfact source hsource⟩

/-- C1 for wo with a `$` caller fact of a TAINT `$` start (spec §2.1 `exact_into`, CA20): the caller
    instance is `Root`, the root sits at `offset` below the callee premise, and an admitted `offset` (`[]`, or a first
    accessor outside the row exclusion) maps it into the callee instance. -/
theorem exact_into (rowExclusion : List Nat) (offset : Path) (hadmit : Admits rowExclusion offset) :
    ∀ source, Root source →
      ∃ middle, Inst rowExclusion middle ∧
        shiftConn (fun target source => target = [] ∧ source = []) offset middle source := by
  intro source hsource
  exact ⟨offset, hadmit, [], (List.append_nil offset).symm, rfl, hsource⟩

/-- SITE C1 (CA20): a wo callee row applied to a `$` caller fact of a TAINT `$` start is wo on `Root`. -/
theorem exact_call_wo (rowExclusion : List Nat) (offset : Path) (row : Conn)
    (hrow : Kind.wo.Holds Whole (Inst rowExclusion) row) (hadmit : Admits rowExclusion offset) :
    Kind.wo.Holds Whole Root (compose row (shiftConn (fun target source => target = [] ∧ source = []) offset)) :=
  call_wo (Inst rowExclusion) Root row (shiftConn (fun target source => target = [] ∧ source = []) offset) hrow
    (exact_into rowExclusion offset hadmit)

/-- VECTOR (CA17): a `$` caller fact of a STAR start holds one premise location, so a wo row does not give wo on the
    instance (the location `[1]` reaches no target). -/
theorem exact_star_call_not_wo :
    ¬ Kind.wo.Holds Whole (Inst []) (compose (starConn []) (fun middle source => middle = [] ∧ source = [])) := by
  intro h
  obtain ⟨_, _, _, _, _, hsource⟩ := h [1] (by intro a _ hmem; nomatch hmem)
  cases hsource

/-- VECTOR (CA18'): an identity row on a `$` caller fact of a TAINT `$` start is not ro (the target `[1]` has no
    source in `Root`, the instance of a premise that NZ1 does not re-key). -/
theorem exact_call_not_ro :
    ¬ Kind.ro.Holds Whole Root
      (compose (starConn []) (shiftConn (fun target source => target = [] ∧ source = []) [])) := by
  intro h
  obtain ⟨_, _, middle, ⟨hmid, _⟩, inner, hpath, hinner, _⟩ := h [1] trivial
  subst hinner
  subst hmid
  simp at hpath

/-- SITE C1 for ro with a `$/E` caller fact of a FLOW `$` start (spec §2.1, CA18): NZ1 re-keys the start `p.$` to
    `p.*/∅`, so the fact reads as the STAR fact `*/E` of the instance `Inst(∅)` (LX). With `E ⊆ rowExcl` it covers the
    row instance, and an ro row gives ro. -/
theorem flow_dollar_call_ro (factExclusion rowExclusion : List Nat) (row : Conn)
    (hsub : Sub factExclusion rowExclusion) (hrow : Kind.ro.Holds Whole (Inst rowExclusion) row) :
    Kind.ro.Holds Whole (Inst []) (compose row (starConn factExclusion)) :=
  call_ro (Inst rowExclusion) (Inst []) row (starConn factExclusion) hrow
    (cover_at [] factExclusion rowExclusion (sub_nil _) hsub)

/-- SITE `mustRecordReadView` (`Reference.kt:92-97`) and the native must view (`Reference.kt:111`): the reversed view
    of a must record is wo in the reading direction, for every pair of record exclusions. -/
theorem must_view_wo (fromExclusion toExclusion : List Nat) (conn : Conn)
    (hrecord : MustRec fromExclusion toExclusion conn) :
    Kind.wo.Holds Whole (Inst toExclusion) (flip conn) := by
  have hro := (mustRec_iff_ro fromExclusion toExclusion conn).1 hrecord
  exact wo_widen ((reverse_ro_iff _ _ conn).1 hro) (fun _ _ => trivial)

/-! ## §5 The key claim with the premise exclusion; what the requirement bought -/

/-- THE KEY CLAIM: an ro row whose premise instance lies inside a must instance taints every target location. -/
theorem key_claim (conn : Conn) (premiseInst mustInst : Region) (taint : Path → Prop)
    (hro : Kind.ro.Holds Whole premiseInst conn) (hinside : ∀ location, premiseInst location → mustInst location)
    (hmust : ∀ location, mustInst location → taint location) : ∀ target, Image conn taint target := by
  intro target
  obtain ⟨source, hinst, hconn⟩ := hro target trivial
  exact ⟨source, hconn, hmust source (hinside source hinst)⟩

/-- At the STAR premise path: a must instance with `mustExclusion ⊆ premiseExclusion` contains the premise instance. -/
theorem key_sound_at (conn : Conn) (premiseExclusion mustExclusion : List Nat) (taint : Path → Prop)
    (hro : Kind.ro.Holds Whole (Inst premiseExclusion) conn) (hsub : Sub mustExclusion premiseExclusion)
    (hmust : MustInst taint mustExclusion) : ∀ target, Image conn taint target :=
  key_claim conn _ _ taint hro (inst_mono hsub) hmust

/-- Above the STAR premise path: a must instance whose exclusion admits the first accessor below it contains the premise
    instance; the premise exclusion does not matter. -/
theorem key_sound_above (conn : Conn) (premiseExclusion mustExclusion : List Nat) (first : Nat) (rest : Path)
    (taintMust : Path → Prop) (hro : Kind.ro.Holds Whole (Inst premiseExclusion) conn)
    (hmust : MustInst taintMust mustExclusion) (hfirst : first ∉ mustExclusion) :
    ∀ target, Image conn (fun source => taintMust (first :: rest ++ source)) target :=
  key_claim conn _ _ _ hro (fun _ _ => trivial) (fun source _ => hmust _ (admits_cons (rest ++ source) hfirst))

/-- A row that reads only the accessor 1 (`f`) below its premise. -/
def readF : Conn := fun target source => source = 1 :: target

/-- E12 r1 (LOST PRECISION): the added fact `x.[any-taint]/{g}` (g = 2) taints every target location of a row that reads only
    `f` (so the round-1 requirement `firstOf{f}` was sound), but it does not contain the premise instance `x.*/∅`. -/
theorem e12_target_tainted (taint : Path → Prop) (hmust : MustInst taint [2]) : ∀ target, Image readF taint target :=
  fun target => ⟨1 :: target, rfl, hmust _ (admits_cons target (by intro hmem; cases hmem with
    | tail _ h => nomatch h))⟩

theorem e12_premise_not_inside : ¬ ∀ location, Inst [] location → Inst [2] location := by
  intro h
  exact h [2] (by intro a _ hmem; nomatch hmem) 2 rfl (List.Mem.head _)

theorem e12_no_cover : ¬ Sub [2] [] := fun h => nomatch h 2 (List.Mem.head _)

/-- C1 (LOST PRECISION): a caller STAR fact `a.*/{g}` (after `a.g = z`) at a callee premise `x.*/∅` whose row reads only
    `f`: the composition is ro, but the cover condition `{g} ⊆ ∅` fails, so the rule gives rw. -/
theorem c1_lost_precision :
    Kind.ro.Holds Whole (Inst []) (compose readF (starConn [2])) ∧ ¬ Sub [2] [] := by
  refine ⟨?_, e12_no_cover⟩
  intro target _
  refine ⟨1 :: target, (by intro a _ hmem; nomatch hmem), 1 :: target, rfl, rfl, ?_⟩
  exact admits_cons target (by intro hmem; cases hmem with | tail _ h => nomatch h)

/-- C1: why the cover condition is needed; a callee row that reads `g` through the caller fact `a.*/{g}` is not ro. -/
theorem c1_needs_cover :
    ¬ Kind.ro.Holds Whole (Inst []) (compose (fun target source => source = 2 :: target) (starConn [2])) := by
  intro h
  obtain ⟨_, _, middle, hrow, hsame, hadmits⟩ := h [] trivial
  subst hrow
  exact hadmits 2 rfl (List.Mem.head _)

/-! ## §6 Transfer inside a forward STAR start: the NEW kinds; R0; the must-start view (analysis) -/

/-- A fact of a STAR start (FLOW, forward restricted run): a STAR fact with its exclusion and layer (`normal`), or a MAY
    fact (always D) with its kind. -/
inductive StarRunFact where
  | star (exclusion : List Nat) (normal : Bool)
  | may (kind : Kind)

/-- ANALYSIS ONLY: a fact of the must start of the same added fact (the CURRENT C2 must start) at the same point. -/
inductive MustFact where
  | must (exclusion : List Nat)
  | may
  | none

/-- Where a STAR-start fact meets the premise of a callee row. -/
inductive CallPos where
  | atPremise
  | above (first : Nat)
  | below

/-- FLOW steps (ap.md §4.1, §4.4, §4.7, §4.3). -/
inductive Step where
  /-- below, rest = [], STAR target; the keep edge of a strong write has the edge exclusion `{field}` -/
  | move (edgeExclusion : List Nat)
  /-- below, rest ≠ [], STAR target, admitted -/
  | moveDeep
  /-- above: a read whose hidden path starts with `first`; STAR target -/
  | read (first : Nat) (edgeExclusion : List Nat)
  /-- a may edge: `[any]` target (W6), or a `$` target that `normalize` makes `[any]` -/
  | mayEdge
  /-- the field-limit cut -/
  | cut
  /-- a cleaner strictly below the fact; it cleans `accessor` -/
  | clean (accessor : Nat)
  /-- a D STAR row (the layer becomes D; the flows stay) -/
  | demandRow
  /-- a callee `[any]` row of kind `rowKind` of the callee STAR start `src.*/rowExclusion`; `calleeMustStart` (read only
      by the analysis): C2 gives the callee a must start for the same added fact -/
  | callRow (rowKind : Kind) (position : CallPos) (calleeMustStart : Bool) (rowExclusion : List Nat)

/-- `subsetB set1 set2`: every accessor of `set1` is in `set2`. -/
def subsetB : List Nat → List Nat → Bool
  | [], _ => true
  | accessor :: rest, set => decide (accessor ∈ set) && subsetB rest set

theorem subsetB_sub : ∀ {set1 set2 : List Nat}, subsetB set1 set2 = true → Sub set1 set2
  | [], _, _ => sub_nil _
  | accessor :: rest, set2, h => by
    cases hdecide : decide (accessor ∈ set2) with
    | false =>
      have hfalse : subsetB (accessor :: rest) set2 = false := by
        show (decide (accessor ∈ set2) && subsetB rest set2) = false
        rw [hdecide]; rfl
      rw [hfalse] at h; cases h
    | true =>
      have hrest : subsetB rest set2 = true := by
        have hunfold : subsetB (accessor :: rest) set2 = subsetB rest set2 := by
          show (decide (accessor ∈ set2) && subsetB rest set2) = subsetB rest set2
          rw [hdecide]; rfl
        rw [← hunfold]; exact h
      intro other hmem
      cases hmem with
      | head => exact of_decide_eq_true hdecide
      | tail _ hmem' => exact subsetB_sub hrest other hmem'

theorem sub_subsetB : ∀ {set1 set2 : List Nat}, Sub set1 set2 → subsetB set1 set2 = true
  | [], _, _ => rfl
  | accessor :: rest, set2, h => by
    show (decide (accessor ∈ set2) && subsetB rest set2) = true
    rw [decide_eq_true (h accessor (List.Mem.head _)),
      sub_subsetB (fun other hmem => h other (List.Mem.tail _ hmem))]
    rfl

/-- NEW: the kind of a callee row applied to a STAR fact at the callee premise (C1): the maximal sound claim
    (`call_ro` with `cover_at`; `call_wo` with `into_at`). -/
def callAt (premiseExclusion : List Nat) (rowKind : Kind) (rowExclusion exclusion : List Nat) : Kind :=
  if rowKind = .ro ∧ subsetB exclusion rowExclusion = true then .ro
  else if rowKind = .wo ∧ subsetB exclusion premiseExclusion = true ∧ subsetB rowExclusion premiseExclusion = true then .wo
  else .rw

/-- NEW: the kind of a callee row applied to a MAY value (C1). -/
def callMay (rowKind : Kind) (position : CallPos) (rowExclusion : List Nat) (kind : Kind) : Kind :=
  match position with
  | .below => if rowKind = .wo ∧ kind = .wo then .wo else .rw
  | .atPremise =>
    if rowKind = .ro ∧ kind = .ro then .ro
    else if rowKind = .wo ∧ kind = .wo ∧ rowExclusion = [] then .wo else .rw
  | .above _ => if rowKind = .ro ∧ kind = .ro then .ro else .rw

/-- NEW transfer in a forward restricted run (`none`: no fact): CURRENT with the maximal sound kind. The layer of a STAR
    fact is not read: no operation of a restricted run drops the exclusion of a FLOW STAR fact (spec K.2, NZ-R1). -/
def stepKind (premiseExclusion : List Nat) : Step → StarRunFact → Option StarRunFact
  | .move edgeExclusion, .star exclusion normal => some (.star (exclusion ++ edgeExclusion) normal)
  | .moveDeep, .star exclusion normal => some (.star exclusion normal)
  | .read first edgeExclusion, .star exclusion _ =>
    if first ∈ exclusion then none else some (.may (if edgeExclusion = [] then .ro else .rw))
  | .mayEdge, .star _ _ => some (.may .rw)
  | .cut, .star exclusion _ => some (.may (if subsetB exclusion premiseExclusion = true then .wo else .rw))
  | .clean _, .star _ _ => some (.may .rw)
  | .demandRow, .star exclusion _ => some (.star exclusion false)
  | .callRow rowKind .atPremise _ rowExclusion, .star exclusion _ =>
    some (.may (callAt premiseExclusion rowKind rowExclusion exclusion))
  | .callRow rowKind (.above first) _ _, .star exclusion _ =>
    if first ∈ exclusion then none else some (.may (if rowKind = .ro then .ro else .rw))
  | .callRow rowKind .below _ _, .star exclusion _ =>
    some (.may (if rowKind = .wo ∧ subsetB exclusion premiseExclusion = true then .wo else .rw))
  | .move edgeExclusion, .may kind => some (.may (if edgeExclusion = [] then kind else .rw))
  | .moveDeep, .may kind => some (.may kind)
  | .read _ edgeExclusion, .may kind => some (.may (if edgeExclusion = [] ∧ kind = .ro then .ro else .rw))
  | .mayEdge, .may _ => some (.may .rw)
  | .cut, .may kind => some (.may (if kind = .wo then .wo else .rw))
  | .clean _, .may _ => some (.may .rw)
  | .demandRow, .may kind => some (.may kind)
  | .callRow rowKind position _ rowExclusion, .may kind => some (.may (callMay rowKind position rowExclusion kind))

def runKind (premiseExclusion : List Nat) : List Step → StarRunFact → Option StarRunFact
  | [], fact => some fact
  | step :: rest, fact => (stepKind premiseExclusion step fact).bind (runKind premiseExclusion rest)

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
  | .callRow _ .atPremise _ _, .star _ _ => some .may
  | .callRow _ (.above first) _ _, .star exclusion _ => if first ∈ exclusion then none else some .may
  | .callRow _ .below _ _, .star _ _ => some .may
  | _, .may => some .may

/-- R0 for transfer: `forget` commutes with each step; the kinds never add or remove a fact. -/
theorem step_forget (premiseExclusion : List Nat) (step : Step) (starFact : StarRunFact) :
    (stepKind premiseExclusion step starFact).map StarRunFact.forget = stepCur step starFact.forget := by
  cases starFact with
  | star exclusion normal =>
    cases step with
    | read first edgeExclusion =>
      simp only [stepKind, stepCur, StarRunFact.forget]
      split <;> rfl
    | callRow rowKind position calleeMustStart rowExclusion =>
      cases position with
      | atPremise => rfl
      | above first =>
        simp only [stepKind, stepCur, StarRunFact.forget]
        split <;> rfl
      | below => rfl
    | _ => rfl
  | may kind =>
    cases step with
    | callRow rowKind position calleeMustStart rowExclusion => cases position <;> rfl
    | _ => rfl

/-- The NEW kinds of a D row: the flows of a D STAR row are the flows of the row, so the kind stays (the D layer is not a
    lost claim); a STAR fact read after a D row is ro. -/
theorem demand_row_keeps :
    stepKind [] .demandRow (.may .ro) = some (.may .ro) ∧
      runKind [] [.demandRow, .read 1 []] (.star [] true) = some (.may .ro) := by
  constructor <;> rfl

/-- The cut of a STAR fact without an extra exclusion is wo; with one, rw. -/
theorem cut_star_kinds :
    stepKind [] .cut (.star [] true) = some (.may .wo) ∧ stepKind [] .cut (.star [2] true) = some (.may .rw) := by
  constructor <;> rfl

/-! ### The must-start view (ANALYSIS ONLY: when is the produced fact already there) -/

/-- ANALYSIS: the kind of a callee row at the premise when the must start of the same added fact has a covering N
    result (the CURRENT must start reaches `[any-taint]/∅`). It is not an engine rule. -/
def coveredCallAt (premiseExclusion : List Nat) (rowKind : Kind) (calleeMustStart : Bool)
    (rowExclusion exclusion : List Nat) (normal : Bool) : Kind :=
  if normal = true ∧ rowKind = .ro ∧ calleeMustStart = true ∧ subsetB exclusion rowExclusion = true then .ro
  else if normal = true ∧ rowKind = .wo ∧ subsetB exclusion premiseExclusion = true ∧
      subsetB rowExclusion premiseExclusion = true then .wo
  else .rw

def coveredCallMay (rowKind : Kind) (position : CallPos) (calleeMustStart : Bool) (rowExclusion : List Nat)
    (kind : Kind) : Kind :=
  match position with
  | .below => if rowKind = .wo ∧ kind = .wo then .wo else .rw
  | .atPremise =>
    if rowKind = .ro ∧ kind = .ro ∧ calleeMustStart = true then .ro
    else if rowKind = .wo ∧ kind = .wo ∧ rowExclusion = [] then .wo else .rw
  | .above _ => if rowKind = .ro ∧ kind = .ro ∧ calleeMustStart = true then .ro else .rw

/-- ANALYSIS: the round-2 transfer; its ro marks the rows whose produced fact the must start already has. -/
def stepCovered (premiseExclusion : List Nat) : Step → StarRunFact → Option StarRunFact
  | .move edgeExclusion, .star exclusion normal => some (.star (exclusion ++ edgeExclusion) normal)
  | .moveDeep, .star exclusion normal => some (.star exclusion normal)
  | .read first edgeExclusion, .star exclusion normal =>
    if first ∈ exclusion then none
    else some (.may (if normal = true ∧ edgeExclusion = [] then .ro else .rw))
  | .mayEdge, .star _ _ => some (.may .rw)
  | .cut, .star exclusion normal =>
    some (.may (if normal = true ∧ subsetB exclusion premiseExclusion = true then .wo else .rw))
  | .clean _, .star _ _ => some (.may .rw)
  | .demandRow, .star exclusion _ => some (.star exclusion false)
  | .callRow rowKind .atPremise calleeMustStart rowExclusion, .star exclusion normal =>
    some (.may (coveredCallAt premiseExclusion rowKind calleeMustStart rowExclusion exclusion normal))
  | .callRow rowKind (.above first) calleeMustStart _, .star exclusion normal =>
    if first ∈ exclusion then none
    else some (.may (if normal = true ∧ rowKind = .ro ∧ calleeMustStart = true then .ro else .rw))
  | .callRow rowKind .below _ _, .star exclusion normal =>
    some (.may (if normal = true ∧ rowKind = .wo ∧ subsetB exclusion premiseExclusion = true then .wo else .rw))
  | .move edgeExclusion, .may kind => some (.may (if edgeExclusion = [] then kind else .rw))
  | .moveDeep, .may kind => some (.may kind)
  | .read _ edgeExclusion, .may kind => some (.may (if edgeExclusion = [] ∧ kind = .ro then .ro else .rw))
  | .mayEdge, .may _ => some (.may .rw)
  | .cut, .may kind => some (.may (if kind = .wo then .wo else .rw))
  | .clean _, .may _ => some (.may .rw)
  | .demandRow, .may _ => some (.may .rw)
  | .callRow rowKind position calleeMustStart rowExclusion, .may kind =>
    some (.may (coveredCallMay rowKind position calleeMustStart rowExclusion kind))

/-- CURRENT transfer of the must start (ap.md §4.1 must rows, §4.4 cut, §4.7 `wholeFlowClean`, `normalize` for a D
    row; a callee row: the callee must start gives `[any-taint]/∅` when the callee STAR row is ro and the must-start
    instance contains the callee premise instance, by the callee view; otherwise the model keeps no N claim). -/
def stepMust : Step → MustFact → MustFact
  | .move edgeExclusion, .must exclusion => .must (exclusion ++ edgeExclusion)
  | .moveDeep, .must exclusion => .must exclusion
  | .read first edgeExclusion, .must exclusion => if first ∈ exclusion then .none else .must edgeExclusion
  | .mayEdge, .must _ => .may
  | .cut, .must _ => .may
  | .clean accessor, .must exclusion => .must (exclusion ++ [accessor])
  | .demandRow, .must _ => .may
  | .callRow rowKind .atPremise calleeMustStart rowExclusion, .must exclusion =>
    if calleeMustStart = true ∧ rowKind = .ro ∧ subsetB exclusion rowExclusion = true then .must [] else .may
  | .callRow rowKind (.above first) calleeMustStart _, .must exclusion =>
    if first ∈ exclusion then .none else if calleeMustStart = true ∧ rowKind = .ro then .must [] else .may
  | .callRow _ .below _ _, .must _ => .may
  | _, .may => .may
  | _, .none => .none

/-- The must-start view: an N STAR fact has a must fact whose exclusion is inside the STAR exclusion; a covered ro MAY
    fact has the must fact `[any-taint]/∅` N at the same point. -/
def MustView : StarRunFact → MustFact → Prop
  | .star exclusion true, mustFact => ∃ mustExclusion, mustFact = .must mustExclusion ∧ Sub mustExclusion exclusion
  | .star _ false, _ => True
  | .may kind, mustFact => kind = .ro → mustFact = .must []

/-- The STAR start `starPath.*/premiseExclusion` and the must start `starPath.[any-taint]/mustExclusion`. -/
theorem view_start (premiseExclusion mustExclusion : List Nat) (hsub : Sub mustExclusion premiseExclusion) :
    MustView (.star premiseExclusion true) (.must mustExclusion) :=
  ⟨mustExclusion, rfl, hsub⟩

theorem sub_append {set1 set2 : List Nat} (extra : List Nat) (hsub : Sub set1 set2) :
    Sub (set1 ++ extra) (set2 ++ extra) := by
  intro accessor hmem
  rcases List.mem_append.1 hmem with h | h
  · exact List.mem_append.2 (Or.inl (hsub accessor h))
  · exact List.mem_append.2 (Or.inr h)

theorem coveredCallAt_d (premiseExclusion : List Nat) (rowKind : Kind) (calleeMustStart : Bool)
    (rowExclusion exclusion : List Nat) :
    coveredCallAt premiseExclusion rowKind calleeMustStart rowExclusion exclusion false = .rw := by
  unfold coveredCallAt
  rw [if_neg (fun h => Bool.false_ne_true h.1), if_neg (fun h => Bool.false_ne_true h.1)]

theorem not_mem_nil_nat (accessor : Nat) : accessor ∉ ([] : List Nat) := fun hmem => nomatch hmem

/-- THE SIMULATION (analysis): one step keeps the must-start view. -/
theorem view_step (premiseExclusion : List Nat) (step : Step) (starFact : StarRunFact) (mustFact : MustFact)
    (nextFact : StarRunFact) (hview : MustView starFact mustFact)
    (hstep : stepCovered premiseExclusion step starFact = some nextFact) :
    MustView nextFact (stepMust step mustFact) := by
  cases starFact with
  | star E n =>
    cases n with
    | false =>
      cases step with
      | move e => cases hstep; trivial
      | moveDeep => cases hstep; trivial
      | read b e =>
        simp only [stepCovered] at hstep
        split at hstep
        · cases hstep
        · cases hstep; intro h
          split at h
          · rename_i hcond; exact absurd hcond.1 Bool.false_ne_true
          · cases h
      | mayEdge => cases hstep; intro h; cases h
      | cut => cases hstep; intro h; split at h <;> cases h
      | clean c => cases hstep; intro h; cases h
      | demandRow => cases hstep; trivial
      | callRow rk pos tw re =>
        cases pos with
        | atPremise =>
          cases hstep; intro h
          rw [coveredCallAt_d] at h; cases h
        | above d =>
          simp only [stepCovered] at hstep
          split at hstep
          · cases hstep
          · cases hstep; intro h
            split at h
            · rename_i hcond; exact absurd hcond.1 Bool.false_ne_true
            · cases h
        | below => cases hstep; intro h; split at h <;> cases h
    | true =>
      obtain ⟨E', rfl, hsub⟩ := hview
      cases step with
      | move e => cases hstep; exact ⟨E' ++ e, rfl, sub_append e hsub⟩
      | moveDeep => cases hstep; exact ⟨E', rfl, hsub⟩
      | read b e =>
        simp only [stepCovered] at hstep
        split at hstep
        · cases hstep
        · rename_i hbE
          cases hstep
          intro h
          split at h
          · rename_i hcond
            obtain ⟨_, he⟩ := hcond
            subst he
            have hb' : b ∉ E' := fun hmem => hbE (hsub b hmem)
            simp only [stepMust, if_neg hb']
          · cases h
      | mayEdge => cases hstep; intro h; cases h
      | cut => cases hstep; intro h; split at h <;> cases h
      | clean c => cases hstep; intro h; cases h
      | demandRow => cases hstep; trivial
      | callRow rk pos tw re =>
        cases pos with
        | atPremise =>
          cases hstep
          intro h
          unfold coveredCallAt at h
          split at h
          · rename_i hcond
            obtain ⟨_, hrk, htw, hsubB⟩ := hcond
            have hsubB' : subsetB E' re = true := sub_subsetB (sub_trans hsub (subsetB_sub hsubB))
            simp only [stepMust]
            rw [if_pos ⟨htw, hrk, hsubB'⟩]
          · split at h <;> cases h
        | above d =>
          simp only [stepCovered] at hstep
          split at hstep
          · cases hstep
          · rename_i hdE
            cases hstep
            intro h
            split at h
            · rename_i hcond
              obtain ⟨_, hrk, htw⟩ := hcond
              have hd' : d ∉ E' := fun hmem => hdE (hsub d hmem)
              simp only [stepMust]
              rw [if_neg hd', if_pos ⟨htw, hrk⟩]
            · cases h
        | below => cases hstep; intro h; split at h <;> cases h
  | may k =>
    cases step with
    | move e =>
      cases hstep
      intro h
      split at h
      · rename_i he
        subst he
        rw [hview h]; rfl
      · cases h
    | moveDeep => cases hstep; intro h; rw [hview h]; rfl
    | read b e =>
      cases hstep
      intro h
      split at h
      · rename_i hcond
        obtain ⟨he, hk⟩ := hcond
        subst he
        rw [hview hk]
        show (if b ∈ ([] : List Nat) then MustFact.none else MustFact.must []) = MustFact.must []
        rw [if_neg (not_mem_nil_nat b)]
      · cases h
    | mayEdge => cases hstep; intro h; cases h
    | cut => cases hstep; intro h; split at h <;> cases h
    | clean c => cases hstep; intro h; cases h
    | demandRow => cases hstep; intro h; cases h
    | callRow rk pos tw re =>
      have hnext : nextFact = .may (coveredCallMay rk pos tw re k) := by
        cases pos <;> (simp only [stepCovered] at hstep; exact (Option.some.inj hstep).symm)
      subst hnext
      intro h
      cases pos with
      | below =>
        simp only [coveredCallMay] at h
        split at h <;> cases h
      | atPremise =>
        simp only [coveredCallMay] at h
        split at h
        · rename_i hcond
          obtain ⟨hrk, hk, htw⟩ := hcond
          rw [hview hk]
          simp only [stepMust]
          rw [if_pos ⟨htw, hrk, rfl⟩]
        · split at h <;> cases h
      | above d =>
        simp only [coveredCallMay] at h
        split at h
        · rename_i hcond
          obtain ⟨hrk, hk, htw⟩ := hcond
          rw [hview hk]
          simp only [stepMust]
          rw [if_neg (not_mem_nil_nat d), if_pos ⟨htw, hrk⟩]
        · cases h

def runCovered (premiseExclusion : List Nat) : List Step → StarRunFact → Option StarRunFact
  | [], starFact => some starFact
  | step :: rest, starFact => (stepCovered premiseExclusion step starFact).bind (runCovered premiseExclusion rest)

def runMust : List Step → MustFact → MustFact
  | [], mustFact => mustFact
  | step :: rest, mustFact => runMust rest (stepMust step mustFact)

theorem view_run (premiseExclusion : List Nat) :
    ∀ (steps : List Step) (starFact : StarRunFact) (mustFact : MustFact) (nextFact : StarRunFact),
      MustView starFact mustFact → runCovered premiseExclusion steps starFact = some nextFact →
        MustView nextFact (runMust steps mustFact) := by
  intro steps
  induction steps with
  | nil => intro s t s' hv hs; cases hs; exact hv
  | cons st rest ih =>
    intro s t s' hv hs
    simp only [runCovered] at hs
    cases hstep : stepCovered premiseExclusion st s with
    | none => rw [hstep] at hs; cases hs
    | some s1 =>
      rw [hstep] at hs
      exact ih s1 (stepMust st t) s' (view_step premiseExclusion st s t s1 hv hstep) hs

/-- THE MUST-START RESULT (analysis, at the STAR premise path): when the analysis gives an ro row and the must-start
    instance contains the premise instance, the must start has `[any-taint]/∅` N at the same point. -/
theorem ro_run_must_start_normal (premiseExclusion mustExclusion : List Nat) (steps : List Step)
    (hrun : runCovered premiseExclusion steps (.star premiseExclusion true) = some (.may .ro))
    (hsub : Sub mustExclusion premiseExclusion) :
    runMust steps (.must mustExclusion) = .must [] :=
  view_run premiseExclusion steps _ _ _ (view_start premiseExclusion mustExclusion hsub) hrun rfl

/-- The analysis order: the analysis kind is never stronger than the NEW kind (`covered` is rw or equal). -/
def KindLe (covered kind : Kind) : Prop := covered = .rw ∨ covered = kind

def FactLe : StarRunFact → StarRunFact → Prop
  | .star exclusion1 _, .star exclusion2 _ => exclusion1 = exclusion2
  | .may kind1, .may kind2 => KindLe kind1 kind2
  | _, _ => False

theorem kindLe_ite {c1 c2 : Prop} [Decidable c1] [Decidable c2] (kind : Kind) (h : c1 → c2) :
    KindLe (if c1 then kind else .rw) (if c2 then kind else .rw) := by
  by_cases h1 : c1
  · rw [if_pos h1, if_pos (h h1)]; exact Or.inr rfl
  · rw [if_neg h1]; exact Or.inl rfl

theorem kindLe_ite2 {c1 c2 d1 d2 : Prop} [Decidable c1] [Decidable c2] [Decidable d1] [Decidable d2]
    (hc : c1 → c2) (hd : d1 → d2) (hdis : d1 → ¬ c2) :
    KindLe (if c1 then Kind.ro else if d1 then Kind.wo else Kind.rw)
      (if c2 then Kind.ro else if d2 then Kind.wo else Kind.rw) := by
  by_cases h1 : c1
  · rw [if_pos h1, if_pos (hc h1)]; exact Or.inr rfl
  · rw [if_neg h1]
    by_cases h2 : d1
    · rw [if_pos h2, if_neg (hdis h2), if_pos (hd h2)]; exact Or.inr rfl
    · rw [if_neg h2]; exact Or.inl rfl

theorem stepCovered_may_rw (premiseExclusion : List Nat) (step : Step) (nextFact : StarRunFact)
    (hstep : stepCovered premiseExclusion step (.may .rw) = some nextFact) : nextFact = .may .rw := by
  cases step with
  | move e => simp only [stepCovered] at hstep; cases hstep; split <;> rfl
  | moveDeep => cases hstep; rfl
  | read b e => cases hstep; simp
  | mayEdge => cases hstep; rfl
  | cut => cases hstep; rfl
  | clean c => cases hstep; rfl
  | demandRow => cases hstep; rfl
  | callRow rk pos tw re => cases pos <;> (cases hstep; simp [coveredCallMay])

/-- One step: the analysis result is below the NEW result. -/
theorem covered_step_le (premiseExclusion : List Nat) (step : Step) (coveredFact kindFact nextFact : StarRunFact)
    (hle : FactLe coveredFact kindFact) (hstep : stepCovered premiseExclusion step coveredFact = some nextFact) :
    ∃ nextKind, stepKind premiseExclusion step kindFact = some nextKind ∧ FactLe nextFact nextKind := by
  cases coveredFact with
  | star E n =>
    cases kindFact with
    | may _ => exact absurd hle id
    | star E' n' =>
      have hE : E = E' := hle
      subst hE
      cases step with
      | move e => cases hstep; refine ⟨_, rfl, ?_⟩; exact rfl
      | moveDeep => cases hstep; refine ⟨_, rfl, ?_⟩; exact rfl
      | read b e =>
        by_cases hb : b ∈ E
        · simp only [stepCovered, if_pos hb] at hstep; cases hstep
        · simp only [stepCovered, if_neg hb] at hstep; cases hstep
          refine ⟨.may (if e = [] then .ro else .rw), by simp only [stepKind, if_neg hb], ?_⟩
          exact kindLe_ite .ro (fun h => h.2)
      | mayEdge => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
      | cut => cases hstep; refine ⟨_, rfl, ?_⟩; exact kindLe_ite .wo (fun h => h.2)
      | clean c => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
      | demandRow => cases hstep; refine ⟨_, rfl, ?_⟩; exact rfl
      | callRow rk pos tw re =>
        cases pos with
        | atPremise =>
          cases hstep
          refine ⟨_, rfl, ?_⟩
          exact kindLe_ite2 (fun h => ⟨h.2.1, h.2.2.2⟩) (fun h => h.2)
            (fun h hc => by rw [h.2.1] at hc; cases hc.1)
        | above d =>
          by_cases hd : d ∈ E
          · simp only [stepCovered, if_pos hd] at hstep; cases hstep
          · simp only [stepCovered, if_neg hd] at hstep; cases hstep
            refine ⟨.may (if rk = .ro then .ro else .rw), by simp only [stepKind, if_neg hd], ?_⟩
            exact kindLe_ite .ro (fun h => h.2.1)
        | below => cases hstep; refine ⟨_, rfl, ?_⟩; exact kindLe_ite .wo (fun h => h.2)
  | may k =>
    cases kindFact with
    | star _ _ => exact absurd hle id
    | may k' =>
      rcases hle with hk | hk
      · subst hk
        have hrw := stepCovered_may_rw premiseExclusion step nextFact hstep
        subst hrw
        cases step with
        | callRow rk pos tw re => cases pos <;> (refine ⟨_, rfl, ?_⟩; exact Or.inl rfl)
        | _ => refine ⟨_, rfl, ?_⟩; exact Or.inl rfl
      · subst hk
        cases step with
        | move e => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
        | moveDeep => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
        | read b e => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
        | mayEdge => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
        | cut => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
        | clean c => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
        | demandRow => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inl rfl
        | callRow rk pos tw re =>
          cases pos with
          | below => cases hstep; refine ⟨_, rfl, ?_⟩; exact Or.inr rfl
          | atPremise =>
            cases hstep; refine ⟨_, rfl, ?_⟩
            exact kindLe_ite2 (fun h => ⟨h.1, h.2.1⟩) id (fun h hc => by rw [h.1] at hc; cases hc.1)
          | above d => cases hstep; refine ⟨_, rfl, ?_⟩; exact kindLe_ite .ro (fun h => ⟨h.1, h.2.1⟩)

theorem covered_run_le (premiseExclusion : List Nat) :
    ∀ (steps : List Step) (coveredFact kindFact nextFact : StarRunFact), FactLe coveredFact kindFact →
      runCovered premiseExclusion steps coveredFact = some nextFact →
        ∃ nextKind, runKind premiseExclusion steps kindFact = some nextKind ∧ FactLe nextFact nextKind := by
  intro steps
  induction steps with
  | nil => intro a b a' hle ha; cases ha; exact ⟨b, rfl, hle⟩
  | cons st rest ih =>
    intro a b a' hle ha
    simp only [runCovered] at ha
    cases hstep : stepCovered premiseExclusion st a with
    | none => rw [hstep] at ha; cases ha
    | some a1 =>
      rw [hstep] at ha
      obtain ⟨b1, hb1, hle1⟩ := covered_step_le premiseExclusion st a b a1 hle hstep
      obtain ⟨b', hb', hle'⟩ := ih a1 b1 a' hle1 ha
      exact ⟨b', by simp only [runKind, hb1]; exact hb', hle'⟩

/-- EVERY COVERED ROW FIRES: a row that the analysis gives ro is ro under the NEW kinds. -/
theorem covered_ro_kind_ro (premiseExclusion : List Nat) (steps : List Step)
    (hrun : runCovered premiseExclusion steps (.star premiseExclusion true) = some (.may .ro)) :
    runKind premiseExclusion steps (.star premiseExclusion true) = some (.may .ro) := by
  obtain ⟨nextKind, hnext, hle⟩ :=
    covered_run_le premiseExclusion steps (.star premiseExclusion true) (.star premiseExclusion true) _ rfl hrun
  cases nextKind with
  | star _ _ => exact absurd hle id
  | may kind =>
    rcases hle with h | h
    · cases h
    · rw [hnext, ← h]

/-- VECTOR (analysis): a write keep below an ro value: the must start has `[any-taint]/{g}`, not `/∅` (the NEW kind is rw,
    `kill_not_ro`). -/
theorem write_keep_vector : ¬ MustView (.may .ro) (stepMust (.move [5]) (.must [])) := by
  intro h
  have hresult := h rfl
  cases hresult

/-- VECTOR (analysis): a cleaner below an ro value: the must start has no `/∅` result (the NEW kind is rw). -/
theorem cleaner_vector : ¬ MustView (.may .ro) (stepMust (.clean 5) (.must [])) := by
  intro h
  have hresult := h rfl
  cases hresult

/-- VECTOR (analysis, DV-N): a D row keeps ro under the NEW kinds, but the must start has only D there: the produced N fact
    is new. -/
theorem demand_row_not_covered :
    stepKind [] .demandRow (.may .ro) = some (.may .ro) ∧ stepMust .demandRow (.must []) = .may := by
  constructor <;> rfl

/-- VECTOR (analysis, DV-N): an ro callee row of a callee without a must start for the same added fact: ro under the NEW
    kinds, D in the must start. -/
theorem callee_without_must_start_not_covered :
    stepKind [] (.callRow .ro .atPremise false []) (.may .ro) = some (.may .ro) ∧
      stepMust (.callRow .ro .atPremise false []) (.must []) = .may := by
  constructor <;> rfl

/-! ## §7 The must start of the added fact (C2); the instance condition; A1 (analysis) -/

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

theorem prefixB_append : ∀ (path rest : List Nat), prefixB path (path ++ rest) = true
  | [], _ => rfl
  | accessor :: tail, rest => by
    show (decide (accessor = accessor) && prefixB tail (tail ++ rest)) = true
    rw [prefixB_append tail rest, decide_eq_true rfl]; rfl

theorem append_cons_ne : ∀ (path rest : List Nat) (first : Nat), path ≠ path ++ first :: rest
  | [], _, _ => fun h => nomatch h
  | accessor :: tail, rest, first => fun h =>
    append_cons_ne tail rest first (List.cons.inj (h : accessor :: tail = accessor :: (tail ++ first :: rest))).2

/-- C2 (ap.md §6.3, `RestrictedInitialPolicy.emit`) for a NORMAL must added fact at `actualPath` with `actualExclusion`
    against an `[any]` entry with the mark `*` at `entryPath`: `some exclusion` is the must start
    `entryPath.[any-taint]/exclusion` (the must start of the added fact). -/
def mustEmission (entryPath actualPath actualExclusion : List Nat) : Option (List Nat) :=
  if actualPath = entryPath then some actualExclusion
  else if prefixB actualPath entryPath = true then
    match entryPath.drop actualPath.length with
    | first :: _ => if first ∈ actualExclusion then none else some []
    | [] => none
  else none

/-- The must start exists only for an added fact at or above the entry. -/
theorem must_start_at_or_above (entryPath actualPath actualExclusion mustExclusion : List Nat)
    (hemission : mustEmission entryPath actualPath actualExclusion = some mustExclusion) :
    prefixB actualPath entryPath = true := by
  unfold mustEmission at hemission
  by_cases hsame : actualPath = entryPath
  · subst hsame; exact prefixB_refl _
  · rw [if_neg hsame] at hemission
    by_cases hprefix : prefixB actualPath entryPath = true
    · exact hprefix
    · rw [if_neg hprefix] at hemission; cases hemission

/-- At the entry path, the must start has the exclusion of the added fact. -/
theorem must_start_at (path actualExclusion : List Nat) :
    mustEmission path path actualExclusion = some actualExclusion := by
  simp [mustEmission]

/-- Above the entry path, the must start has the empty exclusion. -/
theorem must_start_above_empty (entryPath actualPath actualExclusion mustExclusion : List Nat)
    (hdiffer : actualPath ≠ entryPath)
    (hemission : mustEmission entryPath actualPath actualExclusion = some mustExclusion) :
    mustExclusion = [] := by
  unfold mustEmission at hemission
  rw [if_neg hdiffer] at hemission
  split at hemission
  · split at hemission
    · split at hemission
      · cases hemission
      · cases hemission; rfl
    · cases hemission
  · cases hemission

/-- VECTOR: an added fact below the entry has no must start (C2 gives a STAR start at the first field below the entry). -/
theorem must_start_below_none : mustEmission [1] [1, 2] [] = none := by decide

/-- The instance condition: the instance `upperPath.[any-taint]/upperExclusion` contains the premise instance
    `lowerPath.*/lowerExclusion`. At the same path: `upperExclusion ⊆ lowerExclusion`. Above: the first accessor below
    `upperPath` is not in `upperExclusion`. The key rule reads it on the added fact; the analysis reads it on the must
    start. -/
def instanceCovers (upperPath lowerPath upperExclusion lowerExclusion : List Nat) : Bool :=
  if lowerPath = upperPath then subsetB upperExclusion lowerExclusion
  else if prefixB upperPath lowerPath = true then
    match lowerPath.drop upperPath.length with
    | first :: _ => !decide (first ∈ upperExclusion)
    | [] => false
  else false

theorem drop_self : ∀ path : List Nat, path.drop path.length = []
  | [] => rfl
  | _ :: rest => drop_self rest

/-- THE INSTANCE CONDITION IS SOUND: every premise-instance location (below `lowerPath`) is an upper-instance location
    (below `upperPath`, shifted by the path between them). -/
theorem instance_covers_sound (upperPath lowerPath upperExclusion lowerExclusion : List Nat)
    (hcovers : instanceCovers upperPath lowerPath upperExclusion lowerExclusion = true) :
    ∀ location, Inst lowerExclusion location →
      Inst upperExclusion (lowerPath.drop upperPath.length ++ location) := by
  unfold instanceCovers at hcovers
  by_cases hsame : lowerPath = upperPath
  · subst hsame
    rw [if_pos rfl] at hcovers
    intro location hlocation
    rw [drop_self]
    exact inst_mono (subsetB_sub hcovers) location hlocation
  · rw [if_neg hsame] at hcovers
    split at hcovers
    · split at hcovers
      · rename_i first rest hdrop
        intro location _
        rw [hdrop]
        cases hdecide : decide (first ∈ upperExclusion) with
        | false => exact admits_cons (rest ++ location) (of_decide_eq_false hdecide)
        | true => rw [hdecide] at hcovers; cases hcovers
      · cases hcovers
    · cases hcovers

/-- THE KEY RULE IS SOUND (produce form): an ro row of a STAR start and a NORMAL must added fact that contains the premise
    instance: every target location is tainted, so `callerDst.[any-taint]/∅` N is sound. No other start is read. -/
theorem key_produce_sound (conn : Conn) (actualPath starPath actualExclusion premiseExclusion : List Nat)
    (taintActual : Path → Prop) (hro : Kind.ro.Holds Whole (Inst premiseExclusion) conn)
    (hcovers : instanceCovers actualPath starPath actualExclusion premiseExclusion = true)
    (hmust : MustInst taintActual actualExclusion) :
    ∀ target, Image conn (fun source => taintActual (starPath.drop actualPath.length ++ source)) target :=
  key_claim conn _ _ _ hro (fun location hlocation =>
    instance_covers_sound actualPath starPath actualExclusion premiseExclusion hcovers location hlocation)
    (fun _ h => hmust _ h)

/-- E12 r1: an added fact `/{g}` at the STAR premise `/∅`: no produced fact (the D reply stays). -/
theorem e12_no_produce : instanceCovers [] [] [2] [] = false := by decide

/-- Above the STAR premise, the condition does not read the premise exclusion. -/
theorem above_ignores_premise : instanceCovers [] [1] [2] [] = true := by decide

/-- VECTOR: an added fact whose exclusion has the first accessor below its path does not contain the premise instance. -/
theorem excluded_first_no_produce : instanceCovers [] [1] [1] [] = false := by decide

/-- ANALYSIS: where the must start of the added fact contains the premise instance, the added fact does too (so the key
    rule fires wherever the must start covers). `entryPath = actualPath ++ middle`, `starPath = entryPath ++ lower`. -/
theorem produce_where_must_start_covers (actualPath middle lower actualExclusion premiseExclusion mustExclusion : List Nat)
    (hemission : mustEmission (actualPath ++ middle) actualPath actualExclusion = some mustExclusion)
    (hcovers : instanceCovers (actualPath ++ middle) (actualPath ++ middle ++ lower) mustExclusion premiseExclusion = true) :
    instanceCovers actualPath (actualPath ++ middle ++ lower) actualExclusion premiseExclusion = true := by
  cases middle with
  | nil =>
    rw [List.append_nil, must_start_at] at hemission
    cases hemission
    rw [List.append_nil] at hcovers
    rw [List.append_nil]
    exact hcovers
  | cons first rest =>
    have hne : actualPath ≠ actualPath ++ first :: rest := append_cons_ne actualPath rest first
    have hfirst : first ∉ actualExclusion := by
      intro hmem
      unfold mustEmission at hemission
      rw [if_neg hne, if_pos (prefixB_append actualPath (first :: rest)), List.drop_left] at hemission
      change (if first ∈ actualExclusion then none else some []) = some mustExclusion at hemission
      rw [if_pos hmem] at hemission
      cases hemission
    have hshape : actualPath ++ first :: rest ++ lower = actualPath ++ first :: (rest ++ lower) :=
      List.append_assoc _ _ _
    rw [hshape]
    unfold instanceCovers
    rw [if_neg (append_cons_ne actualPath (rest ++ lower) first).symm,
      if_pos (prefixB_append actualPath (first :: (rest ++ lower))), List.drop_left]
    change (!decide (first ∈ actualExclusion)) = true
    rw [decide_eq_false hfirst]; rfl

/-- ASSUMED engine property A1 (analysis only, spec §8.3): restricted to the locations below `starPath`, a must start
    above the STAR premise has a covering N result at every point where the must start `starPath.[any-taint]/∅` has
    `[any-taint]/∅`. `coverResult steps`: the covering must start has such a result after `steps`. -/
def SubInstance (coverResult : List Step → Prop) : Prop :=
  ∀ steps, runMust steps (.must []) = .must [] → coverResult steps

/-- THE COVERING MUST-START RESULT (analysis, above the STAR premise): under A1, a covered ro row has a covering N result
    of the must start above. -/
theorem ro_run_cover_must_start (premiseExclusion : List Nat) (steps : List Step) (coverResult : List Step → Prop)
    (hrun : runCovered premiseExclusion steps (.star premiseExclusion true) = some (.may .ro))
    (hsub : SubInstance coverResult) : coverResult steps :=
  hsub steps (ro_run_must_start_normal premiseExclusion [] steps hrun (sub_nil _))

/-! ## §8 Demand intersection of the exit (ap.md §6.4, `restrictConclusionOnly`) -/

/-- The exit demand tail after `normalizeDemandFieldExclusion` (a FLOW STAR exit has no exclusion). -/
inductive ExitTail where
  | exact
  | any
  | star (exitExclusion : List Nat)

inductive ExitPos where
  | atExit
  | belowExit
  | aboveExit

/-- CURRENT restriction of an `[any]` conclusion with the NEW kind: `some kind` when the result keeps the `[any]` tail,
    `none` when it becomes `$`. At the exit the `[any]` stays whole (`meetConclusion`); above it the target region
    shrinks to the exit path (a read of a part: ro stays, `sub_read_ro`; wo becomes rw, `sub_read_not_wo` and
    `sub_read_cut_not_ro`); below it the row is kept. -/
def restrictMay (kind : Kind) : ExitPos → ExitTail → Option Kind
  | .belowExit, _ => some kind
  | .atExit, .exact => none
  | .aboveExit, .exact => none
  | .atExit, _ => some kind
  | .aboveExit, _ => some (if kind = .ro then .ro else .rw)

inductive MustOut where
  | must (exclusion : List Nat)
  | exact

/-- ANALYSIS: CURRENT restriction of the must-start result `[any-taint]/∅`. -/
def restrictMust : ExitPos → ExitTail → MustOut
  | .belowExit, _ => .must []
  | .atExit, .exact => .exact
  | .aboveExit, .exact => .exact
  | .atExit, .any => .must []
  | .aboveExit, .any => .must []
  | .atExit, .star exitExclusion => .must exitExclusion
  | .aboveExit, .star exitExclusion => .must exitExclusion

/-- ANALYSIS: the restricted must-start result keeps `/∅`. -/
def exitKeepsEmpty : ExitPos → ExitTail → Bool
  | .belowExit, _ => true
  | _, .exact => false
  | _, .any => true
  | _, .star exitExclusion => exitExclusion.isEmpty

/-- R0 for the restriction: the tail of the result does not depend on the kind. -/
theorem restrict_forget (kind : Kind) (position : ExitPos) (tail : ExitTail) :
    (restrictMay kind position tail).isSome = (restrictMay .rw position tail).isSome := by
  cases position <;> cases tail <;> rfl

/-- ro survives every restriction that keeps the `[any]` tail (the restriction narrows the demand, not the flows). -/
theorem restrict_ro_kept (position : ExitPos) (tail : ExitTail) (kind : Kind)
    (hrestrict : restrictMay .ro position tail = some kind) : kind = .ro := by
  cases position <;> cases tail <;> simp only [restrictMay] at hrestrict <;>
    first | (cases hrestrict; rfl) | cases hrestrict

/-- ANALYSIS: when the restriction keeps `/∅`, the restricted must-start result is `[any-taint]/∅`. -/
theorem restrict_must_start_empty (position : ExitPos) (tail : ExitTail)
    (hkeeps : exitKeepsEmpty position tail = true) : restrictMust position tail = .must [] := by
  cases position with
  | belowExit => rfl
  | atExit =>
    cases tail with
    | exact => cases hkeeps
    | any => rfl
    | star exitExclusion =>
      cases exitExclusion with
      | nil => rfl
      | cons _ _ => cases hkeeps
  | aboveExit =>
    cases tail with
    | exact => cases hkeeps
    | any => rfl
    | star exitExclusion =>
      cases exitExclusion with
      | nil => rfl
      | cons _ _ => cases hkeeps

/-- VECTOR (analysis, DV-N): at a concrete-mark exit `*/{f}` ro is kept, but the must-start result is
    `[any-taint]/{f}`: the produced `[any-taint]/∅` is new there. -/
theorem restrict_star_exclusion :
    restrictMay .ro .atExit (.star [5]) = some .ro ∧ restrictMust .atExit (.star [5]) = .must [5] ∧
      exitKeepsEmpty .atExit (.star [5]) = false := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §9 The key rule (summary application, produce form) -/

/-- Results at the caller: an N `[any-taint]/exclusion` result at a path, or a D `[any]` reply at a path. -/
inductive Out where
  | normalMust (path exclusion : List Nat)
  | demandMay (path : List Nat)
  deriving DecidableEq

def Out.path : Out → List Nat
  | .normalMust path _ => path
  | .demandMay path => path

/-- A STAR-start row read by a NORMAL must added fact: its kind and its target at the caller. -/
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

/-- The result `callerDst.[any-taint]/∅` covers its own target. -/
theorem covers_same (callerDst : List Nat) : Covers (.normalMust callerDst []) callerDst := by
  refine ⟨prefixB_refl callerDst, fun _ => rfl, ?_⟩
  intro first _ hmem
  nomatch hmem

/-- CURRENT: each `[any]` row gives a D reply; `others` are the other results at the caller (the results of the must
    start of the same added fact among them). -/
def applyCurrent (rows : List KeyRow) (others : List Out) : List Out :=
  rows.map (fun row => Out.demandMay row.callerDst) ++ others

/-- The key rule fires for an ro row when the added fact contains the premise instance (`condition`,
    `instanceCovers`). -/
def produces (condition : Bool) (kind : Kind) : Bool := condition && decide (kind = .ro)

/-- NEW: a firing row gives `callerDst.[any-taint]/∅` N INSTEAD OF the D reply `callerDst.[any]`. -/
def applyNew (condition : Bool) (rows : List KeyRow) (others : List Out) : List Out :=
  rows.map (fun row => if produces condition row.kind then Out.normalMust row.callerDst [] else Out.demandMay row.callerDst)
    ++ others

/-- R0 for the summary application: one fact replaces one fact. -/
theorem key_rule_count (condition : Bool) (rows : List KeyRow) (others : List Out) :
    (applyNew condition rows others).length = (applyCurrent rows others).length := by
  simp only [applyNew, applyCurrent, List.length_append, List.length_map]

/-- R0 for the summary application: the replacing fact has the same path. -/
theorem key_rule_paths (condition : Bool) (rows : List KeyRow) (others : List Out) :
    (applyNew condition rows others).map Out.path = (applyCurrent rows others).map Out.path := by
  simp only [applyNew, applyCurrent, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  simp only [Function.comp]
  split <;> rfl

/-- THE PRODUCED FACT IS SUBSUMED where another N result covers its target (the must start of the same added fact, §7):
    then every NEW result is a CURRENT result, or a produced fact that a CURRENT result covers; only the D reply goes. -/
theorem key_rule_subsumed (condition : Bool) (rows : List KeyRow) (others : List Out)
    (hcover : ∀ row ∈ rows, produces condition row.kind = true → ∃ result ∈ others, Covers result row.callerDst) :
    ∀ result ∈ applyNew condition rows others, result ∈ applyCurrent rows others ∨
      ∃ cover ∈ others, ∃ path, result = Out.normalMust path [] ∧ Covers cover path := by
  intro result hresult
  simp only [applyNew, List.mem_append, List.mem_map] at hresult
  rcases hresult with ⟨row, hrow, hvalue⟩ | hother
  · by_cases hfire : produces condition row.kind = true
    · rw [if_pos hfire] at hvalue
      obtain ⟨cover, hmem, hcovers⟩ := hcover row hrow hfire
      exact Or.inr ⟨cover, hmem, row.callerDst, hvalue.symm, hcovers⟩
    · rw [if_neg hfire] at hvalue
      exact Or.inl (List.mem_append_left _ (List.mem_map.2 ⟨row, hrow, hvalue⟩))
  · exact Or.inl (List.mem_append_right _ hother)

/-- VECTOR (DV-N): where no other result covers the target, the produced fact is a layer change D → N. -/
theorem key_rule_layer_change :
    Out.normalMust [7] [] ∈ applyNew true [⟨.ro, [7]⟩] [] ∧
      ∀ result ∈ applyCurrent [⟨.ro, [7]⟩] [], ¬ Covers result [7] := by
  constructor
  · simp [applyNew, produces]
  · intro result hresult
    simp only [applyCurrent, List.map, List.append_nil, List.mem_singleton] at hresult
    subst hresult
    intro h
    exact h

/-- REJECTED drop form (round 2): a firing row gives no D reply. -/
def applyDrop (condition : Bool) (rows : List KeyRow) (others : List Out) : List Out :=
  (rows.filter (fun row => !produces condition row.kind)).map (fun row => Out.demandMay row.callerDst) ++ others

/-- VECTOR: the drop form without a covering result leaves the target uncovered (so, without a flag, the drop form loses
    results where the must start is D; the produce form is used). -/
theorem drop_form_uncovered : ¬ ∃ result ∈ applyDrop true [⟨.ro, [7]⟩] [], Covers result [7] := by
  have hempty : applyDrop true [⟨.ro, [7]⟩] [] = [] := by decide
  rw [hempty]
  intro h
  obtain ⟨_, hmem, _⟩ := h
  nomatch hmem

/-! ## §10 The store: one row per position -/

structure Row (Pos : Type) where
  position : Pos
  kind : Kind
  deriving DecidableEq, Repr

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

/-- The step-1 prototype law (RO1 + RO5): rows are keyed by the ro bit, and a plain row never covers an ro row. -/
def insertProto {Pos : Type} [DecidableEq Pos] (store : List (Row Pos)) (newRow : Row Pos) : List (Row Pos) :=
  if store.any (fun stored => decide (stored.position = newRow.position) &&
      (!decide (newRow.kind = .ro) || decide (stored.kind = .ro)))
  then store
  else newRow :: store

/-- VECTOR (V1): the prototype keeps two rows at one position where CURRENT keeps one. -/
theorem proto_store_grows :
    (insertProto [(⟨0, .rw⟩ : Row Nat)] ⟨0, .ro⟩).length = 2 ∧
      (insertCurrent (fun position1 position2 => decide (position1 = position2)) [0] 0).length = 1 := by
  constructor <;> rfl

/-- VECTOR (V1): the prototype row count depends on the arrival order. -/
theorem proto_store_order_dependent : (insertProto [(⟨0, .ro⟩ : Row Nat)] ⟨0, .rw⟩).length = 1 := rfl

/-! ## §11 Transports, hand-off, normalization -/

/-- Transports of a row (spec §7.2): in one direction the kind stays; across directions it is reversed. -/
inductive Transport where
  | restriction
  | savedRecord
  | preparedProgram
  | handoffForwardToBackward
  | handoffBackwardToForward
  | reverseView

/-- The kind that the reader of a transported row sees. -/
def Transport.kind : Transport → Kind → Kind
  | .handoffForwardToBackward, kind => kind.reverse
  | .handoffBackwardToForward, kind => kind.reverse
  | .reverseView, kind => kind.reverse
  | _, kind => kind

/-- Every transport is sound in its reading direction (same direction: the same relation; across: `flip`). -/
theorem transport_sound (transport : Transport) (kind : Kind) (region inst : Region) (conn : Conn)
    (hkind : kind.Holds region inst conn) :
    (transport = .handoffForwardToBackward ∨ transport = .handoffBackwardToForward ∨ transport = .reverseView) →
      (transport.kind kind).Holds inst region (flip conn) := by
  intro hcross
  rcases hcross with h | h | h <;> subst h <;> exact Kind.reverse_sound kind region inst conn hkind

/-- A round trip across directions gives the kind back. -/
theorem transport_round_trip (kind : Kind) :
    Transport.handoffBackwardToForward.kind (Transport.handoffForwardToBackward.kind kind) = kind :=
  Kind.reverse_reverse kind

/-- CURRENT tails. -/
inductive CTail where
  | star
  | any
  | anyTaint
  | exact
  deriving DecidableEq

/-- NEW tails: `[any]` carries a kind. -/
inductive NTail where
  | star
  | any (kind : Kind)
  | anyTaint
  | exact

def NTail.forget : NTail → CTail
  | .star => .star
  | .any _ => .any
  | .anyTaint => .anyTaint
  | .exact => .exact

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

/-- The must FLOW record with empty exclusions is the ro row of the whole premise (`RoAny.normalize_iff`), and it taints
    every target location of a must instance with an empty exclusion. -/
theorem normalized_record_key (conn : Conn) (taint : Path → Prop) (hmust : MustInst taint [])
    (hrecord : MustRec [] [] conn) : ∀ target, Image conn taint target := by
  have hro : RoOn (Inst []) (Inst []) conn := (mustRec_iff_ro [] [] conn).1 hrecord
  exact key_sound_at conn [] [] taint (fun target _ => hro target (by intro a _ hmem; nomatch hmem))
    (sub_refl []) hmust

/-- VECTOR (N2a): a write after a read. The must start gives `[any-taint]/{f}` N; the STAR start gives rw, so without a
    must start the caller gets D where CURRENT gets N. -/
theorem n2_loses_normal_exclusion :
    stepKind [] (.move [5]) (.may .ro) = some (.may .rw) ∧ stepMust (.move [5]) (.must []) = .must [5] := by
  constructor <;> rfl

/-- VECTOR (N2b): two derivations at one position, one ro and one rw: the conservative join does not claim; CURRENT has
    the N result of the ro derivation in the must start. -/
theorem n2_join_loses_disjunction : Kind.join .ro .rw = .rw := rfl

/-- VECTOR (N2c): a STAR start has a fact (the read of an excluded accessor) that the must start does not have. -/
theorem n2_star_run_extra_fact :
    runKind [] [.read 1 []] (.star [] true) = some (.may .ro) ∧ runMust [.read 1 []] (.must [1]) = .none := by
  constructor
  · rfl
  · rfl

/-! ## §12 Demand kinds (spec round 8: §4, §5, §7.3) -/

/-- C2 (spec §4, DK1-DK3): every kind holds when every location is connected. So no kind proves that a location of a
    start does not reach the exit, and the kind of a demand entry cannot narrow or remove a start. -/
theorem every_kind_allows_full_conn (kind : Kind) (region inst : Region) (hregion : ∃ target, region target)
    (hinst : ∃ source, inst source) : kind.Holds region inst (fun _ _ => True) := by
  cases kind with
  | ro =>
    intro target _
    obtain ⟨source, hsource⟩ := hinst
    exact ⟨source, hsource, trivial⟩
  | wo =>
    intro source _
    obtain ⟨target, htarget⟩ := hregion
    exact ⟨target, htarget, trivial⟩
  | rw => trivial

/-- Demand construction (spec §7.3, DC5): a wider premise instance keeps ro (the source is in the smaller instance). -/
theorem ro_inst_widen {region inst wider : Region} {conn : Conn} (hro : RoOn region inst conn)
    (hwide : ∀ source, inst source → wider source) : RoOn region wider conn := by
  intro target htarget
  obtain ⟨source, hsource, hconn⟩ := hro target htarget
  exact ⟨source, hwide source hsource, hconn⟩

/-- VECTOR (spec §7.3 DC6, §5.1 NZ1): a wider premise instance loses wo. The root of a `$` premise reaches a target; the
    other locations of the STAR instance reach nothing. -/
theorem wo_inst_widen_vector :
    Kind.wo.Holds Whole Root (fun target source => target = [] ∧ source = []) ∧
      ¬ Kind.wo.Holds Whole (Inst []) (fun target source => target = [] ∧ source = []) := by
  constructor
  · intro source hsource
    exact ⟨[], trivial, rfl, hsource⟩
  · intro h
    obtain ⟨_, _, _, hsource⟩ := h [1] (by intro a _ hmem; nomatch hmem)
    cases hsource

/-- VECTOR (spec §7.3 DC3, §5 condition R2): a wider target region loses ro. The region `Inst [2]` is connected; the
    location `[2]` is not. -/
theorem ro_region_widen_vector :
    Kind.ro.Holds (Inst [2]) Whole (fun target source => source = target ∧ Admits [2] target) ∧
      ¬ Kind.ro.Holds Whole Whole (fun target source => source = target ∧ Admits [2] target) := by
  constructor
  · intro target htarget
    exact ⟨target, trivial, rfl, htarget⟩
  · intro h
    obtain ⟨_, _, _, hadmits⟩ := h [2] trivial
    exact hadmits 2 rfl (List.Mem.head _)

/-- NOT ADOPTED P-K5 (spec §5, RF1): a restricted row of kind rw at the exit of its pair takes the reversed pair kind. -/
def refine (rowKind pairKind : Kind) : Kind := if rowKind = .rw then pairKind.reverse else rowKind

/-- P-K5 is sound when the row and the pair are about the same flows. The row relates the entry region (its premise
    instance) to the exit instance (its target region); the pair kind is the claim of the producer about the same flows
    in the other direction (`flip`). -/
theorem refine_sound (rowKind pairKind : Kind) (entryRegion exitInst : Region) (conn : Conn)
    (hrow : rowKind.Holds exitInst entryRegion conn) (hpair : pairKind.Holds entryRegion exitInst (flip conn)) :
    (refine rowKind pairKind).Holds exitInst entryRegion conn := by
  unfold refine
  by_cases hrw : rowKind = .rw
  · rw [if_pos hrw]
    exact Kind.reverse_sound pairKind entryRegion exitInst (flip conn) hpair
  · rw [if_neg hrw]
    exact hrow

/-- VECTOR (P-K5 condition R1): the start lies below the entry. ro about the whole entry region does not hold for the
    smaller premise instance. -/
theorem refine_start_below_not_ro :
    Kind.ro.Holds Whole Whole (fun target source => source = target) ∧
      ¬ Kind.ro.Holds Whole (fun location => ∃ rest, location = 1 :: rest) (fun target source => source = target) := by
  constructor
  · intro target _
    exact ⟨target, trivial, rfl⟩
  · intro h
    obtain ⟨_, ⟨_, hpath⟩, hsame⟩ := h [] trivial
    subst hsame
    cases hpath

/-- VECTOR (P-K5 condition R2, a row below the exit): wo of the whole exit instance does not hold for a smaller target
    region. (ro does: `ro_narrow`.) -/
theorem refine_below_exit_not_wo :
    Kind.wo.Holds Whole Whole (fun target source => source = target) ∧
      ¬ Kind.wo.Holds (fun location => ∃ rest, location = 1 :: rest) Whole (fun target source => source = target) := by
  constructor
  · intro source _
    exact ⟨source, trivial, rfl⟩
  · intro h
    obtain ⟨_, ⟨_, hpath⟩, hsame⟩ := h [] trivial
    subst hsame
    cases hpath

/-- VECTOR (P-K5, A2; spec RF1): the pair kind holds on the derivation of the producer row (identity, ro). A consumer
    derivation that the producer row does not have (only the root is connected) breaks the refined kind wo. -/
theorem refine_other_derivation_vector :
    Kind.ro.Holds Whole Whole (flip (fun target source => source = target)) ∧ refine .rw .ro = .wo ∧
      ¬ Kind.wo.Holds Whole Whole (fun target source => target = [] ∧ source = []) := by
  refine ⟨?_, rfl, ?_⟩
  · intro target _
    exact ⟨target, trivial, rfl⟩
  · intro h
    obtain ⟨_, _, _, hsource⟩ := h [1] trivial
    cases hsource

/-- VECTOR (spec §5.1 NZE6, round 9): NZ4 widens an `[any]` row restricted at a `$` exit to a D STAR fact. TR3c reads it
    as the identity (`starConn []`, `promotion_ro`). On the execution only the root of the target is connected, to the
    premise location `[1]` (`ret = x.f`), so a read below it (`y = r.g`) has no source: not ro. -/
theorem nz4_read_not_ro :
    Kind.ro.Holds Whole (Inst []) (readConn (starConn []) [2]) ∧
      ¬ Kind.ro.Holds Whole (Inst []) (readConn (fun target source => target = [] ∧ source = [1]) [2]) := by
  constructor
  · exact promotion_ro [] [] 2 [] (sub_refl []) (fun hmem => nomatch hmem)
  · intro h
    obtain ⟨_, _, htarget, _⟩ := h [] trivial
    simp at htarget

/-! ## §13 Cover lift (spec round 8: §6) -/

/-- The kind that a covered row below gives to the region of the covering row (spec §6, `lift`). -/
def liftBelow : Kind → Kind
  | .wo => .wo
  | _ => .rw

/-- The lift is sound: the covered row read on the region of the covering row is a shift by the path between them. -/
theorem liftBelow_sound (kind : Kind) (inst : Region) (conn : Conn) (rest : Path)
    (hkind : kind.Holds Whole inst conn) : (liftBelow kind).Holds Whole inst (shiftConn conn rest) := by
  cases kind with
  | wo => exact cut_keeps_wo inst conn rest hkind
  | ro => exact rw_holds _ _ _
  | rw => exact rw_holds _ _ _

/-- VECTOR (ST6, ST7): an ro row below is not ro on the region of the covering row. -/
theorem liftBelow_ro_vector :
    Kind.ro.Holds Whole (Inst []) (starConn []) ∧ ¬ Kind.ro.Holds Whole (Inst []) (shiftConn (starConn []) [7]) := by
  refine ⟨?_, cut_not_ro⟩
  intro target _
  exact ⟨target, (by intro a _ hmem; nomatch hmem), rfl, (by intro a _ hmem; nomatch hmem)⟩

/-- The cover join (spec §6): the covering row takes `kind ⊔ liftBelow(covered kind)`. It holds on the derivations of
    the covering row and on the covered derivation read on the region of the covering row. -/
theorem cover_join_sound (coveringKind coveredKind : Kind) (inst : Region) (coveringConn coveredConn : Conn)
    (rest : Path) (hcovering : coveringKind.Holds Whole inst coveringConn)
    (hcovered : coveredKind.Holds Whole inst coveredConn) :
    (coveringKind.join (liftBelow coveredKind)).Holds Whole inst coveringConn ∧
      (coveringKind.join (liftBelow coveredKind)).Holds Whole inst (shiftConn coveredConn rest) :=
  ⟨Kind.join_holds_left _ _ _ _ _ hcovering,
    Kind.join_holds_right _ _ _ _ _ (liftBelow_sound coveredKind inst coveredConn rest hcovered)⟩

/-- The kind of a new row that covers stored rows: its kind joined with the lifted kinds of the covered rows. -/
def liftFold {Pos : Type} (covers : Pos → Pos → Bool) (lift : Kind → Kind) (store : List (Row Pos)) (newRow : Row Pos) :
    Kind :=
  (store.filter (fun stored => covers newRow.position stored.position)).foldl
    (fun kind stored => kind.join (lift stored.kind)) newRow.kind

/-- NEW insertion with the cover lift (round 8): positions as CURRENT. A covered new row joins its lifted kind into each
    stored row that covers it; a new row that covers stored rows joins their lifted kinds. -/
def insertLift {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (lift : Kind → Kind)
    (store : List (Row Pos)) (newRow : Row Pos) : List (Row Pos) :=
  if store.any (fun stored => decide (stored.position = newRow.position)) then
    store.map (fun stored =>
      if stored.position = newRow.position then { stored with kind := stored.kind.join newRow.kind } else stored)
  else if store.any (fun stored => covers stored.position newRow.position) then
    store.map (fun stored =>
      if covers stored.position newRow.position then { stored with kind := stored.kind.join (lift newRow.kind) }
      else stored)
  else
    { newRow with kind := liftFold covers lift store newRow } ::
      store.filter (fun stored => !covers newRow.position stored.position)

/-- R0 for the store with the cover lift: the positions are the CURRENT positions. -/
theorem insertLift_forget {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (lift : Kind → Kind)
    (hreflexive : ∀ position, covers position position = true) (store : List (Row Pos)) (newRow : Row Pos) :
    (insertLift covers lift store newRow).map Row.position =
      insertCurrent covers (store.map Row.position) newRow.position := by
  unfold insertLift insertCurrent
  have hany : (store.map Row.position).any (fun stored => covers stored newRow.position) =
      store.any (fun stored => covers stored.position newRow.position) := by
    rw [List.any_map]; rfl
  by_cases h1 : store.any (fun stored => decide (stored.position = newRow.position)) = true
  · have hc : store.any (fun stored => covers stored.position newRow.position) = true := by
      rw [List.any_eq_true] at h1 ⊢
      obtain ⟨stored, hmem, heq⟩ := h1
      refine ⟨stored, hmem, ?_⟩
      rw [of_decide_eq_true heq]; exact hreflexive _
    rw [if_pos h1, if_pos (hany.trans hc), List.map_map]
    apply List.map_congr_left
    intro stored _
    simp only [Function.comp]
    split <;> rfl
  · rw [if_neg h1]
    by_cases h2 : store.any (fun stored => covers stored.position newRow.position) = true
    · rw [if_pos h2, if_pos (hany.trans h2), List.map_map]
      apply List.map_congr_left
      intro stored _
      simp only [Function.comp]
      split <;> rfl
    · rw [if_neg h2, if_neg (by rw [hany]; exact h2), List.map_cons, List.filter_map]
      rfl

/-- R0 for the store with the cover lift: the row count is the CURRENT row count. -/
theorem insertLift_count {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (lift : Kind → Kind)
    (hreflexive : ∀ position, covers position position = true) (store : List (Row Pos)) (newRow : Row Pos) :
    (insertLift covers lift store newRow).length =
      (insertCurrent covers (store.map Row.position) newRow.position).length := by
  rw [← insertLift_forget covers lift hreflexive store newRow, List.length_map]

/-! ## §13a The store law of round 40 (user decisions Q-A, Q-B; Z1, Z2)

  Round 40 replaces the cover lift of §13. The kind is part of the fact. Equal positions join into one row (Q-A, §10).
  A cover that the kinds do not permit keeps both rows (Q-B). `permits` is the cover of one pair of rows: sound
  (`permitted_cover_sound`). Z1: with the join of Q-A, a per-pair permission makes the store depend on the arrival
  order (`permitted_order_vector`). Z2 (the real rows, `AnyKindsOpsExamples`): a row without a kind (STAR) can hold
  derivations that it covered, so its lift is not known. The round-40 law: only an `rw` row (or, as CURRENT, a row
  without a kind) drops another row; equal positions join; a join that gives `rw` drops the rows that the row covers.
  It is order independent (`insertRw_order_triples`). -/

/-- `kind1 ⊑ kind2`: `kind2` claims at most what `kind1` claims; `rw` is the top. -/
def Kind.le (kind1 kind2 : Kind) : Bool := kind1 == kind2 || kind2 == .rw

theorem Kind.le_holds (kind1 kind2 : Kind) (region inst : Region) (conn : Conn) (hle : kind1.le kind2 = true)
    (hkind : kind1.Holds region inst conn) : kind2.Holds region inst conn := by
  cases kind1 <;> cases kind2 <;> first | exact hkind | trivial | simp [Kind.le] at hle

theorem Kind.le_join (kind1 kind2 : Kind) : kind1.le kind2 = (kind1.join kind2 == kind2) := by
  cases kind1 <;> cases kind2 <;> rfl

theorem Kind.le_rw (kind : Kind) : kind.le .rw = true := by cases kind <;> rfl

/-- A permitted cover is sound: the covering kind holds on the covered derivation read on its region. -/
theorem permitted_cover_sound (coveringKind coveredKind : Kind) (inst : Region) (coveredConn : Conn) (rest : Path)
    (hle : (liftBelow coveredKind).le coveringKind = true) (hcovered : coveredKind.Holds Whole inst coveredConn) :
    coveringKind.Holds Whole inst (shiftConn coveredConn rest) :=
  Kind.le_holds _ _ _ _ _ hle (liftBelow_sound coveredKind inst coveredConn rest hcovered)

/-- VECTORS of the per-pair permission: an `ro` row below is not permitted under an `ro` row (ST6a) nor under a `wo`
    row; a `wo` row below is permitted under a `wo` row (ST6b; round 40 keeps both rows, Z1); every row below is
    permitted under an `rw` row (ST6d). -/
theorem permitted_vectors :
    (liftBelow .ro).le .ro = false ∧ (liftBelow .ro).le .wo = false ∧ (liftBelow .wo).le .wo = true ∧
      (liftBelow .wo).le .ro = false ∧ (liftBelow .ro).le .rw = true ∧ (liftBelow .rw).le .rw = true := by
  decide

/-- The permitted cover of a stored row over a new row. -/
def permits {Pos : Type} (covers : Pos → Pos → Bool) (lift : Kind → Kind) (covering covered : Row Pos) : Bool :=
  covers covering.position covered.position && (lift covered.kind).le covering.kind

/-- NEW insertion (round 40). An equal position joins (Q-A); a joined row whose kind changed removes the rows that it
    covers with permission. A new row that a stored row covers with permission is dropped. Otherwise the new row is
    added and removes the rows that it covers with permission. A cover without permission keeps both rows (Q-B). -/
def insertKeep {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (lift : Kind → Kind)
    (store : List (Row Pos)) (newRow : Row Pos) : List (Row Pos) :=
  if store.any (fun stored => decide (stored.position = newRow.position)) then
    let merged := store.map (fun stored =>
      if stored.position = newRow.position then { stored with kind := stored.kind.join newRow.kind } else stored)
    let changed := (store.filter (fun stored => decide (stored.position = newRow.position) &&
      decide (stored.kind.join newRow.kind ≠ stored.kind))).map
        (fun stored => { stored with kind := stored.kind.join newRow.kind })
    merged.filter (fun stored =>
      !changed.any (fun joined => decide (joined.position ≠ stored.position) && permits covers lift joined stored))
  else if store.any (fun stored => permits covers lift stored newRow) then store
  else newRow :: store.filter (fun stored => !permits covers lift newRow stored)

theorem filter_const_true {α : Type} (list : List α) : list.filter (fun _ => true) = list := by
  induction list with
  | nil => rfl
  | cons head tail ih => simp [List.filter, ih]

theorem any_congr_mem {α : Type} (list : List α) (p q : α → Bool) (h : ∀ item ∈ list, p item = q item) :
    list.any p = list.any q := by
  induction list with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.any_cons]
    rw [h head (List.mem_cons_self ..), ih (fun item hmem => h item (List.mem_cons_of_mem _ hmem))]

/-- R0 anchor: with every kind `rw` (CURRENT), the NEW store has the CURRENT positions. -/
theorem insertKeep_rw {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (lift : Kind → Kind)
    (hreflexive : ∀ position, covers position position = true) (store : List (Row Pos)) (newRow : Row Pos)
    (hstore : ∀ stored ∈ store, stored.kind = .rw) (hnew : newRow.kind = .rw) :
    (insertKeep covers lift store newRow).map Row.position =
      insertCurrent covers (store.map Row.position) newRow.position := by
  have hperm : ∀ covering covered : Row Pos, covering.kind = .rw →
      permits covers lift covering covered = covers covering.position covered.position := by
    intro covering covered h
    simp [permits, h, Kind.le_rw]
  unfold insertKeep insertCurrent
  have hany : (store.map Row.position).any (fun stored => covers stored newRow.position) =
      store.any (fun stored => permits covers lift stored newRow) := by
    rw [List.any_map]
    exact any_congr_mem store _ _ (fun stored hmem => (hperm stored newRow (hstore stored hmem)).symm)
  by_cases h1 : store.any (fun stored => decide (stored.position = newRow.position)) = true
  · have hc : (store.map Row.position).any (fun stored => covers stored newRow.position) = true := by
      rw [List.any_map]
      rw [List.any_eq_true] at h1 ⊢
      obtain ⟨stored, hmem, heq⟩ := h1
      refine ⟨stored, hmem, ?_⟩
      simp only [Function.comp]
      rw [of_decide_eq_true heq]; exact hreflexive _
    rw [if_pos h1, if_pos hc]
    have hchanged : store.filter (fun stored => decide (stored.position = newRow.position) &&
        decide (stored.kind.join newRow.kind ≠ stored.kind)) = [] := by
      have hall : ∀ rows : List (Row Pos), (∀ stored ∈ rows, stored.kind = .rw) →
          rows.filter (fun stored => decide (stored.position = newRow.position) &&
            decide (stored.kind.join newRow.kind ≠ stored.kind)) = [] := by
        intro rows
        induction rows with
        | nil => intro _; rfl
        | cons head tail ih =>
          intro hrows
          have hhead : (decide (head.position = newRow.position) &&
              decide (head.kind.join newRow.kind ≠ head.kind)) = false := by
            rw [hrows head (List.mem_cons_self ..), hnew]
            have hfalse : decide (Kind.rw.join Kind.rw ≠ Kind.rw) = false := rfl
            rw [hfalse, Bool.and_false]
          rw [List.filter_cons, hhead]
          exact ih (fun stored hmem => hrows stored (List.mem_cons_of_mem _ hmem))
      exact hall store hstore
    simp only [hchanged, List.map_nil, List.any_nil, Bool.not_false]
    rw [filter_const_true, List.map_map]
    apply List.map_congr_left
    intro stored _
    simp only [Function.comp]
    split <;> rfl
  · rw [if_neg h1]
    by_cases h2 : store.any (fun stored => permits covers lift stored newRow) = true
    · rw [if_pos h2, if_pos (hany.trans h2)]
    · rw [if_neg h2, if_neg (by rw [hany]; exact h2), List.map_cons, List.filter_map]
      congr 1
      congr 1
      apply List.filter_congr
      intro stored _
      simp only [Function.comp]
      rw [hperm newRow stored hnew]

/-- The round-40 store law: the cover by an `rw` row only (`lift` is `rw` for every row). -/
def insertRw {Pos : Type} [DecidableEq Pos] (covers : Pos → Pos → Bool) (store : List (Row Pos)) (newRow : Row Pos) :
    List (Row Pos) :=
  insertKeep covers (fun _ => .rw) store newRow

/-- A cover of the round-40 law is sound: the covering row is `rw`. -/
theorem insertRw_permits {Pos : Type} (covers : Pos → Pos → Bool) (covering covered : Row Pos)
    (h : permits covers (fun _ => .rw) covering covered = true) : covering.kind = .rw := by
  simp only [permits, Bool.and_eq_true] at h
  cases hk : covering.kind <;> simp_all [Kind.le]

/-- VECTOR (Q-B, ST6a): an `ro` row below an `ro` row stays: two rows where CURRENT keeps one. -/
theorem keep_both_grows :
    insertRw (fun position1 position2 => decide (position1 ≤ position2)) [⟨0, .ro⟩] (⟨1, .ro⟩ : Row Nat) =
      [⟨1, .ro⟩, ⟨0, .ro⟩] ∧
    insertCurrent (fun position1 position2 => decide (position1 ≤ position2)) [0] 1 = [0] := by
  decide

/-- VECTOR (Q-A, then the re-check): the join `ro ⊔ rw = rw` at 0 drops the `ro` row below. -/
theorem rejoin_removes :
    insertRw (fun position1 position2 => decide (position1 ≤ position2)) [⟨1, .ro⟩, ⟨0, .ro⟩]
      (⟨0, .rw⟩ : Row Nat) = [⟨0, .rw⟩] := by
  decide

/-- The rows of the order checks: three positions on one path (`0` above `1` above `2`), each kind. -/
def orderRows : List (Row Nat) := [0, 1, 2].flatMap fun position => [.ro, .wo, .rw].map fun kind => ⟨position, kind⟩

def sameRows (rows1 rows2 : List (Row Nat)) : Bool :=
  rows1.all (fun row => rows2.any fun other => other.position == row.position && other.kind == row.kind) &&
    rows2.all (fun row => rows1.any fun other => other.position == row.position && other.kind == row.kind)

def onPath (position1 position2 : Nat) : Bool := decide (position1 ≤ position2)

def insertAllPermitted (rows : List (Row Nat)) : List (Row Nat) := rows.foldl (insertKeep onPath liftBelow) []
def insertAllRw (rows : List (Row Nat)) : List (Row Nat) := rows.foldl (insertRw onPath) []

def orders3 {α : Type} (a b c : α) : List (List α) := [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]

/-- VECTOR Z1: Q-A with the per-pair permission depends on the order. `(1, wo)` that `(0, wo)` dropped first does not
    join `(1, ro)` later. -/
theorem permitted_order_vector :
    insertAllPermitted [⟨0, .wo⟩, ⟨1, .ro⟩, ⟨1, .wo⟩] = [⟨1, .rw⟩, ⟨0, .wo⟩] ∧
      insertAllPermitted [⟨0, .wo⟩, ⟨1, .wo⟩, ⟨1, .ro⟩] = [⟨1, .ro⟩, ⟨0, .wo⟩] := by
  decide

/-- CHECK (bounded): the round-40 law gives one store for each order of each three rows of `orderRows`. -/
theorem insertRw_order_triples :
    orderRows.all (fun row1 => orderRows.all fun row2 => orderRows.all fun row3 =>
      (orders3 row1 row2 row3).all fun order => sameRows (insertAllRw order) (insertAllRw [row1, row2, row3])) =
      true := by
  decide

/-! ## §14 The `$` start at an `[ro-any]` entry (round 11, PROPOSED ES1)

  A `$` start tracks the root of the entry fact; NZ1 extends its rows by object identity. It serves the flows of a
  MOVED leaf: every flow into a location below the fact is the flow of the root, extended by that location, and no flow
  enters a written first accessor. The K.1 `ro` claim alone does not give it (`ro_not_moved_vector`). -/

/-- The flows that a `$` start serves after NZ1: `target` below the fact is connected to `root ++ target` for each
    source `root` of the root of the fact, unless the run wrote the first accessor of `target`. -/
def dollarConn (rootSource : Path → Prop) (written : List Nat) : Conn :=
  fun target source => ∃ root, rootSource root ∧ source = root ++ target ∧ Admits written target

/-- moved: every flow of the leaf is the flow of its root, extended by the location below the root. -/
def Moved (conn : Conn) (written : List Nat) : Prop :=
  ∀ target source, conn target source → ∃ root, conn [] root ∧ source = root ++ target ∧ Admits written target

/-- A `$` start serves every flow of a moved leaf. -/
theorem dollar_serves_moved (conn : Conn) (written : List Nat) (hmoved : Moved conn written) :
    ∀ target source, conn target source → dollarConn (conn []) written target source :=
  fun target source hconn => hmoved target source hconn

/-- The read below a STAR fact (TR1, TR3, TR3c: `y = x.f;`) is moved: `y` is the object at the premise path `f`. -/
theorem read_star_moved (factExclusion : List Nat) (first : Nat) (rest : Path) :
    Moved (readConn (starConn factExclusion) (first :: rest)) [] := by
  intro target source hconn
  obtain ⟨hsource, hadmits⟩ := hconn
  have hfirst : first ∉ factExclusion := hadmits first (by simp)
  refine ⟨first :: rest, ?_, hsource, ?_⟩
  · show starConn factExclusion ((first :: rest) ++ []) (first :: rest)
    refine ⟨by simp, ?_⟩
    intro a ha
    simp at ha
    subst ha
    exact hfirst
  · intro a _ hmem
    simp at hmem

/-- Two moved derivations of one leaf give a moved leaf (the join `ro ⊔ ro = ro`). -/
theorem moved_join (conn1 conn2 : Conn) (written : List Nat) (h1 : Moved conn1 written)
    (h2 : Moved conn2 written) : Moved (fun target source => conn1 target source ∨ conn2 target source) written := by
  rintro target source (hconn | hconn)
  · obtain ⟨root, hroot, hsource, hadmits⟩ := h1 target source hconn
    exact ⟨root, Or.inl hroot, hsource, hadmits⟩
  · obtain ⟨root, hroot, hsource, hadmits⟩ := h2 target source hconn
    exact ⟨root, Or.inr hroot, hsource, hadmits⟩

/-- `ret = j.s;` then `ret.q = j.r;`: the root of the leaf came from `0`, its location `1` from `2`. -/
def wroteConn : Conn := fun target source =>
  (target.head? ≠ some 1 ∧ source = 0 :: target) ∨ (∃ rest, target = 1 :: rest ∧ source = 2 :: rest)

/-- VECTOR (ES-S1): every location is connected (`ro`), but no `$` start serves the flow `1 ← 2`. -/
theorem ro_not_moved_vector :
    Kind.ro.Holds Whole (Inst []) wroteConn ∧ wroteConn [1] [2] ∧
      ∀ written, ¬ dollarConn (wroteConn []) written [1] [2] := by
  refine ⟨?_, Or.inr ⟨[], rfl, rfl⟩, ?_⟩
  · intro target _
    by_cases h : target.head? = some 1
    · cases target with
      | nil => simp at h
      | cons a rest =>
        simp at h
        subst h
        exact ⟨2 :: rest, fun _ _ hmem => by simp at hmem, Or.inr ⟨rest, rfl, rfl⟩⟩
    · exact ⟨0 :: target, fun _ _ hmem => by simp at hmem, Or.inl ⟨h, rfl⟩⟩
  · rintro written ⟨root, hroot, hsource, _⟩
    rcases hroot with ⟨_, hroot⟩ | ⟨rest, hnil, _⟩
    · subst hroot
      simp at hsource
    · simp at hnil

end ApSpec.AnyKinds

#print axioms ApSpec.AnyKinds.rw_holds
#print axioms ApSpec.AnyKinds.exact_into
#print axioms ApSpec.AnyKinds.exact_call_wo
#print axioms ApSpec.AnyKinds.exact_star_call_not_wo
#print axioms ApSpec.AnyKinds.exact_call_not_ro
#print axioms ApSpec.AnyKinds.flow_dollar_call_ro
#print axioms ApSpec.AnyKinds.mustRec_iff_ro
#print axioms ApSpec.AnyKinds.reverse_ro_iff
#print axioms ApSpec.AnyKinds.reverse_wo_iff
#print axioms ApSpec.AnyKinds.Kind.reverse_sound
#print axioms ApSpec.AnyKinds.Kind.reverse_complete
#print axioms ApSpec.AnyKinds.Kind.reverse_reverse
#print axioms ApSpec.AnyKinds.flip_flip
#print axioms ApSpec.AnyKinds.wo_widen
#print axioms ApSpec.AnyKinds.ro_narrow
#print axioms ApSpec.AnyKinds.Kind.join_comm
#print axioms ApSpec.AnyKinds.Kind.join_assoc
#print axioms ApSpec.AnyKinds.Kind.join_idem
#print axioms ApSpec.AnyKinds.Kind.join_rw
#print axioms ApSpec.AnyKinds.Kind.reverse_join
#print axioms ApSpec.AnyKinds.Kind.join_holds_left
#print axioms ApSpec.AnyKinds.Kind.join_holds_right
#print axioms ApSpec.AnyKinds.Kind.join_change_rw
#print axioms ApSpec.AnyKinds.changes_rw
#print axioms ApSpec.AnyKinds.changes_le_one
#print axioms ApSpec.AnyKinds.join_swap
#print axioms ApSpec.AnyKinds.fold_perm
#print axioms ApSpec.AnyKinds.fold_ro_iff
#print axioms ApSpec.AnyKinds.sub_refl
#print axioms ApSpec.AnyKinds.sub_trans
#print axioms ApSpec.AnyKinds.sub_nil
#print axioms ApSpec.AnyKinds.inst_mono
#print axioms ApSpec.AnyKinds.admits_cons
#print axioms ApSpec.AnyKinds.admits_nil_path
#print axioms ApSpec.AnyKinds.promotion_ro
#print axioms ApSpec.AnyKinds.promotion_edge_exclusion_not_ro
#print axioms ApSpec.AnyKinds.demand_star_read_not_ro
#print axioms ApSpec.AnyKinds.exact_target_not_ro
#print axioms ApSpec.AnyKinds.sub_read_ro
#print axioms ApSpec.AnyKinds.sub_read_not_wo
#print axioms ApSpec.AnyKinds.move_keeps
#print axioms ApSpec.AnyKinds.kill_not_ro
#print axioms ApSpec.AnyKinds.taint_clean_kept_ro
#print axioms ApSpec.AnyKinds.kill_not_wo
#print axioms ApSpec.AnyKinds.cut_star_wo
#print axioms ApSpec.AnyKinds.cut_not_ro
#print axioms ApSpec.AnyKinds.cut_star_exclusion_not_wo
#print axioms ApSpec.AnyKinds.cut_keeps_wo
#print axioms ApSpec.AnyKinds.demand_star_read_not_wo
#print axioms ApSpec.AnyKinds.promotion_edge_exclusion_not_wo
#print axioms ApSpec.AnyKinds.exact_target_not_wo
#print axioms ApSpec.AnyKinds.empty_conn_rw
#print axioms ApSpec.AnyKinds.root_clean_rw
#print axioms ApSpec.AnyKinds.field_move_rw
#print axioms ApSpec.AnyKinds.sub_read_cut_not_ro
#print axioms ApSpec.AnyKinds.exact_start_wo
#print axioms ApSpec.AnyKinds.exact_start_not_ro
#print axioms ApSpec.AnyKinds.start_identity
#print axioms ApSpec.AnyKinds.call_ro
#print axioms ApSpec.AnyKinds.call_wo
#print axioms ApSpec.AnyKinds.cover_at
#print axioms ApSpec.AnyKinds.cover_above
#print axioms ApSpec.AnyKinds.cover_may
#print axioms ApSpec.AnyKinds.into_below
#print axioms ApSpec.AnyKinds.into_at
#print axioms ApSpec.AnyKinds.must_view_wo
#print axioms ApSpec.AnyKinds.key_claim
#print axioms ApSpec.AnyKinds.key_sound_at
#print axioms ApSpec.AnyKinds.key_sound_above
#print axioms ApSpec.AnyKinds.e12_target_tainted
#print axioms ApSpec.AnyKinds.e12_premise_not_inside
#print axioms ApSpec.AnyKinds.e12_no_cover
#print axioms ApSpec.AnyKinds.c1_lost_precision
#print axioms ApSpec.AnyKinds.c1_needs_cover
#print axioms ApSpec.AnyKinds.subsetB_sub
#print axioms ApSpec.AnyKinds.sub_subsetB
#print axioms ApSpec.AnyKinds.step_forget
#print axioms ApSpec.AnyKinds.demand_row_keeps
#print axioms ApSpec.AnyKinds.cut_star_kinds
#print axioms ApSpec.AnyKinds.view_start
#print axioms ApSpec.AnyKinds.sub_append
#print axioms ApSpec.AnyKinds.coveredCallAt_d
#print axioms ApSpec.AnyKinds.not_mem_nil_nat
#print axioms ApSpec.AnyKinds.view_step
#print axioms ApSpec.AnyKinds.view_run
#print axioms ApSpec.AnyKinds.ro_run_must_start_normal
#print axioms ApSpec.AnyKinds.kindLe_ite
#print axioms ApSpec.AnyKinds.kindLe_ite2
#print axioms ApSpec.AnyKinds.stepCovered_may_rw
#print axioms ApSpec.AnyKinds.covered_step_le
#print axioms ApSpec.AnyKinds.covered_run_le
#print axioms ApSpec.AnyKinds.covered_ro_kind_ro
#print axioms ApSpec.AnyKinds.write_keep_vector
#print axioms ApSpec.AnyKinds.cleaner_vector
#print axioms ApSpec.AnyKinds.demand_row_not_covered
#print axioms ApSpec.AnyKinds.callee_without_must_start_not_covered
#print axioms ApSpec.AnyKinds.prefixB_refl
#print axioms ApSpec.AnyKinds.prefixB_append
#print axioms ApSpec.AnyKinds.append_cons_ne
#print axioms ApSpec.AnyKinds.must_start_at_or_above
#print axioms ApSpec.AnyKinds.must_start_at
#print axioms ApSpec.AnyKinds.must_start_above_empty
#print axioms ApSpec.AnyKinds.must_start_below_none
#print axioms ApSpec.AnyKinds.drop_self
#print axioms ApSpec.AnyKinds.instance_covers_sound
#print axioms ApSpec.AnyKinds.key_produce_sound
#print axioms ApSpec.AnyKinds.e12_no_produce
#print axioms ApSpec.AnyKinds.above_ignores_premise
#print axioms ApSpec.AnyKinds.excluded_first_no_produce
#print axioms ApSpec.AnyKinds.produce_where_must_start_covers
#print axioms ApSpec.AnyKinds.ro_run_cover_must_start
#print axioms ApSpec.AnyKinds.restrict_forget
#print axioms ApSpec.AnyKinds.restrict_ro_kept
#print axioms ApSpec.AnyKinds.restrict_must_start_empty
#print axioms ApSpec.AnyKinds.restrict_star_exclusion
#print axioms ApSpec.AnyKinds.covers_same
#print axioms ApSpec.AnyKinds.key_rule_count
#print axioms ApSpec.AnyKinds.key_rule_paths
#print axioms ApSpec.AnyKinds.key_rule_subsumed
#print axioms ApSpec.AnyKinds.key_rule_layer_change
#print axioms ApSpec.AnyKinds.drop_form_uncovered
#print axioms ApSpec.AnyKinds.insert_forget
#print axioms ApSpec.AnyKinds.insert_count
#print axioms ApSpec.AnyKinds.proto_store_grows
#print axioms ApSpec.AnyKinds.proto_store_order_dependent
#print axioms ApSpec.AnyKinds.transport_sound
#print axioms ApSpec.AnyKinds.transport_round_trip
#print axioms ApSpec.AnyKinds.handoff_forget
#print axioms ApSpec.AnyKinds.emission_forget
#print axioms ApSpec.AnyKinds.normalized_record_key
#print axioms ApSpec.AnyKinds.n2_loses_normal_exclusion
#print axioms ApSpec.AnyKinds.n2_join_loses_disjunction
#print axioms ApSpec.AnyKinds.n2_star_run_extra_fact
#print axioms ApSpec.AnyKinds.every_kind_allows_full_conn
#print axioms ApSpec.AnyKinds.ro_inst_widen
#print axioms ApSpec.AnyKinds.wo_inst_widen_vector
#print axioms ApSpec.AnyKinds.ro_region_widen_vector
#print axioms ApSpec.AnyKinds.refine_sound
#print axioms ApSpec.AnyKinds.refine_start_below_not_ro
#print axioms ApSpec.AnyKinds.refine_below_exit_not_wo
#print axioms ApSpec.AnyKinds.refine_other_derivation_vector
#print axioms ApSpec.AnyKinds.nz4_read_not_ro
#print axioms ApSpec.AnyKinds.liftBelow_sound
#print axioms ApSpec.AnyKinds.liftBelow_ro_vector
#print axioms ApSpec.AnyKinds.cover_join_sound
#print axioms ApSpec.AnyKinds.insertLift_forget
#print axioms ApSpec.AnyKinds.insertLift_count
#print axioms ApSpec.AnyKinds.Kind.le_holds
#print axioms ApSpec.AnyKinds.permitted_cover_sound
#print axioms ApSpec.AnyKinds.permitted_vectors
#print axioms ApSpec.AnyKinds.insertKeep_rw
#print axioms ApSpec.AnyKinds.insertRw_permits
#print axioms ApSpec.AnyKinds.keep_both_grows
#print axioms ApSpec.AnyKinds.rejoin_removes
#print axioms ApSpec.AnyKinds.permitted_order_vector
#print axioms ApSpec.AnyKinds.insertRw_order_triples
#print axioms ApSpec.AnyKinds.dollar_serves_moved
#print axioms ApSpec.AnyKinds.read_star_moved
#print axioms ApSpec.AnyKinds.moved_join
#print axioms ApSpec.AnyKinds.ro_not_moved_vector
