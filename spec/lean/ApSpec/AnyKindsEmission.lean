import ApSpec.AnyKinds

/-!
  ApSpec.AnyKindsEmission — the NEW C2 emission (ES1, ES2, ES3, NF1, EA1) and the C5 image (IA1, IA3) of
  spec/any-kinds.md §4, §4.4 and §5.2.

  Model.
  * One base. A path is a `List Nat`. Two marks: `flow` (the abstract mark `*`) and `taint` (one concrete mark).
  * An entry `x.p.tail`: `$`, `*`, or `[any]` with its `entryKind`. An added fact `x.q.tail`: `$`, `*/excl`, `[any]`,
    `[any-taint]/excl`. A start `x.r.tail`: `$`, `*/∅`, `[any-taint]/excl`.
  * `pos entryPath addedPath`: the added fact is at, above or below the entry, or apart.
  * `primaryCur` is `RestrictedInitialPolicy.emit`; `admissionsCur` is `emitAdmissions` (primary, FLOW form, companion);
    `admissionsNew` is `emitNEW` with NF1 and CP1 (`companionNew`: the companion only at a FLOW entry).
  * `admissionsNew`: EA1 first; ES1 (FLOW) and ES2 (TAINT) at an `[ro-any]` entry; ES3 at a `[wo-any]` entry; NF1 (no
    FLOW form) everywhere.
  * Locations are paths from the base: a location of a start, of an added fact or of an entry region is
    `path ++ rest` with a condition on `rest` (`LocsRel`).
  * The C5 image: `imageCur` is `canStoreInitial` (with the FLOW-form clause); `imageNew` drops that clause (NF1) and
    adds `aboveImage` (IA1). `lookupPrefixes` and `around` are the pair look-ups of IA3.
  * `reads` is the path gate of the read (spec §2: `satisfyingPart`; `satisfies` gives the same gate): a STAR or `$`
    caller fact reads premises at or above it; a MAY or MUST caller fact reads every premise on its path.

  Results.
  1. `c2_contract_new`: every common location of the added fact and the entry lies in a NEW start, or a `$` start at a
     moved entry serves it (`Serves`; its soundness is `AnyKinds.dollar_serves_moved`). Exceptions: the locations
     strictly below a TAINT `[ro-any]` entry (the FLOW side, ES2, `FlowSide`) and two CURRENT exemptions (`Exempt`).
     `c2_contract_current_gap`: VECTOR, CURRENT has no start for a STAR added fact above an entry (EA-S5).
  2. `em1`, `em1_join`: the starts grow with the entry kind (EM1).
  3. `new_covered_by_current`: without EA1 every location of a NEW start is a location of a CURRENT start (DK3);
     `ea1_current_none`: EA1 acts only where CURRENT has no start (DV-A).
  4. `emit_in_image_new`: every NEW start with the entry mark is in the NEW C5 image (IA1); with CP1 every NEW start
     has the entry mark (`new_start_mark`), so every NEW start is in it (`emit_in_image_new_all`);
     `nf1_companion_not_in_image`: VECTOR, without CP1 the companion of a TAINT entry is not;
     `ea1_not_in_current_image`: VECTOR, without IA1 the EA1 start has no image (EAD4); `image_cur_lookup`,
     `image_new_around`, `ea1_lookup_prefixes_misses`: the look-up of IA3; `companion_taint_not_in_image`: the
     mark-`*` companion of a TAINT entry binds only to a FLOW pair (CURRENT).
  5. `emit_new_readable`: the caller fact reads every NEW start; `entry_start_unreadable`: VECTOR, a start at the
     entry path is not read by a STAR caller fact above it (why EA1 starts at the added path and IA2 keeps the premise).
  6. `ea1_dollar_vector`: VECTOR, the region of an `[ro-any]` entry is moved while the region of the added fact above it
     is not, so a `$` start at the added path misses a flow (EA-S4, EAV1): EA1 reads no kind.
  7. `flow_entry_flow_starts`, `taint_added_flow_cover`: a FLOW entry at any position gives FLOW starts that cover or
     serve every common location of a TAINT added fact (the PO-E2-4 step with EA1, §4.2.2); `ea1_covers_taint_star`:
     the E2V1 cell, where CURRENT gives no start.

  Model differences: no layers, field limit, static or ZERO base, or group marks; one concrete mark; a STAR entry has no
  exclusion (`normalizeDemandFieldExclusion`); an entry with the tail `[any-taint]` is not modeled (EA1 and IA1 exclude
  it).
-/

namespace ApSpec.AnyKindsEmission

open ApSpec.RoAny ApSpec.AnyKinds

/-! ## Patterns and positions -/

inductive Mk where
  | flow
  | taint
  deriving DecidableEq, Repr

/-- The tail of a demand entry; `any kind` is an `[any]` entry with its `entryKind`. -/
inductive ETail where
  | exact
  | star
  | any (kind : Kind)
  deriving DecidableEq, Repr

/-- The tail of an added fact. -/
inductive ATail where
  | exact
  | star (excl : List Nat)
  | any
  | must (excl : List Nat)
  deriving DecidableEq, Repr

/-- The tail of a start. A STAR start has `∅`. -/
inductive STail where
  | exact
  | star
  | must (excl : List Nat)
  deriving DecidableEq, Repr

structure Entry where
  path : List Nat
  tail : ETail
  mark : Mk
  deriving DecidableEq, Repr

structure Added where
  path : List Nat
  tail : ATail
  mark : Mk
  deriving DecidableEq, Repr

structure Start where
  path : List Nat
  tail : STail
  mark : Mk
  deriving DecidableEq, Repr

/-- The position of the added fact: `above first rest` when `entry = added ++ first :: rest`, `below first rest` when
    `added = entry ++ first :: rest`. -/
inductive Pos where
  | atEntry
  | above (first : Nat) (rest : List Nat)
  | below (first : Nat) (rest : List Nat)
  | apart
  deriving DecidableEq, Repr

def pos : List Nat → List Nat → Pos
  | [], [] => .atEntry
  | [], first :: rest => .below first rest
  | first :: rest, [] => .above first rest
  | a :: entryRest, b :: addedRest => if a = b then pos entryRest addedRest else .apart

theorem pos_self : ∀ path : List Nat, pos path path = .atEntry
  | [] => rfl
  | _ :: rest => by simp [pos, pos_self rest]

theorem pos_above : ∀ (addedPath : List Nat) (first : Nat) (rest : List Nat),
    pos (addedPath ++ first :: rest) addedPath = .above first rest
  | [], _, _ => rfl
  | _ :: addedPath, first, rest => by simp [pos, pos_above addedPath first rest]

theorem pos_below : ∀ (entryPath : List Nat) (first : Nat) (rest : List Nat),
    pos entryPath (entryPath ++ first :: rest) = .below first rest
  | [], _, _ => rfl
  | _ :: entryPath, first, rest => by simp [pos, pos_below entryPath first rest]

theorem pos_at_eq : ∀ {entryPath addedPath : List Nat}, pos entryPath addedPath = .atEntry → addedPath = entryPath
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [pos] at h
  | _ :: _, [], h => by simp [pos] at h
  | a :: entryPath, b :: addedPath, h => by
    by_cases hab : a = b
    · subst hab
      simp [pos] at h
      rw [pos_at_eq h]
    · simp [pos, hab] at h

theorem pos_above_eq : ∀ {entryPath addedPath : List Nat} {first : Nat} {rest : List Nat},
    pos entryPath addedPath = .above first rest → entryPath = addedPath ++ first :: rest
  | [], [], _, _, h => by simp [pos] at h
  | [], _ :: _, _, _, h => by simp [pos] at h
  | _ :: _, [], _, _, h => by
    simp [pos] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | a :: entryPath, b :: addedPath, first, rest, h => by
    by_cases hab : a = b
    · subst hab
      simp [pos] at h
      rw [pos_above_eq h]
      rfl
    · simp [pos, hab] at h

theorem pos_below_eq : ∀ {entryPath addedPath : List Nat} {first : Nat} {rest : List Nat},
    pos entryPath addedPath = .below first rest → addedPath = entryPath ++ first :: rest
  | [], [], _, _, h => by simp [pos] at h
  | [], _ :: _, _, _, h => by
    simp [pos] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | _ :: _, [], _, _, h => by simp [pos] at h
  | a :: entryPath, b :: addedPath, first, rest, h => by
    by_cases hab : a = b
    · subst hab
      simp [pos] at h
      rw [pos_below_eq h]
      rfl
    · simp [pos, hab] at h

theorem pos_apart : ∀ {entryPath addedPath : List Nat}, pos entryPath addedPath = .apart →
    ∀ rest1 rest2 : List Nat, addedPath ++ rest1 ≠ entryPath ++ rest2
  | [], [], h => by simp [pos] at h
  | [], _ :: _, h => by simp [pos] at h
  | _ :: _, [], h => by simp [pos] at h
  | a :: entryPath, b :: addedPath, h => by
    intro rest1 rest2 heq
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨hba, hrest⟩ := heq
    subst hba
    simp [pos] at h
    exact pos_apart h rest1 rest2 hrest

theorem admits_empty (excl : List Nat) : Admits excl [] := by
  intro a h
  simp at h

theorem admits_any (rest : List Nat) : Admits [] rest := by
  intro a _ h
  simp at h

theorem admits_cons_iff (excl : List Nat) (first : Nat) (rest : List Nat) :
    Admits excl (first :: rest) ↔ first ∉ excl := by
  constructor
  · intro h
    exact h first rfl
  · intro h a ha
    simp at ha
    subst ha
    exact h

/-! ## Locations -/

def Start.LocsRel (start : Start) (rest : List Nat) : Prop :=
  match start.tail with
  | .exact => rest = []
  | .star => True
  | .must excl => Admits excl rest

def Start.Locs (start : Start) (location : List Nat) : Prop :=
  ∃ rest, location = start.path ++ rest ∧ start.LocsRel rest

def Added.LocsRel (added : Added) (rest : List Nat) : Prop :=
  match added.tail with
  | .exact => rest = []
  | .star excl => Admits excl rest
  | .any => True
  | .must excl => Admits excl rest

def Added.Locs (added : Added) (location : List Nat) : Prop :=
  ∃ rest, location = added.path ++ rest ∧ added.LocsRel rest

def Entry.RegionRel (entry : Entry) (rest : List Nat) : Prop :=
  match entry.tail with
  | .exact => rest = []
  | _ => True

def Entry.Region (entry : Entry) (location : List Nat) : Prop :=
  ∃ rest, location = entry.path ++ rest ∧ entry.RegionRel rest

/-- Every start contains its own path. -/
theorem start_locs_root (start : Start) : start.Locs start.path := by
  refine ⟨[], by simp, ?_⟩
  obtain ⟨path, tail, mk⟩ := start
  cases tail <;> simp [Start.LocsRel, admits_empty]

/-! ## C2: CURRENT and NEW -/

/-- The entry mark admits the mark of the added fact (`markSub`). -/
def markSub : Mk → Mk → Bool
  | .flow, _ => true
  | .taint, added => decide (added = .taint)

/-- `RestrictedInitialPolicy.emit` (`:15-64`); the start takes the entry mark (`boundMark`). -/
def primaryCur (run2 : Bool) (entry : Entry) (added : Added) : Option Start :=
  if markSub entry.mark added.mark = false then none
  else if entry.tail = .exact ∧ added.tail = .any ∧ entry.mark = .flow then none
  else
    match pos entry.path added.path with
    | .atEntry =>
      match entry.tail, added.tail with
      | .any _, .exact => some ⟨entry.path, .exact, entry.mark⟩
      | .any _, .must excl => some ⟨entry.path, .must excl, entry.mark⟩
      | .any _, _ => some ⟨entry.path, .star, entry.mark⟩
      | _, _ => some ⟨entry.path, .exact, entry.mark⟩
    | .above first _ =>
      match entry.tail, added.tail with
      | .any _, .any => some ⟨entry.path, .star, entry.mark⟩
      | .any _, .must excl => if first ∈ excl then none else some ⟨entry.path, .must [], entry.mark⟩
      | _, .any => some ⟨entry.path, .exact, entry.mark⟩
      | _, .must excl => if first ∈ excl then none else some ⟨entry.path, .exact, entry.mark⟩
      | _, _ => none
    | .below first rest =>
      match entry.tail with
      | .star => if run2 then some ⟨entry.path, .star, entry.mark⟩ else none
      | .any _ =>
        some ⟨entry.path ++ [first],
          (if entry.mark = .taint ∧ added.tail = .exact ∧ rest = [] then .exact else .star), entry.mark⟩
      | .exact => none
    | .apart => none

/-- The companion `x.p.$` N (mark `*`) of an added fact strictly below an `[any]` entry (`emitAdmissions` `:80-84`). -/
def companion (entry : Entry) (added : Added) : List Start :=
  match entry.tail, pos entry.path added.path with
  | .any _, .below _ _ => [⟨entry.path, .exact, .flow⟩]
  | _, _ => []

/-- The CURRENT FLOW form of a concrete-mark STAR start (`emitAdmissions` `:77-79`). -/
def flowForm (start : Start) : List Start :=
  if start.tail = .star ∧ start.mark = .taint then [{ start with mark := .flow }] else []

/-- `emitAdmissions` (`:73-87`): the primary, its FLOW form, the companion; nothing without a primary. -/
def admissionsCur (run2 : Bool) (entry : Entry) (added : Added) : List Start :=
  match primaryCur run2 entry added with
  | none => []
  | some start => start :: (flowForm start ++ companion entry added)

/-- EA1 (§4.4): a STAR added fact strictly above the entry whose exclusion admits the first accessor below it. -/
def ea1 (entry : Entry) (added : Added) : Bool :=
  markSub entry.mark added.mark &&
    match added.tail, pos entry.path added.path with
    | .star excl, .above first _ => !decide (first ∈ excl)
    | _, _ => false

/-- CP1 (§4.3): the companion only at an entry with the mark `*` (a FLOW entry). -/
def companionNew (entry : Entry) (added : Added) : List Start :=
  if entry.mark = .flow then companion entry added else []

theorem companionNew_sub {entry : Entry} {added : Added} {s : Start} (h : s ∈ companionNew entry added) :
    s ∈ companion entry added := by
  simp only [companionNew] at h
  split at h
  · exact h
  · simp at h

theorem companionNew_flow {entry : Entry} {added : Added} {s : Start} (h : s ∈ companionNew entry added) :
    entry.mark = .flow := by
  simp only [companionNew] at h
  split at h
  · assumption
  · simp at h

/-- NEW C2 (§4, `emitNEW`): EA1 first; ES1 and ES2 at an `[ro-any]` entry; ES3 at a `[wo-any]` entry; NF1 with CP1. -/
def admissionsNew (run2 : Bool) (entry : Entry) (added : Added) : List Start :=
  if ea1 entry added then [⟨added.path, .star, entry.mark⟩]
  else
    match entry.tail with
    | .any .ro =>
      match pos entry.path added.path with
      | .below _ _ => if entry.mark = .flow then [⟨entry.path, .exact, .flow⟩] else []
      | _ => (primaryCur run2 { entry with tail := .star } added).toList
    | .any .wo => (primaryCur run2 entry added).toList
    | _ =>
      match primaryCur run2 entry added with
      | none => []
      | some start => start :: companionNew entry added

/-! ## 1. The C2 contract -/

/-- A `$` start at a moved entry (a STAR entry, or a FLOW `[ro-any]` entry: INV-M) serves the entry region through
    object identity (NZ1; `AnyKinds.dollar_serves_moved`). -/
def MovedEntry (entry : Entry) : Prop :=
  entry.tail = .star ∨ (entry.tail = .any .ro ∧ entry.mark = .flow)

def Serves (entry : Entry) (start : Start) : Prop :=
  start.tail = .exact ∧ start.path = entry.path ∧ MovedEntry entry

/-- ES2: below a TAINT `[ro-any]` entry the FLOW side serves the locations (E2-S2, §4.2.2). -/
def FlowSide (entry : Entry) (location : List Nat) : Prop :=
  entry.mark = .taint ∧ entry.tail = .any .ro ∧ location ≠ entry.path

/-- Exemptions: a FLOW `$` entry with an `[any]` added fact (`:22`), which does not occur in a run (INV-F$, spec §4.6);
    a STAR entry gives a start below it only in run 2 (`:43`, CURRENT). -/
def Exempt (run2 : Bool) (entry : Entry) (added : Added) : Prop :=
  (entry.tail = .exact ∧ added.tail = .any ∧ entry.mark = .flow) ∨
    (entry.tail = .star ∧ run2 = false ∧ ∃ first rest, pos entry.path added.path = .below first rest)

theorem ea1_true_iff (entry : Entry) (added : Added) :
    ea1 entry added = true ↔ markSub entry.mark added.mark = true ∧
      ∃ excl first rest, added.tail = .star excl ∧ pos entry.path added.path = .above first rest ∧ first ∉ excl := by
  obtain ⟨path, tail, mk⟩ := entry
  obtain ⟨apath, atail, amk⟩ := added
  simp only [ea1, Bool.and_eq_true]
  constructor
  · rintro ⟨hmark, h⟩
    refine ⟨hmark, ?_⟩
    cases atail with
    | star excl =>
      cases hp : pos path apath with
      | above first rest =>
        rw [hp] at h
        simp at h
        exact ⟨excl, first, rest, rfl, rfl, h⟩
      | atEntry => rw [hp] at h; simp at h
      | below _ _ => rw [hp] at h; simp at h
      | apart => rw [hp] at h; simp at h
    | exact => simp at h
    | any => simp at h
    | must _ => simp at h
  · rintro ⟨hmark, excl, first, rest, htail, hp, hfirst⟩
    refine ⟨hmark, ?_⟩
    subst htail
    rw [hp]
    simpa using hfirst

theorem below_primary (run2 : Bool) (path : List Nat) (kind : Kind) (mark : Mk) (first : Nat) (rest : List Nat)
    (atail : ATail) (amark : Mk) (ra : List Nat) (hmark : markSub mark amark = true)
    (hra : Added.LocsRel ⟨path ++ first :: rest, atail, amark⟩ ra) :
    ∃ start, primaryCur run2 ⟨path, .any kind, mark⟩ ⟨path ++ first :: rest, atail, amark⟩ = some start ∧
      start.Locs (path ++ first :: rest ++ ra) := by
  by_cases hc : mark = .taint ∧ atail = .exact ∧ rest = []
  · obtain ⟨h1, h2, h3⟩ := hc
    subst h1 h2 h3
    refine ⟨⟨path ++ [first], .exact, .taint⟩, by simp [primaryCur, hmark, pos_below], ?_⟩
    simp [Added.LocsRel] at hra
    subst hra
    exact ⟨[], by simp, rfl⟩
  · refine ⟨⟨path ++ [first], .star, mark⟩, by simp [primaryCur, hmark, pos_below, hc], ?_⟩
    exact ⟨rest ++ ra, by simp, trivial⟩

theorem c2_contract_new (run2 : Bool) (entry : Entry) (added : Added) (location : List Nat)
    (hmark : markSub entry.mark added.mark = true) (hexempt : ¬ Exempt run2 entry added)
    (hadded : added.Locs location) (hregion : entry.Region location) (hside : ¬ FlowSide entry location) :
    ∃ start ∈ admissionsNew run2 entry added, start.Locs location ∨ Serves entry start := by
  obtain ⟨path, tail, mk⟩ := entry
  obtain ⟨apath, atail, amk⟩ := added
  obtain ⟨ra, rfl, hra⟩ := hadded
  obtain ⟨re, hre, hrre⟩ := hregion
  simp only at hra hrre hre hmark hside hexempt ⊢
  by_cases hea : ea1 ⟨path, tail, mk⟩ ⟨apath, atail, amk⟩ = true
  · refine ⟨⟨apath, .star, mk⟩, by simp [admissionsNew, hea], Or.inl ⟨ra, rfl, trivial⟩⟩
  · have hea' : ea1 ⟨path, tail, mk⟩ ⟨apath, atail, amk⟩ = false := by simpa using hea
    cases hp : pos path apath with
    | apart => exact absurd hre (pos_apart hp ra re)
    | atEntry =>
      have hpath := pos_at_eq hp
      subst hpath
      have hra' : ra = re := List.append_cancel_left hre
      subst hra'
      cases tail with
      | exact =>
        have hnot : ¬ (atail = .any ∧ mk = .flow) := fun h => hexempt (Or.inl ⟨rfl, h.1, h.2⟩)
        refine ⟨⟨apath, .exact, mk⟩, ?_, Or.inl ⟨ra, rfl, hrre⟩⟩
        simp [admissionsNew, hea', primaryCur, hmark, hp]
        cases atail <;> cases mk <;> simp_all
      | star =>
        refine ⟨⟨apath, .exact, mk⟩, ?_, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
        simp [admissionsNew, hea', primaryCur, hmark, hp]
      | any kind =>
        cases kind with
        | ro =>
          refine ⟨⟨apath, .exact, mk⟩, ?_, ?_⟩
          · simp [admissionsNew, hea', primaryCur, hmark, hp]
          · cases mk with
            | flow => exact Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
            | taint =>
              have hra : ra = [] := by
                refine Decidable.byContradiction fun hne => ?_
                exact hside ⟨rfl, rfl, by simpa using hne⟩
              exact Or.inl ⟨ra, rfl, hra⟩
        | wo =>
          cases atail with
          | exact => exact ⟨⟨apath, .exact, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, hra⟩⟩
          | star excl => exact ⟨⟨apath, .star, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, trivial⟩⟩
          | any => exact ⟨⟨apath, .star, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, trivial⟩⟩
          | must excl => exact ⟨⟨apath, .must excl, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, hra⟩⟩
        | rw =>
          cases atail with
          | exact => exact ⟨⟨apath, .exact, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, hra⟩⟩
          | star excl => exact ⟨⟨apath, .star, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, trivial⟩⟩
          | any => exact ⟨⟨apath, .star, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, trivial⟩⟩
          | must excl => exact ⟨⟨apath, .must excl, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], Or.inl ⟨ra, rfl, hra⟩⟩
    | above first rest =>
      have hpath := pos_above_eq hp
      subst hpath
      have hra' : ra = first :: (rest ++ re) := by
        have := hre
        simp only [List.append_assoc, List.cons_append] at this
        exact List.append_cancel_left this
      subst hra'
      cases atail with
      | exact => simp [Added.LocsRel] at hra
      | star excl =>
        exfalso
        apply hea
        rw [ea1_true_iff]
        exact ⟨hmark, excl, first, rest, rfl, hp, (admits_cons_iff _ _ _).1 hra⟩
      | any =>
        cases tail with
        | exact =>
          cases mk with
          | flow => exact absurd ⟨rfl, rfl, rfl⟩ (fun h => hexempt (Or.inl h))
          | taint =>
            simp [Entry.RegionRel] at hrre
            exact ⟨⟨apath ++ first :: rest, .exact, .taint⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp],
              Or.inl ⟨re, by simp, hrre⟩⟩
        | star =>
          exact ⟨⟨apath ++ first :: rest, .exact, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp],
            Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
        | any kind =>
          cases kind with
          | ro =>
            refine ⟨⟨apath ++ first :: rest, .exact, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp], ?_⟩
            cases mk with
            | flow => exact Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
            | taint =>
              refine Or.inl ⟨re, by simp, ?_⟩
              show re = []
              refine Decidable.byContradiction fun hne => ?_
              exact hside ⟨rfl, rfl, by simpa using hne⟩
          | wo => exact ⟨⟨apath ++ first :: rest, .star, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp],
              Or.inl ⟨re, by simp, trivial⟩⟩
          | rw => exact ⟨⟨apath ++ first :: rest, .star, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp],
              Or.inl ⟨re, by simp, trivial⟩⟩
      | must excl =>
        have hfirst : first ∉ excl := (admits_cons_iff _ _ _).1 hra
        cases tail with
        | exact =>
          refine ⟨⟨apath ++ first :: rest, .exact, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp, hfirst], ?_⟩
          simp [Entry.RegionRel] at hrre
          exact Or.inl ⟨re, by simp, hrre⟩
        | star =>
          exact ⟨⟨apath ++ first :: rest, .exact, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp, hfirst],
            Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
        | any kind =>
          cases kind with
          | ro =>
            refine ⟨⟨apath ++ first :: rest, .exact, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp, hfirst], ?_⟩
            cases mk with
            | flow => exact Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
            | taint =>
              refine Or.inl ⟨re, by simp, ?_⟩
              show re = []
              refine Decidable.byContradiction fun hne => ?_
              exact hside ⟨rfl, rfl, by simpa using hne⟩
          | wo => exact ⟨⟨apath ++ first :: rest, .must [], mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp, hfirst],
              Or.inl ⟨re, by simp, admits_any re⟩⟩
          | rw => exact ⟨⟨apath ++ first :: rest, .must [], mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp, hfirst],
              Or.inl ⟨re, by simp, admits_any re⟩⟩
    | below first rest =>
      have hpath := pos_below_eq hp
      subst hpath
      have hre' : re = first :: (rest ++ ra) := by
        have := hre
        simp only [List.append_assoc, List.cons_append] at this
        exact (List.append_cancel_left this).symm
      subst hre'
      cases tail with
      | exact => simp [Entry.RegionRel] at hrre
      | star =>
        cases run2 with
        | true => exact ⟨⟨path, .star, mk⟩, by simp [admissionsNew, hea', primaryCur, hmark, hp],
            Or.inl ⟨first :: (rest ++ ra), by simp, trivial⟩⟩
        | false => exact absurd (Or.inr ⟨rfl, rfl, first, rest, hp⟩) hexempt
      | any kind =>
        cases kind with
        | ro =>
          cases mk with
          | flow => exact ⟨⟨path, .exact, .flow⟩, by simp [admissionsNew, hea', hp],
              Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
          | taint => exact absurd ⟨rfl, rfl, by simp⟩ hside
        | wo =>
          obtain ⟨start, hprim, hloc⟩ := below_primary run2 path .wo mk first rest atail amk ra hmark hra
          exact ⟨start, by simp [admissionsNew, hea', hprim], Or.inl hloc⟩
        | rw =>
          obtain ⟨start, hprim, hloc⟩ := below_primary run2 path .rw mk first rest atail amk ra hmark hra
          exact ⟨start, by simp [admissionsNew, hea', hprim], Or.inl hloc⟩

/-- VECTOR (EA-S5): CURRENT gives a STAR added fact above an entry no start, although they share locations. -/
theorem c2_contract_current_gap (run2 : Bool) :
    Added.Locs ⟨[], .star [], .flow⟩ [0] ∧ Entry.Region ⟨[0], .any .rw, .flow⟩ [0] ∧
      admissionsCur run2 ⟨[0], .any .rw, .flow⟩ ⟨[], .star [], .flow⟩ = [] ∧
      admissionsNew run2 ⟨[0], .any .rw, .flow⟩ ⟨[], .star [], .flow⟩ = [⟨[], .star, .flow⟩] := by
  refine ⟨⟨[0], rfl, admits_any _⟩, ⟨[], rfl, trivial⟩, ?_, ?_⟩ <;> cases run2 <;> decide

/-! ## 2. EM1: the starts grow with the entry kind -/

theorem markSub_of_primary {run2 : Bool} {entry : Entry} {added : Added} {start : Start}
    (h : primaryCur run2 entry added = some start) : markSub entry.mark added.mark = true := by
  cases hm : markSub entry.mark added.mark
  · simp [primaryCur, hm] at h
  · rfl

/-- At or above an entry, a STAR-entry primary is the `$` start at the entry, and an `[any]` entry of any kind has a
    primary at the entry path too. -/
theorem star_primary (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (kind : Kind) (start : Start)
    (hbelow : ∀ first rest, pos path added.path ≠ .below first rest)
    (hs : primaryCur run2 ⟨path, .star, mark⟩ added = some start) :
    start = ⟨path, .exact, mark⟩ ∧ (added.tail = .any ∨ ∃ excl, added.tail = .must excl) ∨
      start = ⟨path, .exact, mark⟩ ∧ pos path added.path = .atEntry := by
  have hm := markSub_of_primary hs
  obtain ⟨apath, atail, amark⟩ := added
  simp only at hbelow hm ⊢
  cases hp : pos path apath with
  | below first rest => exact absurd hp (hbelow first rest)
  | apart => simp [primaryCur, hp] at hs
  | atEntry =>
    simp [primaryCur, hm, hp] at hs
    exact Or.inr ⟨hs.symm, rfl⟩
  | above first rest =>
    cases atail with
    | exact => simp [primaryCur, hm, hp] at hs
    | star excl => simp [primaryCur, hm, hp] at hs
    | any =>
      simp [primaryCur, hm, hp] at hs
      exact Or.inl ⟨hs.symm, Or.inl rfl⟩
    | must excl =>
      by_cases hf : first ∈ excl
      · simp [primaryCur, hm, hp, hf] at hs
      · simp [primaryCur, hm, hp, hf] at hs
        exact Or.inl ⟨hs.symm, Or.inr ⟨excl, rfl⟩⟩

theorem any_primary_at (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (kind : Kind)
    (hm : markSub mark added.mark = true)
    (hcase : pos path added.path = .atEntry ∨
      ((added.tail = .any ∨ ∃ excl first rest, added.tail = .must excl ∧ first ∉ excl ∧
        pos path added.path = .above first rest) ∧ ∃ first rest, pos path added.path = .above first rest)) :
    ∃ start, primaryCur run2 ⟨path, .any kind, mark⟩ added = some start ∧ start.path = path := by
  obtain ⟨apath, atail, amark⟩ := added
  simp only at hm hcase
  rcases hcase with hp | ⟨htail, first, rest, hp⟩
  · cases atail with
    | exact => exact ⟨⟨path, .exact, mark⟩, by simp [primaryCur, hm, hp], rfl⟩
    | star excl => exact ⟨⟨path, .star, mark⟩, by simp [primaryCur, hm, hp], rfl⟩
    | any => exact ⟨⟨path, .star, mark⟩, by simp [primaryCur, hm, hp], rfl⟩
    | must excl => exact ⟨⟨path, .must excl, mark⟩, by simp [primaryCur, hm, hp], rfl⟩
  · rcases htail with htail | ⟨excl, first', rest', htail, hf, hp'⟩
    · subst htail
      exact ⟨⟨path, .star, mark⟩, by simp [primaryCur, hm, hp], rfl⟩
    · subst htail
      rw [hp] at hp'
      cases hp'
      exact ⟨⟨path, .must [], mark⟩, by simp [primaryCur, hm, hp, hf], rfl⟩

/-- The `$` start of an `[ro-any]` entry at or above it lies inside a start of the `[rw-any]` entry. -/
theorem ro_root_in_rw (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (kind : Kind) (start : Start)
    (hbelow : ∀ first rest, pos path added.path ≠ .below first rest)
    (hs : primaryCur run2 ⟨path, .star, mark⟩ added = some start) :
    start = ⟨path, .exact, mark⟩ ∧
      ∃ start', primaryCur run2 ⟨path, .any kind, mark⟩ added = some start' ∧ start'.path = path := by
  have hm := markSub_of_primary hs
  have hstart : start = ⟨path, .exact, mark⟩ := by
    rcases star_primary run2 path mark added kind start hbelow hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  refine ⟨hstart, ?_⟩
  obtain ⟨apath, atail, amark⟩ := added
  cases hp : pos path apath with
  | atEntry => exact any_primary_at run2 path mark _ kind hm (Or.inl hp)
  | below first rest => exact absurd hp (hbelow first rest)
  | apart => simp [primaryCur, hp] at hs
  | above first rest =>
    simp only at hm
    cases atail with
    | exact => simp [primaryCur, hm, hp] at hs
    | star excl => simp [primaryCur, hm, hp] at hs
    | any => exact any_primary_at run2 path mark _ kind hm (Or.inr ⟨Or.inl rfl, first, rest, hp⟩)
    | must excl =>
      by_cases hf : first ∈ excl
      · simp [primaryCur, hm, hp, hf] at hs
      · exact any_primary_at run2 path mark _ kind hm
          (Or.inr ⟨Or.inr ⟨excl, first, rest, rfl, hf, hp⟩, first, rest, hp⟩)

theorem primaryCur_kind (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (k1 k2 : Kind) :
    primaryCur run2 ⟨path, .any k1, mark⟩ added = primaryCur run2 ⟨path, .any k2, mark⟩ added := by
  obtain ⟨apath, atail, amark⟩ := added
  cases hp : pos path apath <;> cases atail <;> simp [primaryCur, hp]

theorem ea1_kind (path : List Nat) (mark : Mk) (added : Added) (t1 t2 : ETail) :
    ea1 ⟨path, t1, mark⟩ added = ea1 ⟨path, t2, mark⟩ added := rfl

theorem em1 (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (kind : Kind) (start : Start)
    (hstart : start ∈ admissionsNew run2 ⟨path, .any kind, mark⟩ added) (location : List Nat)
    (hloc : start.Locs location) :
    ∃ start' ∈ admissionsNew run2 ⟨path, .any .rw, mark⟩ added, start'.Locs location := by
  by_cases hea : ea1 ⟨path, .any kind, mark⟩ added = true
  · have hea2 : ea1 ⟨path, .any .rw, mark⟩ added = true := by rw [ea1_kind path mark added _ (.any kind)]; exact hea
    simp [admissionsNew, hea] at hstart
    exact ⟨start, by simp [admissionsNew, hea2, hstart], hloc⟩
  · have hea1 : ea1 ⟨path, .any kind, mark⟩ added = false := by simpa using hea
    have hea2 : ea1 ⟨path, .any .rw, mark⟩ added = false := by
      rw [ea1_kind path mark added _ (.any kind)]; exact hea1
    cases kind with
    | rw => exact ⟨start, hstart, hloc⟩
    | wo =>
      simp only [admissionsNew, hea1, hea2, Bool.false_eq_true, ↓reduceIte] at hstart ⊢
      rw [primaryCur_kind run2 path mark added .wo .rw] at hstart
      cases hprim : primaryCur run2 ⟨path, .any .rw, mark⟩ added with
      | none => simp [hprim] at hstart
      | some s =>
        simp [hprim] at hstart
        subst hstart
        exact ⟨start, by simp, hloc⟩
    | ro =>
      simp only [admissionsNew, hea1, hea2, Bool.false_eq_true, ↓reduceIte] at hstart ⊢
      cases hp : pos path added.path with
      | below first rest =>
        rw [hp] at hstart
        cases mark with
        | taint => simp at hstart
        | flow =>
          simp at hstart
          subst hstart
          cases hprim : primaryCur run2 ⟨path, .any .rw, .flow⟩ added with
          | none =>
            obtain ⟨apath, atail, amark⟩ := added
            simp only at hp
            simp [primaryCur, markSub, hp] at hprim
          | some s =>
            refine ⟨⟨path, .exact, .flow⟩, ?_, hloc⟩
            simp [companionNew, companion, hp]
      | atEntry | above _ _ | apart =>
        all_goals
          rw [hp] at hstart
          simp only [Option.mem_toList, Option.mem_def] at hstart
          have hbelow : ∀ first rest, pos path added.path ≠ .below first rest := by intro f r h; rw [hp] at h; cases h
          obtain ⟨rfl, start', hprim, hpath⟩ := ro_root_in_rw run2 path mark added .rw start hbelow hstart
          obtain ⟨rest, rfl, hrest⟩ := hloc
          simp [Start.LocsRel] at hrest
          subst hrest
          refine ⟨start', ?_, ?_⟩
          · simp [hprim]
          · rw [← hpath]; simpa using start_locs_root start'

/-- EM1 with the join (K.4): a pattern whose pairs join to `k1 ⊔ k2` gets at least the locations of the starts of a
    `k1` pattern. -/
theorem em1_join (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (k1 k2 : Kind) (start : Start)
    (hstart : start ∈ admissionsNew run2 ⟨path, .any k1, mark⟩ added) (location : List Nat)
    (hloc : start.Locs location) :
    ∃ start' ∈ admissionsNew run2 ⟨path, .any (Kind.join k1 k2), mark⟩ added, start'.Locs location := by
  cases k1 <;> cases k2 <;>
    first
      | exact ⟨start, hstart, hloc⟩
      | exact em1 run2 path mark added _ start hstart location hloc

/-! ## 3. DK3 and DV-A: no new location without EA1; EA1 only where CURRENT has none -/

theorem ea1_current_none (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    admissionsCur run2 entry added = [] := by
  obtain ⟨path, tail, mark⟩ := entry
  obtain ⟨apath, atail, amark⟩ := added
  obtain ⟨hmark, excl, first, rest, htail, hp, _⟩ := (ea1_true_iff _ _).1 h
  simp only at htail hp hmark
  subst htail
  cases tail <;> simp [admissionsCur, primaryCur, hmark, hp]

theorem new_covered_by_current (run2 : Bool) (entry : Entry) (added : Added) (hea : ea1 entry added = false)
    (start : Start) (hstart : start ∈ admissionsNew run2 entry added) (location : List Nat)
    (hloc : start.Locs location) :
    ∃ start' ∈ admissionsCur run2 entry added, start'.Locs location := by
  obtain ⟨path, tail, mark⟩ := entry
  have hcur : ∀ s, s ∈ (match primaryCur run2 ⟨path, tail, mark⟩ added with
      | none => []
      | some start => start :: companionNew ⟨path, tail, mark⟩ added) → s ∈ admissionsCur run2 ⟨path, tail, mark⟩ added := by
    intro s hs
    cases hprim : primaryCur run2 ⟨path, tail, mark⟩ added with
    | none => simp [hprim] at hs
    | some p =>
      simp [hprim] at hs
      simp only [admissionsCur, hprim]
      rcases hs with rfl | hs
      · simp
      · simp [companionNew_sub hs]
  cases tail with
  | exact => exact ⟨start, hcur start (by simpa [admissionsNew, hea] using hstart), hloc⟩
  | star => exact ⟨start, hcur start (by simpa [admissionsNew, hea] using hstart), hloc⟩
  | any kind =>
    cases kind with
    | rw => exact ⟨start, hcur start (by simpa [admissionsNew, hea] using hstart), hloc⟩
    | wo =>
      simp only [admissionsNew, hea, Bool.false_eq_true, ↓reduceIte] at hstart
      cases hprim : primaryCur run2 ⟨path, .any .wo, mark⟩ added with
      | none => simp [hprim] at hstart
      | some s =>
        simp [hprim] at hstart
        subst hstart
        exact ⟨start, by simp [admissionsCur, hprim], hloc⟩
    | ro =>
      simp only [admissionsNew, hea, Bool.false_eq_true, ↓reduceIte] at hstart
      cases hp : pos path added.path with
      | below first rest =>
        rw [hp] at hstart
        cases mark with
        | taint => simp at hstart
        | flow =>
          simp at hstart
          subst hstart
          cases hprim : primaryCur run2 ⟨path, .any .ro, .flow⟩ added with
          | none =>
            obtain ⟨apath, atail, amark⟩ := added
            simp only at hp
            simp [primaryCur, markSub, hp] at hprim
          | some s => exact ⟨⟨path, .exact, .flow⟩, by simp [admissionsCur, hprim, companion, hp], hloc⟩
      | atEntry | above _ _ | apart =>
        all_goals
          rw [hp] at hstart
          simp only [Option.mem_toList, Option.mem_def] at hstart
          have hbelow : ∀ first rest, pos path added.path ≠ .below first rest := by intro f r h; rw [hp] at h; cases h
          obtain ⟨rfl, start', hprim, hpath⟩ := ro_root_in_rw run2 path mark added .ro start hbelow hstart
          obtain ⟨rest, rfl, hrest⟩ := hloc
          simp [Start.LocsRel] at hrest
          subst hrest
          refine ⟨start', by simp [admissionsCur, hprim], ?_⟩
          rw [← hpath]; simpa using start_locs_root start'

/-! ## 4. The C5 image (IA1, IA3) -/

/-- `renderedMark`: one concrete mark, so the start mark equals the entry mark. -/
def renderedMark (entryMark startMark : Mk) : Bool := decide (startMark = entryMark)

/-- `canEmitInitial` and `insideDemand` (`:93-122`): a start at the entry path, or the primary at the first field end
    below it. -/
def imagePrimary (run2 : Bool) (entry : Entry) (start : Start) : Bool :=
  renderedMark entry.mark start.mark &&
    match pos entry.path start.path, start.tail, entry.tail with
    | .atEntry, .exact, _ => true
    | .atEntry, .star, .any _ => true
    | .atEntry, .star, .star => run2
    | .atEntry, .must _, .any _ => true
    | .below _ [], .star, .any _ => true
    | .below _ [], .exact, .any _ => decide (entry.mark = .taint)
    | _, _, _ => false

/-- `primaryImage` (`:114-120`): a FLOW STAR `∅` start is also read as its EXACT twin. -/
def imageBase (run2 : Bool) (entry : Entry) (start : Start) : Bool :=
  imagePrimary run2 entry start ||
    (decide (start.mark = .flow) && decide (start.tail = .star) && imagePrimary run2 entry { start with tail := .exact })

/-- CURRENT `canStoreInitial` (`:113-127`): with the FLOW-form clause (`:123-126`). -/
def imageCur (run2 : Bool) (entry : Entry) (start : Start) : Bool :=
  imageBase run2 entry start ||
    (decide (start.mark = .flow) && decide (start.tail = .star) && decide (entry.mark = .taint) &&
      imageBase run2 entry { start with mark := .taint })

/-- IA1: a STAR start of the entry mark strictly above the entry path. -/
def aboveImage (entry : Entry) (start : Start) : Bool :=
  renderedMark entry.mark start.mark && decide (start.tail = .star) &&
    match pos entry.path start.path with
    | .above _ _ => true
    | _ => false

/-- NEW `canStoreInitial`: NF1 drops the FLOW-form clause; IA1 adds the EA1 image. -/
def imageNew (run2 : Bool) (entry : Entry) (start : Start) : Bool :=
  imageBase run2 entry start || aboveImage entry start

theorem pos_first_end (path : List Nat) (first : Nat) (rest : List Nat) :
    pos (path ++ [first]) (path ++ first :: rest) = (match rest with
      | [] => .atEntry
      | next :: more => .below next more) := by
  have h : path ++ first :: rest = (path ++ [first]) ++ rest := by simp
  cases rest with
  | nil => exact pos_self _
  | cons next more => rw [h]; exact pos_below _ _ _

theorem primary_image (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (h : primaryCur run2 entry added = some start) : imagePrimary run2 entry start = true := by
  simp only [primaryCur] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> (repeat' split at h) <;> (try cases h) <;>
        simp_all [imagePrimary, renderedMark, pos_self, pos_below]


theorem emit_in_image_new (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsNew run2 entry added) (hmark : start.mark = entry.mark) :
    imageNew run2 entry start = true := by
  by_cases hea : ea1 entry added = true
  · obtain ⟨_, excl, first, rest, _, hp, _⟩ := (ea1_true_iff _ _).1 hea
    simp [admissionsNew, hea] at hstart
    subst hstart
    simp [imageNew, aboveImage, renderedMark, hp]
  · have hea' : ea1 entry added = false := by simpa using hea
    obtain ⟨path, tail, mark⟩ := entry
    have hprim : ∀ s, primaryCur run2 ⟨path, tail, mark⟩ added = some s → imageNew run2 ⟨path, tail, mark⟩ s = true :=
      fun s hs => by simp [imageNew, imageBase, primary_image run2 _ added s hs]
    have hcomp : ∀ s, s ∈ companion ⟨path, tail, mark⟩ added → s.mark = mark →
        imageNew run2 ⟨path, tail, mark⟩ s = true := by
      intro s hs hsm
      simp only [companion] at hs
      split at hs
      · simp at hs
        subst hs
        simp at hsm
        subst hsm
        simp [imageNew, imageBase, imagePrimary, renderedMark, pos_self]
      · simp at hs
    cases tail with
    | any kind =>
      cases kind with
      | ro =>
        simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte] at hstart
        split at hstart
        · split at hstart
          · simp at hstart
            subst hstart
            simp_all [imageNew, imageBase, imagePrimary, renderedMark, pos_self]
          · simp at hstart
        · simp only [Option.mem_toList, Option.mem_def] at hstart
          rename_i hnb
          have hbelow : ∀ first rest, pos path added.path ≠ .below first rest := by
            intro f r h; exact hnb f r h
          obtain ⟨rfl, _⟩ := ro_root_in_rw run2 path mark added .ro start hbelow hstart
          simp [imageNew, imageBase, imagePrimary, renderedMark, pos_self]
      | wo =>
        simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte, Option.mem_toList, Option.mem_def] at hstart
        exact hprim start hstart
      | rw =>
        simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte] at hstart
        split at hstart
        · simp at hstart
        · rename_i s hs
          simp at hstart
          rcases hstart with rfl | hc
          · exact hprim start hs
          · exact hcomp start (companionNew_sub hc) hmark
    | star =>
      simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte] at hstart
      split at hstart
      · simp at hstart
      · rename_i s hs
        simp at hstart
        rcases hstart with rfl | hc
        · exact hprim start hs
        · exact hcomp start (companionNew_sub hc) hmark
    | exact =>
      simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte] at hstart
      split at hstart
      · simp at hstart
      · rename_i s hs
        simp at hstart
        rcases hstart with rfl | hc
        · exact hprim start hs
        · exact hcomp start (companionNew_sub hc) hmark

/-- VECTOR (EAD4): without IA1 the C5 image has no EA1 start. -/
theorem ea1_not_in_current_image (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    imageCur run2 entry ⟨added.path, .star, entry.mark⟩ = false := by
  obtain ⟨_, excl, first, rest, _, hp, _⟩ := (ea1_true_iff _ _).1 h
  simp [imageCur, imageBase, imagePrimary, hp]

/-- The mark-`*` companion of a TAINT entry is in neither image of that entry: it binds only to a FLOW pair. -/
theorem companion_taint_not_in_image (run2 : Bool) (path : List Nat) (kind : Kind) :
    imageCur run2 ⟨path, .any kind, .taint⟩ ⟨path, .exact, .flow⟩ = false ∧
      imageNew run2 ⟨path, .any kind, .taint⟩ ⟨path, .exact, .flow⟩ = false := by
  simp [imageCur, imageNew, imageBase, imagePrimary, aboveImage, renderedMark]

/-- IA3: `lookupPrefixes` finds the pairs whose entry is at or above the start; `around` finds every comparable
    entry. -/
def lookupPrefixes (entry : Entry) (start : Start) : Bool :=
  match pos entry.path start.path with
  | .atEntry => true
  | .below _ _ => true
  | _ => false

def around (entry : Entry) (start : Start) : Bool :=
  match pos entry.path start.path with
  | .apart => false
  | _ => true

/-- Every CURRENT image start lies at or below its entry, so `lookupPrefixes` finds its pairs. -/
theorem image_cur_lookup (run2 : Bool) (entry : Entry) (start : Start) (h : imageCur run2 entry start = true) :
    lookupPrefixes entry start = true := by
  simp only [imageCur, imageBase, imagePrimary, Bool.or_eq_true, Bool.and_eq_true] at h
  cases hp : pos entry.path start.path <;> simp_all [lookupPrefixes]

theorem image_new_around (run2 : Bool) (entry : Entry) (start : Start) (h : imageNew run2 entry start = true) :
    around entry start = true := by
  simp only [imageNew, imageBase, imagePrimary, aboveImage, Bool.or_eq_true, Bool.and_eq_true] at h
  cases hp : pos entry.path start.path <;> simp_all [around]

/-- IA3: the pair of an EA1 start is below the start, so `lookupPrefixes` misses it. -/
theorem ea1_lookup_prefixes_misses (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    lookupPrefixes entry ⟨added.path, .star, entry.mark⟩ = false ∧ around entry ⟨added.path, .star, entry.mark⟩ = true := by
  obtain ⟨_, excl, first, rest, _, hp, _⟩ := (ea1_true_iff _ _).1 h
  simp [lookupPrefixes, around, hp]

/-! ## 5. The caller reads every NEW start -/

/-- The path gate of the read (spec §2: `satisfyingPart` `Summary.kt:34-62`; `satisfies` `Reference.kt:188-200`
    gives the same gate): a STAR or `$` caller fact reads a premise at or above it; a MAY or MUST caller fact reads
    every premise on its path. RX1 (spec §2) needs a must start of a STAR added fact, which `primaryCur` never
    gives. -/
def reads (added : Added) (start : Start) : Bool :=
  match added.tail, pos start.path added.path with
  | _, .apart => false
  | .star _, .atEntry => true
  | .star _, .below _ _ => true
  | .exact, .atEntry => true
  | .exact, .below _ _ => true
  | .any, _ => true
  | .must _, _ => true
  | _, _ => false

theorem reads_at_or_above (added : Added) (start : Start)
    (h : pos start.path added.path = .atEntry ∨ ∃ first rest, pos start.path added.path = .below first rest) :
    reads added start = true := by
  obtain ⟨apath, atail, amark⟩ := added
  rcases h with hp | ⟨first, rest, hp⟩ <;> cases atail <;> simp_all [reads]

theorem primary_readable (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (h : primaryCur run2 entry added = some start) : reads added start = true := by
  simp only [primaryCur] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hp
        (repeat' split at h) <;> (try cases h) <;> exact reads_at_or_above _ _ (Or.inl hp)
      · (repeat' split at h) <;> (try cases h) <;> simp_all [reads]
      · rename_i first rest hp
        have hpath := pos_below_eq hp
        (repeat' split at h) <;> (try cases h)
        all_goals first
          | exact reads_at_or_above _ _ (Or.inr ⟨first, rest, hp⟩)
          | (apply reads_at_or_above; rw [hpath, pos_first_end]; cases rest <;> simp)
      · cases h


theorem emit_new_readable (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsNew run2 entry added) : reads added start = true := by
  by_cases hea : ea1 entry added = true
  · simp [admissionsNew, hea] at hstart
    subst hstart
    exact reads_at_or_above _ _ (Or.inl (pos_self _))
  · have hea' : ea1 entry added = false := by simpa using hea
    obtain ⟨path, tail, mark⟩ := entry
    have hcomp : ∀ s, s ∈ companion ⟨path, tail, mark⟩ added → reads added s = true := by
      intro s hs
      simp only [companion] at hs
      split at hs
      · rename_i first rest hp
        simp at hs
        subst hs
        exact reads_at_or_above _ _ (Or.inr ⟨first, rest, hp⟩)
      · simp at hs
    have hlist : ∀ s, s ∈ (match primaryCur run2 ⟨path, tail, mark⟩ added with
        | none => []
        | some start => start :: companionNew ⟨path, tail, mark⟩ added) → reads added s = true := by
      intro s hs
      split at hs
      · simp at hs
      · rename_i p hp
        simp at hs
        rcases hs with rfl | hc
        · exact primary_readable run2 _ added s hp
        · exact hcomp s (companionNew_sub hc)
    cases tail with
    | any kind =>
      cases kind with
      | ro =>
        simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte] at hstart
        split at hstart
        · rename_i first rest hp
          split at hstart
          · simp at hstart
            subst hstart
            exact reads_at_or_above _ _ (Or.inr ⟨first, rest, hp⟩)
          · simp at hstart
        · simp only [Option.mem_toList, Option.mem_def] at hstart
          exact primary_readable run2 _ added start hstart
      | wo =>
        simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte, Option.mem_toList, Option.mem_def] at hstart
        exact primary_readable run2 _ added start hstart
      | rw => exact hlist start (by simpa [admissionsNew, hea'] using hstart)
    | star => exact hlist start (by simpa [admissionsNew, hea'] using hstart)
    | exact => exact hlist start (by simpa [admissionsNew, hea'] using hstart)

/-- VECTOR (IA2): a start at the entry path `x.0` is not read by the STAR caller fact `x.*` above it; the EA1 start
    `x.*` is. -/
theorem entry_start_unreadable :
    reads ⟨[], .star [], .flow⟩ ⟨[0], .star, .flow⟩ = false ∧ reads ⟨[], .star [], .flow⟩ ⟨[], .star, .flow⟩ = true := by
  decide

/-! ## 6. EA1 reads no kind -/

/-- Below the added path `x.q`: the entry `x.q.0` holds the object at the premise location `0` (a read), and the run
    wrote `x.q.1` from the premise location `2`. -/
def eav1Conn : Conn := fun target source =>
  (∃ rest, target = 0 :: rest ∧ source = 0 :: rest) ∨ (target = [1] ∧ source = [2])

/-- VECTOR (EA-S4, EAV1): the entry region is `ro` and moved; the region of the added fact is not moved, and a `$` start
    at the added path misses the flow `x.q.1 ← x.q.2`. -/
theorem ea1_dollar_vector :
    Kind.ro.Holds Whole (Inst []) (fun target source => eav1Conn (0 :: target) source) ∧
      Moved (fun target source => eav1Conn (0 :: target) source) [] ∧ ¬ Moved eav1Conn [] ∧
      eav1Conn [1] [2] ∧ ∀ written, ¬ dollarConn (eav1Conn []) written [1] [2] := by
  refine ⟨?_, ?_, ?_, Or.inr ⟨rfl, rfl⟩, ?_⟩
  · intro target _
    exact ⟨0 :: target, admits_any _, Or.inl ⟨target, rfl, rfl⟩⟩
  · rintro target source (⟨rest, htarget, rfl⟩ | ⟨htarget, _⟩)
    · simp at htarget
      subst htarget
      exact ⟨[0], Or.inl ⟨[], rfl, rfl⟩, rfl, admits_any _⟩
    · simp at htarget
  · intro h
    obtain ⟨root, hroot, _⟩ := h [1] [2] (Or.inr ⟨rfl, rfl⟩)
    rcases hroot with ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  · rintro written ⟨root, hroot, _⟩
    rcases hroot with ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> simp at h1

/-! ## 7. The FLOW side of ES2 with EA1 (§4.2.2) -/

theorem primary_mark (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (h : primaryCur run2 entry added = some start) : start.mark = entry.mark := by
  simp only [primaryCur] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> (repeat' split at h) <;> (try cases h) <;> rfl


theorem flow_entry_flow_starts (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hflow : entry.mark = .flow) (hstart : start ∈ admissionsNew run2 entry added) : start.mark = .flow := by
  obtain ⟨path, tail, mark⟩ := entry
  simp only at hflow
  subst hflow
  by_cases hea : ea1 ⟨path, tail, .flow⟩ added = true
  · simp [admissionsNew, hea] at hstart
    subst hstart
    rfl
  · have hea' : ea1 ⟨path, tail, .flow⟩ added = false := by simpa using hea
    have hcomp : ∀ s, s ∈ companion ⟨path, tail, .flow⟩ added → s.mark = .flow := by
      intro s hs
      simp only [companion] at hs
      split at hs
      · simp at hs; subst hs; rfl
      · simp at hs
    have hlist : ∀ s, s ∈ (match primaryCur run2 ⟨path, tail, .flow⟩ added with
        | none => []
        | some start => start :: companionNew ⟨path, tail, .flow⟩ added) → s.mark = .flow := by
      intro s hs
      split at hs
      · simp at hs
      · rename_i p hp
        simp at hs
        rcases hs with rfl | hc
        · exact primary_mark run2 _ added s hp
        · exact hcomp s (companionNew_sub hc)
    cases tail with
    | any kind =>
      cases kind with
      | ro =>
        simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte] at hstart
        split at hstart
        · simp at hstart; subst hstart; rfl
        · simp only [Option.mem_toList, Option.mem_def] at hstart
          exact primary_mark run2 _ added start hstart
      | wo =>
        simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte, Option.mem_toList, Option.mem_def] at hstart
        exact primary_mark run2 _ added start hstart
      | rw => exact hlist start (by simpa [admissionsNew, hea'] using hstart)
    | star => exact hlist start (by simpa [admissionsNew, hea'] using hstart)
    | exact => exact hlist start (by simpa [admissionsNew, hea'] using hstart)

/-- CP1: every NEW start has the mark of its entry; the mark-`*` companion goes only to a FLOW entry. -/
theorem new_start_mark (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsNew run2 entry added) : start.mark = entry.mark := by
  obtain ⟨path, tail, mark⟩ := entry
  cases mark with
  | flow => exact flow_entry_flow_starts run2 _ added start rfl hstart
  | taint =>
    by_cases hea : ea1 ⟨path, tail, .taint⟩ added = true
    · simp [admissionsNew, hea] at hstart
      subst hstart
      rfl
    · have hea' : ea1 ⟨path, tail, .taint⟩ added = false := by simpa using hea
      have hlist : ∀ s, s ∈ (match primaryCur run2 ⟨path, tail, .taint⟩ added with
          | none => []
          | some start => start :: companionNew ⟨path, tail, .taint⟩ added) → s.mark = .taint := by
        intro s hs
        split at hs
        · simp at hs
        · rename_i p hp
          simp at hs
          rcases hs with rfl | hc
          · exact primary_mark run2 _ added s hp
          · exact absurd (companionNew_flow hc) (by simp)
      cases tail with
      | any kind =>
        cases kind with
        | ro =>
          simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte] at hstart
          split at hstart
          · simp at hstart
          · simp only [Option.mem_toList, Option.mem_def] at hstart
            exact (primary_mark run2 ⟨path, .star, .taint⟩ added start hstart : _)
        | wo =>
          simp only [admissionsNew, hea', Bool.false_eq_true, ↓reduceIte, Option.mem_toList, Option.mem_def] at hstart
          exact primary_mark run2 _ added start hstart
        | rw => exact hlist start (by simpa [admissionsNew, hea'] using hstart)
      | star => exact hlist start (by simpa [admissionsNew, hea'] using hstart)
      | exact => exact hlist start (by simpa [admissionsNew, hea'] using hstart)

/-- IM1 with CP1: every NEW start is in the NEW C5 image of its entry. -/
theorem emit_in_image_new_all (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsNew run2 entry added) : imageNew run2 entry start = true :=
  emit_in_image_new run2 entry added start hstart (new_start_mark run2 entry added start hstart)

/-- VECTOR (CP1): without CP1 (NF1 alone) a TAINT `[rw-any]` entry gives the companion below it, which is not in the
    NEW image of that entry. -/
theorem nf1_companion_not_in_image (run2 : Bool) (path : List Nat) (first : Nat) (rest : List Nat) :
    companion ⟨path, .any .rw, .taint⟩ ⟨path ++ first :: rest, .star [], .taint⟩ = [⟨path, .exact, .flow⟩] ∧
      imageNew run2 ⟨path, .any .rw, .taint⟩ ⟨path, .exact, .flow⟩ = false := by
  refine ⟨by simp [companion, pos_below], ?_⟩
  simp [imageNew, imageBase, imagePrimary, aboveImage, renderedMark]

/-- The PO-E2-4 step with EA1: a TAINT added fact meets a FLOW entry at any position (at, above, below), and the FLOW
    starts of that entry cover or serve every common location. -/
theorem taint_added_flow_cover (run2 : Bool) (entry : Entry) (added : Added) (location : List Nat)
    (hflow : entry.mark = .flow) (hexempt : ¬ Exempt run2 entry added)
    (hadded : added.Locs location) (hregion : entry.Region location) :
    ∃ start ∈ admissionsNew run2 entry added, start.mark = .flow ∧ (start.Locs location ∨ Serves entry start) := by
  have hmark : markSub entry.mark added.mark = true := by rw [hflow]; rfl
  have hside : ¬ FlowSide entry location := fun h => by
    have h1 := h.1
    rw [hflow] at h1
    cases h1
  obtain ⟨start, hstart, hcov⟩ := c2_contract_new run2 entry added location hmark hexempt hadded hregion hside
  exact ⟨start, hstart, flow_entry_flow_starts run2 entry added start hflow hstart, hcov⟩

/-- The E2V1 cell: a TAINT STAR added fact `x.q.*(markT)/excl` above a FLOW entry `x.q.first…` gets the FLOW start
    `x.q.*/∅` (EA1), whose locations contain those of the TAINT STAR start `x.q.*(markT)/∅`; CURRENT gives none. -/
theorem ea1_covers_taint_star (run2 : Bool) (q : List Nat) (first : Nat) (rest : List Nat) (kind : Kind)
    (excl : List Nat) (hfirst : first ∉ excl) :
    admissionsNew run2 ⟨q ++ first :: rest, .any kind, .flow⟩ ⟨q, .star excl, .taint⟩ = [⟨q, .star, .flow⟩] ∧
      admissionsCur run2 ⟨q ++ first :: rest, .any kind, .flow⟩ ⟨q, .star excl, .taint⟩ = [] ∧
      ∀ location, Start.Locs ⟨q, .star, .taint⟩ location → Start.Locs ⟨q, .star, .flow⟩ location := by
  have hea : ea1 ⟨q ++ first :: rest, .any kind, .flow⟩ ⟨q, .star excl, .taint⟩ = true :=
    (ea1_true_iff _ _).2 ⟨rfl, excl, first, rest, rfl, pos_above q first rest, hfirst⟩
  refine ⟨by simp [admissionsNew, hea], ea1_current_none run2 _ _ hea, fun location h => h⟩

end ApSpec.AnyKindsEmission

#print axioms ApSpec.AnyKindsEmission.pos_self
#print axioms ApSpec.AnyKindsEmission.pos_above
#print axioms ApSpec.AnyKindsEmission.pos_below
#print axioms ApSpec.AnyKindsEmission.pos_at_eq
#print axioms ApSpec.AnyKindsEmission.pos_above_eq
#print axioms ApSpec.AnyKindsEmission.pos_below_eq
#print axioms ApSpec.AnyKindsEmission.pos_apart
#print axioms ApSpec.AnyKindsEmission.admits_empty
#print axioms ApSpec.AnyKindsEmission.admits_any
#print axioms ApSpec.AnyKindsEmission.admits_cons_iff
#print axioms ApSpec.AnyKindsEmission.start_locs_root
#print axioms ApSpec.AnyKindsEmission.ea1_true_iff
#print axioms ApSpec.AnyKindsEmission.below_primary
#print axioms ApSpec.AnyKindsEmission.c2_contract_new
#print axioms ApSpec.AnyKindsEmission.c2_contract_current_gap
#print axioms ApSpec.AnyKindsEmission.markSub_of_primary
#print axioms ApSpec.AnyKindsEmission.star_primary
#print axioms ApSpec.AnyKindsEmission.any_primary_at
#print axioms ApSpec.AnyKindsEmission.ro_root_in_rw
#print axioms ApSpec.AnyKindsEmission.primaryCur_kind
#print axioms ApSpec.AnyKindsEmission.ea1_kind
#print axioms ApSpec.AnyKindsEmission.em1
#print axioms ApSpec.AnyKindsEmission.em1_join
#print axioms ApSpec.AnyKindsEmission.ea1_current_none
#print axioms ApSpec.AnyKindsEmission.new_covered_by_current
#print axioms ApSpec.AnyKindsEmission.pos_first_end
#print axioms ApSpec.AnyKindsEmission.primary_image
#print axioms ApSpec.AnyKindsEmission.emit_in_image_new
#print axioms ApSpec.AnyKindsEmission.ea1_not_in_current_image
#print axioms ApSpec.AnyKindsEmission.companion_taint_not_in_image
#print axioms ApSpec.AnyKindsEmission.image_cur_lookup
#print axioms ApSpec.AnyKindsEmission.image_new_around
#print axioms ApSpec.AnyKindsEmission.ea1_lookup_prefixes_misses
#print axioms ApSpec.AnyKindsEmission.reads_at_or_above
#print axioms ApSpec.AnyKindsEmission.primary_readable
#print axioms ApSpec.AnyKindsEmission.emit_new_readable
#print axioms ApSpec.AnyKindsEmission.entry_start_unreadable
#print axioms ApSpec.AnyKindsEmission.ea1_dollar_vector
#print axioms ApSpec.AnyKindsEmission.primary_mark
#print axioms ApSpec.AnyKindsEmission.flow_entry_flow_starts
#print axioms ApSpec.AnyKindsEmission.taint_added_flow_cover
#print axioms ApSpec.AnyKindsEmission.ea1_covers_taint_star
#print axioms ApSpec.AnyKindsEmission.new_start_mark
#print axioms ApSpec.AnyKindsEmission.emit_in_image_new_all
#print axioms ApSpec.AnyKindsEmission.nf1_companion_not_in_image
