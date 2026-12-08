import ApSpec.AnyKindsEmission

/-!
  ApSpec.PjPr — PJ (the projected start, C2) and PR (the projected read) of spec/pj-pr.md. They replace EA1 (C2,
  spec/any-kinds.md §4.4) and IA1-IA4 (C5 and the hand-off, §5.2).

  Model. The model of `ApSpec.AnyKindsEmission` (one base, paths `List Nat`, the marks `flow` and `taint`, no layers):
  * `admissionsBase` is the NEW C2 of any-kinds.md §4 without EA1: ES1, ES2, ES3, NF1, CP1 (`admissionsNew` after the
    EA1 test).
  * `pjApplies` is the EA1 condition: a STAR added fact `x.q.*/E` strictly above the entry `x.p`, `E` admits the first
    accessor of `p` after `q`, and the entry mark admits the mark of the added fact. PJ and EA1 act on the same cells.
  * `project entry added` is `x.p.*(markA)/∅`: the locations of the added fact inside the region of the entry.
  * `admissionsPj` is the NEW C2 of this spec: the at-entry cell of the projection where `pjApplies` holds, else
    `admissionsBase`.
  * `imageBase` is the NEW C5 image without IA1 (any-kinds.md: `imageNew = imageBase ∨ aboveImage`).
  * `readsPr` is the read with PR: the CURRENT path gate `reads`, and the rows of a PJ start of the added fact.
  * The kinds of a PR result are the AnyKinds relations (`Kind.Holds`, `compose`, `readConn`, `starConn`) and the step
    `stepKind` of a STAR fact above a callee row premise.
  * `budget` is the NZ5c exit-depth cut (`Policy.c5Budget`, a path without class accessors).

  Results.
  1. `pj_cell`: the PJ start is one start at the entry path: `x.p.$` at an `[ro-any]`, STAR or `$` entry, `x.p.*/∅` at a
     `[wo-any]` or `[rw-any]` entry, with the entry mark. `pj_at_entry_cell`: it is the NEW at-entry cell of the
     projection. `pj_off`: where PJ does not apply, the starts are the starts of any-kinds.md without EA1.
  2. `c2_contract_pj`: the C2 contract of any-kinds.md (C2K) holds with PJ, with the same exceptions.
  3. `pj_locs_inside`: every location of a PJ start lies in the entry region and in the added fact.
     `pj_locs_in_ea1`: PJ analyzes no location that EA1 does not analyze. VECTORS `ea1_outside_entry` (EA1 analyzes
     locations outside the entry) and `ea1_drops_exclusion` (EA1 analyzes a location that the added fact excludes, M4).
  4. `pj_covered_by_current`: every location of a NEW start lies in a CURRENT start of the added fact or of its
     projection at the same entry (DK3 with PJ); `pj_current_none`: PJ acts only where CURRENT has no start (DV-A).
  5. `em1_pj`, `em1_join_pj`: EM1 with PJ.
  6. `pj_in_image`: every NEW start is in the C5 image without IA1; `pj_image_cur`: it is in the CURRENT image;
     `pj_lookup`: `lookupPrefixes` finds its pairs (no IA3). VECTOR `ea1_not_in_image_pj`: the EA1 start is not in it.
  7. `emit_pj_readable`: the caller reads every NEW start with PR; `pr_needed` (VECTOR): the CURRENT read does not read
     a PJ start; `pr_elsewhere_current`: PR changes the read only for the PJ starts of the added fact (CA13 holds
     elsewhere); `ca13_unchanged`.
  8. `pr_may_form_ro`, `pr_call_ro`, `pr_move_ro`: the PR result is sound with the kind `ro`; `pr_kind_eq_may_form`:
     the kind of a PR result is the kind of the MAY form `x.q.[ro-any]` read from above; `pr_excluded_none`: an
     excluded first accessor gives no read (M5); VECTOR `pr_move_excl_vector`: a move with a row exclusion is not `ro`.
  9. `pj_exit_inside`: the pair exit of a D row of a PJ start is inside the old entry (F70 holds; no IA4); `budget_mono`,
     `pj_budget_gt`: the NZ5c budget of the PJ exit is not smaller than the budget of the EA1 exit, and larger when
     `depth(q) + 1 < L`.

  Model differences: as `ApSpec.AnyKindsEmission` (no layers, no field limit, no static or ZERO base, one concrete
  mark, an entry with the tail `[any-taint]` is not modeled); the PR read is modeled for one entry (the engine reads the
  PJ starts of all entries of the callee); the PR layer (D) and the result shape are checked in `ApSpec.PjPrOps`.
-/

namespace ApSpec.PjPr

open ApSpec.RoAny ApSpec.AnyKinds ApSpec.AnyKindsEmission

/-! ## 1. The rules -/

/-- The NEW C2 of any-kinds.md §4 without EA1: `admissionsNew` after the EA1 test (ES1, ES2, ES3, NF1, CP1). -/
def admissionsBase (run2 : Bool) (entry : Entry) (added : Added) : List Start :=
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

theorem admissionsNew_of_not_ea1 {run2 : Bool} {entry : Entry} {added : Added} (h : ea1 entry added = false) :
    admissionsNew run2 entry added = admissionsBase run2 entry added := by
  simp only [admissionsNew, h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The PJ condition is the EA1 condition (§4.4 of any-kinds.md): PJ and EA1 act on the same cells. -/
abbrev pjApplies (entry : Entry) (added : Added) : Bool := ea1 entry added

/-- `project(a, p) = x.p.*(markA)/∅`: the locations of the added fact inside the region of the entry. -/
def project (entry : Entry) (added : Added) : Added := ⟨entry.path, .star [], added.mark⟩

/-- NEW C2 (this spec): PJ in place of EA1. -/
def admissionsPj (run2 : Bool) (entry : Entry) (added : Added) : List Start :=
  if pjApplies entry added then admissionsBase run2 entry (project entry added)
  else admissionsBase run2 entry added

theorem project_not_ea1 (entry : Entry) (added : Added) : ea1 entry (project entry added) = false := by
  simp [ea1, project, pos_self]

/-- PJ is the NEW at-entry cell of the projection. -/
theorem pj_at_entry_cell (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    admissionsPj run2 entry added = admissionsNew run2 entry (project entry added) := by
  rw [admissionsNew_of_not_ea1 (project_not_ea1 entry added)]
  simp [admissionsPj, h]

/-- Where PJ does not apply, the starts are the NEW starts of any-kinds.md (EA1 does not apply either). -/
theorem pj_off (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = false) :
    admissionsPj run2 entry added = admissionsNew run2 entry added := by
  rw [admissionsNew_of_not_ea1 h]
  simp [admissionsPj, h]

/-- The tail of a PJ start: `$` at an `[ro-any]` entry (ES1, ES2), a STAR entry and a `$` entry; `*/∅` at a `[wo-any]`
    and an `[rw-any]` entry. -/
def pjTail : ETail → STail
  | .any .wo => .star
  | .any .rw => .star
  | _ => .exact

/-- THE PJ CELL: one start at the entry path, with the tail `pjTail` and the entry mark. -/
theorem pj_cell (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    admissionsPj run2 entry added = [⟨entry.path, pjTail entry.tail, entry.mark⟩] := by
  obtain ⟨hmark, _⟩ := (ea1_true_iff entry added).1 h
  obtain ⟨path, tail, mark⟩ := entry
  simp only at hmark
  rw [pj_at_entry_cell run2 _ added h, admissionsNew_of_not_ea1 (project_not_ea1 _ added)]
  cases tail with
  | exact =>
    cases mark <;> simp [admissionsBase, project, primaryCur, hmark, pos_self, companionNew, companion, pjTail]
  | star =>
    cases mark <;> simp [admissionsBase, project, primaryCur, hmark, pos_self, companionNew, companion, pjTail]
  | any kind =>
    cases kind <;> cases mark <;>
      simp [admissionsBase, project, primaryCur, hmark, pos_self, companionNew, companion, pjTail]

/-- The EA1 start, for the comparison: `x.q.*/∅` at the path of the added fact. -/
theorem ea1_start (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    admissionsNew run2 entry added = [⟨added.path, .star, entry.mark⟩] := by
  simp [admissionsNew, h]

/-! ## 2. The C2 contract -/

/-- C2K with PJ: the hypotheses and the exceptions of `c2_contract_new`. In a PJ cell the location lies in the
    projection, and the at-entry cell of the projection covers or serves it. -/
theorem c2_contract_pj (run2 : Bool) (entry : Entry) (added : Added) (location : List Nat)
    (hmark : markSub entry.mark added.mark = true) (hexempt : ¬ Exempt run2 entry added)
    (hadded : added.Locs location) (hregion : entry.Region location) (hside : ¬ FlowSide entry location) :
    ∃ start ∈ admissionsPj run2 entry added, start.Locs location ∨ Serves entry start := by
  cases hea : ea1 entry added with
  | false =>
    rw [pj_off run2 entry added hea]
    exact c2_contract_new run2 entry added location hmark hexempt hadded hregion hside
  | true =>
    rw [pj_at_entry_cell run2 entry added hea]
    obtain ⟨re, hloc, hrel⟩ := hregion
    have hproj : (project entry added).Locs location := ⟨re, hloc, admits_any re⟩
    have hexempt' : ¬ Exempt run2 entry (project entry added) := by
      rintro (⟨_, htail, _⟩ | ⟨_, _, first, rest, hp⟩)
      · simp [project] at htail
      · simp [project, pos_self] at hp
    exact c2_contract_new run2 entry (project entry added) location hmark hexempt' hproj ⟨re, hloc, hrel⟩ hside

/-! ## 3. Where PJ analyzes: inside the entry and inside the added fact -/

theorem pj_locs_inside (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true)
    (start : Start) (hstart : start ∈ admissionsPj run2 entry added) (location : List Nat)
    (hloc : start.Locs location) : entry.Region location ∧ added.Locs location := by
  rw [pj_cell run2 entry added h] at hstart
  simp only [List.mem_singleton] at hstart
  subst hstart
  obtain ⟨_, excl, first, rest, htail, hp, hfirst⟩ := (ea1_true_iff entry added).1 h
  have hpath := pos_above_eq hp
  obtain ⟨r, rfl, hr⟩ := hloc
  constructor
  · refine ⟨r, rfl, ?_⟩
    obtain ⟨path, tail, mark⟩ := entry
    cases tail with
    | exact => simpa [Entry.RegionRel, Start.LocsRel, pjTail] using hr
    | star => simp [Entry.RegionRel]
    | any _ => simp [Entry.RegionRel]
  · refine ⟨first :: (rest ++ r), ?_, ?_⟩
    · simp [hpath]
    · simp only [Added.LocsRel, htail]
      exact (admits_cons_iff excl first _).2 hfirst

/-- PJ analyzes no location that the EA1 start does not analyze. -/
theorem pj_locs_in_ea1 (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true)
    (start : Start) (hstart : start ∈ admissionsPj run2 entry added) (location : List Nat)
    (hloc : start.Locs location) : Start.Locs ⟨added.path, .star, entry.mark⟩ location := by
  obtain ⟨_, r, hr, _⟩ := pj_locs_inside run2 entry added h start hstart location hloc
  exact ⟨r, hr, trivial⟩

/-- VECTOR (EA-S3, R2): the EA1 start `x.*/∅` above the entry `x.0` analyzes `x.1`, outside the entry; the PJ start is
    `x.0.*/∅`. -/
theorem ea1_outside_entry (run2 : Bool) :
    admissionsNew run2 ⟨[0], .any .rw, .flow⟩ ⟨[], .star [], .flow⟩ = [⟨[], .star, .flow⟩] ∧
      Start.Locs ⟨[], .star, .flow⟩ [1] ∧ ¬ Entry.Region ⟨[0], .any .rw, .flow⟩ [1] ∧
      admissionsPj run2 ⟨[0], .any .rw, .flow⟩ ⟨[], .star [], .flow⟩ = [⟨[0], .star, .flow⟩] := by
  refine ⟨by cases run2 <;> decide, ⟨[1], rfl, trivial⟩, ?_, by cases run2 <;> decide⟩
  rintro ⟨r, hr, _⟩
  simp at hr

/-- VECTOR (M4): the added fact `x.*/{1}` above the entries `x.0` and `x.1`. EA1 gives `x.*/∅` for the entry `x.0`,
    which holds `x.1`, a location that the added fact excludes. PJ gives `x.0.*/∅` for `x.0` and no start for `x.1`. -/
theorem ea1_drops_exclusion (run2 : Bool) :
    admissionsNew run2 ⟨[0], .any .rw, .flow⟩ ⟨[], .star [1], .flow⟩ = [⟨[], .star, .flow⟩] ∧
      Start.Locs ⟨[], .star, .flow⟩ [1] ∧ ¬ Added.Locs ⟨[], .star [1], .flow⟩ [1] ∧
      admissionsPj run2 ⟨[0], .any .rw, .flow⟩ ⟨[], .star [1], .flow⟩ = [⟨[0], .star, .flow⟩] ∧
      admissionsPj run2 ⟨[1], .any .rw, .flow⟩ ⟨[], .star [1], .flow⟩ = [] := by
  refine ⟨by cases run2 <;> decide, ⟨[1], rfl, trivial⟩, ?_, by cases run2 <;> decide, by cases run2 <;> decide⟩
  rintro ⟨r, hr, hadm⟩
  simp at hr
  subst hr
  exact hadm 1 rfl (List.Mem.head _)

/-! ## 4. DK3 and DV-A with PJ -/

/-- DV-A: PJ acts only where CURRENT gives no start. -/
theorem pj_current_none (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    admissionsCur run2 entry added = [] :=
  ea1_current_none run2 entry added h

/-- DK3 with PJ: every location of a NEW start lies in a CURRENT start of the same entry, for the added fact or, in a
    PJ cell, for its projection (the CURRENT added fact `x.p.*/∅` at the entry). -/
theorem pj_covered_by_current (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsPj run2 entry added) (location : List Nat) (hloc : start.Locs location) :
    ∃ added' : Added, (added' = added ∨ (ea1 entry added = true ∧ added' = project entry added)) ∧
      ∃ start' ∈ admissionsCur run2 entry added', start'.Locs location := by
  cases hea : ea1 entry added with
  | false =>
    rw [pj_off run2 entry added hea] at hstart
    exact ⟨added, Or.inl rfl, new_covered_by_current run2 entry added hea start hstart location hloc⟩
  | true =>
    rw [pj_at_entry_cell run2 entry added hea] at hstart
    exact ⟨project entry added, Or.inr ⟨rfl, rfl⟩,
      new_covered_by_current run2 entry _ (project_not_ea1 entry added) start hstart location hloc⟩

/-! ## 5. EM1 with PJ -/

theorem em1_pj (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (kind : Kind) (start : Start)
    (hstart : start ∈ admissionsPj run2 ⟨path, .any kind, mark⟩ added) (location : List Nat)
    (hloc : start.Locs location) :
    ∃ start' ∈ admissionsPj run2 ⟨path, .any .rw, mark⟩ added, start'.Locs location := by
  have hk : ea1 ⟨path, .any .rw, mark⟩ added = ea1 ⟨path, .any kind, mark⟩ added := ea1_kind path mark added _ _
  cases hea : ea1 ⟨path, .any kind, mark⟩ added with
  | false =>
    rw [pj_off run2 _ added hea] at hstart
    rw [pj_off run2 _ added (hk.trans hea)]
    exact em1 run2 path mark added kind start hstart location hloc
  | true =>
    rw [pj_at_entry_cell run2 _ added hea] at hstart
    rw [pj_at_entry_cell run2 _ added (hk.trans hea)]
    exact em1 run2 path mark (project ⟨path, .any kind, mark⟩ added) kind start hstart location hloc

theorem em1_join_pj (run2 : Bool) (path : List Nat) (mark : Mk) (added : Added) (k1 k2 : Kind) (start : Start)
    (hstart : start ∈ admissionsPj run2 ⟨path, .any k1, mark⟩ added) (location : List Nat)
    (hloc : start.Locs location) :
    ∃ start' ∈ admissionsPj run2 ⟨path, .any (Kind.join k1 k2), mark⟩ added, start'.Locs location := by
  cases k1 <;> cases k2 <;>
    first
      | exact ⟨start, hstart, hloc⟩
      | exact em1_pj run2 path mark added _ start hstart location hloc

/-! ## 6. C5 without IA: the image and the pair look-up -/

theorem base_start_mark (run2 : Bool) (entry : Entry) (added : Added) (hea : ea1 entry added = false) (start : Start)
    (hstart : start ∈ admissionsBase run2 entry added) : start.mark = entry.mark := by
  rw [← admissionsNew_of_not_ea1 hea] at hstart
  exact new_start_mark run2 entry added start hstart

/-- Every start of `admissionsBase` is in the C5 image without IA1 (the proof of `emit_in_image_new` without its EA1
    case). -/
theorem base_in_image (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsBase run2 entry added) (hmark : start.mark = entry.mark) :
    imageBase run2 entry start = true := by
  obtain ⟨path, tail, mark⟩ := entry
  have hprim : ∀ s, primaryCur run2 ⟨path, tail, mark⟩ added = some s →
      imageBase run2 ⟨path, tail, mark⟩ s = true :=
    fun s hs => by simp [imageBase, primary_image run2 _ added s hs]
  have hcomp : ∀ s, s ∈ companion ⟨path, tail, mark⟩ added → s.mark = mark →
      imageBase run2 ⟨path, tail, mark⟩ s = true := by
    intro s hs hsm
    simp only [companion] at hs
    split at hs
    · simp at hs
      subst hs
      simp at hsm
      subst hsm
      simp [imageBase, imagePrimary, renderedMark, pos_self]
    · simp at hs
  have hlist : ∀ s, s ∈ (match primaryCur run2 ⟨path, tail, mark⟩ added with
      | none => []
      | some start => start :: companionNew ⟨path, tail, mark⟩ added) → s.mark = mark →
      imageBase run2 ⟨path, tail, mark⟩ s = true := by
    intro s hs hsm
    split at hs
    · simp at hs
    · rename_i p hp
      simp at hs
      rcases hs with rfl | hc
      · exact hprim s hp
      · exact hcomp s (companionNew_sub hc) hsm
  cases tail with
  | any kind =>
    cases kind with
    | ro =>
      simp only [admissionsBase] at hstart
      split at hstart
      · split at hstart
        · simp at hstart
          subst hstart
          simp_all [imageBase, imagePrimary, renderedMark, pos_self]
        · simp at hstart
      · simp only [Option.mem_toList] at hstart
        rename_i hnb
        have hbelow : ∀ first rest, pos path added.path ≠ .below first rest := by
          intro f r h; exact hnb f r h
        obtain ⟨rfl, _⟩ := ro_root_in_rw run2 path mark added .ro start hbelow hstart
        simp [imageBase, imagePrimary, renderedMark, pos_self]
    | wo =>
      simp only [admissionsBase, Option.mem_toList] at hstart
      exact hprim start hstart
    | rw => exact hlist start (by simpa [admissionsBase] using hstart) hmark
  | star => exact hlist start (by simpa [admissionsBase] using hstart) hmark
  | exact => exact hlist start (by simpa [admissionsBase] using hstart) hmark

/-- IM1 with PJ: every NEW start is in the C5 image without IA1. -/
theorem pj_in_image (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsPj run2 entry added) : imageBase run2 entry start = true := by
  unfold admissionsPj at hstart
  split at hstart
  · exact base_in_image run2 entry _ start hstart
      (base_start_mark run2 entry _ (project_not_ea1 entry added) start hstart)
  · rename_i hea
    have hea' : ea1 entry added = false := by simpa using hea
    exact base_in_image run2 entry added start hstart (base_start_mark run2 entry added hea' start hstart)

/-- Every NEW start is in the CURRENT image (the image with the FLOW-form clause). -/
theorem pj_image_cur (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsPj run2 entry added) : imageCur run2 entry start = true := by
  simp [imageCur, pj_in_image run2 entry added start hstart]

/-- No IA3: `lookupPrefixes` finds the pairs of every NEW start. -/
theorem pj_lookup (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsPj run2 entry added) : lookupPrefixes entry start = true :=
  image_cur_lookup run2 entry start (pj_image_cur run2 entry added start hstart)

/-- VECTOR: the EA1 start is not in the image without IA1 (so EA1 needed IA1, and PJ does not). -/
theorem ea1_not_in_image_pj (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) :
    imageBase run2 entry ⟨added.path, .star, entry.mark⟩ = false := by
  have hcur := ea1_not_in_current_image run2 entry added h
  simp only [imageCur, Bool.or_eq_false_iff] at hcur
  exact hcur.1

/-! ## 7. PR: the read -/

/-- The read with PR: the CURRENT path gate, and the rows of a PJ start of the added fact. -/
def readsPr (run2 : Bool) (entry : Entry) (added : Added) (start : Start) : Bool :=
  reads added start || (pjApplies entry added && decide (start ∈ admissionsPj run2 entry added))

/-- RD1 with PR: the caller reads every NEW start. -/
theorem emit_pj_readable (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (hstart : start ∈ admissionsPj run2 entry added) : readsPr run2 entry added start = true := by
  cases hea : ea1 entry added with
  | true => simp [readsPr, hea, hstart]
  | false =>
    have h := hstart
    rw [pj_off run2 entry added hea] at h
    simp [readsPr, emit_new_readable run2 entry added start h]

/-- VECTOR: the CURRENT read does not read a PJ start (a STAR caller fact reads no premise below it, CA13): PR is
    necessary. -/
theorem pr_needed (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true) (start : Start)
    (hstart : start ∈ admissionsPj run2 entry added) : reads added start = false := by
  rw [pj_cell run2 entry added h] at hstart
  simp only [List.mem_singleton] at hstart
  subst hstart
  obtain ⟨_, excl, first, rest, htail, hp, _⟩ := (ea1_true_iff entry added).1 h
  simp [reads, htail, hp]

/-- PR changes the read only for the PJ starts of the added fact: CA13 holds for every other premise. -/
theorem pr_elsewhere_current (run2 : Bool) (entry : Entry) (added : Added) (start : Start)
    (h : ea1 entry added = false ∨ start ∉ admissionsPj run2 entry added) :
    readsPr run2 entry added start = reads added start := by
  rcases h with h | h <;> simp [readsPr, h]

/-- CA13: the caller fact `a.*/∅` at the entry `a.[rw-any]` does not read the deeper start `a.r.*/∅` (no PJ cell). -/
theorem ca13_unchanged (run2 : Bool) :
    readsPr run2 ⟨[], .any .rw, .flow⟩ ⟨[], .star [], .flow⟩ ⟨[0], .star, .flow⟩ = false := by
  cases run2 <;> decide

/-! ## 8. PR: the kind of the result -/

/-- The claim of the caller leaf on the PJ region: the STAR identity `x.q.*/E`, read at `x.q·first·rest` with
    `first ∉ E`, is `ro` on the caller instance. This is the MAY form `x.q.first·rest.[ro-any]` (`promotion_ro`). -/
theorem pr_may_form_ro (callerPremiseExcl callerExcl : List Nat) (first : Nat) (rest : Path)
    (hgrow : Sub callerPremiseExcl callerExcl) (hfirst : first ∉ callerExcl) :
    Kind.ro.Holds Whole (Inst callerPremiseExcl) (readConn (starConn callerExcl) (first :: rest)) :=
  promotion_ro callerPremiseExcl callerExcl first rest hgrow hfirst

/-- PR soundness, an `[ro-any]` row: an `ro` row of the PJ start read by the STAR caller fact above it gives `ro`
    (`call_ro` with `cover_above`). The same result comes from the MAY form (`cover_may`). -/
theorem pr_call_ro (rowInst : Region) (row : Conn) (callerPremiseExcl callerExcl : List Nat) (first : Nat)
    (rest : Path) (hrow : Kind.ro.Holds Whole rowInst row) (hgrow : Sub callerPremiseExcl callerExcl)
    (hfirst : first ∉ callerExcl) :
    Kind.ro.Holds Whole (Inst callerPremiseExcl) (compose row (readConn (starConn callerExcl) (first :: rest))) ∧
      (∀ middle, ∃ source, Inst callerPremiseExcl source ∧
        readConn (readConn (starConn callerExcl) (first :: rest)) [] middle source) :=
  ⟨call_ro rowInst _ row _ hrow (fun middle _ => cover_above callerPremiseExcl callerExcl first rest hgrow hfirst middle),
    cover_may _ _ [] (pr_may_form_ro callerPremiseExcl callerExcl first rest hgrow hfirst)⟩

/-- The flow of a move row `src.*/∅ → dst.*/∅`: `dst·target` holds `src·target`. -/
def moveConn : Conn := fun target source => source = target

/-- PR soundness, a row with a STAR target and no exclusion (`moveKind`): `ro`. -/
theorem pr_move_ro (callerPremiseExcl callerExcl : List Nat) (first : Nat) (rest : Path)
    (hgrow : Sub callerPremiseExcl callerExcl) (hfirst : first ∉ callerExcl) :
    Kind.ro.Holds Whole (Inst callerPremiseExcl) (compose moveConn (readConn (starConn callerExcl) (first :: rest))) :=
  (pr_call_ro (Inst []) moveConn callerPremiseExcl callerExcl first rest
    (fun target _ => ⟨target, admits_any target, rfl⟩) hgrow hfirst).1

/-- VECTOR: a move row with the exclusion `{2}` (`src.*/{2} → dst.*/{2}`) is not `ro` through PR: `dst.2` has no
    source. `moveKind` gives `rw` (`rowExcl ≠ ∅`). -/
theorem pr_move_excl_vector :
    ¬ Kind.ro.Holds Whole (Inst []) (compose (starConn [2]) (readConn (starConn []) [0])) := by
  intro h
  obtain ⟨_, _, middle, ⟨hsame, hadm⟩, _⟩ := h [2] trivial
  subst hsame
  exact hadm 2 rfl (List.Mem.head _)

/-- THE PR KIND: a STAR fact above a callee row premise with an admitted first accessor gets the kind of the MAY form
    `[ro-any]` read from above (`stepKind`, the `above` position). -/
theorem pr_kind_eq_may_form (premiseExcl : List Nat) (rowKind : Kind) (first : Nat) (calleeMust : Bool)
    (rowExcl excl : List Nat) (normal : Bool) (hfirst : first ∉ excl) :
    stepKind premiseExcl (.callRow rowKind (.above first) calleeMust rowExcl) (.star excl normal) =
      stepKind premiseExcl (.callRow rowKind (.above first) calleeMust rowExcl) (.may .ro) := by
  cases rowKind <;> simp [stepKind, callMay, hfirst]

/-- M5: an excluded first accessor gives no read (and no PJ start). -/
theorem pr_excluded_none (premiseExcl : List Nat) (rowKind : Kind) (first : Nat) (calleeMust : Bool)
    (rowExcl excl : List Nat) (normal : Bool) (hfirst : first ∈ excl) :
    stepKind premiseExcl (.callRow rowKind (.above first) calleeMust rowExcl) (.star excl normal) = none := by
  simp [stepKind, hfirst]

/-! ## 9. The hand-off: the exit and the NZ5c budget -/

/-- No IA4: the pair of a D row of a PJ start has the start as its exit, and every location of the exit is inside the
    old entry (F70: the restriction is an intersection). -/
theorem pj_exit_inside (run2 : Bool) (entry : Entry) (added : Added) (h : ea1 entry added = true)
    (start : Start) (hstart : start ∈ admissionsPj run2 entry added) :
    start.path = entry.path ∧ ∀ location, start.Locs location → entry.Region location := by
  refine ⟨?_, fun location hloc => (pj_locs_inside run2 entry added h start hstart location hloc).1⟩
  rw [pj_cell run2 entry added h] at hstart
  simp only [List.mem_singleton] at hstart
  rw [hstart]

/-- The NZ5c budget of an exit of counted depth `depth` (`Policy.c5Budget`). -/
def budget (fieldLimit depth : Nat) : Nat := if depth ≥ fieldLimit then fieldLimit else depth + 1

theorem budget_mono (fieldLimit d1 d2 : Nat) (h : d1 ≤ d2) : budget fieldLimit d1 ≤ budget fieldLimit d2 := by
  unfold budget
  split <;> split <;> omega

/-- The PJ exit `x.p` cuts deeper than the EA1 exit `x.q` (`q` a strict prefix of `p`) when `depth(q) + 1 < L`. -/
theorem pj_budget_gt (fieldLimit : Nat) (q : List Nat) (first : Nat) (rest : List Nat)
    (hq : q.length + 1 < fieldLimit) :
    budget fieldLimit q.length < budget fieldLimit (q ++ first :: rest).length := by
  unfold budget
  simp only [List.length_append, List.length_cons]
  split <;> split <;> omega

/-! ## 10. PO-E2-4 (any-kinds.md §4.2.2) with PJ -/

/-- The PO-E2-4 step with PJ: a TAINT added fact meets a FLOW entry at any position, and the FLOW starts of that entry
    cover or serve every common location (as `taint_added_flow_cover`, with PJ in place of EA1). -/
theorem taint_added_flow_cover_pj (run2 : Bool) (entry : Entry) (added : Added) (location : List Nat)
    (hflow : entry.mark = .flow) (hexempt : ¬ Exempt run2 entry added)
    (hadded : added.Locs location) (hregion : entry.Region location) :
    ∃ start ∈ admissionsPj run2 entry added, start.mark = .flow ∧ (start.Locs location ∨ Serves entry start) := by
  cases hea : ea1 entry added with
  | false =>
    rw [pj_off run2 entry added hea]
    exact taint_added_flow_cover run2 entry added location hflow hexempt hadded hregion
  | true =>
    have hmark : markSub entry.mark added.mark = true := by rw [hflow]; rfl
    have hside : ¬ FlowSide entry location := fun h => by
      have h1 := h.1
      rw [hflow] at h1
      cases h1
    obtain ⟨start, hstart, hcov⟩ := c2_contract_pj run2 entry added location hmark hexempt hadded hregion hside
    have hm : start.mark = .flow := by
      rw [pj_cell run2 entry added hea] at hstart
      simp only [List.mem_singleton] at hstart
      rw [hstart, hflow]
    exact ⟨start, hstart, hm, hcov⟩

/-- The E2V1 cell with PJ: a TAINT STAR added fact `x.q.*(markT)/excl` above a FLOW entry `x.q.first·rest` gets the
    FLOW start at the entry path (`x.q.first·rest.$` at an `[ro-any]` entry, `.*/∅` at a `[wo-any]` or `[rw-any]`
    entry). It holds the locations of the TAINT STAR start `x.q.*(markT)/∅` inside the entry region (or serves them, ES1);
    VECTOR: it does not hold the root `x.q` of that start, so the literal `covered(T)` of §4.2.2 holds only inside the
    entry. -/
theorem pj_covers_taint_star (run2 : Bool) (q : List Nat) (first : Nat) (rest : List Nat) (kind : Kind)
    (excl : List Nat) (hfirst : first ∉ excl) :
    admissionsPj run2 ⟨q ++ first :: rest, .any kind, .flow⟩ ⟨q, .star excl, .taint⟩ =
        [⟨q ++ first :: rest, pjTail (.any kind), .flow⟩] ∧
      admissionsCur run2 ⟨q ++ first :: rest, .any kind, .flow⟩ ⟨q, .star excl, .taint⟩ = [] ∧
      ¬ Start.Locs ⟨q ++ first :: rest, pjTail (.any kind), .flow⟩ q ∧ Start.Locs ⟨q, .star, .taint⟩ q := by
  have hea : ea1 ⟨q ++ first :: rest, .any kind, .flow⟩ ⟨q, .star excl, .taint⟩ = true :=
    (ea1_true_iff _ _).2 ⟨rfl, excl, first, rest, rfl, pos_above q first rest, hfirst⟩
  refine ⟨pj_cell run2 _ _ hea, ea1_current_none run2 _ _ hea, ?_, start_locs_root _⟩
  rintro ⟨r, hr, _⟩
  have hlen := congrArg List.length hr
  simp only [List.length_append, List.length_cons] at hlen
  omega

end ApSpec.PjPr

#print axioms ApSpec.PjPr.admissionsNew_of_not_ea1
#print axioms ApSpec.PjPr.taint_added_flow_cover_pj
#print axioms ApSpec.PjPr.pj_covers_taint_star
#print axioms ApSpec.PjPr.project_not_ea1
#print axioms ApSpec.PjPr.pj_at_entry_cell
#print axioms ApSpec.PjPr.pj_off
#print axioms ApSpec.PjPr.pj_cell
#print axioms ApSpec.PjPr.ea1_start
#print axioms ApSpec.PjPr.c2_contract_pj
#print axioms ApSpec.PjPr.pj_locs_inside
#print axioms ApSpec.PjPr.pj_locs_in_ea1
#print axioms ApSpec.PjPr.ea1_outside_entry
#print axioms ApSpec.PjPr.ea1_drops_exclusion
#print axioms ApSpec.PjPr.pj_current_none
#print axioms ApSpec.PjPr.pj_covered_by_current
#print axioms ApSpec.PjPr.em1_pj
#print axioms ApSpec.PjPr.em1_join_pj
#print axioms ApSpec.PjPr.base_start_mark
#print axioms ApSpec.PjPr.base_in_image
#print axioms ApSpec.PjPr.pj_in_image
#print axioms ApSpec.PjPr.pj_image_cur
#print axioms ApSpec.PjPr.pj_lookup
#print axioms ApSpec.PjPr.ea1_not_in_image_pj
#print axioms ApSpec.PjPr.emit_pj_readable
#print axioms ApSpec.PjPr.pr_needed
#print axioms ApSpec.PjPr.pr_elsewhere_current
#print axioms ApSpec.PjPr.ca13_unchanged
#print axioms ApSpec.PjPr.pr_may_form_ro
#print axioms ApSpec.PjPr.pr_call_ro
#print axioms ApSpec.PjPr.pr_move_ro
#print axioms ApSpec.PjPr.pr_move_excl_vector
#print axioms ApSpec.PjPr.pr_kind_eq_may_form
#print axioms ApSpec.PjPr.pr_excluded_none
#print axioms ApSpec.PjPr.pj_exit_inside
#print axioms ApSpec.PjPr.budget_mono
#print axioms ApSpec.PjPr.pj_budget_gt
