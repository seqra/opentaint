/-
  ApSpec.HtpHandoff — rule HTP (MUST cover at the forward hand-off), spec htp-handoff-cover.md.

  The model is the hand-off level of the bidirectional driver. It does not model facts. It models:
    * the DEMAND target rows of one forward run (`Inst.rows`, sink-carrying rows `DemandSinkTarget`),
      the cover test H4 (`Inst.covered`), and the provenance links H6 (`Inst.derived`: a row and the
      row it was made from);
    * the provenance closure H7 as a concept (`Kept`: some uncovered row reaches the row) and as the
      executable saturation that the driver runs (`keptB`), with `keptB_iff : keptB I r = true ↔ Kept I r`;
    * the backward navigation (`Entered`: roots, then callees whose method has a handed-off target row
      or another entry pair), the seeds and the seed liveness H8 (`live`);
    * the report (`entries`: confirmed sinks, plus provisional sinks at a RUN_LIMIT end only).

  Main results.
    * `kept_closed`, `kept_least`: `Kept` is the least set that holds the uncovered rows and is closed
      under the provenance links (H7 is the concept, BFS is the optimization: `keptB_iff`).
    * `dropped_ancestor_dropped`: a row that derives (transitively) from a dropped row is dropped too;
      so every row above a dropped row is covered.
    * `seed_fires`: if a seed row of sink `s` has a derivation from a ROOT ZERO row and `s` is not
      confirmed, HTP keeps the seed and the backward run reaches its method. `lost_seed`: a seed that
      native fires and HTP does not fire belongs to a confirmed sink, or none of its rows has a ROOT
      ZERO derivation (an orphan).
    * `orphan0_not_entered` (case B0): native does not enter a root without a target row, so an orphan
      seed under it does not fire in native either. `orphan_lost` (counterexample, case B): an orphan
      seed that native fires because the root is entered through the row of another sink; HTP drops
      it; its sink is not confirmed.
    * `attack1_kept` (case C): the closure keeps the covered row of the reviewer attack;
      `attack1_lost_without_closure`: the first form drops it.
    * H7' (the anchored closure, a candidate): `droppedA_sub` (H7' drops fewer witness edges than H7),
      `anchored_lost_confirmed` (a seed that native fires and H7' does not fire belongs to a confirmed sink),
      `orphan_kept_anchored` (case B), `bprime_h7_not_entered` and `bprime_anchored` (case B': H7 does not
      enter m, H7' enters m and keeps the seed), `second_dropped_anchored` (case A: H7' drops the second route
      as H7 does).
    * `report_le`: if HTP ends at RUN_LIMIT only when native does, and its confirmed and reached sets
      are subsets of native's (hypothesis `Mono`, ASSUMED for the engine), each HTP entry is a native
      entry and each HTP confirmed entry is confirmed in native. `timeout_gain`: with a native TIMEOUT
      the hypothesis fails and HTP can have more entries (Stirling-PDF, spec case E).

  Constructive: no classical axioms (`#print axioms` at the end).
-/
namespace HtpHandoff

/-! ## Rows, cover and the provenance closure -/

/-- One forward hand-off. `rows`: the DemandSinkTarget rows (method, scope, premise, sink) that the
closure inspects (`TargetProvenance.dropped` candidates). `covered`: rule H4. `derived`: rule H6,
`(row, source)` means `row` (a caller or enclosing row) was made from `source`. -/
structure Inst where
  rows    : List Nat
  covered : Nat → Bool
  derived : List (Nat × Nat)

/-- `Reach I u r`: `r` is `u`, or a source of a row that `u` reaches (sources inside `rows`). -/
inductive Reach (I : Inst) : Nat → Nat → Prop
  | refl (u : Nat) : Reach I u u
  | step {u c s : Nat} : Reach I u c → (c, s) ∈ I.derived → s ∈ I.rows → Reach I u s

theorem Reach.trans {I : Inst} {u c r : Nat} (h1 : Reach I u c) (h2 : Reach I c r) : Reach I u r := by
  induction h2 with
  | refl => exact h1
  | step _ hd hs ih => exact Reach.step ih hd hs

/-- Rule H7, the concept: a row stays when an uncovered row reaches it (itself included). -/
def Kept (I : Inst) (r : Nat) : Prop := ∃ u, u ∈ I.rows ∧ I.covered u = false ∧ Reach I u r

/-- A row leaves the hand-off when it is covered and not kept back. -/
def Dropped (I : Inst) (r : Nat) : Prop := r ∈ I.rows ∧ I.covered r = true ∧ ¬ Kept I r

theorem reach_mem {I : Inst} {u r : Nat} (hu : u ∈ I.rows) (h : Reach I u r) : r ∈ I.rows := by
  cases h with
  | refl => exact hu
  | step _ _ hs => exact hs

theorem kept_mem {I : Inst} {r : Nat} (h : Kept I r) : r ∈ I.rows := by
  obtain ⟨u, hu, _, hr⟩ := h; exact reach_mem hu hr

theorem uncovered_kept {I : Inst} {r : Nat} (hr : r ∈ I.rows) (hc : I.covered r = false) : Kept I r :=
  ⟨r, hr, hc, Reach.refl r⟩

/-- H7 is closed under the provenance links: a source of a kept row is kept. -/
theorem kept_closed {I : Inst} {c s : Nat} (hc : Kept I c) (hd : (c, s) ∈ I.derived) (hs : s ∈ I.rows) :
    Kept I s := by
  obtain ⟨u, hu, hcov, hr⟩ := hc; exact ⟨u, hu, hcov, Reach.step hr hd hs⟩

/-- H7 is the least such set. -/
theorem kept_least {I : Inst} (S : Nat → Prop)
    (hinit : ∀ u, u ∈ I.rows → I.covered u = false → S u)
    (hclosed : ∀ c s, S c → (c, s) ∈ I.derived → s ∈ I.rows → S s) :
    ∀ r, Kept I r → S r := by
  intro r ⟨u, hu, hcov, hr⟩
  induction hr with
  | refl => exact hinit _ hu hcov
  | step _ hd hs ih => exact hclosed _ _ ih hd hs

/-- A row that derives (transitively) from a dropped row, that is a row above it, is dropped too: it
is not kept, so it is covered. -/
theorem dropped_ancestor_dropped {I : Inst} {u r : Nat} (hr : Dropped I r) (hu : u ∈ I.rows)
    (hur : Reach I u r) : Dropped I u := by
  obtain ⟨_, _, hnk⟩ := hr
  have hnku : ¬ Kept I u := fun ⟨w, hw, hwc, hwu⟩ => hnk ⟨w, hw, hwc, hwu.trans hur⟩
  refine ⟨hu, ?_, hnku⟩
  cases hcu : I.covered u with
  | true => rfl
  | false => exact absurd (uncovered_kept hu hcu) hnku

/-! ## The executable closure (the driver's saturation) -/

/-- The sources that the current set adds in one step. -/
def newSrc (I : Inst) (S : List Nat) : List Nat :=
  (I.derived.filter (fun e => decide (e.1 ∈ S) && decide (e.2 ∈ I.rows) && !decide (e.2 ∈ S))).map Prod.snd

def step (I : Inst) (S : List Nat) : List Nat := S ++ newSrc I S

def iter (I : Inst) : Nat → List Nat → List Nat
  | 0, S => S
  | n + 1, S => iter I n (step I S)

def init (I : Inst) : List Nat := I.rows.filter (fun r => !I.covered r)

def keptList (I : Inst) : List Nat := iter I (I.rows.length + 1) (init I)

def keptB (I : Inst) (r : Nat) : Bool := decide (r ∈ keptList I)

/-- The number of rows that the set does not hold yet. -/
def measure (I : Inst) (S : List Nat) : Nat := (I.rows.filter (fun r => !decide (r ∈ S))).length

theorem mem_newSrc {I : Inst} {S : List Nat} {s : Nat} :
    s ∈ newSrc I S ↔ ∃ c, (c, s) ∈ I.derived ∧ c ∈ S ∧ s ∈ I.rows ∧ s ∉ S := by
  simp only [newSrc, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨c, s'⟩, ⟨hd, ⟨hc, hs⟩, hn⟩, rfl⟩; exact ⟨c, hd, hc, hs, hn⟩
  · rintro ⟨c, hd, hc, hs, hn⟩; exact ⟨(c, s), ⟨hd, ⟨hc, hs⟩, hn⟩, rfl⟩

theorem step_sub {I : Inst} {S : List Nat} {x : Nat} (h : x ∈ S) : x ∈ step I S :=
  List.mem_append.mpr (Or.inl h)

theorem iter_sub {I : Inst} : ∀ (n : Nat) {S : List Nat} {x : Nat}, x ∈ S → x ∈ iter I n S
  | 0, _, _, h => h
  | n + 1, _, _, h => iter_sub n (step_sub h)

theorem step_fix {I : Inst} {S : List Nat} (h : newSrc I S = []) : step I S = S := by
  simp [step, h]

theorem iter_fix {I : Inst} {S : List Nat} (h : newSrc I S = []) : ∀ n, iter I n S = S
  | 0 => rfl
  | n + 1 => by simp only [iter, step_fix h]; exact iter_fix h n

theorem measure_le (I : Inst) (S : List Nat) : measure I S ≤ I.rows.length :=
  List.length_filter_le _ _

theorem measure_step_lt {I : Inst} {S : List Nat} (h : newSrc I S ≠ []) :
    measure I (step I S) < measure I S := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨c, _, _, hsr, hsn⟩ := mem_newSrc.mp hs
  have hss : s ∈ step I S := List.mem_append.mpr (Or.inr hs)
  unfold measure
  -- the filter for `step I S` is the filter for `S` filtered again
  have hsub : I.rows.filter (fun r => !decide (r ∈ step I S)) =
      (I.rows.filter (fun r => !decide (r ∈ S))).filter (fun r => !decide (r ∈ step I S)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x ∈ step I S
    · simp [hx]
    · have : x ∉ S := fun h' => hx (step_sub h')
      simp [hx, this]
  rw [hsub, List.length_filter_lt_length_iff_exists]
  exact ⟨s, List.mem_filter.mpr ⟨hsr, by simp [hsn]⟩, by simp [hss]⟩

theorem iter_progress {I : Inst} : ∀ (n : Nat) (S : List Nat),
    newSrc I (iter I n S) = [] ∨ measure I (iter I n S) + n ≤ measure I S
  | 0, S => Or.inr (by simp [iter])
  | n + 1, S => by
    by_cases h : newSrc I S = []
    · left; simp only [iter, step_fix h, iter_fix h n]; exact h
    · have hlt := measure_step_lt h
      rcases iter_progress n (step I S) with h' | h'
      · exact Or.inl h'
      · right; simp only [iter]; omega

theorem keptList_fix (I : Inst) : newSrc I (keptList I) = [] := by
  rcases iter_progress (I := I) (I.rows.length + 1) (init I) with h | h
  · exact h
  · have := measure_le I (init I); unfold keptList at *; omega

theorem iter_sound {I : Inst} : ∀ (n : Nat) (S : List Nat), (∀ x, x ∈ S → Kept I x) →
    ∀ x, x ∈ iter I n S → Kept I x
  | 0, _, h => h
  | n + 1, S, h => by
    apply iter_sound n (step I S)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · obtain ⟨c, hd, hc, hs, _⟩ := mem_newSrc.mp hx
      exact kept_closed (h c hc) hd hs

theorem init_kept {I : Inst} : ∀ x, x ∈ init I → Kept I x := by
  intro x hx
  obtain ⟨hr, hc⟩ := List.mem_filter.mp hx
  exact uncovered_kept hr (by simpa using hc)

/-- The executable closure computes the concept. -/
theorem keptB_iff (I : Inst) (r : Nat) : keptB I r = true ↔ Kept I r := by
  unfold keptB; rw [decide_eq_true_eq]
  constructor
  · exact iter_sound _ _ init_kept r
  · apply kept_least (fun x => x ∈ keptList I)
    · intro u hu hc; exact iter_sub _ (List.mem_filter.mpr ⟨hu, by simp [hc]⟩)
    · intro c s hc hd hs
      by_cases hn : s ∈ keptList I
      · exact hn
      · have : s ∈ newSrc I (keptList I) := mem_newSrc.mpr ⟨c, hd, hc, hs, hn⟩
        rw [keptList_fix] at this; cases this

instance (I : Inst) (r : Nat) : Decidable (Kept I r) :=
  decidable_of_iff _ (keptB_iff I r)

/-! ## Backward navigation and seeds -/

/-- The backward run (`RunManager.startRoots`, `DemandStore.initials` for a `Reach` start): a method is
admitted when it has a handed-off target row (`H`) or another entry pair (`other`: ZERO entries of summary
rows, which H1 never removes). A root is entered when it is admitted; a callee (or block scope) is entered
from an entered caller when it is admitted. -/
structure Nav where
  roots : List Nat
  calls : List (Nat × Nat)
  other : Nat → Bool
  owner : Nat → Nat

def Admitted (N : Nav) (H : Nat → Prop) (n : Nat) : Prop := N.other n = true ∨ ∃ r, H r ∧ N.owner r = n

inductive Entered (N : Nav) (H : Nat → Prop) : Nat → Prop
  | root {m : Nat} : m ∈ N.roots → Admitted N H m → Entered N H m
  | call {m n : Nat} : Entered N H m → (m, n) ∈ N.calls → Admitted N H n → Entered N H n

theorem admitted_mono {N : Nav} {H H' : Nat → Prop} (hsub : ∀ r, H r → H' r) {n : Nat}
    (h : Admitted N H n) : Admitted N H' n := by
  rcases h with h | ⟨r, hr, hown⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hsub r hr, hown⟩

theorem entered_mono {N : Nav} {H H' : Nat → Prop} (hsub : ∀ r, H r → H' r) {m : Nat}
    (h : Entered N H m) : Entered N H' m := by
  induction h with
  | root hm ha => exact Entered.root hm (admitted_mono hsub ha)
  | call _ hc ha ih => exact Entered.call ih hc (admitted_mono hsub ha)

/-- A sink seed: its method, its sink and the target rows of its DEMAND witness edges (H8).
`recorded = false`: a seed without a recorded sink (always live). -/
structure Seed where
  method   : Nat
  sink     : Nat
  rows     : List Nat
  recorded : Bool

/-- H8 with H5 and H7: a witness edge is covered when its own row is covered and not kept back. -/
def live (I : Inst) (σ : Seed) : Prop :=
  σ.recorded = false ∨ ∃ r, r ∈ σ.rows ∧ ¬ (I.covered r = true ∧ ¬ Kept I r)

/-- The structure that the code gives (VERIFIED in the spec, §2). -/
structure Wf (I : Inst) (N : Nav) (sink : Nat → Nat) (rootZero : Nat → Bool) (confirmed : List Nat) : Prop where
  /-- a derived row keeps the sink id (rows are per sink) -/
  derived_sink : ∀ c s, (c, s) ∈ I.derived → sink c = sink s
  /-- a derived row is made at a call site (or a block link) of its owner -/
  derived_call : ∀ c s, (c, s) ∈ I.derived → (N.owner c, N.owner s) ∈ N.calls
  /-- a ROOT ZERO row is a row of a root -/
  root_owner : ∀ u, rootZero u = true → N.owner u ∈ N.roots
  /-- `Report.prepare`: a NormalTarget under ZERO at a root is a confirmed entry; H4 covers a ROOT
  ZERO row only with such a NormalTarget of the same sink -/
  cover_report : ∀ u, I.covered u = true → rootZero u = true → sink u ∈ confirmed

def SeedWf (N : Nav) (sink : Nat → Nat) (σ : Seed) : Prop :=
  ∀ r, r ∈ σ.rows → sink r = σ.sink ∧ N.owner r = σ.method

theorem reach_sink {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool} {conf : List Nat}
    (w : Wf I N sink rootZero conf) {u r : Nat} (h : Reach I u r) : sink u = sink r := by
  induction h with
  | refl => rfl
  | step _ hd _ ih => exact ih.trans (w.derived_sink _ _ hd)

/-- The backward run reaches each row that a kept ROOT ZERO row reaches, in the HTP hand-off. -/
theorem entered_chain {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool} {conf : List Nat}
    (w : Wf I N sink rootZero conf) (H : Nat → Prop) (hH : ∀ r, Kept I r → H r)
    {u : Nat} (hu : u ∈ I.rows) (huc : I.covered u = false) (hz : rootZero u = true) :
    ∀ {x : Nat}, Reach I u x → Entered N H (N.owner x) := by
  intro x hx
  induction hx with
  | refl => exact Entered.root (w.root_owner _ hz) (Or.inr ⟨u, hH _ (uncovered_kept hu huc), rfl⟩)
  | step hr hd hs ih =>
    exact Entered.call ih (w.derived_call _ _ hd) (Or.inr ⟨_, hH _ ⟨u, hu, huc, Reach.step hr hd hs⟩, rfl⟩)

/-- Sink-level preservation. A seed row of an unconfirmed sink with a ROOT ZERO derivation: HTP keeps
the seed (H8) and the backward run enters its method. -/
theorem seed_fires {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool} {conf : List Nat}
    (w : Wf I N sink rootZero conf) (σ : Seed) (hσ : SeedWf N sink σ) (H : Nat → Prop)
    (hH : ∀ r, Kept I r → H r) (hnc : σ.sink ∉ conf)
    {r u : Nat} (hr : r ∈ σ.rows) (hu : u ∈ I.rows) (hz : rootZero u = true) (hur : Reach I u r) :
    live I σ ∧ Entered N H σ.method := by
  have hsink : sink u = σ.sink := (reach_sink w hur).trans (hσ r hr).1
  have huc : I.covered u = false := by
    cases hc : I.covered u with
    | false => rfl
    | true => exact absurd (hsink ▸ w.cover_report u hc hz) hnc
  have hk : Kept I r := ⟨u, hu, huc, hur⟩
  refine ⟨Or.inr ⟨r, hr, fun ⟨_, hn⟩ => hn hk⟩, ?_⟩
  have := entered_chain w H hH hu huc hz hur
  rwa [(hσ r hr).2] at this

/-- A seed that HTP does not fire belongs to a confirmed sink, or none of its rows has a ROOT ZERO
derivation (an orphan seed). -/
theorem lost_seed {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool} {conf : List Nat}
    (w : Wf I N sink rootZero conf) (σ : Seed) (hσ : SeedWf N sink σ) (H : Nat → Prop)
    (hH : ∀ r, Kept I r → H r) (hlost : ¬ (live I σ ∧ Entered N H σ.method)) :
    σ.sink ∈ conf ∨ ∀ r, r ∈ σ.rows → ∀ u, u ∈ I.rows → rootZero u = true → ¬ Reach I u r := by
  by_cases hc : σ.sink ∈ conf
  · exact Or.inl hc
  · exact Or.inr fun r hr u hu hz hur => hlost (seed_fires w σ hσ H hH hc hr hu hz hur)

/-! ## HTP-Z: no cover of a ZERO-premise row

The prototype mode `mustCoverZero=skip`: H1 and H4 do not cover a row with the ZERO premise. In the model:
no ROOT ZERO row is covered. -/

/-- HTP-Z keeps every seed with a ROOT ZERO derivation, confirmed sink or not. -/
theorem seed_fires_zero {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool} {conf : List Nat}
    (w : Wf I N sink rootZero conf) (hz0 : ∀ u, rootZero u = true → I.covered u = false)
    (σ : Seed) (hσ : SeedWf N sink σ) (H : Nat → Prop) (hH : ∀ r, Kept I r → H r)
    {r u : Nat} (hr : r ∈ σ.rows) (hu : u ∈ I.rows) (hz : rootZero u = true) (hur : Reach I u r) :
    live I σ ∧ Entered N H σ.method := by
  have huc := hz0 u hz
  have hk : Kept I r := ⟨u, hu, huc, hur⟩
  refine ⟨Or.inr ⟨r, hr, fun ⟨_, hn⟩ => hn hk⟩, ?_⟩
  have := entered_chain w H hH hu huc hz hur
  rwa [(hσ r hr).2] at this

/-- HTP-Z loses only orphan seeds: no row of a lost seed has a ROOT ZERO derivation. -/
theorem lost_seed_zero {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool} {conf : List Nat}
    (w : Wf I N sink rootZero conf) (hz0 : ∀ u, rootZero u = true → I.covered u = false)
    (σ : Seed) (hσ : SeedWf N sink σ) (H : Nat → Prop) (hH : ∀ r, Kept I r → H r)
    (hlost : ¬ (live I σ ∧ Entered N H σ.method)) :
    ∀ r, r ∈ σ.rows → ∀ u, u ∈ I.rows → rootZero u = true → ¬ Reach I u r :=
  fun _ hr _ hu hz hur => hlost (seed_fires_zero w hz0 σ hσ H hH hr hu hz hur)

/-! ## Instances: case B (orphan, lost) and case C (reviewer attack 1, kept) -/

/-- Case B0: m (method 7) has one DEMAND row 1 of sink 5, covered by the ND NORMAL row (H4), made
from no other row and with no row made from it. The root 0 has no target row, so native does not enter
the root and does not fire the seed either: no difference. -/
def orphan0I : Inst := { rows := [1], covered := fun r => r == 1, derived := [] }
def orphan0N : Nav := { roots := [0], calls := [(0, 7)], other := fun _ => false, owner := fun r => if r == 1 then 7 else 0 }

theorem orphan0_not_entered : ¬ Entered orphan0N (fun r => r ∈ orphan0I.rows) 0 := by
  intro h
  cases h with
  | root _ ha =>
    rcases ha with ha | ⟨r, hr, hown⟩
    · cases ha
    · have : r = 1 := by simpa [orphan0I] using hr
      subst this; cases hown
  | call _ hc _ => simp [orphan0N] at hc

/-- Case B: as B0, and the root has the uncovered row 2 of another sink 6 (a DEMAND witness at the
root that stays open). Native enters the root through row 2 and m through row 1 and fires the orphan
seed; HTP drops row 1 and the seed. Sink 5 is not confirmed. -/
def orphanI : Inst := { rows := [1, 2], covered := fun r => r == 1, derived := [] }
def orphanN : Nav := { roots := [0], calls := [(0, 7)], other := fun _ => false, owner := fun r => if r == 1 then 7 else 0 }
def orphanSeed : Seed := { method := 7, sink := 5, rows := [1], recorded := true }

theorem orphan_lost :
    Entered orphanN (fun r => r ∈ orphanI.rows) orphanSeed.method ∧ ¬ live orphanI orphanSeed := by
  refine ⟨Entered.call (Entered.root (by decide) (Or.inr ⟨2, by decide, rfl⟩)) (by decide)
    (Or.inr ⟨1, by decide, rfl⟩), ?_⟩
  rintro (h | ⟨r, hr, hn⟩)
  · cases h
  · have hr1 : r = 1 := by simpa [orphanSeed] using hr
    subst hr1
    exact hn ⟨rfl, fun hk => by
      have := (keptB_iff orphanI 1).mpr hk
      revert this; decide⟩

/-- Case C: m's covered row 1 joins at call site c3; the root row 2 (ZERO, not covered: the root has no
NormalTarget of the sink) is made from it. The closure keeps row 1 and its seed. -/
def attackI : Inst := { rows := [1, 2], covered := fun r => r == 1, derived := [(2, 1)] }
def attackSeed : Seed := { method := 7, sink := 5, rows := [1], recorded := true }

theorem attack1_kept : Kept attackI 1 ∧ live attackI attackSeed :=
  have hk : Kept attackI 1 := (keptB_iff attackI 1).mp (by decide)
  ⟨hk, Or.inr ⟨1, by decide, fun ⟨_, hn⟩ => hn hk⟩⟩

/-- The first prototype form, without H7: a witness edge is covered when its row is covered. -/
def liveNoClosure (I : Inst) (σ : Seed) : Prop := σ.recorded = false ∨ ∃ r, r ∈ σ.rows ∧ I.covered r = false

/-- Without H7 the attack seed is dropped (the sink was lost, design record §4.1). -/
theorem attack1_lost_without_closure : ¬ liveNoClosure attackI attackSeed := by
  rintro (h | ⟨r, hr, hc⟩)
  · cases h
  · have : r = 1 := by simpa [attackSeed] using hr
    subst this; cases hc

/-! ## The anchored closure H7' (candidate, spec §6)

H7' changes two things in H7. A covered witness edge stays covered only when a covered ROOT ZERO row (a
confirmed sink, `Wf.cover_report`) reaches its row; and every target row is handed off, so the backward run
enters the same methods as native (`Entered N (· ∈ I.rows)`). -/

/-- A row is anchored when a covered ROOT ZERO row reaches it. -/
def Anchored (I : Inst) (rootZero : Nat → Bool) (r : Nat) : Prop :=
  ∃ u, u ∈ I.rows ∧ rootZero u = true ∧ I.covered u = true ∧ Reach I u r

/-- H7': the witness edges of a row stay covered when the row is covered, not kept back and anchored. -/
def DroppedA (I : Inst) (rootZero : Nat → Bool) (r : Nat) : Prop :=
  I.covered r = true ∧ ¬ Kept I r ∧ Anchored I rootZero r

def liveA (I : Inst) (rootZero : Nat → Bool) (σ : Seed) : Prop :=
  σ.recorded = false ∨ ∃ r, r ∈ σ.rows ∧ ¬ DroppedA I rootZero r

/-- H7' drops fewer witness edges than H7. -/
theorem droppedA_sub {I : Inst} {rootZero : Nat → Bool} {r : Nat} (h : DroppedA I rootZero r) : Dropped I r := by
  obtain ⟨hc, hk, u, hu, _, _, hur⟩ := h
  exact ⟨reach_mem hu hur, hc, hk⟩

theorem live_liveA {I : Inst} {rootZero : Nat → Bool} {σ : Seed} (h : live I σ) : liveA I rootZero σ := by
  rcases h with h | ⟨r, hr, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hr, fun hd => hn ⟨hd.1, hd.2.1⟩⟩

theorem anchored_confirmed {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool} {conf : List Nat}
    (w : Wf I N sink rootZero conf) {r : Nat} (h : Anchored I rootZero r) : sink r ∈ conf := by
  obtain ⟨u, _, hz, hc, hur⟩ := h
  exact (reach_sink w hur) ▸ w.cover_report u hc hz

/-- H7' keeps every seed of an unconfirmed sink: a seed that native fires and H7' does not fire belongs to
a confirmed sink. The navigation is native (all rows handed off), so the seed fires when it is live. -/
theorem anchored_lost_confirmed {I : Inst} {N : Nav} {sink : Nat → Nat} {rootZero : Nat → Bool}
    {conf : List Nat} (w : Wf I N sink rootZero conf) (σ : Seed) (hσ : SeedWf N sink σ)
    (hne : σ.rows ≠ []) (hlost : ¬ liveA I rootZero σ) : σ.sink ∈ conf := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
  by_cases hc : σ.sink ∈ conf
  · exact hc
  · exact absurd (Or.inr ⟨r, hr, fun hd => hc ((hσ r hr).1 ▸ anchored_confirmed w hd.2.2)⟩) hlost

/-- Case B under H7': the orphan seed stays (row 2 of the open sink is not covered, so no anchor). -/
theorem orphan_kept_anchored : liveA orphanI (fun r => r == 2) orphanSeed :=
  Or.inr ⟨1, by decide, fun ⟨_, _, u, hu, hz, hc, _⟩ => by
    have : u = 1 ∨ u = 2 := by simpa [orphanI] using hu
    rcases this with rfl | rfl
    · cases hz
    · cases hc⟩

/-- Case B': as B, and row 2 (the root row of sink 6) is covered: sink 6 is confirmed. H7 hands off no
row, so the backward run does not enter the root and m; H7' hands off both rows, enters m and keeps the
orphan seed (row 1 is not anchored: no row reaches it). -/
def bprimeI : Inst := { rows := [1, 2], covered := fun _ => true, derived := [] }

theorem bprime_h7_not_entered : ¬ Entered orphanN (Kept bprimeI) 7 := by
  have hnk : ∀ r, ¬ Kept bprimeI r := fun r ⟨u, _, hc, _⟩ => by cases hc
  intro h
  cases h with
  | root hm _ => simp [orphanN] at hm
  | call hm _ ha =>
    rcases ha with ha | ⟨r, hr, _⟩
    · cases ha
    · exact hnk r hr

theorem bprime_anchored :
    Entered orphanN (fun r => r ∈ bprimeI.rows) orphanSeed.method ∧ liveA bprimeI (fun r => r == 2) orphanSeed := by
  refine ⟨Entered.call (Entered.root (by decide) (Or.inr ⟨2, by decide, rfl⟩)) (by decide)
    (Or.inr ⟨1, by decide, rfl⟩), Or.inr ⟨1, by decide, fun ⟨_, _, u, hu, hz, _, hur⟩ => ?_⟩⟩
  have : u = 1 ∨ u = 2 := by simpa [bprimeI] using hu
  rcases this with rfl | rfl
  · cases hz
  · cases hur with
    | step _ hd _ => simp [bprimeI] at hd

/-- Case A under H7': the covered ROOT ZERO row anchors itself, so its seed (the second route) is dropped
as in H7; the sink is confirmed. -/
def secondI : Inst := { rows := [1], covered := fun _ => true, derived := [] }
def secondSeed : Seed := { method := 0, sink := 5, rows := [1], recorded := true }

theorem second_dropped_anchored : ¬ liveA secondI (fun _ => true) secondSeed := by
  rintro (h | ⟨r, hr, hn⟩)
  · cases h
  · have : r = 1 := by simpa [secondSeed] using hr
    subst this
    have hnk : ¬ Kept secondI 1 := fun ⟨u, _, hc, _⟩ => by cases hc
    exact hn ⟨rfl, hnk, 1, by decide, rfl, rfl, Reach.refl 1⟩

/-- Case A under HTP-Z: the root row is not covered, so the second route keeps its seed. -/
theorem second_kept_zero : live { secondI with covered := fun _ => false } secondSeed :=
  Or.inr ⟨1, by decide, fun ⟨hc, _⟩ => by cases hc⟩

/-! ## The report -/

inductive End | noDemand | runLimit | timeout
  deriving DecidableEq

/-- `ReportBuilder.build`: confirmed entries (`false`), and at a RUN_LIMIT end the sinks of the last
forward run that are not confirmed (`true`, provisional). -/
def entries (e : End) (conf reached : List Nat) : List (Nat × Bool) :=
  conf.map (fun s => (s, false)) ++
    (if e = End.runLimit then (reached.filter (fun s => !decide (s ∈ conf))).map (fun s => (s, true)) else [])

/-- Report comparison under the engine hypothesis `Mono` (ASSUMED: a smaller hand-off gives subsets of
confirmed and reached sinks later, and HTP reaches RUN_LIMIT only when native does). Then every HTP
entry is a native entry, and an HTP confirmed entry is confirmed in native. -/
theorem report_le (eN eH : End) (confN reachN confH reachH : List Nat)
    (hconf : ∀ s, s ∈ confH → s ∈ confN) (hreach : ∀ s, s ∈ reachH → s ∈ reachN)
    (hend : eH = End.runLimit → eN = End.runLimit) :
    ∀ s p, (s, p) ∈ entries eH confH reachH →
      ∃ p', (s, p') ∈ entries eN confN reachN ∧ (p = false → p' = false) := by
  intro s p h
  simp only [entries, List.mem_append, List.mem_map, Prod.mk.injEq] at h
  rcases h with ⟨s', hs', rfl, rfl⟩ | h
  · exact ⟨false, by simp [entries, hconf s' hs'], fun _ => rfl⟩
  · by_cases he : eH = End.runLimit
    · simp only [he, if_true, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
      obtain ⟨s', ⟨hs', _⟩, rfl, rfl⟩ := h
      have hN := hend he
      by_cases hc : s' ∈ confN
      · exact ⟨false, by simp [entries, hc], fun _ => rfl⟩
      · exact ⟨true, by simp [entries, hN, hreach s' hs', hc], fun h => by cases h⟩
    · simp [he] at h

/-- Case E (Stirling-PDF): native times out with sinks 1, 2 reached and 1 confirmed; HTP ends at the
run limit with the same sets. HTP has the provisional entry 2, native has not: `hend` fails. -/
theorem timeout_gain :
    (2, true) ∈ entries End.runLimit [1] [1, 2] ∧ (2, true) ∉ entries End.timeout [1] [1, 2] := by
  decide

/-- Case B at the report level: native ends at RUN_LIMIT with the orphan sink 5 reached; HTP ends with
no demand. Native has the provisional entry, HTP has no entry. -/
theorem orphan_report :
    entries End.runLimit [] [5] = [(5, true)] ∧ entries End.noDemand [] [5] = [] := by
  decide

/-! ## The current run and the target kind (H2) -/

/-- H2 changes the target key: `DemandSinkTarget s` in place of `DemandTarget`. Two sinks of one
premise give two rows where native gave one, but the projection to entry pairs
(`projectTargetGuidance`: one `Target` pair per premise member) forgets the sink, so the hand-off
pairs are the same. -/
inductive Tgt | demand | demandSink (s : Nat)
  deriving DecidableEq

def project (rows : List (Nat × Tgt)) : List Nat := (rows.map Prod.fst).eraseDups

theorem project_forget (rows : List (Nat × Nat)) :
    project (rows.map fun (p, s) => (p, Tgt.demandSink s)) = project (rows.map fun (p, _) => (p, Tgt.demand)) := by
  simp [project, List.map_map, Function.comp_def]

end HtpHandoff

#print axioms HtpHandoff.keptB_iff
#print axioms HtpHandoff.seed_fires
#print axioms HtpHandoff.lost_seed
#print axioms HtpHandoff.orphan_lost
#print axioms HtpHandoff.attack1_kept
#print axioms HtpHandoff.attack1_lost_without_closure
#print axioms HtpHandoff.orphan0_not_entered
#print axioms HtpHandoff.entered_mono
#print axioms HtpHandoff.dropped_ancestor_dropped
#print axioms HtpHandoff.kept_least
#print axioms HtpHandoff.orphan_report
#print axioms HtpHandoff.project_forget
#print axioms HtpHandoff.droppedA_sub
#print axioms HtpHandoff.anchored_lost_confirmed
#print axioms HtpHandoff.orphan_kept_anchored
#print axioms HtpHandoff.bprime_h7_not_entered
#print axioms HtpHandoff.bprime_anchored
#print axioms HtpHandoff.second_dropped_anchored
#print axioms HtpHandoff.seed_fires_zero
#print axioms HtpHandoff.lost_seed_zero
#print axioms HtpHandoff.second_kept_zero
#print axioms HtpHandoff.report_le
#print axioms HtpHandoff.timeout_gain
