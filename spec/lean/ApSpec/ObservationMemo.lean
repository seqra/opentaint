/-
  ApSpec.ObservationMemo — rule L1-O of spec/next-iteration-l1-f1-o1.md (L1): a per-run memo of the
  loop observations that the loop output restriction makes (engine/MethodBlockRuntime.kt `observe`,
  engine/LoopRestrictionSession.kt `trial`, engine/LoopOutputRestriction.kt `restrictScalar`).

  Model. One enclosing scope, one loop and one original premise are fixed. Then:
    * `o : C → O` is the native observation of a candidate value `c` (`observer.observe`). The code
      reading is that it reads only frozen run inputs (demand views, saved records, NORMAL targets)
      and pure caches, so in one run it is a function of (scope, loop, original, value).
    * `oc : C → O` is the observation after a completed probe (`observeCompleted`, with the admission
      bundle of the probe). The code requires `oc = o` (the bundle is the same admissions).
    * `probe : O → C → Probe` is the early admission probe of a trial against a baseline.
      `ProbeSound`: a rejected probe means the observation is not the baseline.
    * The memo is a list of (candidate, observation) pairs. `observe` reads it and on a miss stores
      the fresh observation. `trial` reads it before the probe; on a hit it skips the probe and the
      observer (rule L1-O).
    * `restrictScalar`: one baseline observation of the raw value; an empty baseline drops the value;
      else the first cut (budgets 1 .. depth-1, the list `cuts`) whose trial gives the baseline;
      else the raw value.

  Theorems.
    * `trial_decides`: with a sound memo, a memo trial accepts a cut iff the native trial accepts it.
    * `restrict_eq`: with a sound memo, the memo restriction of a scalar is the native restriction,
       and the memo stays sound.
    * `run_eq`: for every sequence of scalars and clears, the results are the native results.
    * `probe_sound_needed`, `completed_agrees_needed`: the two obligations are real (without each,
       a memo hit can change a decision).

  Constructive: no classical axioms beyond `propext` (simp).
-/
import ApSpec.RestrictionMemo

namespace ApSpec.ObservationMemo

open ApSpec.RestrictionMemo (lookup lookup_sound)

set_option linter.unusedSectionVars false

/-- The result of the early admission probe (`LoopAdmissionProbe`). -/
inductive Probe where
  | rejected
  | complete
  | unsupported
  deriving DecidableEq

variable {C O : Type} [DecidableEq C] [DecidableEq O]
variable (o oc : C → O) (probe : O → C → Probe) (isEmpty : O → Bool)

/-- Every stored observation is the native observation of its candidate. -/
abbrev Sound (memo : List (C × O)) : Prop := ApSpec.RestrictionMemo.Sound o memo

/-- The code obligation of the probe: a rejected probe means a different observation. -/
def ProbeSound : Prop := ∀ b c, probe b c = .rejected → o c ≠ b

/-- The code obligation of the completed probe: its observation is the plain observation. -/
def CompletedAgrees : Prop := ∀ c, oc c = o c

/-! ### Native runtime -/

def nativeTrial (b : O) (c : C) : Option O :=
  match probe b c with
  | .rejected => none
  | .complete => some (oc c)
  | .unsupported => some (o c)

def firstNative (b : O) : List C → Option C
  | [] => none
  | c :: cs => if nativeTrial o oc probe b c = some b then some c else firstNative b cs

/-- `restrictScalar` of the native runtime: `none` drops the value. -/
def restrictNative (raw : C) (cuts : List C) : Option C :=
  if isEmpty (o raw) then none else some ((firstNative o oc probe (o raw) cuts).getD raw)

/-! ### Runtime with the memo -/

/-- `MethodBlockRuntime.observe` with the memo: a hit returns the stored value, a miss stores. -/
def observeM (memo : List (C × O)) (c : C) (fresh : O) : O × List (C × O) :=
  match lookup memo c with
  | some v => (v, memo)
  | none => (fresh, (c, fresh) :: memo)

/-- `LoopRestrictionSession.trial` with the memo read first (rule L1-O). -/
def trialM (memo : List (C × O)) (b : O) (c : C) : Option O × List (C × O) :=
  match lookup memo c with
  | some v => (some v, memo)
  | none =>
    match probe b c with
    | .rejected => (none, memo)
    | .complete => let r := observeM memo c (oc c); (some r.1, r.2)
    | .unsupported => let r := observeM memo c (o c); (some r.1, r.2)

def firstM (b : O) : List C → List (C × O) → Option C × List (C × O)
  | [], memo => (none, memo)
  | c :: cs, memo =>
    let r := trialM o oc probe memo b c
    if r.1 = some b then (some c, r.2) else firstM b cs r.2

def restrictM (memo : List (C × O)) (raw : C) (cuts : List C) : Option C × List (C × O) :=
  let base := observeM memo raw (o raw)
  if isEmpty base.1 then (none, base.2)
  else let r := firstM o oc probe base.1 cuts base.2; (some (r.1.getD raw), r.2)

/-! ### Lemmas -/

theorem observeM_eq (memo : List (C × O)) (h : Sound o memo) (c : C) :
    (observeM memo c (o c)).1 = o c := by
  unfold observeM
  cases hl : lookup memo c with
  | none => rfl
  | some v => exact lookup_sound o memo h c v hl

theorem observeM_sound (memo : List (C × O)) (h : Sound o memo) (c : C) :
    Sound o (observeM memo c (o c)).2 := by
  unfold observeM
  cases lookup memo c with
  | some v => exact h
  | none =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact h p hp

theorem trialM_sound (hc : CompletedAgrees o oc) (memo : List (C × O)) (h : Sound o memo)
    (b : O) (c : C) : Sound o (trialM o oc probe memo b c).2 := by
  unfold trialM
  cases lookup memo c with
  | some v => exact h
  | none =>
    cases probe b c with
    | rejected => exact h
    | complete => simp only; rw [hc c]; exact observeM_sound o memo h c
    | unsupported => exact observeM_sound o memo h c

/-- A memo trial accepts a cut iff the native trial accepts it. The memo may return an observation
    where the native trial returns `none` (a rejected probe); then neither accepts. -/
theorem trial_decides (hp : ProbeSound o probe) (hc : CompletedAgrees o oc)
    (memo : List (C × O)) (h : Sound o memo) (b : O) (c : C) :
    ((trialM o oc probe memo b c).1 = some b) ↔ (nativeTrial o oc probe b c = some b) := by
  unfold trialM nativeTrial
  cases hl : lookup memo c with
  | some v =>
    have hv : v = o c := lookup_sound o memo h c v hl
    subst hv
    cases hpr : probe b c with
    | rejected =>
      simp only [reduceCtorEq, iff_false, Option.some.injEq]
      exact hp b c hpr
    | complete => simp only [hc c]
    | unsupported => rfl
  | none =>
    cases hpr : probe b c with
    | rejected => rfl
    | complete =>
      simp only [Option.some.injEq]
      rw [hc c, observeM_eq o memo h c]
    | unsupported =>
      simp only [Option.some.injEq]
      rw [observeM_eq o memo h c]

theorem firstM_eq (hp : ProbeSound o probe) (hc : CompletedAgrees o oc) (b : O) (cuts : List C)
    (memo : List (C × O)) (h : Sound o memo) :
    (firstM o oc probe b cuts memo).1 = firstNative o oc probe b cuts ∧
      Sound o (firstM o oc probe b cuts memo).2 := by
  induction cuts generalizing memo with
  | nil => exact ⟨rfl, h⟩
  | cons c cs ih =>
    have hd := trial_decides o oc probe hp hc memo h b c
    have hs := trialM_sound o oc probe hc memo h b c
    simp only [firstM, firstNative]
    by_cases ht : (trialM o oc probe memo b c).1 = some b
    · rw [if_pos ht, if_pos (hd.mp ht)]
      exact ⟨rfl, hs⟩
    · have hn : ¬ nativeTrial o oc probe b c = some b := fun x => ht (hd.mpr x)
      rw [if_neg ht, if_neg hn]
      exact ih _ hs

/-- Rule L1-O is exact for one scalar: the memo restriction is the native restriction. -/
theorem restrict_eq (hp : ProbeSound o probe) (hc : CompletedAgrees o oc)
    (memo : List (C × O)) (h : Sound o memo) (raw : C) (cuts : List C) :
    (restrictM o oc probe isEmpty memo raw cuts).1 = restrictNative o oc probe isEmpty raw cuts ∧
      Sound o (restrictM o oc probe isEmpty memo raw cuts).2 := by
  have hb := observeM_eq o memo h raw
  have hbs := observeM_sound o memo h raw
  unfold restrictM restrictNative
  simp only
  rw [hb]
  by_cases he : isEmpty (o raw) = true
  · simp only [he, if_true]
    exact ⟨trivial, hbs⟩
  · simp only [he]
    have hf := firstM_eq o oc probe hp hc (o raw) cuts _ hbs
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by rw [hf.1], hf.2⟩

/-! ### Runs -/

/-- The events of one method runtime in one run: a scalar restriction or a clear (release). -/
inductive Op (C : Type) where
  | scalar (raw : C) (cuts : List C)
  | clear

def runM : List (Op C) → List (C × O) → List (Option C)
  | [], _ => []
  | .clear :: ops, _ => runM ops []
  | .scalar raw cuts :: ops, memo =>
    (restrictM o oc probe isEmpty memo raw cuts).1 :: runM ops (restrictM o oc probe isEmpty memo raw cuts).2

def runNative : List (Op C) → List (Option C)
  | [] => []
  | .clear :: ops => runNative ops
  | .scalar raw cuts :: ops => restrictNative o oc probe isEmpty raw cuts :: runNative ops

theorem empty_sound : Sound o ([] : List (C × O)) := by
  intro p hp; cases hp

/-- Rule L1-O is exact: from a sound memo (the empty memo of a new runtime), every scalar gets the
    native restriction, whatever the order of the scalars and the clears. -/
theorem run_eq (hp : ProbeSound o probe) (hc : CompletedAgrees o oc) (ops : List (Op C))
    (memo : List (C × O)) (h : Sound o memo) :
    runM o oc probe isEmpty ops memo = runNative o oc probe isEmpty ops := by
  induction ops generalizing memo with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | clear => simp only [runM, runNative]; exact ih [] (empty_sound o)
    | scalar raw cuts =>
      have hr := restrict_eq o oc probe isEmpty hp hc memo h raw cuts
      simp only [runM, runNative]
      rw [hr.1, ih _ hr.2]

/-! ### The obligations are real -/

/-- Without `ProbeSound`, a memo hit accepts a cut that the native trial rejects. -/
theorem probe_sound_needed :
    (trialM (fun _ : Bool => true) (fun _ => true) (fun _ _ => Probe.rejected) [(false, true)] true false).1 =
        some true ∧
      nativeTrial (fun _ : Bool => true) (fun _ => true) (fun _ _ => Probe.rejected) true false ≠ some true := by
  constructor
  · rfl
  · intro h; cases h

/-- Without `CompletedAgrees`, a miss after a completed probe stores an observation that is not the
    plain observation, so the memo is no longer sound (a later baseline read can return it). -/
theorem completed_agrees_needed :
    (trialM (fun _ : Bool => true) (fun _ => false) (fun _ _ => Probe.complete) [] true false).2 =
        [(false, false)] ∧
      ¬ Sound (fun _ : Bool => true) [((false : Bool), (false : Bool))] := by
  constructor
  · rfl
  · intro h
    have := h (false, false) (List.mem_cons_self ..)
    cases this

end ApSpec.ObservationMemo
