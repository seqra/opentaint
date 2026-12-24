import ApSpec.AnyKindsEmission
import ApSpec.PjPrOps
import ApSpec.SubsumptionDelay
import ApSpec.MustCoverApply

/-! # ALTERNATIVE: the starts of a concrete STAR entry (RT1) and the hand-off cover of protected rows (HZ1-P)

  The first proposal for defect 1 had these two rules. spec/known-defect-fixes.md now repairs the FLOW row (§4,
  `FlowRootExclusion.lean`) and keeps these rules as a rejected alternative (§10.2). The engine does not have them.

  RT1 IS INCOMPLETE: it starts after run 2, but B2 has the same hole at the entry (`region_misses_run2`).

  THE HOLE. `AnyKindsEmission.c2_contract_new` says: each location that the added fact and the entry share lies in a
  start, or a `$` start at a STAR entry SERVES it. `Serves` is an assumption: the FLOW row of the same object carries
  the location. This is true for a value. For a concrete mark it is true only if the FLOW row keeps the mark. An exact
  reset of the mark (`RemoveMark(T, ret)`) removes the mark from the whole FLOW row, but from one location only.

  * §1 the hole and its repair, on a callee `ret = x; RemoveMark(T, ret.r)`: `current_loses` (witness),
    `current_serves_without_reset` (why it was not seen), `region_serves` (all paths, all resets).
  * §2 RT1: `region_contract`, `region_inside`, `region_eq_any` (RT1 is the CURRENT `[any]` entry rule inside the
    entry), `below_two`, `region_depth` (one new field for each run),
    `point_key_current` and `point_key_region` (the service key of the hand-off must change with the rule).
  * §3 the executable rule for the oracle: `emitRt`, `emitRt_off` (each other entry keeps its starts).
  * §4 a check on the operations of `SubsumptionDelay` with a STAR entry and no FLOW start (H3): `h3_star_case`
    (kernel) and the `#guard` checks (all cases): CURRENT loses, RT1 does not.
  * §5 HZ1-P: the cover of equal protection flags is an instance of the generic HZ (`hzp_covers`, `hzp_sub`,
    `hzp_same_class`), it adds covers only (`hzp_extends`), and it ends the repeated demand of the trace
    (`repeat_current`, `repeat_new`).

  Not modeled: marks other than the entry mark, more than one call, the field limit cut of the added fact, the rule of
  protection itself (`FlowBackedProtection`). The convergence of acyclic code is NOT proved here (spec §7).
-/

namespace ApSpec.StarEntry

/-! ## 2. RT1 (stated first: §1 uses it) -/

section Contract
open ApSpec.AnyKindsEmission

def startTail : ATail → STail
  | .exact => .exact
  | .star _ => .star
  | .any => .star
  | .must excl => .must excl

/-- Below the entry: the exact added position if it is the first field, otherwise the region of that field. -/
def belowTail : List Nat → ATail → STail
  | [], .exact => .exact
  | _, _ => .star

/-- The start of a concrete STAR entry after run 2. The `.star` case above the entry is the PJ projection. -/
def regionStart (entry : Entry) (added : Added) : Option Start :=
  if markSub entry.mark added.mark = false then none
  else
    match pos entry.path added.path with
    | .atEntry => some ⟨entry.path, startTail added.tail, entry.mark⟩
    | .above first _ =>
      match added.tail with
      | .exact => none
      | .any => some ⟨entry.path, .star, entry.mark⟩
      | .star excl => if first ∈ excl then none else some ⟨entry.path, .star, entry.mark⟩
      | .must excl => if first ∈ excl then none else some ⟨entry.path, .must [], entry.mark⟩
    | .below first rest => some ⟨entry.path ++ [first], belowTail rest added.tail, entry.mark⟩
    | .apart => none

theorem startTail_locs (path : List Nat) (tail : ATail) (mark mark' : Mk) (location : List Nat)
    (h : Added.Locs ⟨path, tail, mark'⟩ location) : Start.Locs ⟨path, startTail tail, mark⟩ location := by
  obtain ⟨rest, hloc, hrel⟩ := h
  refine ⟨rest, hloc, ?_⟩
  cases tail <;> simp_all [Added.LocsRel, Start.LocsRel, startTail]

/-- Every location that the added fact and the entry share lies in the start. -/
theorem region_contract (entry : Entry) (added : Added) (location : List Nat) (htail : entry.tail = .star)
    (hmark : markSub entry.mark added.mark = true) (hadded : added.Locs location) (hentry : entry.Region location) :
    ∃ start, regionStart entry added = some start ∧ start.Locs location := by
  obtain ⟨epath, etail, emark⟩ := entry
  obtain ⟨apath, atail, amark⟩ := added
  simp only at htail hmark
  subst htail
  have hadded' := hadded
  obtain ⟨ra, hla, hra⟩ := hadded
  obtain ⟨re, hle, _⟩ := hentry
  simp only at hla hle
  cases hp : pos epath apath with
  | atEntry =>
    have heq := pos_at_eq hp
    subst heq
    exact ⟨⟨apath, startTail atail, emark⟩, by simp [regionStart, hmark, hp], startTail_locs _ _ _ _ _ hadded'⟩
  | below first rest =>
    have heq := pos_below_eq hp
    subst heq
    refine ⟨⟨epath ++ [first], belowTail rest atail, emark⟩, by simp [regionStart, hmark, hp], rest ++ ra, ?_, ?_⟩
    · simp [hla]
    · cases rest <;> cases atail <;> simp_all [Added.LocsRel, Start.LocsRel, belowTail]
  | above first rest =>
    have heq := pos_above_eq hp
    subst heq
    have hrest : ra = first :: (rest ++ re) := by
      rw [hle] at hla
      simp only [List.append_assoc, List.cons_append] at hla
      exact (List.append_cancel_left hla).symm
    subst hrest
    cases atail with
    | exact => simp [Added.LocsRel] at hra
    | any => exact ⟨⟨apath ++ first :: rest, .star, emark⟩, by simp [regionStart, hmark, hp], ⟨re, hle, trivial⟩⟩
    | star excl =>
      have hfirst : first ∉ excl := (admits_cons_iff excl first _).1 hra
      exact ⟨⟨apath ++ first :: rest, .star, emark⟩, by simp [regionStart, hmark, hp, hfirst], ⟨re, hle, trivial⟩⟩
    | must excl =>
      have hfirst : first ∉ excl := (admits_cons_iff excl first _).1 hra
      exact ⟨⟨apath ++ first :: rest, .must [], emark⟩, by simp [regionStart, hmark, hp, hfirst], ⟨re, hle, admits_any re⟩⟩
  | apart => exact absurd (hla.symm.trans hle) (pos_apart hp ra re)

/-- Every location of the start lies in the entry. -/
theorem region_inside (entry : Entry) (added : Added) (start : Start) (location : List Nat) (htail : entry.tail = .star)
    (hstart : regionStart entry added = some start) (hloc : start.Locs location) : entry.Region location := by
  obtain ⟨epath, etail, emark⟩ := entry
  obtain ⟨apath, atail, amark⟩ := added
  simp only at htail
  subst htail
  obtain ⟨rest, hl, _⟩ := hloc
  have hpath : ∃ more, start.path = epath ++ more := by
    simp only [regionStart] at hstart
    split at hstart
    · simp at hstart
    · split at hstart
      · simp only [Option.some.injEq] at hstart; subst hstart; exact ⟨[], by simp⟩
      · split at hstart
        · simp at hstart
        · simp only [Option.some.injEq] at hstart; subst hstart; exact ⟨[], by simp⟩
        · split at hstart
          · simp at hstart
          · simp only [Option.some.injEq] at hstart; subst hstart; exact ⟨[], by simp⟩
        · split at hstart
          · simp at hstart
          · simp only [Option.some.injEq] at hstart; subst hstart; exact ⟨[], by simp⟩
      · rename_i first more hp
        simp only [Option.some.injEq] at hstart; subst hstart
        exact ⟨[first], rfl⟩
      · simp at hstart
  obtain ⟨more, hm⟩ := hpath
  exact ⟨more ++ rest, by rw [hl, hm]; simp, trivial⟩

/-- VECTOR, CURRENT: `T` at `x.0` meets the entry `x.*(T)`; there is no start (`scrubbed`, run 3). -/
theorem old_gap_below :
    Added.Locs ⟨[0], .exact, .taint⟩ [0] ∧ Entry.Region ⟨[], .star, .taint⟩ [0] ∧
      primaryCur false ⟨[], .star, .taint⟩ ⟨[0], .exact, .taint⟩ = none ∧
      regionStart ⟨[], .star, .taint⟩ ⟨[0], .exact, .taint⟩ = some ⟨[0], .exact, .taint⟩ := by
  refine ⟨⟨[], rfl, rfl⟩, ⟨[0], rfl, trivial⟩, ?_, ?_⟩ <;> decide

/-- VECTOR, CURRENT: `x.[any](T)` meets the entry `x.*(T)`; the start `x.$` misses `x.0` (`stored`, run 4). -/
theorem old_gap_at :
    Added.Locs ⟨[], .any, .taint⟩ [0] ∧ Entry.Region ⟨[], .star, .taint⟩ [0] ∧
      primaryCur false ⟨[], .star, .taint⟩ ⟨[], .any, .taint⟩ = some ⟨[], .exact, .taint⟩ ∧
      ¬ Start.Locs ⟨[], .exact, .taint⟩ [0] ∧
      regionStart ⟨[], .star, .taint⟩ ⟨[], .any, .taint⟩ = some ⟨[], .star, .taint⟩ := by
  refine ⟨⟨[0], rfl, trivial⟩, ⟨[0], rfl, trivial⟩, by decide, ?_, by decide⟩
  rintro ⟨rest, hl, hrel⟩
  simp only [Start.LocsRel] at hrel
  subst hrel
  simp at hl

/-- One entry has at most two starts below it for one field: `x.p.f.$` and `x.p.f.*`. -/
theorem below_two (entry : Entry) (added : Added) (first : Nat) (rest : List Nat) (start : Start)
    (hp : pos entry.path added.path = .below first rest) (hstart : regionStart entry added = some start) :
    start = ⟨entry.path ++ [first], .exact, entry.mark⟩ ∨ start = ⟨entry.path ++ [first], .star, entry.mark⟩ := by
  simp only [regionStart, hp] at hstart
  split at hstart
  · simp at hstart
  · simp only [Option.some.injEq] at hstart
    subst hstart
    cases rest <;> cases added.tail <;> simp [belowTail]

/-- RT1 is the CURRENT rule of an `[any]` entry at the same path. The one difference: a STAR added fact strictly above the
    entry (there CURRENT makes the PJ start for each entry). -/
theorem region_eq_any (path : List Nat) (kind : ApSpec.AnyKinds.Kind) (added : Added)
    (habove : ∀ first rest excl, pos path added.path = .above first rest → added.tail ≠ .star excl) :
    regionStart ⟨path, .star, .taint⟩ added = primaryCur false ⟨path, .any kind, .taint⟩ added := by
  obtain ⟨apath, atail, amark⟩ := added
  cases hp : pos path apath with
  | atEntry => cases atail <;> cases amark <;> simp [regionStart, primaryCur, markSub, hp, startTail]
  | above first rest =>
    cases atail with
    | star excl => exact absurd rfl (habove first rest excl hp)
    | _ => cases amark <;> simp [regionStart, primaryCur, markSub, hp]
  | below first rest =>
    cases rest <;> cases atail <;> cases amark <;> simp [regionStart, primaryCur, markSub, hp, belowTail]
  | apart => cases amark <;> simp [regionStart, primaryCur, markSub, hp]

/-- THE SERVICE KEY (`HandoffServiceKeys.point`). CURRENT: a STAR entry and a `$` entry at one path give the same starts, so
    the hand-off keeps one of the two demand pairs. -/
theorem point_key_current (path : List Nat) (added : Added) :
    primaryCur false ⟨path, .star, .taint⟩ added = primaryCur false ⟨path, .exact, .taint⟩ added := by
  obtain ⟨apath, atail, amark⟩ := added
  cases hp : pos path apath <;> cases atail <;> cases amark <;> simp [primaryCur, markSub, hp]

/-- With RT1 the two entries differ, so one key for both would lose the starts of the STAR entry. -/
theorem point_key_region : regionStart ⟨[0], .star, .taint⟩ ⟨[0, 1], .exact, .taint⟩ = some ⟨[0, 1], .exact, .taint⟩ ∧
    primaryCur false ⟨[0], .exact, .taint⟩ ⟨[0, 1], .exact, .taint⟩ = none := by
  constructor <;> rfl

/-- One run adds at most one field below the entry. The demand of the next runs refines the start field by field. -/
theorem region_depth (entry : Entry) (added : Added) (start : Start) (hstart : regionStart entry added = some start) :
    start.path.length ≤ entry.path.length + 1 := by
  simp only [regionStart] at hstart
  split at hstart
  · simp at hstart
  · split at hstart
    · simp only [Option.some.injEq] at hstart; subst hstart; exact Nat.le_succ _
    · split at hstart
      · simp at hstart
      · simp only [Option.some.injEq] at hstart; subst hstart; exact Nat.le_succ _
      · split at hstart
        · simp at hstart
        · simp only [Option.some.injEq] at hstart; subst hstart; exact Nat.le_succ _
      · split at hstart
        · simp at hstart
        · simp only [Option.some.injEq] at hstart; subst hstart; exact Nat.le_succ _
    · simp only [Option.some.injEq] at hstart; subst hstart; simp
    · simp at hstart

/-! ## 1. The hole: a call with an exact reset -/

/-- The callee `ret = x; RemoveMark(T, ret.r)`. `none`: no reset. The FLOW row `x.* → ret.*` has one mark exclusion for all
    its locations. -/
structure Reset where
  at_ : Option (List Nat)

/-- `T` at `x.location` before the call is at `ret.location` after it. -/
def Reset.Keeps (callee : Reset) (location : List Nat) : Prop := callee.at_ ≠ some location

/-- The FLOW row carries `T` only if the callee has no reset. -/
def Reset.FlowCarries (callee : Reset) : Prop := callee.at_ = none

/-- A run carries `T` through the call at this location: by a row of a TAINT start, or by the FLOW row. -/
def Carried (callee : Reset) (start : Option Start) (location : List Nat) : Prop :=
  (∃ s, start = some s ∧ s.Locs location ∧ callee.Keeps location) ∨ callee.FlowCarries

/-- WITNESS (`rendered`, F3): the entry `x.f.*(T)`, the added fact `x.f.g.$(T)`, the reset at `ret`. The flow is real, and
    the CURRENT rule carries nothing. Fields: `f = 0`, `g = 1`. -/
theorem current_loses :
    Added.Locs ⟨[0, 1], .exact, .taint⟩ [0, 1] ∧ Entry.Region ⟨[0], .star, .taint⟩ [0, 1] ∧ Reset.Keeps ⟨some []⟩ [0, 1] ∧
      ¬ Carried ⟨some []⟩ (primaryCur false ⟨[0], .star, .taint⟩ ⟨[0, 1], .exact, .taint⟩) [0, 1] := by
  refine ⟨⟨[], rfl, rfl⟩, ⟨[1], rfl, trivial⟩, by simp [Reset.Keeps], ?_⟩
  rintro (⟨s, hs, _⟩ | h)
  · simp [primaryCur, markSub, pos] at hs
  · simp [Reset.FlowCarries] at h

/-- WITNESS at the entry (`stored`): the added fact `x.[any](T)`. The CURRENT start `x.$` misses `x.f`. -/
theorem current_loses_at :
    Added.Locs ⟨[], .any, .taint⟩ [0] ∧ Entry.Region ⟨[], .star, .taint⟩ [0] ∧ Reset.Keeps ⟨some []⟩ [0] ∧
      ¬ Carried ⟨some []⟩ (primaryCur false ⟨[], .star, .taint⟩ ⟨[], .any, .taint⟩) [0] := by
  refine ⟨⟨[0], rfl, trivial⟩, ⟨[0], rfl, trivial⟩, by simp [Reset.Keeps], ?_⟩
  rintro (⟨s, hs, ⟨rest, hl, hrel⟩, _⟩ | h)
  · simp [primaryCur, markSub, pos] at hs
    subst hs
    simp only [Start.LocsRel] at hrel
    subst hrel
    simp at hl
  · simp [Reset.FlowCarries] at h

/-- Why the hole was not seen: without a reset the FLOW row carries each location, with any start or with none. -/
theorem current_serves_without_reset (start : Option Start) (location : List Nat) : Carried ⟨none⟩ start location :=
  Or.inr rfl

/-- RT1 carries each kept location that the added fact and the entry share, for every reset. -/
theorem region_serves (callee : Reset) (entry : Entry) (added : Added) (location : List Nat) (htail : entry.tail = .star)
    (hmark : markSub entry.mark added.mark = true) (hadded : added.Locs location) (hentry : entry.Region location)
    (hkeeps : callee.Keeps location) : Carried callee (regionStart entry added) location := by
  obtain ⟨start, hs, hl⟩ := region_contract entry added location htail hmark hadded hentry
  exact Or.inl ⟨start, hs, hl, hkeeps⟩

end Contract

/-! ## 3. The executable rule -/

section Ops
open ApSpec.AnyKindsOps
open ApSpec.PjPrOps

/-- `ownsRegion(d)`. -/
def ownsRegion (policy : Policy) (d : Pat) : Bool := decide (policy.run > 2) && d.tail == .star && !d.mark.isStar

/-- `emit(d, a)` at a concrete STAR entry after run 2, with the guards of `emit` before the position test. -/
def emitRegion (policy : Policy) (demand actual : Pat) : Option Pat :=
  if !validDemand demand then none
  else
    let d := normalizeDemandFieldExclusion demand
    if d.base != actual.base || !markSub policy.cat d.mark actual.mark then none
    else if !policy.fitsBudget d || !policy.fitsBudget actual then none
    else
      let p := d.path
      let q := actual.path
      let at_ : Option (Path × Option Tail) :=
        if q == p then some (p, none)
        else if p.isPrefixOf q then
          if d.tailAdmits (q.drop p.length) then
            (firstFieldEnd d.base p q).map fun finish =>
              (q.take finish, some (if actual.tail == .exact && finish == q.length then .exact else .star))
          else none
        else if q.isPrefixOf p && actual.tail.isAny && actual.tailAdmits (p.drop q.length) then some (p, none)
        else none
      match at_ with
      | none => none
      | some (path, some tail) =>
        let value : Pat := ⟨d.base, path, tail, policy.boundMark d.mark actual.mark, []⟩
        if policy.legalInitial value then some value else none
      | some (path, none) =>
        let (tail, excl) : Tail × Excl := match actual.tail with
          | .exact => (.exact, [])
          | .star | .any _ => (.star, d.excl)
          | .must =>
            if policy.dir == .B then (.star, d.excl)
            else if q == p then (.must, d.excl ++ actual.excl.filter fun a => !d.excl.contains a)
            else (.must, d.excl)
        let value : Pat := ⟨d.base, path, tail, policy.boundMark d.mark actual.mark, excl⟩
        if policy.legalInitial value then some value else none

/-- C2 of one entry with RT1. An `[ro-any]` entry keeps the `$` start (ES2). EE1 needs a kind record and stays. -/
def emitRt (policy : Policy) (entry : Pat) (entryKind : ApSpec.AnyKinds.Kind) (added : Fact) : List Fact :=
  let d := entry.forget
  let a := added.toPat.forget
  if ownsRegion policy d then
    let a := if pjApplies policy d a then projectPat d a else a
    ((emitRegion policy d a).map fun start => ⟨start, admissionLayer start a added.layer⟩).toList
  else emitPj policy entry entryKind added

/-- `Policy.c2New` with `emitRt`. -/
def c2Rt (policy : Policy) (pairs : List Pair) (added : Fact) : List Fact :=
  let a := limit added policy.fieldLimit
  let carry := if policy.carries a then emitRt policy (carryEntryNew a.toPat) ApSpec.AnyKinds.Kind.rw a else []
  dedup ((entriesOf pairs).flatMap (fun entry => emitRt policy entry (entryKindOf pairs entry) a) ++ carry)

/-- Every entry other than a concrete STAR entry after run 2 keeps its starts. -/
theorem emitRt_off (policy : Policy) (entry : Pat) (entryKind : ApSpec.AnyKinds.Kind) (added : Fact)
    (h : ownsRegion policy entry.forget = false) : emitRt policy entry entryKind added = emitPj policy entry entryKind added := by
  simp [emitRt, h]

end Ops

/-! ## 4. H3 of `SubsumptionDelay` with a STAR entry

  `SubsumptionDelay.emitOf` takes `[rw-any]` entries only ("the widest entries"). So its checks never met the STAR cells.
  Here the only entry is `x.*(T)`, and no FLOW start carries `T`. The callee has no cleaner: the truth is `flowTruth`. -/

section H3
open ApSpec.AnyKindsOps ApSpec.AnyKindsOps.Ex ApSpec.SubsumptionInvariant ApSpec.SubsumptionDelay

def entryS : Pat := ⟨bX, [], .star, .conc mT, []⟩

def startsS (region : Bool) (rc : RunCtx) (c : Row) : List Fact :=
  if region then emitRt (policyOf rc) entryS .rw c.concl else ApSpec.PjPrOps.emitPj (policyOf rc) entryS .rw c.concl

/-- One caller fact, one flow of the callee: the rows of the starts cover the triples of the fact. `flowRow`: the callee
    also has the FLOW start `x.*`, so its rows carry `T`. -/
def soundS (region flowRow : Bool) (rc : RunCtx) (c : Row) (flow : Flow) : Bool :=
  let starts := startsS region rc c ++ (if flowRow then [startX] else [])
  let rows := starts.flatMap (rowsOf true rc [flow])
  noLoss rc.run1 (applyAll true rc [c] rows) (truthItems rc.run1 [c] [flow])

/-- The caller facts for `T`, and the flows without a cleaner. -/
def factsS (rc : RunCtx) : List Row := (factsR rc).filter fun c => c.concl.mark == .conc mT
def flowsS : List Flow := flowsU.filter fun flow => match flow with | .copy _ _ _ clean => !clean | .pass _ _ => true

/-- The number of the pairs (caller fact, flow) that lose a triple. -/
def failsS (region flowRow : Bool) (rc : RunCtx) : Nat :=
  ((factsS rc).map fun c => (flowsS.filter fun flow => !soundS region flowRow rc c flow).length).foldl (· + ·) 0

-- CHECKED (compiled evaluation at build time, not kernel theorems). Universe: 124 caller facts and 14 flows in a forward
-- run, 76 and 14 in a backward run.
#guard (factsS rcF).length == 124 && (factsS rcB).length == 76 && flowsS.length == 14
-- CURRENT without the FLOW row: 1,041 of 1,736 forward cases and 633 of 1,064 backward cases lose a triple.
#guard failsS false false rcF == 1041 && failsS false false rcB == 633
-- CURRENT with the FLOW row: no loss. So the missing FLOW row is the exact condition of the defect.
#guard failsS false true rcF == 0 && failsS false true rcB == 0
-- RT1: no loss with or without the FLOW row.
#guard failsS true false rcF == 0 && failsS true false rcB == 0
#guard failsS true true rcF == 0 && failsS true true rcB == 0

/-- One case in the kernel: the caller fact `x.f.$(T)` N and the callee `ret = x`. -/
def deepFact : Row := ⟨⟨.zero, [], .exact, .conc 0, []⟩, ⟨⟨bX, [fF], .exact, .conc mT, []⟩, .N⟩⟩

theorem h3_star_case : soundS false false rcF deepFact (.copy [] [] [] false) = false ∧
    soundS false true rcF deepFact (.copy [] [] [] false) = true ∧
    soundS true false rcF deepFact (.copy [] [] [] false) = true := by decide +kernel

/-- WITNESS: in B2 the fact `x.[any](T)` D at the entry `x.*(T)` still gives the start `x.$(T)` only. A reset in the callee then
    loses each field below `x`. The program is in spec/known-defect-fixes.md §10.2. -/
theorem region_misses_run2 :
    let policy : Policy := ⟨2, 1, .B, Catalog.plain⟩
    let added : Fact := ⟨⟨bX, [], .any (some .rw), .conc mT, []⟩, .D⟩
    emitRt policy entryS .rw added = [⟨⟨bX, [], .exact, .conc mT, []⟩, .D⟩] := by decide +kernel

/-! The cells of RT1: entry `x.f.*(T)/{h}`, run 3, field limit 4. Each line: the added fact, the CURRENT
    starts, the RT1 starts. -/

def cellFacts : List Fact :=
  let fact := fun path tail excl layer => (⟨⟨bX, path, tail, .conc mT, excl⟩, layer⟩ : Fact)
  [fact [fF] .exact [] .N, fact [fF] .star [] .D, fact [fF] (.any (some .rw)) [] .D, fact [fF] .must [fG] .N,
   fact [] (.any (some .rw)) [] .D, fact [] .must [] .N, fact [] .star [] .D, fact [] .exact [] .N,
   fact [fF, fG] .exact [] .N, fact [fF, fG] .must [] .N, fact [fF, fG, fF] .exact [] .N, fact [fF, fH] .exact [] .N]

def cellsOf (dir : Dir) : List (List Fact × List Fact) :=
  let policy : Policy := ⟨3, 4, dir, Catalog.plain⟩
  let entry : Pat := ⟨bX, [fF], .star, .conc mT, [fH]⟩
  cellFacts.map fun added => (ApSpec.PjPrOps.emitPj policy entry .rw added, emitRt policy entry .rw added)

def cellsExpected (dir : Dir) : List (List Fact × List Fact) :=
  let start := fun path tail excl layer => (⟨⟨bX, path, tail, .conc mT, excl⟩, layer⟩ : Fact)
  let point := fun layer => [start [fF] .exact [] layer]
  let region := [start [fF] .star [fH] .D]
  let must := fun excl => if dir == .B then region else [start [fF] .must excl .N]
  [(point .N, point .N), (point .D, region), (point .D, region), (point .N, must [fH, fG]),
   (point .D, region), (point .N, must [fH]), (point .D, region), ([], []),
   ([], [start [fF, fG] .exact [] .N]), ([], [start [fF, fG] .star [] .D]), ([], [start [fF, fG] .star [] .D]), ([], [])]

#guard cellsOf .F == cellsExpected .F
#guard cellsOf .B == cellsExpected .B

end H3

/-! ## 5. HZ1-P: the hand-off cover of equal protection flags -/

section Protected
open ApSpec.MustCoverApply
variable {α : Type} (xcov : α → α → Bool)

/-- A coordinate of a row and its protection flag (`nonSubsumable`). -/
abbrev Flagged (α : Type) := α × Bool

/-- CURRENT HZ1: neither side is protected. -/
def covCurrent (n d : Flagged α) : Bool := !n.2 && !d.2 && xcov n.1 d.1

/-- HZ1-P: both sides have the same flag. -/
def covEqual (n d : Flagged α) : Bool := (n.2 == d.2) && xcov n.1 d.1

/-- HZ1-P keeps each CURRENT cover. -/
theorem hzp_extends (n d : Flagged α) (h : covCurrent xcov n d = true) : covEqual xcov n d = true := by
  obtain ⟨n, np⟩ := n
  obtain ⟨d, dp⟩ := d
  cases np <;> cases dp <;> simp_all [covCurrent, covEqual]

/-- An unprotected row never covers a protected one, and the reverse. -/
theorem hzp_same_class (n d : Flagged α) (h : covEqual xcov n d = true) : n.2 = d.2 := by
  simp only [covEqual, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- The cover keeps the locations (P1): the hypothesis of the generic HZ for the flagged coordinates. -/
theorem hzp_sound {Loc : Type} (mem : α → Loc → Bool) (hsound : ∀ n d l, xcov n d = true → mem d l = true → mem n l = true)
    (n d : Flagged α) (l : Loc) (hc : covEqual xcov n d = true) (hl : mem d.1 l = true) : mem n.1 l = true := by
  simp only [covEqual, Bool.and_eq_true] at hc
  exact hsound n.1 d.1 l hc.2 hl

variable {P : Type} [DecidableEq P] (zero : P → Bool)

/-- NO NEW DEMAND. -/
theorem hzp_sub {rows : List (Row P (Flagged α))} {r : Row P (Flagged α)} {x : Flagged α}
    (hr : r ∈ hz (covEqual xcov) zero rows) (hx : x ∈ r.coords) :
    ∃ r0 ∈ rows, r0.normal = false ∧ r0.premise = r.premise ∧ x ∈ r0.coords := hz_sub _ zero hr hx

/-- COVERAGE: a DEMAND coordinate goes to the next run, or a NORMAL row of the same premise and the same flag covers it. -/
theorem hzp_covers {rows : List (Row P (Flagged α))} {r0 : Row P (Flagged α)} {x : Flagged α}
    (hr0 : r0 ∈ rows) (hd : r0.normal = false) (hx : x ∈ r0.coords) :
    (∃ r ∈ hz (covEqual xcov) zero rows, r.premise = r0.premise ∧ x ∈ r.coords) ∨
      (zero r0.premise = false ∧ ∃ n ∈ normalsOf rows r0.premise, n.2 = x.2 ∧ xcov n.1 x.1 = true) := by
  rcases hz_covers (covEqual xcov) zero hr0 hd hx with h | ⟨hz0, n, hn, hc⟩
  · exact Or.inl h
  · refine Or.inr ⟨hz0, n, hn, hzp_same_class xcov n x hc, ?_⟩
    simp only [covEqual, Bool.and_eq_true] at hc
    exact hc.2

/-- THE END OF A CHAIN: if a NORMAL row of the same premise and flag covers each DEMAND coordinate, and no premise is ZERO,
    the method gives no demand to the next run. -/
theorem hzp_ends {rows : List (Row P (Flagged α))} (hnz : ∀ r ∈ rows, zero r.premise = false)
    (hall : ∀ r ∈ rows, r.normal = false → ∀ x ∈ r.coords, ∃ n ∈ normalsOf rows r.premise, covEqual xcov n x = true) :
    hz (covEqual xcov) zero rows = [] := by
  cases hrows : hz (covEqual xcov) zero rows with
  | nil => rfl
  | cons r rest =>
    exfalso
    have hr : r ∈ hz (covEqual xcov) zero rows := hrows ▸ List.mem_cons_self
    have hmem := hr
    unfold hz at hmem
    obtain ⟨hmap, hne⟩ := List.mem_filter.mp hmem
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hr0, hd⟩ := List.mem_filter.mp hr0
    have hd' : r0.normal = false := by cases h : r0.normal with
      | false => rfl
      | true => rw [h] at hd; exact absurd hd (by decide)
    cases hc : (hzRow (covEqual xcov) zero rows r0).coords with
    | nil => rw [hc] at hne; exact Bool.noConfusion hne
    | cons x xs =>
      have hx : x ∈ (hzRow (covEqual xcov) zero rows r0).coords := hc ▸ List.mem_cons_self
      unfold hzRow at hx
      rw [hnz r0 hr0] at hx
      obtain ⟨hx0, hnot⟩ := (mem_remaining (covEqual xcov)).mp hx
      obtain ⟨n, hn, hcov⟩ := hall r0 hr0 hd' x hx0
      rw [(coveredBy_spec (covEqual xcov)).mpr ⟨n, hn, hcov⟩] at hnot
      exact absurd hnot (by decide)

/-- The rows of `mid` in F9 of the trace `wrapped` (F9, F11 and F13 are equal): the premise `x.[any-taint](T)`; `true` = protected. The coordinate 0 is
    `ret.c.[any-taint](T)`; it covers itself. -/
def midRows : List (Row Nat (Flagged Nat)) := [⟨1, true, [(0, true)]⟩, ⟨1, false, [(0, true)]⟩]

/-- CURRENT: `mid` gives the same DEMAND row to the next run. -/
theorem repeat_current : hz (covCurrent (· == ·)) (· == 0) midRows = [⟨1, false, [(0, true)]⟩] := rfl

/-- HZ1-P: no demand is left. -/
theorem repeat_new : hz (covEqual (· == ·)) (· == 0) midRows = [] := rfl

/-- An unprotected NORMAL row beside a protected DEMAND row: the demand stays with both rules. -/
theorem mixed_stays : hz (covEqual (· == ·)) (· == 0)
    [⟨1, true, [(0, false)]⟩, ⟨1, false, [((0 : Nat), true)]⟩] = [⟨1, false, [(0, true)]⟩] := rfl

end Protected
end ApSpec.StarEntry

#print axioms ApSpec.StarEntry.region_contract
#print axioms ApSpec.StarEntry.region_inside
#print axioms ApSpec.StarEntry.region_eq_any
#print axioms ApSpec.StarEntry.region_serves
#print axioms ApSpec.StarEntry.current_loses
#print axioms ApSpec.StarEntry.h3_star_case
#print axioms ApSpec.StarEntry.hzp_covers
#print axioms ApSpec.StarEntry.hzp_ends
#print axioms ApSpec.StarEntry.repeat_current
#print axioms ApSpec.StarEntry.repeat_new
#print axioms ApSpec.StarEntry.mixed_stays
#print axioms ApSpec.StarEntry.region_depth
#print axioms ApSpec.StarEntry.emitRt_off
#print axioms ApSpec.StarEntry.current_loses_at
#print axioms ApSpec.StarEntry.hzp_extends
#print axioms ApSpec.StarEntry.point_key_current
#print axioms ApSpec.StarEntry.point_key_region
