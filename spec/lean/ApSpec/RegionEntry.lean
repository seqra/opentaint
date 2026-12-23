import ApSpec.AnyKindsEmission
import ApSpec.PjPrOps

/-! # RT1: after run 2 a concrete STAR entry carries its whole region (spec/any-kinds.md §4.7)

  Before RT1 a STAR entry `x.p.*(T)` gave the start `x.p.$` at or above `x.p` and no start below it. The rest of the
  region was left to a FLOW pair of the same entry. An exact cleaner removes the mark `T` from that FLOW row. Then no
  start carries `T` below `x.p`.

  RT1: the entry gives the starts of an `[any]` entry, inside its own exclusion. Below the entry the start is at the first
  field only, so one entry gives at most two starts for each field; the next runs refine them.

  * `region_contract`: every location that the added fact and the entry share lies in the start.
  * `region_inside`: every location of the start lies in the entry.
  * `below_two`: below the entry one field has at most two starts.
  * `old_gap_below`, `old_gap_at`: the two cells before RT1 miss a shared location.
  * `emitRt`: the executable rule for the oracle; `emitRt_off`: every other entry keeps its starts.
-/

namespace ApSpec.RegionEntry

/-! ## 1. The contract -/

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

/-- VECTOR, before RT1: `T` at `x.0` meets the entry `x.*(T)`; there is no start (`scrubbed`, run 3). -/
theorem old_gap_below :
    Added.Locs ⟨[0], .exact, .taint⟩ [0] ∧ Entry.Region ⟨[], .star, .taint⟩ [0] ∧
      primaryCur false ⟨[], .star, .taint⟩ ⟨[0], .exact, .taint⟩ = none ∧
      regionStart ⟨[], .star, .taint⟩ ⟨[0], .exact, .taint⟩ = some ⟨[0], .exact, .taint⟩ := by
  refine ⟨⟨[], rfl, rfl⟩, ⟨[0], rfl, trivial⟩, ?_, ?_⟩ <;> decide

/-- VECTOR, before RT1: `x.[any](T)` meets the entry `x.*(T)`; the start `x.$` misses `x.0` (`stored`, run 4). -/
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

end Contract

/-! ## 2. The executable rule -/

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
end ApSpec.RegionEntry
