import ApSpec.ConclusionGrouping
import ApSpec.TreeCall
import ApSpec.TreeKinds

/-! Composition at a fixed downstream boundary. The view selects a complete continuation
context and decodes each atom with its protection class. A caller may also supply a fixed
leafwise prefix of the continuation. No theorem assumes that a Kotlin packet operation
already has that form. -/
namespace ApSpec.TreeRefinement

open ConclusionGrouping AnyKindsOps

def view {α : Type} (ctx : Context) (decode : Atom → List α) (ps : List Packet) : List (List α) :=
  ps.map fun p => if p.ctx = ctx then p.atoms.flatMap decode else []

theorem view_member {α : Type} (ctx : Context) (decode : Atom → List α) (ps : List Packet) (v : α) :
    v ∈ (view ctx decode ps).flatten ↔ ∃ a, (ctx, a) ∈ unpack ps ∧ v ∈ decode a := by
  simp only [view, List.mem_flatten, List.mem_map, mem_unpack]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hv⟩
    split at hv
    · rename_i h
      obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hv
      exact ⟨a, ⟨p, hp, h, ha⟩, hv⟩
    · contradiction
  · rintro ⟨a, ⟨p, hp, h, ha⟩, hv⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [if_pos h]
    exact List.mem_flatMap.mpr ⟨a, ha, hv⟩

theorem packed_view {α : Type} (ctx : Context) (decode : Atom → List α) (ps : List Packet) (v : α) :
    v ∈ (view ctx decode (packed ps)).flatten ↔ v ∈ (view ctx decode ps).flatten := by
  simp only [view_member, packed_membership]

/-- Relation indexed by the original leaf, even when two emissions share a key. -/
def links (call : TreeCall.Call) (packets : TreeCall.Packets Bool) :=
  (TreeCall.subscriptions call packets).flatMap fun leaf =>
    (TreeCall.installedKeys call leaf).map (fun key => (leaf, key))

theorem links_congr (call : TreeCall.Call) {xs ys : TreeCall.Packets Bool}
    (h : TreeCall.SameLeaves xs ys) (link : TreeCall.Leaf Bool × Pat) :
    link ∈ links call xs ↔ link ∈ links call ys := by
  simp only [links, List.mem_flatMap, (TreeCall.repartition call h).2.1]

def callInput (a : Atom) : List (TreeCall.Leaf Bool) := [⟨a.fact, a.isProtected⟩]
def kindInput (a : Atom) : List TreeKinds.Leaf := [⟨a.fact, a.isProtected⟩]

open TreeCall in
theorem group_call (ctx : Context) (ps : List Packet) (call : Call)
    (toCall : Atom → List (TreeCall.Leaf Bool) := callInput) :
    let x := view ctx toCall (packed ps)
    let y := view ctx toCall ps
    (∀ s, s ∈ starts call x ↔ s ∈ starts call y) ∧
    (∀ l, l ∈ links call x ↔ l ∈ links call y) ∧
    (∀ a, a ∈ subscriptions call x ↔ a ∈ subscriptions call y) ∧
    (∀ e, e ∈ savedEffects call x ↔ e ∈ savedEffects call y) ∧
    (∀ e, e ∈ liveEffects call x ↔ e ∈ liveEffects call y) := by
  have h : SameLeaves (view ctx toCall (packed ps)) (view ctx toCall ps) := packed_view ctx toCall ps
  have e := repartition call h
  exact ⟨e.1, links_congr call h, e.2⟩

open TreeKinds in
theorem group_kinds (c : Context) (ps : List ConclusionGrouping.Packet) (ctx : Ctx) (role : Role) (row : Row)
    (protect : RowProtection) (slot : Coordinate) (toRow : Atom → List Leaf := kindInput) :
    let x := view c toRow (packed ps)
    let y := view c toRow ps
    rawRowMap protect ctx role row x slot = rawRowMap protect ctx role row y slot ∧
    rowMap protect ctx role row x slot = rowMap protect ctx role row y slot ∧
    cutMap ctx.fieldLimit ctx.start ctx.run1 x slot = cutMap ctx.fieldLimit ctx.start ctx.run1 y slot := by
  have h : SameLeaves (view c toRow (packed ps)).flatten (view c toRow ps).flatten :=
    packed_view c toRow ps
  exact ⟨rawRowMap_congr protect ctx role row h slot, rowMap_congr protect ctx role row h slot,
    cutMap_congr _ _ _ h slot⟩

namespace Ex

open ConclusionGrouping.Ex (here field)
open AnyKindsOps.Ex (pS pE pA T pair row)
open TreeCall (Call starts subscriptions packetLiveEffects liveEffects)

/-- Two return-field alternatives at the next call. The root row can be produced
    independently. The specific entry admits the first sibling only. -/
def backward : Call :=
  let pol : Policy := ⟨6, 5, .B, Catalog.plain⟩
  let pairs := [pair (pS (.var 2) []) (pS (.var 3) []) .rw,
    pair (pA (.var 2) [.fld 0] none T) (pE (.var 3) [.fld 0] T) .rw]
  { policy := pol, callerPremise := pS (.var 1) [] [] T, callerLayer := .D, pairs := pairs,
    currentRows := PjPrOps.publishPj pol pairs (row (pE (.var 2) []) (pE (.var 3) []).n) }

def separate := view here callInput [field 0, field 1]
def together := view here callInput (packed [field 0, field 1])

def reply (i : Nat) : TreeCall.Effect Bool := .reply false (pA (.var 3) [.fld i] (some .ro) T).d

theorem sibling_call :
    separate.length = 2 ∧ together.length = 1 ∧
    starts backward separate = starts backward together ∧
    (subscriptions backward together).length = 1 ∧
    packetLiveEffects backward separate = [reply 0] ∧
    packetLiveEffects backward together = [reply 0, reply 1] ∧
    liveEffects backward separate = [reply 0] ∧ liveEffects backward together = [reply 0] := by
  decide

end Ex
end ApSpec.TreeRefinement
