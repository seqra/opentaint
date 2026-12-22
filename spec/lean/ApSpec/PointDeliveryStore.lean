import ApSpec.PointDelivery
import ApSpec.FocusedTaintGroup
import ApSpec.TreeImplementation

/-! Connect exact delivery to the existing focused store and typed collector.
The store instance projects all positions. Use it with one RW ANY header and
only ANY marks. The K rules in this model do not include cross-kind joins. -/

namespace ApSpec.PointDelivery.Store
open FocusedTaintGroup

abbrev Member := Path × Atom
abbrev Cell := Row Atom Hdr

def positions (rs : List Cell) := rs.flatMap Row.pos

/-- At most one visible row for the selected header. Its slot can change. -/
def visible (slot : Nat) (members : List Member) : List Cell :=
  if members = [] then [] else [⟨slot, hRW, members⟩]

theorem fresh_projection (i j : Nat) (v w : List Member) :
    positions (fresh K (visible i v) (visible j w)) = diff w v := by
  have de : diff w [] = w := by simp [diff]
  by_cases hw : w = []
  · subst w
    rfl
  by_cases hv : v = []
  · subst v
    simp [visible, hw, positions, fresh, de]
  simp [visible, hw, hv, positions, fresh, K, diff, rebuild, List.filterMap_cons]
  generalize List.filter (fun x => !decide (x ∈ v)) w = z
  by_cases hz : z = []
  · rw [if_pos hz, hz]
    rfl
  rw [if_neg hz]
  by_cases he : z = w <;> simp [he]

theorem rule_subset {rs out : List Cell} (fire : kRules rs = some out) :
    positions out ⊆ positions rs := by
  induction rs generalizing out with
  | nil => contradiction
  | cons r rs ih =>
    rw [kRules] at fire
    split at fire
    · rename_i s hs
      cases fire
      intro x hx
      simp only [positions, List.flatMap_cons, List.mem_append] at hx ⊢
      rcases hx with ((hr | ht) | he)
      · exact .inl hr
      · exact .inr (List.mem_flatMap.mpr ⟨s, List.mem_of_find?_eq_some hs, (List.mem_filter.mp ht).1⟩)
      · obtain ⟨t, hm, hv⟩ := List.mem_flatMap.mp he
        exact .inr (List.mem_flatMap.mpr ⟨t, (List.mem_filter.mp hm).1, hv⟩)
    · cases h : kRules rs with
      | none => simp [h] at fire
      | some ts =>
        rw [h] at fire
        cases fire
        intro x hx
        simp only [positions, List.flatMap_cons, List.mem_append] at hx ⊢
        exact hx.imp_right (fun ht => ih h ht)

theorem canon_subset (fuel : Nat) (focus : Path → Bool) (rs : List Cell) :
    positions (canon K focus fuel rs) ⊆ positions rs := by
  induction fuel generalizing focus rs with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [canon]
    split
    · rename_i ts fire
      exact (ih full ts).trans (rule_subset fire)
    · have hp : positions (pass K focus rs).1 ⊆ positions rs := by
        intro x hx
        obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hx
        obtain ⟨r, hr, _, hpos, _⟩ := pass_shrink laws_K focus rs t ht
        exact List.mem_flatMap.mpr ⟨r, hr, hpos x hm⟩
      dsimp only
      split
      · exact (ih focus _).trans hp
      · exact hp

def packet (atoms : List Member) : Cell := ⟨0, hRW, atoms⟩

def update (fuel : Nat) (rs : List Cell) (atoms : List Member) :=
  (call K true fuel rs (packet atoms)).1

theorem update_subset (fuel : Nat) (rs : List Cell) (atoms : List Member) :
    positions (update fuel rs atoms) ⊆ positions rs ++ atoms := by
  unfold update call
  split
  · exact List.subset_append_left _ _
  rename_i merged he
  apply (canon_subset _ _ _).trans
  unfold mergeIn at he
  split at he
  · rename_i r hr
    dsimp only at he
    split at he
    · contradiction
    · cases he
      intro x hx
      obtain ⟨_, hm, ht⟩ := List.mem_flatMap.mp hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      apply List.mem_append.mpr
      split at ht
      · rcases List.mem_append.mp ht with hv | hv
        · exact .inl (List.mem_flatMap.mpr ⟨r, List.mem_of_find?_eq_some hr, hv⟩)
        · exact .inr (List.mem_filter.mp hv).1
      · exact .inl (List.mem_flatMap.mpr ⟨s, hs, ht⟩)
  · cases he
    simp [positions, packet]

def steps (fuel : Nat) (rs : List Cell) : List (List Member) → List (Step Member)
  | [] => []
  | xs :: xss =>
    let next := update fuel rs xs
    ⟨xs, positions next⟩ :: steps fuel next xss

theorem selects (fuel : Nat) (rs : List Cell) (ps : List (List Member)) :
    Selects (positions rs) (steps fuel rs ps) := by
  induction ps generalizing rs with
  | nil => trivial
  | cons p ps ih => exact ⟨update_subset fuel rs p, ih _⟩

theorem raw_steps (fuel : Nat) (rs : List Cell) (ps : List (List Member)) :
    (steps fuel rs ps).flatMap Step.raw = ps.flatten := by
  induction ps generalizing rs with
  | nil => rfl
  | cons p ps ih => simp [steps, ih]

/-- No assumption about convergence, order or how the input is split is
needed for this projection. Fuel bounds only the old store computation. -/
theorem delivered (fuel : Nat) (ps : List (List Member)) (x : Member) :
    x ∈ (PointDelivery.run (steps fuel [] ps)).flatMap Delta.sent ↔ x ∈ ps.flatten := by
  rw [exact_delivery x (selects fuel [] ps), raw_steps]

end ApSpec.PointDelivery.Store

namespace ApSpec.PointDelivery

/-- A fixed list of destinations for the selected base. This is the projection
of each completed fan-out onto its (destination, member) obligations. -/
def route (targets : List Nat) (xs : List α) :=
  xs.flatMap fun x => targets.map fun t => (t, x)

theorem routed {α : Type} [DecidableEq α] (ts : List Nat) (ss : List (Step α))
    (done pending : List (Nat × α))
    (accounted : (done ++ pending).Perm (route ts ((run ss).flatMap Delta.sent)))
    (t : Nat) (x : α) :
    (t, x) ∈ done ∨ (t, x) ∈ pending ↔ t ∈ ts ∧ x ∈ required [] ss := by
  rw [← List.mem_append, accounted.mem_iff]
  rw [← support x ss, route, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hm⟩
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨hu, ha⟩
  · rintro ⟨ht, hx⟩
    exact ⟨x, hx, List.mem_map.mpr ⟨t, ht, rfl⟩⟩

theorem complete_one {α : Type} (job : Nat × α) (done pending all : List (Nat × α))
    (accounted : (done ++ job :: pending).Perm all) :
    ((done ++ [job]) ++ pending).Perm all := by
  simpa using accounted

/-- View the ordinary part as a packet, and the extra part as singletons.
An empty ordinary projection contributes no leaves. -/
def packets (ds : List (Delta α)) :=
  ds.flatMap fun d => d.ordinary :: d.extra.map (fun x => [x])

theorem flatten_packets (ds : List (Delta α)) :
    (packets ds).flatten = ds.flatMap Delta.sent := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have singles (xs : List α) : (xs.map (fun x => [x])).flatten = xs := by
      induction xs <;> simp_all only [List.map_nil, List.flatten_nil, List.map_cons,
        List.flatten_cons, List.cons_append, List.nil_append]
    unfold packets at ih ⊢
    simp [Delta.sent, singles, ih]

open ConclusionGrouping (Context Packet Atom)
open ConclusionGroupingImpl (Typed collect)
open TreeRefinement (view links)
open TreeCall (Call Leaf starts subscriptions savedEffects liveEffects)

/-- A fixed typed producer, then a point, then a fixed restricted call.
The two store traces may have different intermediate visible projections.
Both input views must select the same point key with the same decoder. -/
theorem through_point (ctx : Context) (ps : List Packet) (typed : ∀ p ∈ ps, Typed p)
    (decode : Atom → List (Leaf Bool)) (call : Call)
    (xs ys : List (Step (Leaf Bool))) (hx : Selects [] xs) (hy : Selects [] ys)
    (packed : ∀ x, x ∈ xs.flatMap Step.raw ↔ x ∈ (view ctx decode (collect ps).output).flatten)
    (direct : ∀ x, x ∈ ys.flatMap Step.raw ↔ x ∈ (view ctx decode ps).flatten) :
    let l := packets (run xs)
    let r := packets (run ys)
    (∀ k, k ∈ starts call l ↔ k ∈ starts call r) ∧
    (∀ k, k ∈ links call l ↔ k ∈ links call r) ∧
    (∀ a, a ∈ subscriptions call l ↔ a ∈ subscriptions call r) ∧
    (∀ e, e ∈ savedEffects call l ↔ e ∈ savedEffects call r) ∧
    (∀ e, e ∈ liveEffects call l ↔ e ∈ liveEffects call r) := by
  have same : TreeCall.SameLeaves (packets (run xs)) (packets (run ys)) := by
    intro x
    rw [flatten_packets, flatten_packets, exact_delivery x hx, exact_delivery x hy, packed, direct]
    exact TreeImplementation.collected_view ctx decode ps typed x
  have eq := TreeCall.repartition call same
  exact ⟨eq.1, TreeRefinement.links_congr call same, eq.2⟩

end ApSpec.PointDelivery
