import ApSpec.FlowPublication
import ApSpec.PointDelivery

/-! A finite index for one endpoint. A number identifies each interned
premise. Position tests may ignore this number. Delta tests may not. -/

namespace ApSpec.FlowPublication.Index

open PointDelivery

structure Key where
  base : Nat
  path : List Nat
  token : Nat
  deriving DecidableEq, Repr

def reaches (p q : Key) := p.base == q.base && p.path.isPrefixOf q.path
def watch (writes : List Key) (k : Key) := writes.any fun i => reaches i k

theorem refl (p : Key) : reaches p p = true := by
  rw [reaches, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
  exact ⟨rfl, List.prefix_refl _⟩

theorem trans {p q r : Key} (a : reaches p q = true) (b : reaches q r = true) :
    reaches p r = true := by
  simp only [reaches, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at *
  exact ⟨a.1.trans b.1, a.2.trans b.2⟩

variable {S P H : Type}

/-- Each write can change the input premise and any same-base extension.
A step carries its own state transform. Several writes may use the same key. -/
structure Update (S : Type) where
  input : Key
  run : (Key → S) → Key → S
  localWrite : ∀ s k, reaches input k = false → run s k = s k

def finish (s : Key → S) (steps : List (Update S)) :=
  steps.foldl (fun state op => op.run state) s

/-- A provider of an unvisited key is also unvisited. -/
theorem provider {writes : List Key} {k q : Key}
    (h : watch writes k = false) (hq : reaches q k = true) : watch writes q = false := by
  simp only [watch, List.any_eq_false] at *
  exact fun i hi e => h i hi (trans e hq)

theorem unchanged (s : Key → S) (steps : List (Update S)) (k : Key)
    (h : watch (steps.map Update.input) k = false) : finish s steps k = s k := by
  induction steps generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, watch, List.any_cons, Bool.or_eq_false_iff] at h
    exact (ih (op.run s) h.2).trans (op.localWrite s k h.1)

/-- The eligible view reads the premise and its prefix providers only.
This is the interface obligation of retainedPart on FLOW. -/
def LocalRead (read : (Key → S) → View Key P H) : Prop :=
  ∀ s t k, (∀ q, reaches q k = true → s q = t q) → read s k = read t k

theorem frame (s : Key → S) (steps : List (Update S)) (read : (Key → S) → View Key P H)
    (hr : LocalRead read) :
    Frame (watch (steps.map Update.input)) (read s) (read (finish s steps)) := by
  intro k hk a ha
  rw [hr (finish s steps) s k (fun q hq => unchanged s steps q (provider hk hq))] at ha
  exact ha

/-- The extension directory is read before the first write. The list
includes all different initials at an equal position. -/
def Directory (old : List Key) (lookup : Key → List Key) : Prop :=
  ∀ i k, k ∈ lookup i ↔ k ∈ old ∧ reaches i k = true

def firstOnly (xs : List Key) := (unique xs.reverse).reverse

def visit (lookup : Key → List Key) (writes : List Key) :=
  firstOnly (writes.flatMap fun i => i :: lookup i)

theorem visit_nd (lookup : Key → List Key) (writes : List Key) :
    (visit lookup writes).Nodup := by
  unfold visit firstOnly List.Nodup
  rw [List.pairwise_reverse]
  exact List.Pairwise.imp (fun h => Ne.symm h) (unique_nodup _)

theorem visit_mem (old : List Key) (lookup : Key → List Key) (hd : Directory old lookup)
    (writes : List Key) (k : Key) :
    k ∈ visit lookup writes ↔ k ∈ writes ∨ k ∈ old ∧ watch writes k = true := by
  simp only [visit, firstOnly, List.mem_reverse, mem_unique, List.mem_flatMap, List.mem_cons,
    watch, List.any_eq_true]
  unfold Directory at hd
  simp only [hd]
  constructor
  · rintro ⟨i,hi,he | ⟨ho,hr⟩⟩
    · exact .inl (he.symm ▸ hi)
    · exact .inr ⟨ho,i,hi,hr⟩
  · rintro (hw | ⟨ho,i,hi,hr⟩)
    · exact ⟨k,hw,.inl rfl⟩
    · exact ⟨i,hi,.inr ⟨ho,hr⟩⟩

/-- The slow oracle also inspects every unrelated existing premise.
The extra order has no effect because those keys produce no packets. -/
def others (old writes : List Key) := old.filter fun k => !watch writes k
def order (old writes : List Key) (lookup : Key → List Key) :=
  visit lookup writes ++ others old writes

theorem visited (old : List Key) (lookup : Key → List Key) (hd : Directory old lookup)
    (writes : List Key) (k : Key) (hk : k ∈ visit lookup writes) : watch writes k = true := by
  rcases (visit_mem old lookup hd writes k).mp hk with h | h
  · exact List.any_eq_true.mpr ⟨k,h,refl k⟩
  · exact h.2

theorem order_nd (old writes : List Key) (lookup : Key → List Key) (hd : Directory old lookup)
    (ho : old.Nodup) : (order old writes lookup).Nodup := by
  refine List.nodup_append.mpr ⟨visit_nd lookup writes, ho.sublist List.filter_sublist, ?_⟩
  intro k hk j hj he
  subst j
  have hn := (List.mem_filter.mp hj).2
  simp [visited old lookup hd writes k hk] at hn

theorem order_mem (old writes : List Key) (lookup : Key → List Key) (hd : Directory old lookup)
    (k : Key) : k ∈ order old writes lookup ↔ k ∈ writes ∨ k ∈ old := by
  simp only [order, List.mem_append, visit_mem old lookup hd, others, List.mem_filter]
  cases watch writes k <;> simp

theorem filter_order (old writes : List Key) (lookup : Key → List Key)
    (hd : Directory old lookup) :
    (order old writes lookup).filter (watch writes) = visit lookup writes := by
  have keep := List.filter_eq_self.mpr (visited old lookup hd writes)
  have skip : (others old writes).filter (watch writes) = [] := by
    apply filter_none
    intro k hk e
    have hn := (List.mem_filter.mp hk).2
    simp [e] at hn
  rw [order, List.filter_append, keep, skip, List.append_nil]

/-- Rebuilding a descendant can change its rows or remove it. Only a
direct input can create a previously absent premise. -/
def OnlyInput (active : S → Bool) (steps : List (Update S)) : Prop :=
  ∀ op ∈ steps, ∀ s k, active (op.run s k) = true →
    k = op.input ∨ active (s k) = true

theorem support (active : S → Bool) (s : Key → S) (steps : List (Update S))
    (h : OnlyInput active steps) (k : Key) (hk : active (finish s steps k) = true) :
    k ∈ steps.map Update.input ∨ active (s k) = true := by
  induction steps generalizing s with
  | nil => exact .inr hk
  | cons op ops ih =>
    have tail : OnlyInput active ops := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rcases ih (op.run s) tail hk with late | early
    · exact .inl (List.mem_cons_of_mem _ late)
    · rcases h op (List.mem_cons_self ..) s k early with eq | ha
      · exact .inl (List.mem_cons.mpr (.inl eq))
      · exact .inr ha

variable [DecidableEq P] [DecidableEq H]

/-- The optimized output uses the directory and never constructs order. -/
def indexed (lookup : Key → List Key) (writes : List Key) (before final : View Key P H)
    (sent : List (Packet Key P H)) :=
  sent ++ extra (visit lookup writes) before final sent

theorem indexed_eq (s : Key → S) (steps : List (Update S)) (read : (Key → S) → View Key P H)
    (hr : LocalRead read) (old : List Key) (lookup : Key → List Key)
    (hd : Directory old lookup) (sent : List (Packet Key P H)) :
    let writes := steps.map Update.input
    indexed lookup writes (read s) (read (finish s steps)) sent =
      reference (order old writes lookup) (read s) (read (finish s steps)) sent := by
  intro writes
  rw [← sparse_eq _ _ _ _ _ (frame s steps read hr), sparse, filter_order old writes lookup hd]
  rfl

/-- Full result for one eligible final member. A member previously
available can still occur in the preserved stream. No new emission is
required for it. -/
theorem indexed_delivered (s : Key → S) (steps : List (Update S))
    (read : (Key → S) → View Key P H) (hr : LocalRead read)
    (active : S → Bool) (birth : OnlyInput active steps)
    (visible : ∀ t k a, a ∈ GroupingPublication.atoms (read t k) → active (t k) = true)
    (old : List Key) (nd : old.Nodup) (listed : ∀ k, active (s k) = true → k ∈ old)
    (lookup : Key → List Key) (hd : Directory old lookup)
    (sent : List (Packet Key P H)) (k : Key) (a : H × P)
    (ha : a ∈ GroupingPublication.atoms (read (finish s steps) k)) :
    a ∈ GroupingPublication.atoms (rowsAt k
      (indexed lookup (steps.map Update.input) (read s) (read (finish s steps)) sent)) ↔
      a ∈ GroupingPublication.atoms (rowsAt k sent) ∨ a ∉ GroupingPublication.atoms (read s k) := by
  have key := support active s steps birth k (visible _ _ a ha)
  have hk := (order_mem old (steps.map Update.input) lookup hd k).mpr
    (key.imp_right (listed k))
  rw [indexed_eq s steps read hr old lookup hd sent, delivered _ _ _ _ _ (order_nd _ _ _ hd nd) hk]
  simp only [ha, true_and]

/-- Exact number of premise comparisons saved. This cost excludes directory
visits, key deduplication, normalization, subtraction and delivery. -/
theorem comparisons (old writes : List Key) (lookup : Key → List Key) :
    (order old writes lookup).length =
      (visit lookup writes).length + (others old writes).length := List.length_append

theorem strict (old writes : List Key) (lookup : Key → List Key)
    (k : Key) (present : k ∈ old) (outside : watch writes k = false) :
    (visit lookup writes).length < (order old writes lookup).length := by
  have mem : k ∈ others old writes := List.mem_filter.mpr ⟨present, by simp [outside]⟩
  have pos := List.length_pos_of_mem mem
  rw [comparisons]
  omega

/-- For one write outside the old subtrees the directory returns no
extensions. The number of old premises is unrestricted. -/
theorem one_write (old : List Key) (lookup : Key → List Key)
    (hd : Directory old lookup) (i : Key)
    (disjoint : ∀ k ∈ old, reaches i k = false) :
    lookup i = [] ∧ visit lookup [i] = [i] ∧
    (order old [i] lookup).length = 1 + old.length := by
  have he : lookup i = [] := by
    apply nil_of_absent
    intro k hk
    obtain ⟨ho,hr⟩ := (hd i k).mp hk
    exact Bool.false_ne_true ((disjoint k ho).symm.trans hr)
  have hv : visit lookup [i] = [i] := by simp [visit, he, firstOnly, unique]
  have hu : others old [i] = old := by
    apply List.filter_eq_self.mpr
    intro k hk
    simp [watch, disjoint k hk]
  exact ⟨he,hv, by rw [comparisons, hv, hu]; rfl⟩

end ApSpec.FlowPublication.Index
