import ApSpec.FlowPublicationImpl

/-! FLOW projection of one owner. A write supplies arbitrary replacement
rows. The owner can rebuild an existing extension, but can create a group
only at the input. Reading a borrowed row can inspect all prefix groups. -/
namespace ApSpec.FlowPublication.Owner

open Index Impl Trie GroupingPublication

variable {H O : Type}

structure Write (H : Type) where
  input : Key
  replace : Stored H → Stored H

def active (rs : List (Payload H)) := !rs.isEmpty

def applyWrite (op : Write H) (s : Stored H) (k : Key) :=
  if k = op.input ∨ (reaches op.input k = true ∧ active (s k) = true)
  then op.replace s k else s k

def update (op : Write H) : Update (List (Payload H)) where
  input := op.input
  run := applyWrite op
  localWrite := by
    intro s k h
    apply if_neg
    rintro (rfl | ⟨eq,_⟩)
    · rw [Index.refl] at h
      contradiction
    · exact Bool.false_ne_true (h.symm.trans eq)

theorem birth (ops : List (Write H)) : OnlyInput active (ops.map update) := by
  intro u hu s k h
  obtain ⟨op,_,rfl⟩ := List.mem_map.mp hu
  by_cases e : k = op.input
  · exact .inl e
  right
  cases a : active (s k) with
  | true => rfl
  | false => simp [update, applyWrite, e, a] at h

def providers (s : Stored H) (k : Key) : Stored H :=
  fun q => if reaches q k then s q else []

abbrev Check (H : Type) := Key → Stored H → Payload H → Option (Payload H)

def eligible (check : Check H) (s : Stored H) : Stored H :=
  fun k => (s k).filterMap (check k (providers s k))

theorem local_read (check : Check H) : LocalRead (fun s => view (eligible check s)) := by
  intro s t k agree
  have eq : providers s k = providers t k := by
    funext q
    unfold providers
    by_cases h : reaches q k = true
    · rw [agree q h]
    · rw [if_neg h, if_neg h]
  simp only [view, eligible, eq, agree k (Index.refl k)]

theorem visible (check : Check H) (s : Stored H) (k : Key) (a : H × Path)
    (h : a ∈ atoms (view (eligible check s) k)) : active (s k) = true := by
  cases he : s k with
  | nil => simp [view, eligible, he, atoms] at h
  | cons _ _ => rfl

/-- Finite directory membership, independent of the order of the postings. -/
def Exact (s : Stored H) (keys : List Key) :=
  keys.Nodup ∧ ∀ k, k ∈ keys ↔ active (s k) = true

/-- Model the effect of posting the input and retiring empty groups.
The actual trie chooses its own traversal order. -/
def maintain (s : Stored H) (op : Write H) (keys : List Key) :=
  (Index.firstOnly (op.input :: keys)).filter fun k => active (applyWrite op s k)

theorem maintained (s : Stored H) (op : Write H) (keys : List Key) (h : Exact s keys) :
    Exact (applyWrite op s) (maintain s op keys) := by
  constructor
  · apply List.Nodup.sublist List.filter_sublist
    unfold firstOnly List.Nodup
    rw [List.pairwise_reverse]
    exact List.Pairwise.imp (fun ne => Ne.symm ne) (PointDelivery.unique_nodup _)
  intro k
  simp only [maintain, List.mem_filter, firstOnly, List.mem_reverse, PointDelivery.mem_unique,
    List.mem_cons, h.2 k]
  exact ⟨And.right, fun ha => ⟨birth [op] (update op) (List.mem_cons_self ..) s k ha, ha⟩⟩

def extensions (keys : List Key) (i : Key) := keys.filter (reaches i)

theorem directory (keys : List Key) : Directory keys (extensions keys) :=
  fun _ _ => List.mem_filter

variable [DecidableEq H]

/-- Every mixed batch has the same ordered packets as the full scan.
Any exact directory order is allowed. -/
theorem ordered_batch (s : Stored H) (ops : List (Write H)) (check : Check H)
    (keys : List Key) (lookup : Key → List Key) (hd : Directory keys lookup)
    (es : List (Event H O)) :
    let steps := ops.map update
    let writes := steps.map Update.input
    let old := eligible check s
    let now := eligible check (finish s steps)
    run lookup writes old now es = oracle (order keys writes lookup) old now es :=
  implementation_eq _ _ _ _ _ _ hd (Index.frame s (ops.map update) _ (local_read check))

theorem delivered_batch (s : Stored H) (ops : List (Write H)) (check : Check H)
    (keys : List Key) (h : Exact s keys) (lookup : Key → List Key) (hd : Directory keys lookup)
    (es : List (Event H O)) (k : Key) (a : H × Path) :
    let steps := ops.map update
    let old := eligible check s
    let now := eligible check (finish s steps)
    a ∈ atoms (view now k) →
    (a ∈ atoms (rowsAt k (flows (run lookup (steps.map Update.input) old now es))) ↔
      a ∈ atoms (rowsAt k (project es)) ∨ a ∉ atoms (view old k)) := by
  intro steps old now ha
  rw [projection]
  exact indexed_delivered s steps _ (local_read check) active (birth ops) (visible check)
    keys h.1 (fun k => (h.2 k).mpr) lookup hd (project es) k a ha

end ApSpec.FlowPublication.Owner
