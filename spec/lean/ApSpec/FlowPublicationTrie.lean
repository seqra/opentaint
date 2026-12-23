import ApSpec.FocusImpl
import ApSpec.FlowPublication

/-! Exact FLOW subtraction. Unfold immutable sharing once for each path.
The Boolean leaf encodes LEAF or NONE. Accessors are injective labels.
Children keep their original order. -/

namespace ApSpec.FlowPublication.Trie

open FocusImpl
abbrev T := Tr Bool
abbrev Path := List Nat
abbrev Kids := List (Nat × T)

mutual
def paths : T → List Path
  | .node leaf kids => (if leaf then [[]] else []) ++ below kids
def below : Kids → List Path
  | [] => []
  | (a,t) :: rest => (paths t).map (a :: ·) ++ below rest
end

def read : Option T → List Path
  | none => []
  | some t => paths t

/-- Native nodes have unique child labels and represent at least one path. -/
inductive Valid : T → Prop
  | node (leaf : Bool) (kids : Kids) (unique : (kids.map Prod.fst).Nodup)
      (next : ∀ a t, (a,t) ∈ kids → Valid t) (live : paths (.node leaf kids) ≠ []) : Valid (.node leaf kids)

def Good (s : Option T) := ∀ t, s = some t → Valid t

theorem step_good (s : Option T) (h : Good s) (a : Nat) : Good (child s a) := by
  intro t ht
  cases s with
  | none => contradiction
  | some n =>
    cases h n rfl with
    | node l kids _ next _ =>
      simp only [child, Option.map_eq_some_iff] at ht
      obtain ⟨⟨b,v⟩,found,e⟩ := ht
      cases e
      exact next b v (List.mem_of_find?_eq_some found)

theorem label (kids : Kids) (a : Nat) (p : Path) :
    a :: p ∈ below kids ↔ ∃ t, (a,t) ∈ kids ∧ p ∈ paths t := by
  induction kids with
  | nil => simp [below]
  | cons pair rest ih =>
    obtain ⟨b,v⟩ := pair
    simp only [below, List.mem_append, List.mem_map, List.cons.injEq, ih, List.mem_cons,
      Prod.mk.injEq]
    constructor
    · rintro (⟨q,hq,rfl,rfl⟩ | ⟨t,ht,hp⟩)
      · exact ⟨v,.inl ⟨rfl,rfl⟩,hq⟩
      · exact ⟨t,.inr ht,hp⟩
    · rintro ⟨t,(⟨rfl,rfl⟩ | ht),hp⟩
      · exact .inl ⟨p,hp,rfl,rfl⟩
      · exact .inr ⟨t,ht,hp⟩

theorem select (kids : Kids) (nd : (kids.map Prod.fst).Nodup) (a : Nat) (t : T)
    (ht : (a,t) ∈ kids) : (kids.find? (fun p => p.1 == a)) = some (a,t) := by
  induction kids with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨b,v⟩ := pair
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ht with eq | hm
    · cases eq
      apply List.find?_cons_of_pos
      exact beq_iff_eq.mpr rfl
    · have h : b ≠ a := fun e => hn (List.mem_map.mpr ⟨(a,t),hm,e.symm⟩)
      rw [List.find?_cons_of_neg (by intro e; exact h (beq_iff_eq.mp e))]
      exact ih hs hm

theorem at_child (s : Option T) (h : Good s) (a : Nat) (p : Path) :
    a :: p ∈ read s ↔ p ∈ read (child s a) := by
  cases s with
  | none => simp [child, read]
  | some n =>
    cases h n rfl with
    | node l kids nd _ _ =>
      have step : a :: p ∈ paths (.node l kids) ↔ a :: p ∈ below kids := by
        cases l <;> simp [paths]
      rw [read, step, label, child]
      constructor
      · rintro ⟨t,ht,hp⟩
        rw [select kids nd a t ht]
        exact hp
      · cases he : kids.find? (fun x => x.1 == a) with
        | none => simp [read]
        | some pair =>
          obtain ⟨b,v⟩ := pair
          have hit := List.find?_some he
          have e : b = a := beq_iff_eq.mp hit
          subst b
          exact fun hp => ⟨v,List.mem_of_find?_eq_some he,hp⟩

/-- mapChildren drops a null branch and keeps other branches in order. -/
def consChild (a : Nat) (t : Option T) (rest : Kids) : Kids :=
  match t with
  | none => rest
  | some v => (a,v) :: rest

def pack (leaf : Bool) (kids : Kids) : Option T :=
  if !leaf && kids.isEmpty then none else some (.node leaf kids)

theorem read_pack (leaf : Bool) (kids : Kids) :
    read (pack leaf kids) = (if leaf then [[]] else []) ++ below kids := by
  cases leaf <;> cases kids <;> rfl

theorem below_cons (a : Nat) (t : Option T) (rest : Kids) :
    below (consChild a t rest) = (read t).map (a :: ·) ++ below rest := by
  cases t <;> rfl

mutual
def minus : T → Option T → Option T
  | .node leaf kids, none => some (.node leaf kids)
  | .node leaf kids, some (.node b others) =>
    pack (leaf && !b) (subtractKids kids (some (.node b others)))
def subtractKids : Kids → Option T → Kids
  | [], _ => []
  | (a,t) :: rest, s => consChild a (minus t (child s a)) (subtractKids rest s)
end

theorem root_absent (kids : Kids) : [] ∉ below kids := by
  induction kids with
  | nil => simp [below]
  | cons pair rest ih =>
    obtain ⟨a,t⟩ := pair
    simp [below, ih]

private theorem keep (xs : List Path) : xs.filter (fun _ => true) = xs :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

mutual
theorem minus_eq : ∀ (t : T) (s : Option T), Good s →
    read (minus t s) = (paths t).filter (fun p => decide (p ∉ read s))
  | .node l kids, none, _ => by simp [minus, read, keep]
  | .node l kids, some (.node b others), h => by
    rw [minus, read_pack, kids_eq _ _ h, paths, List.filter_append]
    cases l <;> cases b <;> simp [read, paths, root_absent]
theorem kids_eq : ∀ (kids : Kids) (s : Option T), Good s →
    below (subtractKids kids s) = (below kids).filter (fun p => decide (p ∉ read s))
  | [], _, _ => rfl
  | (a,t) :: rest, s, h => by
    rw [subtractKids, below_cons, minus_eq _ _ (step_good s h a), kids_eq rest s h, below,
      List.filter_append, List.filter_map]
    simp only [Function.comp_def, at_child s h]
end

/-- Null roots have no paths. The implementation stops at the first one. -/
def reduce : Option T → List T → Option T
  | none, _ => none
  | t, [] => t
  | some t, b :: bs => reduce (minus t (some b)) bs

theorem reduce_eq (t : Option T) (bs : List T) (h : ∀ b ∈ bs, Valid b) :
    read (reduce t bs) = (read t).filter (fun p => decide (p ∉ bs.flatMap paths)) := by
  induction bs generalizing t with
  | nil => cases t <;> simp [reduce, read, keep]
  | cons b bs ih =>
    cases t with
    | none => rfl
    | some t =>
      have good : Good (some b) := by
        rintro v e
        cases e
        exact h b (List.mem_cons_self ..)
      rw [reduce, ih _ (fun x hx => h _ (List.mem_cons_of_mem _ hx)), minus_eq t _ good, List.filter_filter]
      apply List.filter_congr
      intro p _
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      simp only [read, List.flatMap_cons, List.mem_append, not_or, and_comm]

theorem identical (t : T) (h : Valid t) : read (minus t (some t)) = [] := by
  rw [minus_eq _ _ (by intro v e; cases e; exact h)]
  apply ApSpec.FlowPublication.filter_none
  intro p hp
  simp [read, hp]

theorem exists_path {t : T} (h : Valid t) : paths t ≠ [] := by
  cases h with
  | node _ _ _ _ live => exact live

theorem pack_good (l : Bool) (kids : Kids) (nd : (kids.map Prod.fst).Nodup)
    (next : ∀ a t, (a,t) ∈ kids → Valid t) : Good (pack l kids) := by
  intro t ht
  unfold pack at ht
  split at ht
  · contradiction
  · rename_i keepNode
    cases ht
    apply Valid.node _ _ nd next
    cases l with
    | true => simp [paths]
    | false =>
      cases kids with
      | nil => contradiction
      | cons pair rest =>
        obtain ⟨a,v⟩ := pair
        have h := exists_path (next a v (List.mem_cons_self ..))
        simp [paths, below, h]

theorem labels (kids : Kids) (s : Option T) :
    ((subtractKids kids s).map Prod.fst).Sublist (kids.map Prod.fst) := by
  induction kids with
  | nil => exact .slnil
  | cons pair rest ih =>
    obtain ⟨a,t⟩ := pair
    rw [subtractKids]
    cases minus t (child s a) with
    | none => exact .cons a ih
    | some v => exact .cons_cons a ih

mutual
theorem good_minus : ∀ (t : T) (s : Option T), Valid t → Good (minus t s)
  | t, none, ht => by
    cases t
    intro v h
    cases h
    exact ht
  | .node l kids, some (.node b others), ht => by
    cases ht with
    | node _ _ nd next _ =>
      apply pack_good _ _ (nd.sublist (labels _ _))
      exact good_kids kids _ next
theorem good_kids : ∀ (kids : Kids) (s : Option T),
    (∀ a t, (a,t) ∈ kids → Valid t) →
    ∀ a t, (a,t) ∈ subtractKids kids s → Valid t
  | [], _, _, _, _, h => by contradiction
  | (a,v) :: rest, s, h, x, t, ht => by
    have ih := good_kids rest s (fun b n hn => h b n (List.mem_cons_of_mem _ hn))
    rw [subtractKids] at ht
    cases e : minus v (child s a) with
    | none =>
      rw [e] at ht
      exact ih x t ht
    | some w =>
      rw [e] at ht
      rcases List.mem_cons.mp ht with eq | hm
      · cases eq
        exact good_minus v _ (h a v (List.mem_cons_self ..)) _ e
      · exact ih x t hm
end

theorem good_reduce (t : Option T) (bs : List T) (h : Good t) : Good (reduce t bs) := by
  induction bs generalizing t with
  | nil => cases t <;> exact h
  | cons b bs ih =>
    cases t with
    | none => exact h
    | some n => exact ih _ (good_minus n (some b) (h n rfl))

theorem null_iff (t : Option T) (h : Good t) : t = none ↔ read t = [] := by
  cases t with
  | none => simp [read]
  | some t => exact ⟨by intro h; contradiction, fun e => (exists_path (h t rfl) e).elim⟩

end ApSpec.FlowPublication.Trie
