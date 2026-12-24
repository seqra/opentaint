import ApSpec.FlowRootExclusion
/-
Grouping: several facts go to the next operation in one tree. Spec: ../../known-defect-fixes.md, section 6.

Part 1. Grouping is one order of separate delivery. So it cannot make a result that separate delivery cannot make, and it can lose a
result only if separate delivery loses it in some order.
Part 2. In one run all orders say the same, if a wider fact makes wider results.
Part 3. The run after it: the pair of a dropped fact is not necessary at a STAR entry, with mark kinds. With the CURRENT row it is.

A fact here has its program point, its premise and its layer inside. No theorem speaks about the number of runs.
-/
namespace ApSpec.GroupingOrder

/-- What the order of delivery cannot change: which fact covers which, and what the next operation makes of ONE fact. That a tree gives
    the results of its facts is `ConclusionGrouping.packed_membership` and `TreeRefinement.group_call`. -/
structure Rules (A : Type) where
  covers : A → A → Prop
  trans : ∀ {a b c}, covers a b → covers b c → covers a c
  refl : ∀ a, covers a a
  next : A → List A

/-- `sent`: the facts that a point has accepted and sent on. `pending`: the facts that wait. -/
structure State (A : Type) where
  sent : List A
  pending : List A

section Orders
variable {A : Type}

/-- The point has a fact that covers `a`. -/
def Known (R : Rules A) (sent : List A) (a : A) : Prop := ∃ s ∈ sent, R.covers s a

/-- Separate delivery: ANY pending fact is next. A covered fact is dropped. -/
inductive Sep (R : Rules A) : State A → State A → Prop
  | drop {sent pending rest : List A} {a : A} : pending.Perm (a :: rest) → Known R sent a → Sep R ⟨sent, pending⟩ ⟨sent, rest⟩
  | send {sent pending rest : List A} {a : A} : pending.Perm (a :: rest) → ¬ Known R sent a →
      Sep R ⟨sent, pending⟩ ⟨a :: sent, R.next a ++ rest⟩

/-- Grouping: any packet of pending facts is next. The point keeps `keep`: no fact of it is known or covers another one. Each other fact
    of the packet is covered. The results of `keep` go on together. -/
inductive Grp (R : Rules A) : State A → State A → Prop
  | deliver {sent pending rest keep others : List A} : pending.Perm (keep ++ (others ++ rest)) →
      (∀ a ∈ keep, ¬ Known R sent a) → keep.Pairwise (fun a b => ¬ R.covers a b ∧ ¬ R.covers b a) →
      (∀ a ∈ others, Known R (keep ++ sent) a) → Grp R ⟨sent, pending⟩ ⟨keep.reverse ++ sent, keep.flatMap R.next ++ rest⟩

inductive Steps (step : State A → State A → Prop) : State A → State A → Prop
  | refl (s : State A) : Steps step s s
  | tail {s t u : State A} : Steps step s t → step t u → Steps step s u

theorem Steps.trans {step : State A → State A → Prop} {s t u : State A} (h : Steps step s t) (h' : Steps step t u) : Steps step s u := by
  induction h' with
  | refl => exact h
  | tail _ hs ih => exact .tail ih hs

/-- The same facts, in any order. -/
def Same (s t : State A) : Prop := s.sent.Perm t.sent ∧ s.pending.Perm t.pending

theorem Known.perm {R : Rules A} {l l' : List A} {a : A} (h : l.Perm l') (k : Known R l a) : Known R l' a := by
  obtain ⟨s, hs, hc⟩ := k
  exact ⟨s, h.mem_iff.mp hs, hc⟩

theorem send_all (R : Rules A) : ∀ (keep sent pending rest : List A), pending.Perm (keep ++ rest) →
    (∀ a ∈ keep, ¬ Known R sent a) → keep.Pairwise (fun a b => ¬ R.covers a b ∧ ¬ R.covers b a) →
    ∃ p, Steps (Sep R) ⟨sent, pending⟩ ⟨keep.reverse ++ sent, p⟩ ∧ p.Perm (keep.flatMap R.next ++ rest)
  | [], sent, pending, rest, hp, _, _ => ⟨pending, .refl _, hp⟩
  | a :: ks, sent, pending, rest, hp, fresh, apart => by
    have first : Sep R ⟨sent, pending⟩ ⟨a :: sent, R.next a ++ (ks ++ rest)⟩ := .send hp (fresh a List.mem_cons_self)
    have hp' : (R.next a ++ (ks ++ rest)).Perm (ks ++ (R.next a ++ rest)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right rest List.perm_append_comm
    have fresh' : ∀ b ∈ ks, ¬ Known R (a :: sent) b := by
      intro b hb k
      obtain ⟨s, hs, hc⟩ := k
      cases List.mem_cons.mp hs with
      | inl h => exact ((List.pairwise_cons.mp apart).1 b hb).1 (h ▸ hc)
      | inr h => exact fresh b (List.mem_cons_of_mem _ hb) ⟨s, h, hc⟩
    obtain ⟨p, hs, hq⟩ := send_all R ks (a :: sent) _ (R.next a ++ rest) hp' fresh' (List.pairwise_cons.mp apart).2
    refine ⟨p, ?_, ?_⟩
    · rw [List.reverse_cons, List.append_assoc]
      exact (Steps.tail (.refl _) first).trans hs
    · refine hq.trans ?_
      rw [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right rest List.perm_append_comm

theorem drop_all (R : Rules A) : ∀ (others sent pending rest : List A), pending.Perm (others ++ rest) →
    (∀ a ∈ others, Known R sent a) → ∃ p, Steps (Sep R) ⟨sent, pending⟩ ⟨sent, p⟩ ∧ p.Perm rest
  | [], _, pending, _, hp, _ => ⟨pending, .refl _, hp⟩
  | a :: os, sent, _, rest, hp, known => by
    obtain ⟨p, hs, hq⟩ := drop_all R os sent (os ++ rest) rest (.refl _) fun b hb => known b (List.mem_cons_of_mem _ hb)
    exact ⟨p, (Steps.tail (.refl _) (.drop hp (known a List.mem_cons_self))).trans hs, hq⟩

/-- One grouped delivery is a sequence of separate ones: first the facts that the point keeps, then the covered ones. -/
theorem one_packet (R : Rules A) {s t s' : State A} (h : Grp R s t) (same : Same s s') :
    ∃ t', Steps (Sep R) s' t' ∧ Same t t' := by
  cases h with
  | @deliver sent pending rest keep others split fresh apart covered =>
    obtain ⟨sent', pending'⟩ := s'
    obtain ⟨hs, hp⟩ := same
    simp only at hs hp
    obtain ⟨p, h1, hp1⟩ := send_all R keep sent' pending' (others ++ rest) (hp.symm.trans split)
      (fun a ha k => fresh a ha (k.perm hs.symm)) apart
    have hp2 : p.Perm (others ++ (keep.flatMap R.next ++ rest)) := by
      refine hp1.trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right rest List.perm_append_comm
    have known : ∀ a ∈ others, Known R (keep.reverse ++ sent') a := fun a ha =>
      (covered a ha).perm (List.Perm.append (List.reverse_perm keep).symm hs)
    obtain ⟨q, h2, hq⟩ := drop_all R others _ p _ hp2 known
    exact ⟨⟨keep.reverse ++ sent', q⟩, h1.trans h2, List.Perm.append_left _ hs, hq.symm⟩

/-- **Grouping is one order of separate delivery.** Each state that grouping reaches is a state that separate delivery reaches from the
    same start. No assumption on the operations. -/
theorem grouped_is_separate (R : Rules A) {s t : State A} (h : Steps (Grp R) s t) : ∃ t', Steps (Sep R) s t' ∧ Same t t' := by
  induction h with
  | refl => exact ⟨s, .refl _, .refl _, .refl _⟩
  | tail _ hs ih =>
    obtain ⟨u, hu, same⟩ := ih
    obtain ⟨v, hv, same'⟩ := one_packet R hs same
    exact ⟨v, hu.trans hv, same'⟩

/-! ## 2. One run: all orders say the same -/

/-- The facts that the code of the run can make. -/
inductive From (R : Rules A) (init : List A) : A → Prop
  | start {a : A} : a ∈ init → From R init a
  | next {a b : A} : From R init a → b ∈ R.next a → From R init b

/-- A wider fact makes wider results. -/
def Monotone (R : Rules A) : Prop := ∀ a b, R.covers a b → ∀ y ∈ R.next b, ∃ x ∈ R.next a, R.covers x y

structure Inv (R : Rules A) (init : List A) (s : State A) : Prop where
  sent : ∀ a ∈ s.sent, From R init a
  pending : ∀ a ∈ s.pending, From R init a
  start : ∀ a ∈ init, Known R s.sent a ∨ a ∈ s.pending
  closed : ∀ a ∈ s.sent, ∀ b ∈ R.next a, Known R s.sent b ∨ b ∈ s.pending

theorem Inv.step {R : Rules A} {init : List A} {s t : State A} (h : Sep R s t) (inv : Inv R init s) : Inv R init t := by
  cases h with
  | @drop sent pending rest a hp k =>
    have move : ∀ b, Known R sent b ∨ b ∈ pending → Known R sent b ∨ b ∈ rest := by
      intro b hb
      cases hb with
      | inl h => exact .inl h
      | inr h => cases List.mem_cons.mp (hp.mem_iff.mp h) with
        | inl e => exact .inl (e ▸ k)
        | inr h => exact .inr h
    exact ⟨inv.sent, fun b hb => inv.pending b (hp.mem_iff.mpr (List.mem_cons_of_mem _ hb)), fun b hb => move b (inv.start b hb),
      fun b hb c hc => move c (inv.closed b hb c hc)⟩
  | @send sent pending rest a hp _ =>
    have ha : From R init a := inv.pending a (hp.mem_iff.mpr List.mem_cons_self)
    have move : ∀ b, Known R sent b ∨ b ∈ pending → Known R (a :: sent) b ∨ b ∈ R.next a ++ rest := by
      intro b hb
      cases hb with
      | inl h => obtain ⟨s, hs, hc⟩ := h; exact .inl ⟨s, List.mem_cons_of_mem _ hs, hc⟩
      | inr h => cases List.mem_cons.mp (hp.mem_iff.mp h) with
        | inl e => exact .inl ⟨a, List.mem_cons_self, e ▸ R.refl a⟩
        | inr h => exact .inr (List.mem_append_right _ h)
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => move b (inv.start b hb), fun b hb c hc => ?_⟩
    · cases List.mem_cons.mp hb with
      | inl e => exact e ▸ ha
      | inr h => exact inv.sent b h
    · cases List.mem_append.mp hb with
      | inl h => exact .next ha h
      | inr h => exact inv.pending b (hp.mem_iff.mpr (List.mem_cons_of_mem _ h))
    · cases List.mem_cons.mp hb with
      | inl e => exact .inr (List.mem_append_left _ (e ▸ hc))
      | inr h => exact move c (inv.closed b h c hc)

theorem Inv.reach {R : Rules A} {init : List A} {s : State A} (h : Steps (Sep R) ⟨[], init⟩ s) : Inv R init s := by
  induction h with
  | refl => exact ⟨fun _ h => absurd h List.not_mem_nil, fun a ha => .start ha, fun a ha => .inr ha, fun _ h => absurd h List.not_mem_nil⟩
  | tail _ hs ih => exact ih.step hs

/-- A finished run has each fact that the code can make, itself or a wider one. In each order. -/
theorem finished_has_all {R : Rules A} (mono : Monotone R) {init sent : List A} (h : Steps (Sep R) ⟨[], init⟩ ⟨sent, []⟩) {a : A}
    (ha : From R init a) : Known R sent a := by
  have inv := Inv.reach h
  have done : ∀ b, Known R sent b ∨ b ∈ ([] : List A) → Known R sent b := fun b hb => hb.elim id fun h => absurd h List.not_mem_nil
  induction ha with
  | start hi => exact done _ (inv.start _ hi)
  | @next a b _ hb ih =>
    obtain ⟨s, hs, hc⟩ := ih
    obtain ⟨x, hx, hxy⟩ := mono s a hc b hb
    obtain ⟨u, hu, huc⟩ := done x (inv.closed s hs x hx)
    exact ⟨u, hu, R.trans huc hxy⟩

/-- **One run.** A grouped run and a separate run, both finished, reach the same observers. `reached` is a property that a wider fact
    has too: "an N fact with T is at this observer". -/
theorem same_reports {R : Rules A} (mono : Monotone R) {init grouped separate : List A} (hg : Steps (Grp R) ⟨[], init⟩ ⟨grouped, []⟩)
    (hs : Steps (Sep R) ⟨[], init⟩ ⟨separate, []⟩) (reached : A → Prop) (wide : ∀ a b, R.covers a b → reached b → reached a) :
    (∃ a ∈ grouped, reached a) ↔ (∃ a ∈ separate, reached a) := by
  obtain ⟨⟨sent, pending⟩, ht, hsent, hpending⟩ := grouped_is_separate R hg
  cases hpending.nil_eq
  have one : ∀ {xs ys : List A}, Steps (Sep R) ⟨[], init⟩ ⟨xs, []⟩ → Steps (Sep R) ⟨[], init⟩ ⟨ys, []⟩ →
      (∃ a ∈ xs, reached a) → ∃ a ∈ ys, reached a := by
    intro xs ys hx hy ⟨a, ha, hr⟩
    obtain ⟨b, hb, hc⟩ := finished_has_all mono hy ((Inv.reach hx).sent a ha)
    exact ⟨b, hb, wide b a hc hr⟩
  constructor
  · intro ⟨a, ha, hr⟩
    exact one ht hs ⟨a, hsent.mem_iff.mp ha, hr⟩
  · intro h
    obtain ⟨a, ha, hr⟩ := one hs ht h
    exact ⟨a, hsent.mem_iff.mpr ha, hr⟩

end Orders

/-! ## 3. The order changes what is sent, and so the pairs of the next run -/

/-- Facts of one variable: the path of an `[any]` fact. A shorter path covers a longer one. Paths are read from the end of the list, so
    `[1, 2]` is the child of `[2]`. -/
def anyRules : Rules (List Nat) where
  covers a b := a <:+ b
  trans h h' := h.trans h'
  refl a := List.suffix_refl a
  next _ := []

/-- WITNESS: the parent `p.[any]` and the child `p.v.[any]`. Separate delivery sends both if the child is first, and only the parent if
    the parent is first. Grouping sends only the parent. This is `fields` and `fieldsSwapped`. -/
theorem order_matters :
    Steps (Sep anyRules) ⟨[], [[1, 2], [2]]⟩ ⟨[[2], [1, 2]], []⟩ ∧
    Steps (Sep anyRules) ⟨[], [[1, 2], [2]]⟩ ⟨[[2]], []⟩ ∧
    Steps (Grp anyRules) ⟨[], [[1, 2], [2]]⟩ ⟨[[2]], []⟩ := by
  have child : ¬ Known anyRules [] [1, 2] := fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
  have parent : ¬ Known anyRules [] [2] := fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
  have parent' : ¬ Known anyRules [[1, 2]] [2] := by
    intro ⟨s, hs, hc⟩
    cases List.mem_singleton.mp hs
    exact absurd (show [1, 2] <:+ [2] from hc).length_le (by decide)
  have known : Known anyRules [[2]] [1, 2] := ⟨[2], List.mem_singleton.mpr rfl, ⟨[1], rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · exact .tail (.tail (.refl _) (.send (.refl _) child)) (.send (.refl _) parent')
  · exact .tail (.tail (.refl _) (.send (.swap _ _ _) parent)) (.drop (.refl _) known)
  · exact .tail (.refl _) (.deliver (keep := [[2]]) (others := [[1, 2]]) (rest := []) (.swap _ _ _)
      (fun a ha => List.mem_singleton.mp ha ▸ parent) (List.pairwise_singleton _ _) (fun a ha => List.mem_singleton.mp ha ▸ known))

open ApSpec.FlowRootExclusion

/-- **The next run, STAR pair.** The pair of the parent has the entry `x.p.*`, the pair of the dropped child `x.p.q.*`. An exact fact at
    or below the child gets its result from the FLOW row at the parent, exactly as the code makes it. So the pair of the child is not
    necessary. This needs mark kinds. -/
theorem child_pair_not_needed (steps : List Step) (parent child : Path) (row : Leaf) (h : runLeaf clean steps (start parent) = some row)
    (rest : Path) (mark : Nat) : row.carry ((parent ++ child) ++ rest) mark = runCode steps ((parent ++ child) ++ rest) mark :=
  star_entry_needs_no_start steps parent child row h rest mark

/-- `wrap` of `fields`: `clean(arg); ret.outer.inner = arg`. Variables `arg = 0`, `ret = 1`; fields `outer = 10`, `inner = 11`,
    `value = 12`; `T = 7`. -/
def wrap : List Step := [.reset [0] .exact 7, .move [0] [1, 10, 11] []]

/-- WITNESS: `fields`. The code moves T from `arg.value.value`. The CURRENT row does not say it, so the pair of the child
    `arg.value.* → ret.outer.inner.value.*` is the only way, and grouping has no such pair. With mark kinds the row says it. -/
theorem fields :
    runCode wrap [0, 12, 12] 7 = some [1, 10, 11, 12, 12] ∧
    (runLeaf cleanCur wrap (start [0])).map (·.carry [0, 12, 12] 7) = some none ∧
    (runLeaf clean wrap (start [0])).map (·.carry [0, 12, 12] 7) = some (some [1, 10, 11, 12, 12]) := by decide

end ApSpec.GroupingOrder

#print axioms ApSpec.GroupingOrder.grouped_is_separate
#print axioms ApSpec.GroupingOrder.same_reports
#print axioms ApSpec.GroupingOrder.order_matters
#print axioms ApSpec.GroupingOrder.child_pair_not_needed
#print axioms ApSpec.GroupingOrder.fields
