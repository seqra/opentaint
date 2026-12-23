import ApSpec.StarGrouping
import ApSpec.SubsumptionDelay

/-! Test P8 for a same-mark TAINT ANY cover. The first result uses
the location claims of T5. The second uses the C2 position model.
The final checks run the full C2 and C5 functions on the witness. -/

namespace ApSpec.SubsumptionAcrossRuns

open AnyKindsOps AnyKindsOps.Ex

def point (p : Path) := (pA x p (some .rw) T).d

theorem point_cover (p q : Path) (h : p <+: q) :
    subsumes (point p) (point q) = true := by
  change p.isPrefixOf q = true
  exact List.isPrefixOf_iff_prefix.mpr h

/-- All source, target and mark triples, with no bound on path length. -/
theorem claim_cover (p q : Path) (h : p <+: q) (i : SubsumptionDelay.Item)
    (hi : SubsumptionDelay.leafCovers false (point q) i = true) :
    SubsumptionDelay.leafCovers false (point p) i = true := by
  obtain ⟨src,tgt,m⟩ := i
  have ht : q.isPrefixOf tgt = true := by
    cases he : q.isPrefixOf tgt with
    | true => rfl
    | false => simp [SubsumptionDelay.leafCovers, SubsumptionDelay.claimSrc, point, pA,
                    Pat.d, he] at hi
  have hp := List.isPrefixOf_iff_prefix.mpr (h.trans (List.isPrefixOf_iff_prefix.mp ht))
  simpa only [SubsumptionDelay.leafCovers, SubsumptionDelay.claimSrc, point, pA,
    Pat.d, ht, hp] using hi

namespace Starts
open AnyKindsEmission

abbrev Fields := List Nat

/-- Both point facts are concrete ANY with the same mark. All accessors
are counted. Projecting STAR actuals is inapplicable. Run 2 is excluded. -/
def starts (e : Entry) (p : Fields) : List Start :=
  admissionsNew false e ⟨p, .any, .taint⟩

def adds (e : Entry) (p q : Fields) : Prop :=
  ∃ s, s ∈ starts e q ∧ s ∉ starts e p

def expands (t : ETail) : Prop := t = .any .rw ∨ t = .any .wo

def crosses (e : Entry) (p q : Fields) : Prop :=
  expands e.tail ∧ p <+: e.path ∧ e.path <+: q ∧ e.path ≠ q

theorem head_eq (e : Entry) (p : Fields) (h : p <+: e.path) :
    starts e p = starts e e.path := by
  obtain ⟨d,t,m⟩ := e
  change p <+: d at h
  obtain ⟨suffix,rfl⟩ := h
  cases suffix with
  | nil => simp
  | cons a rest =>
    cases t with
    | any kind =>
      cases kind <;> cases m <;>
        simp [starts, admissionsNew, ea1, primaryCur, companionNew, AnyKindsEmission.companion,
          pos_above, pos_self, AnyKindsEmission.markSub]
    | _ =>
      cases m <;>
        simp [starts, admissionsNew, ea1, primaryCur, companionNew, AnyKindsEmission.companion,
          pos_above, pos_self, AnyKindsEmission.markSub]

theorem below_eq (e : Entry) (a : Nat) (r s : Fields) :
    starts e (e.path ++ a :: r) = starts e (e.path ++ a :: s) := by
  obtain ⟨d,t,m⟩ := e
  cases t with
  | any kind =>
    cases kind <;> cases m <;>
      simp [starts, admissionsNew, ea1, primaryCur, companionNew, AnyKindsEmission.companion, pos_below]
  | _ =>
    cases m <;>
      simp [starts, admissionsNew, ea1, primaryCur, pos_below]

theorem apart (e : Entry) (q : Fields) (h : pos e.path q = .apart) : starts e q = [] := by
  obtain ⟨d,t,m⟩ := e
  change pos d q = .apart at h
  cases t with
  | any kind =>
    cases kind <;> cases m <;>
      simp [starts, admissionsNew, ea1, primaryCur, h, AnyKindsEmission.markSub]
  | _ =>
    cases m <;>
      simp [starts, admissionsNew, ea1, primaryCur, h, AnyKindsEmission.markSub]

theorem boundary (e : Entry) (a : Nat) (r : Fields) :
    adds e e.path (e.path ++ a :: r) ↔ expands e.tail := by
  obtain ⟨d,t,m⟩ := e
  have ne : d ++ [a] ≠ d := by
    intro eq
    have := congrArg List.length eq
    rw [List.length_append, List.length_singleton] at this
    exact Nat.succ_ne_self _ this
  constructor
  · rintro ⟨s,hs,hn⟩
    cases t with
    | any kind =>
      cases kind <;> cases m <;>
        simp [starts, expands, admissionsNew, ea1, primaryCur, companionNew,
          AnyKindsEmission.companion, pos_below, pos_self, AnyKindsEmission.markSub] at hs hn ⊢
      all_goals contradiction
    | _ =>
      cases m <;>
        simp [starts, admissionsNew, ea1, primaryCur, pos_below, AnyKindsEmission.markSub] at hs
  · change expands t → _
    rintro (rfl | rfl) <;> refine ⟨⟨d ++ [a],.star,m⟩,?_⟩ <;> cases m <;>
      simp [starts, admissionsNew, ea1, primaryCur, companionNew, AnyKindsEmission.companion,
        pos_below, pos_self, AnyKindsEmission.markSub, ne]

theorem from_head (e : Entry) (p q : Fields) (h : p <+: e.path) :
    adds e p q ↔ crosses e p q := by
  rw [show adds e p q = adds e e.path q by unfold adds; rw [head_eq e p h]]
  cases he : pos e.path q with
  | below a r =>
    rw [pos_below_eq he, boundary]
    have ne : e.path ≠ e.path ++ a :: r := by
      intro eq
      have := congrArg List.length eq
      rw [List.length_append, List.length_cons] at this
      exact (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.succ_pos _))) this
    exact ⟨fun ht => ⟨ht,h,⟨_,rfl⟩,ne⟩, And.left⟩
  | atEntry =>
    rw [pos_at_eq he]
    exact ⟨fun ⟨_,hs,hn⟩ => (hn hs).elim, fun hc => (hc.2.2.2 rfl).elim⟩
  | above a r =>
    have hq : q <+: e.path := ⟨_, (pos_above_eq he).symm⟩
    unfold adds
    rw [head_eq e q hq]
    refine ⟨fun ⟨_,hs,hn⟩ => (hn hs).elim, fun hc => ?_⟩
    have eq := Nat.le_antisymm hc.2.2.1.length_le hq.length_le
    exact (hc.2.2.2 (List.IsPrefix.eq_of_length hc.2.2.1 eq)).elim
  | apart =>
    refine ⟨?_,?_⟩
    · rintro ⟨s,hs,_⟩
      rw [apart e q he] at hs
      cases hs
    · rintro ⟨_,_,⟨r,er⟩,_⟩
      exact (pos_apart he [] r (by rw [List.append_nil, er])).elim

/-- A covered child can change a start identity precisely when the
entry lies on the path from the parent (inclusive) to the child
(exclusive), and its ANY kind lets C2 follow one new field. -/
theorem classification (e : Entry) (p q : Fields) (cover : p <+: q) :
    adds e p q ↔ crosses e p q := by
  cases h : pos e.path p with
  | atEntry => exact from_head e p q (by rw [pos_at_eq h]; exact List.prefix_refl _)
  | above a r => exact from_head e p q ⟨_, (pos_above_eq h).symm⟩
  | below a r =>
    obtain ⟨s,rfl⟩ := cover
    rw [pos_below_eq h]
    unfold adds
    rw [List.append_assoc, List.cons_append, below_eq e a r (r ++ s)]
    refine ⟨fun ⟨_,hs,hn⟩ => (hn hs).elim, fun hc => ?_⟩
    have le := hc.2.1.length_le
    rw [List.length_append, List.length_cons] at le
    omega
  | apart =>
    obtain ⟨s,rfl⟩ := cover
    have ha : pos e.path (p ++ s) = .apart := by
      cases hq : pos e.path (p ++ s) with
      | apart => rfl
      | atEntry => exact (pos_apart h s [] (by rw [List.append_nil, pos_at_eq hq])).elim
      | below a r => exact (pos_apart h s (a :: r) (pos_below_eq hq)).elim
      | above a r =>
        exact (pos_apart h (s ++ a :: r) [] (by rw [List.append_nil, pos_above_eq hq,
          List.append_assoc])).elim
    refine ⟨?_,?_⟩
    · rintro ⟨_,hs,_⟩
      rw [apart e _ ha] at hs
      cases hs
    · rintro ⟨_,⟨r,er⟩,_⟩
      exact (pos_apart h r [] (by rw [List.append_nil, er])).elim

/-- For an exact actual at the child, a late concrete STAR entry at
any proper prefix has no start. Both locations fit the field limit. -/
theorem late_star (p q : Fields) (h : p <+: q) (ne : p ≠ q) :
    admissionsNew false ⟨p,.star,.taint⟩ ⟨q,.exact,.taint⟩ = [] ∧
    admissionsNew false ⟨q,.star,.taint⟩ ⟨q,.exact,.taint⟩ = [⟨q,.exact,.taint⟩] := by
  obtain ⟨s,rfl⟩ := h
  cases s with
  | nil => simp at ne
  | cons a r =>
    simp [admissionsNew, ea1, primaryCur, companionNew, AnyKindsEmission.markSub,
      pos_self, pos_below]

/-- Test the whole set of entries. A start from another entry can
already supply a start that was absent at a single entry. -/
def allStarts (entries : List Entry) (p : Fields) := entries.flatMap fun e => starts e p

theorem provider (entries : List Entry) (p q : Fields) (h : p <+: q) :
    (∃ s, s ∈ allStarts entries q ∧ s ∉ allStarts entries p) ↔
      ∃ e ∈ entries, crosses e p q ∧
        ∃ s ∈ starts e q, s ∉ allStarts entries p := by
  constructor
  · rintro ⟨s,hs,miss⟩
    obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hs
    have hp : s ∉ starts e p :=
      fun hm => miss (List.mem_flatMap.mpr ⟨e,he,hm⟩)
    exact ⟨e,he,(classification e p q h).mp ⟨s,hq,hp⟩,s,hq,miss⟩
  · rintro ⟨e,he,_,s,hq,miss⟩
    exact ⟨s,List.mem_flatMap.mpr ⟨e,he,hq⟩,miss⟩

def rootEntry : Entry := ⟨[],.any .rw,.taint⟩
def fieldEntry : Entry := ⟨[1],.any .rw,.taint⟩

theorem second_entry :
    starts rootEntry [] = [⟨[],.star,.taint⟩] ∧
    starts rootEntry [1] = [⟨[1],.star,.taint⟩] ∧
    allStarts [rootEntry,fieldEntry] [] = [⟨[],.star,.taint⟩,⟨[1],.star,.taint⟩] ∧
    allStarts [rootEntry,fieldEntry] [1] = [⟨[1],.star,.taint⟩,⟨[1],.star,.taint⟩] := by decide

end Starts

namespace Trace
open PointDelivery.Store PointDelivery.Witness PjPrOps StarGrouping

def left : Member := ([6], .an 1)
def right : Member := ([7], .an 1)
def scalar := [[right],[left]]
def grouped := [[left,right]]

def toRight := summaryEdge (pS x [f,g]) (pS y [.fld 7] [fr])
def toLeft := summaryEdge (pS x [f,g,h]) (pS y [.fld 6] [fr])
def fromRight := summaryEdge (pS y [.fld 7]) (pS r [] [fr])
def fromLeft := summaryEdge (pS y [.fld 6]) (pS r [] [fr])

/-- The selected backward branch of the statement. In this example
each move matches one sibling and emits one RW ANY at the prior base.
An unchanged value at another base has no path to the observed source. -/
def move (packet : List Member) (edge : Edge) : List Fact :=
  ((packet.flatMap (decode y)).flatMap (fun value => backwards value edge)).map
    (fun v => limitNew b4.fieldLimit pZ false (v.withKind .rw))

def schedule (packets : List (List Member)) (edges : List Edge) : List (List Fact) :=
  ((current packets).2.reverse.flatMap fun delta =>
    edges.map (move (positions delta))) |>.filter (!·.isEmpty)

def decodeTrace (ps : List (List Member)) := ps.map (fun v => v.flatMap (decode x))

theorem disjoint :
    subsumes (point [.fld 6]) (point [.fld 7]) = false ∧
    subsumes (point [.fld 7]) (point [.fld 6]) = false ∧
    before scalar = [right,left] ∧ before grouped = [left,right] ∧
    dropsCovered (row pZ (point [f,g])) (row pZ (point [f,g,h])) = true := by decide

theorem order :
    schedule scalar [toRight,toLeft] = decodeTrace first ∧
    schedule grouped [toRight,toLeft] = decodeTrace reverseOrder ∧
    schedule scalar [toLeft,toRight] = decodeTrace first ∧
    schedule grouped [toLeft,toRight] = decodeTrace first := by decide

theorem first_break :
    starts [parent] = [(pS ret [f,g] [] T).d] ∧
    starts [child] = [(pS ret [f,g,h] [] T).d] ∧
    guidance (before first) = [childPair,parentPair] ∧
    guidance (before reverseOrder) = [parentPair] ∧
    insideDemand f5.cat actual.toPat parentPair.entry = true ∧
    c2Pj f5 [parentPair] actual = [] ∧
    canStoreInitialPj f5 parentPair.entry actual.toPat = false ∧
    canStoreInitialPj f5 childPair.entry actual.toPat = true := by decide

/-- F5 uses the actual two moves through the temporary. -/
def observe (ps : List (List Member)) :=
  let pairs := guidance (before ps)
  (c2Pj f5 pairs actual).flatMap fun start =>
    (applyEdge start copyEdge).flatMap fun raw =>
      (publishPj f5 pairs (row start.toPat raw)).flatMap fun out =>
        (applyEdge out.concl (summaryEdge (pS ret []) (pS x []))).flatMap fun wrapped =>
          ([toRight,toLeft].flatMap (applyEdge wrapped)).flatMap fun tmp =>
            [fromRight,fromLeft].flatMap (applyEdge tmp)

theorem loss :
    (current first).1 = (current reverseOrder).1 ∧
    (pE r [] T).n ∈ observe first ∧ observe reverseOrder = [] ∧
    observe packed = [] := by decide

end Trace
end ApSpec.SubsumptionAcrossRuns
