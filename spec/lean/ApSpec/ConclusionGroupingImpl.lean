import ApSpec.ConclusionGrouping

/-! The invocation-local pending collector uses typed headers to compare packets.
    Its payload union models native trie union by exact annotated membership.
    The producer adapter supplies uniform packets and delimiters for its effects.
    Neither the header test nor the counters read a path or mark in a packet. -/

namespace ApSpec.ConclusionGroupingImpl

open ApSpec.AnyKindsOps
open ApSpec.ConclusionGrouping (Context Atom Packet fits allowed keyOf compatible fuse unpack packed)

def Typed (p : Packet) : Prop :=
  ∀ a ∈ p.atoms, fits p.header a = true

private theorem marks_refl (xs : List Nat) : (xs == xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have same := Eq.mpr (Nat.beq_eq_true_eq x x) rfl
    rw [List.cons_beq_cons, same, ih]
    rfl

private theorem exclusions_refl (xs : Excl) : (xs == xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (decide (x = x) && (xs == xs)) = true
    rw [decide_eq_true rfl, ih]
    rfl

/-- Uniform native FLOW has only paths in the payload. -/
def flowAtom (k : GroupKey) (path : Path) : Atom :=
  ⟨⟨⟨k.base, path, k.tail, .star k.markExcl, k.excl⟩, k.layer⟩, false⟩

theorem typed_flow (ctx : Context) (k : GroupKey) (paths : List Path)
    (kind : k.kind = 1) (plain : k.isProtected = false) :
    Typed ⟨ctx, k, paths.map (flowAtom k)⟩ := by
  intro a present
  obtain ⟨path, _, rfl⟩ := List.mem_map.mp present
  have layer : (k.layer == k.layer) = true := decide_eq_true rfl
  have base : (k.base == k.base) = true := decide_eq_true rfl
  have tail : (k.tail == k.tail) = true := decide_eq_true rfl
  change fits k (flowAtom k path) = true
  simp only [fits, flowAtom, kind, plain, layer, base, tail,
    marks_refl, exclusions_refl, Bool.not_false, Bool.and_true, Bool.true_and]
  rfl

/-- Each TAINT payload entry carries its own path, mark and exact-lane bit. -/
def taintAtom (k : GroupKey) (path : Path) (mark : Nat) (isExact : Bool) : Atom :=
  ⟨⟨⟨k.base, path, if isExact then .exact else k.tail, .conc mark,
    if isExact then [] else k.excl⟩, k.layer⟩, k.isProtected⟩

theorem typed_taint (ctx : Context) (k : GroupKey) (cells : List (Path × Nat × Bool))
    (kind : k.kind = 2) (markExcl : k.markExcl = []) (tail : k.tail ≠ .exact)
    (dataMarks : ∀ cell ∈ cells, cell.2.1 ≠ zeroMark) :
    Typed ⟨ctx, k, cells.map (fun cell => taintAtom k cell.1 cell.2.1 cell.2.2)⟩ := by
  intro a present
  obtain ⟨⟨path, mark, isExact⟩, member, rfl⟩ := List.mem_map.mp present
  have nz := dataMarks (path, mark, isExact) member
  have nzKey : (mark == zeroMark) = false := by
    cases h : (mark == zeroMark) with
    | false => rfl
    | true => exact (nz (Eq.mp (Nat.beq_eq_true_eq mark zeroMark) h)).elim
  have nonzero : (mark != zeroMark) = true := Eq.mpr (Bool.not_eq_true' (mark == zeroMark)) nzKey
  have layer : (k.layer == k.layer) = true := decide_eq_true rfl
  have base : (k.base == k.base) = true := decide_eq_true rfl
  have atTail : (k.tail == k.tail) = true := decide_eq_true rfl
  have notExact : (k.tail == Tail.exact) = false := decide_eq_false tail
  have sameProtection : (k.isProtected == k.isProtected) = true := by cases k.isProtected <;> rfl
  have exactSelf : (Tail.exact == Tail.exact) = true := rfl
  change fits k (taintAtom k path mark isExact) = true
  cases isExact <;>
    simp only [fits, taintAtom, kind, markExcl, nonzero, layer, base, atTail, notExact,
      sameProtection, exactSelf, exclusions_refl, Bool.and_true, Bool.true_and,
      List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Abstract root emptiness is a constant-time metadata test on native packets. -/
def headerKey (p : Packet) : Option GroupKey :=
  if allowed p.ctx p.header && !p.atoms.isEmpty then some p.header else none

def headerCompatible (p q : Packet) : Bool :=
  decide (p.ctx = q.ctx) && (headerKey p).isSome && decide (headerKey p = headerKey q)

theorem header_key_correct {p : Packet} (typed : Typed p) :
    headerKey p = keyOf p := by
  have checked : p.atoms.all (fits p.header) = true := List.all_eq_true.mpr typed
  simp [headerKey, keyOf, checked]

/-- This is a relation on corresponding packets, preserving their segment and header. -/
def PacketEq (p q : Packet) : Prop :=
  p.ctx = q.ctx ∧ p.header = q.header ∧ ∀ a, a ∈ p.atoms ↔ a ∈ q.atoms

theorem PacketEq.refl (p : Packet) : PacketEq p p := ⟨rfl, rfl, fun _ => Iff.rfl⟩

theorem PacketEq.typed {p q : Packet} (eq : PacketEq p q) (typed : Typed p) : Typed q := by
  intro a member
  rw [← eq.2.1]
  exact typed a ((eq.2.2 a).mpr member)

theorem PacketEq.headerKey_eq {p q : Packet} (eq : PacketEq p q) :
    headerKey p = headerKey q := by
  have nonempty : p.atoms.isEmpty = q.atoms.isEmpty := by
    apply Bool.not_inj
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨fun ⟨a, h⟩ => ⟨a, (eq.2.2 a).mp h⟩, fun ⟨a, h⟩ => ⟨a, (eq.2.2 a).mpr h⟩⟩
  simp only [headerKey, eq.1, eq.2.1, nonempty]

theorem header_compare_correct {p q r : Packet} (eq : PacketEq p q)
    (tp : Typed p) (tr : Typed r) : headerCompatible p r = compatible q r := by
  rw [headerCompatible, eq.1, eq.headerKey_eq, header_key_correct (eq.typed tp),
    header_key_correct tr, compatible]

/-- Physical union removes only repeated complete memberships within the header.
    For a fully protected TAINT packet, the entire resulting root is protected. -/
def unionPacket (p q : Packet) : Packet :=
  { p with atoms := (p.atoms ++ q.atoms).eraseDups }

theorem union_membership (p q : Packet) (a : Atom) :
    a ∈ (unionPacket p q).atoms ↔ a ∈ p.atoms ∨ a ∈ q.atoms := by
  simp [unionPacket, List.mem_eraseDups]

/-- Reuse the pending packet's cached key after an exact merge. -/
theorem union_header_key_stable {p : Packet} (q : Packet) (nonempty : p.atoms.isEmpty = false) :
    headerKey (unionPacket p q) = headerKey p := by
  obtain ⟨a, member⟩ := List.isEmpty_eq_false_iff_exists_mem.mp nonempty
  have kept : (unionPacket p q).atoms.isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨a, (union_membership p q a).mpr (.inl member)⟩
  simp [headerKey, show (unionPacket p q).ctx = p.ctx from rfl,
    show (unionPacket p q).header = p.header from rfl, nonempty, kept]

theorem union_typed {p q : Packet} (tp : Typed p) (tq : Typed q) (header : p.header = q.header) :
    Typed (unionPacket p q) := by
  intro a member
  rcases (union_membership p q a).mp member with first | second
  · exact tp a first
  · exact header ▸ (show fits q.header a = true from tq a second)

theorem union_refines_fuse {p q : Packet} (eq : PacketEq p q) (r : Packet) :
    PacketEq (unionPacket p r) (fuse q r) := by
  refine ⟨eq.1, eq.2.1, ?_⟩
  intro a
  simp [union_membership, fuse, eq.2.2 a]

structure ScanResult where
  output : List Packet
  comparisons : Nat
  unions : Nat

def scan (pending : Packet) : List Packet → ScanResult
  | [] => ⟨[pending], 0, 0⟩
  | next :: rest =>
    if headerCompatible pending next then
      let out := scan (unionPacket pending next) rest
      ⟨out.output, out.comparisons + 1, out.unions + 1⟩
    else
      let out := scan next rest
      ⟨pending :: out.output, out.comparisons + 1, out.unions⟩

def collect : List Packet → ScanResult
  | [] => ⟨[], 0, 0⟩
  | p :: ps => scan p ps

/-- A mismatch flushes before reading the rest. The first pending value
    remains before every later output, even if a later header agrees. -/
theorem flush_on_mismatch {p q : Packet} (rest : List Packet)
    (different : headerCompatible p q = false) :
    (scan p (q :: rest)).output = p :: (scan q rest).output := by
  simp [scan, different]

theorem header_context_barrier {p q : Packet} (different : p.ctx ≠ q.ctx) :
    headerCompatible p q = false := by simp [headerCompatible, different]

inductive Corresponds : List Packet → List Packet → Prop where
  | nil : Corresponds [] []
  | cons : PacketEq p q → Corresponds ps qs → Corresponds (p :: ps) (q :: qs)

/-- Preserve each output packet's position in the reference segment.
    Only the representation of the atoms within a group can differ. -/
theorem scan_refines {p q : Packet} (ps : List Packet) (eq : PacketEq p q)
    (tp : Typed p) (typed : ∀ r ∈ ps, Typed r) :
    Corresponds (scan p ps).output (ConclusionGrouping.scan q ps) := by
  induction ps generalizing p q with
  | nil => exact .cons eq .nil
  | cons r rs ih =>
    have tr := typed r (by simp)
    have tailTyped : ∀ r ∈ rs, Typed r := fun r h => typed r (List.mem_cons_of_mem _ h)
    have compare := header_compare_correct eq tp tr
    cases matched : compatible q r with
    | false =>
      have fast := compare.trans matched
      simp only [scan, ConclusionGrouping.scan, fast, matched, Bool.false_eq_true, ↓reduceIte]
      exact .cons eq (ih (PacketEq.refl r) tr tailTyped)
    | true =>
      have fast := compare.trans matched
      obtain ⟨_, same, present, _⟩ := ConclusionGrouping.merge_guard _ _ matched
      obtain ⟨k, key⟩ : ∃ k, keyOf q = some k := by
        cases h : keyOf q with
        | none => simp [h] at present
        | some k => exact ⟨k, rfl⟩
      have headers := eq.2.1.trans ((ConclusionGrouping.key_spec _ _ key).1.trans
        (ConclusionGrouping.key_spec _ _ (same.symm.trans key)).1.symm)
      simp only [scan, ConclusionGrouping.scan, fast, matched, ↓reduceIte]
      exact ih (union_refines_fuse eq r) (union_typed tp tr headers) tailTyped

theorem collect_refines (ps : List Packet) (typed : ∀ r ∈ ps, Typed r) :
    Corresponds (collect ps).output (ConclusionGrouping.group ps) := by
  cases ps with
  | nil => exact .nil
  | cons p ps =>
    exact scan_refines ps (PacketEq.refl p) (typed p (by simp))
      (fun r h => typed r (List.mem_cons_of_mem _ h))

theorem corresponding_length {xs ys : List Packet} (eq : Corresponds xs ys) :
    xs.length = ys.length := by
  induction eq with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem corresponding_membership {xs ys : List Packet} (eq : Corresponds xs ys)
    (ctx : Context) (a : Atom) : (ctx, a) ∈ unpack xs ↔ (ctx, a) ∈ unpack ys := by
  induction eq with
  | nil => rfl
  | cons h _ ih =>
    simp only [unpack, List.flatMap_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at ih ⊢
    simp only [h.1, h.2.2, ih]

theorem collect_packed_membership (ps : List Packet) (typed : ∀ r ∈ ps, Typed r)
    (ctx : Context) (a : Atom) :
    (ctx, a) ∈ unpack (collect ps).output ↔ (ctx, a) ∈ unpack (packed ps) := by
  have observed := corresponding_membership (collect_refines ps typed) ctx a
  rw [ConclusionGrouping.unpack_group] at observed
  exact observed.trans (ConclusionGrouping.packed_membership ps ctx a).symm

theorem collect_membership (ps : List Packet) (typed : ∀ r ∈ ps, Typed r) (ctx : Context) (a : Atom) :
    (ctx, a) ∈ unpack (collect ps).output ↔ (ctx, a) ∈ unpack ps :=
  (collect_packed_membership ps typed ctx a).trans (ConclusionGrouping.packed_membership ps ctx a)

/-- Counts header comparisons and successful unions, without charging trie work
    as a constant. Each successful union removes exactly one dispatch. -/
theorem scan_cost (p : Packet) (ps : List Packet) :
    (scan p ps).comparisons = ps.length ∧
    (scan p ps).output.length + (scan p ps).unions = ps.length + 1 := by
  induction ps generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    cases matchKey : headerCompatible p q with
    | false =>
      obtain ⟨checks, count⟩ := ih q
      constructor
      · simp [scan, matchKey, checks]
      · simp only [scan, matchKey, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    | true =>
      obtain ⟨checks, count⟩ := ih (unionPacket p q)
      constructor
      · simp [scan, matchKey, checks]
      · simp only [scan, matchKey, ↓reduceIte, List.length_cons]
        omega

theorem collect_cost (ps : List Packet) :
    (collect ps).comparisons = ps.length - 1 ∧
    (collect ps).output.length + (collect ps).unions = ps.length := by
  cases ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps => simpa [collect] using scan_cost p ps

theorem collect_compatible_cost (p : Packet) (ps : List Packet) (typed : ∀ r ∈ p :: ps, Typed r)
    (compatible : ∀ r ∈ ps, ConclusionGrouping.compatible p r = true) :
    (collect (p :: ps)).output.length = 1 ∧
    (collect (p :: ps)).comparisons = ps.length ∧ (collect (p :: ps)).unions = ps.length := by
  have length := (corresponding_length (collect_refines (p :: ps) typed)).trans
    (ConclusionGrouping.one_dispatch p ps compatible)
  have check := collect_cost (p :: ps)
  have count := check.2
  rw [length] at count
  exact ⟨length, by simpa using check.1, by simp only [List.length_cons] at count; omega⟩

/-- If each dispatch has a fixed charge, compare all extra collection work
    with the saved dispatch charge. This makes no estimate of trie-union cost
    or of work proportional to the number of paths. -/
theorem dispatch_break_even (ps : List Packet) (dispatchCharge collectionCost : Nat) :
    (collectionCost + (collect ps).output.length * dispatchCharge < ps.length * dispatchCharge) ↔
      collectionCost < (collect ps).unions * dispatchCharge := by
  have counts := (collect_cost ps).2
  have charged := congrArg (· * dispatchCharge) counts
  rw [Nat.add_mul] at charged
  rw [← charged, Nat.add_comm ((collect ps).output.length * dispatchCharge)
    ((collect ps).unions * dispatchCharge)]
  exact Nat.add_lt_add_iff_right

inductive Output (Event : Type) where
  | packet (data : Packet)
  | boundary (event : Event)
  deriving DecidableEq, Repr

/-- An effect or re-entry ends one segment. Each segment starts with new pending
    state. The barrier's effect belongs to the caller, outside the union. -/
def emitSegment (ps : List Packet) (event : Event) : List (Output Event) :=
  (collect ps).output.map Output.packet ++ [.boundary event]

def emitSegments (segments : List (List Packet × Event)) : List (Output Event) :=
  segments.flatMap fun (ps, event) => emitSegment ps event

def effects (stream : List (Output Event)) : List Event :=
  stream.filterMap fun
    | .boundary event => some event
    | .packet _ => none

theorem emit_effect_order (segments : List (List Packet × Event)) :
    effects (emitSegments segments) = segments.map Prod.snd := by
  induction segments with
  | nil => rfl
  | cons segment rest ih =>
    obtain ⟨ps, event⟩ := segment
    have allData : List.filterMap (fun _ : Packet => (none : Option Event)) (collect ps).output = [] := by
      simp
    simpa [emitSegments, emitSegment, effects, List.filterMap_map, Function.comp_def, allData] using
      congrArg (List.cons event) ih

namespace Ex

open ApSpec.ConclusionGrouping.Ex (here ro field atPath)

theorem flush_before_effect :
    emitSegments [([field 0], 5), ([field 1], 6)] =
      [.packet (field 0), .boundary 5, .packet (field 1), .boundary 6] := by decide

/-- A Boolean mask-presence bit cannot establish the uniform header contract. -/
theorem partial_mask_needs_adapter :
    let malformed : Packet := ⟨here, {ro with isProtected := true},
      [{atPath [.fld 0] with isProtected := true}, atPath [.fld 1]]⟩
    (headerKey malformed).isSome = true ∧ keyOf malformed = none := by decide

/-- A fallback merge that reuses the first root's protection mask silently
    changes the second membership. The protected union keeps both bits. -/
theorem protected_union_keeps_incoming_mask :
    let p : Packet := ⟨here, {ro with isProtected := true}, [{atPath [.fld 0] with isProtected := true}]⟩
    let q : Packet := ⟨here, p.header, [{atPath [.fld 1] with isProtected := true}]⟩
    let staleMask : Packet := {p with atoms := p.atoms ++ [atPath [.fld 1]]}
    (unionPacket p q).atoms = p.atoms ++ q.atoms ∧ keyOf staleMask = none := by decide

/-- A root-replacement helper that canonicalizes an exact-only TAINT header
    changes the next comparison, even though its leaves decode identically. -/
theorem exact_only_header_needs_preservation :
    let exactPacket := fun i =>
      let a := atPath [.fld i]
      (⟨here, {ro with tail := .star}, [{a with fact := {a.fact with tail := .exact}}]⟩ : Packet)
    let keep := unionPacket (exactPacket 0) (exactPacket 1)
    let normalize := {keep with header := {keep.header with tail := .must}}
    keep.atoms = normalize.atoms ∧ headerCompatible keep (exactPacket 2) = true ∧
      headerCompatible normalize (exactPacket 2) = false := by decide

end Ex
end ApSpec.ConclusionGroupingImpl
