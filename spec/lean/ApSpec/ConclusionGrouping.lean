import ApSpec.AnyKindsOps

/-!
Grouping conclusions of a single producer after the scalar fixes. Packets denote finite sets of annotated
leaves by membership. Keeping duplicates in the scan gives a stronger ordered witness
before physical trie union removes them. See spec/tree-invariance-and-pass-grouping.md.
-/

namespace ApSpec.ConclusionGrouping

open ApSpec.AnyKindsOps

/-- Final data results of a single synchronous producer segment. -/
inductive Producer where
  | aliases
  | summary
  | rule
  deriving DecidableEq, Repr

/-- An injective invocation ID identifies one input, producer segment and continuation.
    It includes actor, site, full caller state, support and resume point. No result or
    effect may move across a segment boundary. A missing premise excludes ND sets.
    A missing producer marks a barrier, including an unverified consumer. -/
structure Context where
  invocation : Nat
  run : Nat
  direction : Dir
  producer : Option Producer
  premise : Option Pat
  identity : Option Bool
  pendingDemotion : Bool := false
  mayReachInherited : Bool := true
  deriving DecidableEq, Repr

structure Atom where
  fact : Fact
  isProtected : Bool
  deriving DecidableEq, Repr

/-- The runtime GroupKey includes the ANY kind. Encode it in GroupKey.tail.
    The trie carries TAINT marks and paths. An exact TAINT membership has no
    exclusion regardless of the header for the non-exact memberships. -/
structure Packet where
  ctx : Context
  header : GroupKey
  atoms : List Atom
  deriving DecidableEq, Repr

def fits (k : GroupKey) (a : Atom) : Bool :=
  a.fact.layer == k.layer && a.fact.base == k.base && a.isProtected == k.isProtected &&
  match a.fact.mark with
  | .star mx =>
    k.kind == 1 && !k.isProtected && mx == k.markExcl &&
    a.fact.tail == k.tail && a.fact.excl == k.excl
  | .conc m =>
    k.kind == 2 && k.markExcl.isEmpty && m != zeroMark &&
    (if a.fact.tail == .exact then a.fact.excl.isEmpty
     else a.fact.tail == k.tail && a.fact.excl == k.excl)

def allowed (ctx : Context) (k : GroupKey) : Bool :=
  ctx.run > 0 && ctx.producer.isSome && ctx.premise.isSome &&
  !(ctx.mayReachInherited && ctx.run == 2) && k.base != .zero

/-- The input adapter supplies well-formed native trees. The reference checks
    every membership. The implementation can use the typed header invariant. -/
def keyOf (p : Packet) : Option GroupKey :=
  if allowed p.ctx p.header && !p.atoms.isEmpty && p.atoms.all (fits p.header)
  then some p.header else none

def compatible (x y : Packet) : Bool :=
  decide (x.ctx = y.ctx) && (keyOf x).isSome && decide (keyOf x = keyOf y)

def fuse (x y : Packet) : Packet := { x with atoms := x.atoms ++ y.atoms }

theorem key_spec (p : Packet) (k : GroupKey) (h : keyOf p = some k) :
    p.header = k ∧ allowed p.ctx k = true ∧ p.atoms.isEmpty = false ∧ p.atoms.all (fits k) = true := by
  unfold keyOf at h
  split at h
  · rename_i ok
    injection h with hk
    subst k
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact ⟨rfl, ok.1.1, ok.1.2, ok.2⟩
  · contradiction

theorem fuse_key (x y : Packet) (k : GroupKey) (hx : keyOf x = some k) (hy : keyOf y = some k) :
    keyOf (fuse x y) = some k := by
  obtain ⟨ex, ax, nx, fx⟩ := key_spec _ _ hx
  have fy := (key_spec _ _ hy).2.2.2
  have nz : (x.atoms ++ y.atoms).isEmpty = false := by
    cases he : x.atoms with
    | nil => rw [he] at nx; cases nx
    | cons => rfl
  simp only [keyOf, fuse, ex, ax, nz, List.all_append, fx, fy,
    Bool.not_false, Bool.and_true, ↓reduceIte]

/-- The scan cannot absorb an ineligible alternative, another invocation or a different key. -/
theorem merge_guard (x y : Packet) (h : compatible x y = true) :
    x.ctx = y.ctx ∧ keyOf x = keyOf y ∧ (keyOf x).isSome = true ∧ keyOf (fuse x y) = keyOf x := by
  simp only [compatible, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.2, h.1.2, ?_⟩
  cases hx : keyOf x with
  | none => simp [hx] at h
  | some k => exact fuse_key x y k hx (h.2.symm.trans hx)

/-- Start a new pending packet on failure. No search past an intervening packet. -/
def scan (p : Packet) : List Packet → List Packet
  | [] => [p]
  | q :: qs =>
    if compatible p q then scan (fuse p q) qs
    else p :: scan q qs

def group : List Packet → List Packet
  | [] => []
  | p :: ps => scan p ps

def unpack (ps : List Packet) : List (Context × Atom) :=
  ps.flatMap fun p => p.atoms.map (fun a => (p.ctx, a))

theorem unpack_scan (p : Packet) (ps : List Packet) :
    unpack (scan p ps) = unpack (p :: ps) := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    rw [scan]
    split
    · rename_i h
      rw [ih]
      simp [unpack, fuse, (merge_guard p q h).1]
    · have h := ih q
      simp only [unpack, List.flatMap_cons] at h ⊢
      rw [h]

theorem unpack_group (ps : List Packet) : unpack (group ps) = unpack ps := by
  cases ps with
  | nil => rfl
  | cons p ps => exact unpack_scan p ps

/-- Includes any per-leaf side effects represented by their witnesses. -/
theorem downstream {α : Type} (apply : Context × Atom → List α) (ps : List Packet) :
    (unpack (group ps)).flatMap apply = (unpack ps).flatMap apply := by
  rw [unpack_group]

theorem scan_bound (p : Packet) (ps : List Packet) :
    (scan p ps).length ≤ ps.length + 1 := by
  induction ps generalizing p with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [scan]
    split
    · exact Nat.le.step (ih _)
    · exact Nat.succ_le_succ (ih _)

theorem dispatch_bound (ps : List Packet) : (group ps).length ≤ ps.length := by
  cases ps with
  | nil => exact Nat.le_refl _
  | cons p ps => exact scan_bound p ps

theorem one_dispatch (p : Packet) (ps : List Packet)
    (h : ∀ q ∈ ps, compatible p q = true) : (group (p :: ps)).length = 1 := by
  change (scan p ps).length = 1
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    rw [scan, if_pos hq]
    apply ih
    intro r hr
    have e := (merge_guard p q hq).2.2.2
    simpa only [compatible, e, show (fuse p q).ctx = p.ctx from rfl] using
      h r (List.mem_cons_of_mem q hr)

/-- Set union is modeled by removing repeated atoms in the eligible packets. -/
def compact (p : Packet) : Packet :=
  if (keyOf p).isSome then { p with atoms := p.atoms.eraseDups } else p

def packed (ps : List Packet) := (group ps).map compact

theorem mem_compact (p : Packet) (a : Atom) :
    (compact p).ctx = p.ctx ∧ (a ∈ (compact p).atoms ↔ a ∈ p.atoms) := by
  unfold compact
  split <;> simp

theorem mem_unpack (ps : List Packet) (c : Context) (a : Atom) :
    (c, a) ∈ unpack ps ↔ ∃ p ∈ ps, p.ctx = c ∧ a ∈ p.atoms := by
  simp only [unpack, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, _, ha, hc, rfl⟩
    exact ⟨p, hp, hc, ha⟩
  · rintro ⟨p, hp, hc, ha⟩
    exact ⟨p, hp, a, ha, hc, rfl⟩

theorem packed_membership (ps : List Packet) (c : Context) (a : Atom) :
    (c, a) ∈ unpack (packed ps) ↔ (c, a) ∈ unpack ps := by
  have h : (c, a) ∈ unpack (packed ps) ↔ (c, a) ∈ unpack (group ps) := by
    simp only [mem_unpack, packed, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hc, ha⟩
      exact ⟨p, hp, (mem_compact p a).1.symm.trans hc, (mem_compact p a).2.mp ha⟩
    · rintro ⟨p, hp, hc, ha⟩
      exact ⟨compact p, ⟨p, hp, rfl⟩, (mem_compact p a).1.trans hc, (mem_compact p a).2.mpr ha⟩
  rwa [unpack_group] at h

/-- Count downstream packet visits only. The merge work and number of denoted leaves are separate. -/
theorem strict_saving (p q : Packet) (qs : List Packet)
    (h : ∀ t ∈ q :: qs, compatible p t = true) :
    (packed (p :: q :: qs)).length = 1 ∧
    (p :: q :: qs).length = (packed (p :: q :: qs)).length + (qs.length + 1) := by
  simp only [packed, List.length_map, one_dispatch p _ h, List.length_cons]
  exact ⟨True.intro, Nat.add_comm (qs.length + 1) 1⟩

/-- Compose several independently checked producer boundaries. Observations include
    visible producer effects in order. A stateful adapter must include any state that
    affects a later read. This property is a hypothesis on each adapter. -/
def Same (xs ys : List Packet) : Prop :=
  ∀ c a, (c, a) ∈ unpack xs ↔ (c, a) ∈ unpack ys

structure Step (Event : Type) where
  run : List Packet → List Event × List Packet
  invariant : ∀ xs ys, Same xs ys →
    (run xs).1 = (run ys).1 ∧ Same (run xs).2 (run ys).2

def execute {Event : Type} (send : List Packet → List Packet) :
    List (Step Event) → List Packet → List Event × List Packet
  | [], ps => ([], ps)
  | step :: steps, ps =>
    let result := step.run ps
    let rest := execute send steps (send result.2)
    (result.1 ++ rest.1, rest.2)

theorem chain {Event : Type} (steps : List (Step Event)) (xs ys : List Packet) (same : Same xs ys) :
    (execute packed steps xs).1 = (execute id steps ys).1 ∧
    Same (execute packed steps xs).2 (execute id steps ys).2 := by
  induction steps generalizing xs ys with
  | nil => exact ⟨rfl, same⟩
  | cons step steps ih =>
    obtain ⟨events, data⟩ := step.invariant xs ys same
    have next : Same (packed (step.run xs).2) (step.run ys).2 :=
      fun c a => (packed_membership _ c a).trans (data c a)
    obtain ⟨rest, last⟩ := ih _ _ next
    simp only [execute, id, events, rest]
    exact ⟨True.intro, last⟩

namespace Ex

def here : Context := {
  invocation := 1, run := 6, direction := .B, producer := some .rule,
  premise := some ⟨.var 1, [], .star, .conc 1, []⟩, identity := some false,
  mayReachInherited := false }
def ro : GroupKey := ⟨2, .D, .var 2, [], [], .any (some .ro), false⟩
def atPath (path : Path) : Atom := ⟨⟨⟨.var 2, path, .any (some .ro), .conc 1, []⟩, .D⟩, false⟩
def field (i : Nat) : Packet := ⟨here, ro, [atPath [.fld i]]⟩
def siblings (n : Nat) := field n :: (List.range n).map field

/-- An unbounded family of distinct read-only field paths. -/
theorem sibling_cost (n : Nat) :
    (siblings n).length = n + 1 ∧ (packed (siblings n)).length = 1 := by
  refine ⟨by simp [siblings], ?_⟩
  rw [packed, List.length_map]
  apply one_dispatch
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  rfl

theorem seven_siblings : (siblings 6).length = 7 ∧ (packed (siblings 6)).length = 1 ∧
    (unpack (packed (siblings 6))).length = 7 := by decide

theorem duplicate_sibling : packed [field 0, field 1, field 0] =
    [⟨here, ro, [atPath [.fld 0], atPath [.fld 1]]⟩] := by decide

def changed (c : Context) : Packet := { field 0 with ctx := c }

/-- The dispatch improvement applies to every iteration and producer on a safe segment. -/
theorem all_sites (n : Nat) (dir : Dir) (site : Producer) :
    let c := { here with run := n + 1, direction := dir, producer := some site }
    let first := changed c
    let second := { field 1 with ctx := c }
    (packed [first, second]).length = 1 := by
  dsimp only
  rw [packed, List.length_map]
  apply one_dispatch
  intro q hq
  have eq := List.mem_singleton.mp hq
  subst q
  simp only [compatible, changed, field, keyOf, allowed, here, decide_eq_true (Nat.succ_pos _),
    decide_true, Bool.true_and, Bool.false_and, Bool.not_false]
  rfl

def flow (i : Nat) : Packet :=
  let c := { here with
    run := 1, direction := .F, producer := some .aliases,
    premise := some ⟨.var 1, [], .star, .STAR, []⟩, identity := none }
  ⟨c, ⟨1, .N, .var 2, [], [], .star, false⟩,
    [⟨⟨⟨.var 2, [.fld i], .star, .STAR, []⟩, .N⟩, false⟩]⟩

def exact (m : Nat) : Packet :=
  let c := { here with
    run := 3, direction := .F, producer := some .rule,
    premise := some ⟨.zero, [], .exact, .conc zeroMark, []⟩ }
  ⟨c, ⟨2, .N, .var 2, [], [], .must, true⟩,
    [⟨⟨⟨.var 2, [], .exact, .conc m, []⟩, .N⟩, true⟩]⟩

theorem forward_and_backward :
    let b2 := changed { here with run := 2, producer := some .summary }
    let exposed := { b2 with ctx := { b2.ctx with mayReachInherited := true } }
    (packed [flow 0, flow 1]).length = 1 ∧
    (packed [b2, b2]).length = 1 ∧
    packed [exposed, exposed] = [exposed, exposed] ∧
    (packed [exact 1, exact 2]).length = 1 ∧
    (unpack (packed [exact 1, exact 2])).length = 2 := by decide

/-- Two valid data headers for one premise. A WO result must separate two RO
    alternatives, even though all three share the same continuation. -/
theorem header_barrier :
    let a := atPath [.fld 3]
    let b : Packet := ⟨here, { ro with tail := .any (some .wo) },
      [⟨{ a.fact with tail := .any (some .wo) }, false⟩]⟩
    keyOf b = some b.header ∧
    packed [field 0, b, field 1] = [field 0, b, field 1] := by decide

/-- A forward rule produces different marks at different depths and paths.
    Packing keeps exactly two correlated memberships. -/
theorem path_mark_pairs :
    let first := exact 1
    let second := exact 2
    let atom := fun m path => (⟨⟨⟨.var 2, path, .exact, .conc m, []⟩, .N⟩, true⟩ : Atom)
    let x := atom 1 [.fld 1]
    let y := atom 2 [.fld 2, .fld 3]
    packed [{ first with atoms := [x] }, { second with atoms := [y] }] =
      [{ first with atoms := [x, y] }] := by decide

/-- A new input, call state, producer, header or observation ends the segment. -/
theorem barriers :
    let sep := changed { here with producer := none }
    let a := field 0
    group [a, sep, field 1] = [a, sep, field 1] ∧
    compatible a (changed { here with invocation := 2 }) = false ∧
    compatible a (changed { here with producer := some .aliases }) = false ∧
    compatible a (changed { here with direction := .F }) = false ∧
    compatible a (changed { here with run := 4 }) = false ∧
    compatible a (changed { here with identity := none }) = false ∧
    compatible a (changed { here with identity := some true }) = false ∧
    compatible a (changed { here with pendingDemotion := true }) = false ∧
    compatible a (changed { here with premise := some ⟨.var 3, [], .star, .conc 1, []⟩ }) = false ∧
    keyOf (changed { here with premise := none }) = none ∧
    keyOf (changed { here with run := 2, mayReachInherited := true }) = none := by decide

/-- TAINT marks and paths are payload. A later member must still fit the header. -/
theorem mixed_memberships :
    let a := atPath [.fld 0]
    let b := atPath [.fld 1]
    let candidate := fun f : Fact => keyOf ⟨here, ro, [a, ⟨f, false⟩]⟩
    candidate b.fact = some ro ∧
    candidate { b.fact with layer := .N } = none ∧
    candidate { b.fact with base := .var 3 } = none ∧
    candidate { b.fact with mark := .conc 2 } = some ro ∧
    candidate { b.fact with tail := .any (some .rw) } = none ∧
    candidate { b.fact with tail := .exact } = some ro ∧
    candidate { b.fact with excl := [.fld 2] } = none ∧
    candidate { b.fact with path := [.fld 1, .elem] } = some ro ∧
    keyOf ⟨here, ro, [a, { b with isProtected := true }]⟩ = none := by decide

end Ex
end ApSpec.ConclusionGrouping
