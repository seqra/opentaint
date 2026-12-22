import ApSpec.SappImpl

/-! Fixed ordinary restricted calls at the callee base. A packet is a finite list of annotated
    caller leaves. Field limits, C2, current row application, and RR1 use the existing scalar
    operations. The row input is the fixed set of available publications, records, views and
    single-member targets. The model describes membership after those deliveries, before
    downstream canonicalization, and has no scheduling, C5 closure, ND joins or run-1 requests.
    The label is opaque provenance carried alongside a leaf and its effects. -/

namespace ApSpec.TreeCall

open ApSpec.AnyKindsOps
open ApSpec.PjPrOps

structure TargetRow where
  id : Nat
  premise : Pat
  normal : Bool
  deriving DecidableEq, Repr

structure Call where
  policy : Policy
  callerPremise : Pat
  callerLayer : Layer
  pairs : List Pair
  directRecords : List Row := []
  oppositeViews : List Row := []
  currentRows : List Row := []
  savedTargets : List TargetRow := []
  currentTargets : List TargetRow := []

def Call.context (call : Call) : Ctx :=
  ⟨call.callerPremise, false, call.policy.dir, call.policy.fieldLimit⟩

structure Leaf (Label : Type) where
  fact : Fact
  label : Label
  deriving DecidableEq, Repr

abbrev Packets (Label : Type) := List (List (Leaf Label))

inductive Effect (Label : Type) where
  | reply (label : Label) (value : Fact)
  | target (label : Label) (row : TargetRow) (layer : Layer)
  deriving DecidableEq, Repr

def SameLeaves (left right : Packets Label) : Prop :=
  ∀ leaf, leaf ∈ left.flatten ↔ leaf ∈ right.flatten

def startsOf (call : Call) (leaf : Leaf Label) : List Fact :=
  c2Pj call.policy call.pairs leaf.fact

def eligible (call : Call) (leaf : Leaf Label) : Bool :=
  !(startsOf call leaf).isEmpty

/-- One complete local C2 query. Retain the successful bounded inputs before the
    engine coalesces equal initial keys. An original offer can have repeated images. -/
def imageOf (call : Call) (leaf : Leaf Label) : Fact :=
  limit leaf.fact call.policy.fieldLimit

def emissions (call : Call) (packet : List (Leaf Label)) : List (Fact × Fact) :=
  packet.flatMap fun leaf => (startsOf call leaf).map fun key => (imageOf call leaf, key)

def mask (call : Call) (packet : List (Leaf Label)) : List Fact :=
  ((emissions call packet).map Prod.fst).eraseDups

def restore (call : Call) (packet : List (Leaf Label)) : List (Leaf Label) :=
  packet.filter fun leaf => decide (imageOf call leaf ∈ mask call packet)

theorem same_image (call : Call) (x y : Leaf Label)
    (h : imageOf call x = imageOf call y) : startsOf call x = startsOf call y := by
  unfold imageOf at h
  simp only [startsOf, c2Pj, h]

theorem mask_correct (call : Call) (packet : List (Leaf Label)) (x : Leaf Label) (hx : x ∈ packet) :
    imageOf call x ∈ mask call packet ↔ eligible call x = true := by
  simp only [mask, List.mem_eraseDups, List.mem_map, emissions, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨leaf, _, key, hk, rfl⟩, heq⟩
    rw [same_image call leaf x heq] at hk
    unfold eligible
    cases hs : startsOf call x with
    | nil => simp [hs] at hk
    | cons => rfl
  · intro yes
    unfold eligible at yes
    cases hs : startsOf call x with
    | nil => simp [hs] at yes
    | cons k ks =>
      exact ⟨_, ⟨x, hx, k, by simp [hs], rfl⟩, rfl⟩

/-- A mask reconstructed on original memberships, including suffix and label, realizes
    precisely the scalar enrollment decision even when inputs share keys. -/
theorem restore_correct (call : Call) (packet : List (Leaf Label)) :
    restore call packet = packet.filter (eligible call) := by
  apply List.filter_congr
  intro leaf h
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, mask_correct call packet leaf h])

/-- Link cache entries for explicit local pairs, before set insertion. The native
    callback keeps the original PJ start and its NZ1 key (SappImpl IP3). -/
def installedKeys (call : Call) (leaf : Leaf Label) : List Pat :=
  let cut := imageOf call leaf
  (entriesOf call.pairs).flatMap fun entry =>
    if pjApplies call.policy entry.forget cut.toPat.forget then
      (emitPj call.policy entry (entryKindOf call.pairs entry) cut).flatMap fun start =>
        ApSpec.SappImpl.linkKeys start.toPat
    else []

/-- The existing scalar reader models rows under the normalized key. -/
def pjKeys (call : Call) (leaf : Leaf Label) : List Pat :=
  ApSpec.SappExamples.pjLinks call.policy call.pairs leaf.fact

def savedReplies (call : Call) (leaf : Leaf Label) : List Fact :=
  call.directRecords.flatMap (readRecordR call.context leaf.fact) ++
  call.oppositeViews.flatMap (applyNew call.context .savedOpposite leaf.fact)

def liveReplies (call : Call) (leaf : Leaf Label) : List Fact :=
  call.currentRows.flatMap (readRunRow call.context leaf.fact (pjKeys call leaf))

def savedEffectsOf (call : Call) (leaf : Leaf Label) : List (Effect Label) :=
  (savedReplies call leaf).map (.reply leaf.label) ++
    call.savedTargets.flatMap fun target =>
      if call.policy.dir == .B || target.premise.base == .zero then []
      else (targetBind call.context .savedDirect (target.premise.tail != .must)
        call.callerLayer target.normal target.premise leaf.fact).toList.map (.target leaf.label target)

def liveEffectsOf (call : Call) (leaf : Leaf Label) : List (Effect Label) :=
  (liveReplies call leaf).map (.reply leaf.label) ++
    call.currentTargets.flatMap fun target =>
      let direct := (targetBind call.context .current false call.callerLayer target.normal
        target.premise leaf.fact).toList
      let projected := if (pjKeys call leaf).contains target.premise then
        (targetPr call.context call.callerLayer target.normal target.premise leaf.fact).toList
        else []
      (direct ++ projected).map (.target leaf.label target)

def starts (call : Call) (packets : Packets Label) : List Fact :=
  packets.flatMap fun packet => packet.flatMap (startsOf call)

def subscriptions (call : Call) (packets : Packets Label) : List (Leaf Label) :=
  packets.flatMap (List.filter (eligible call))

def savedEffects (call : Call) (packets : Packets Label) : List (Effect Label) :=
  packets.flatMap fun packet => packet.flatMap (savedEffectsOf call)

def liveEffects (call : Call) (packets : Packets Label) : List (Effect Label) :=
  (subscriptions call packets).flatMap (liveEffectsOf call)

/-- Every observed membership has a leaf witness and every leaf's C2 emissions are kept. -/
theorem mem_starts (call : Call) (packets : Packets Label) (start : Fact) :
    start ∈ starts call packets ↔
      ∃ leaf ∈ packets.flatten, start ∈ startsOf call leaf := by
  simp only [starts, List.mem_flatMap, List.mem_flatten]
  constructor
  · rintro ⟨packet, packetIn, leaf, leafIn, emitted⟩
    exact ⟨leaf, ⟨packet, packetIn, leafIn⟩, emitted⟩
  · rintro ⟨leaf, ⟨packet, packetIn, leafIn⟩, emitted⟩
    exact ⟨packet, packetIn, leaf, leafIn, emitted⟩

/-- C2 admissions are local to the original leaf, even when the bounded image is shorter. -/
theorem mem_subscriptions (call : Call) (packets : Packets Label) (leaf : Leaf Label) :
    leaf ∈ subscriptions call packets ↔ leaf ∈ packets.flatten ∧ eligible call leaf = true := by
  simp only [subscriptions, List.mem_flatMap, List.mem_filter, List.mem_flatten]
  constructor
  · rintro ⟨packet, packetIn, leafIn, allowed⟩
    exact ⟨⟨packet, packetIn, leafIn⟩, allowed⟩
  · rintro ⟨⟨packet, packetIn, leafIn⟩, allowed⟩
    exact ⟨packet, packetIn, leafIn, allowed⟩

/-- Saved replay uses every original leaf, without the live C2 gate. -/
theorem mem_savedEffects (call : Call) (packets : Packets Label) (effect : Effect Label) :
    effect ∈ savedEffects call packets ↔
      ∃ leaf ∈ packets.flatten, effect ∈ savedEffectsOf call leaf := by
  simp only [savedEffects, List.mem_flatMap, List.mem_flatten]
  constructor
  · rintro ⟨packet, packetIn, leaf, leafIn, read⟩
    exact ⟨leaf, ⟨packet, packetIn, leafIn⟩, read⟩
  · rintro ⟨leaf, ⟨packet, packetIn, leafIn⟩, read⟩
    exact ⟨packet, packetIn, leaf, leafIn, read⟩

/-- The live match uses the same original leaf and its own PJ keys against all current rows. -/
theorem mem_liveEffects (call : Call) (packets : Packets Label) (effect : Effect Label) :
    effect ∈ liveEffects call packets ↔
      ∃ leaf ∈ packets.flatten, eligible call leaf = true ∧ effect ∈ liveEffectsOf call leaf := by
  simp only [liveEffects, List.mem_flatMap, mem_subscriptions, and_assoc]

/-- The data path is the existing scalar A1, A2, A5 and A6 algorithm. -/
theorem scalar_replies_eq_applyAtCallR (call : Call) (leaf : Leaf Label) :
    savedReplies call leaf ++ (if eligible call leaf then liveReplies call leaf else []) =
      applyAtCallR call.context leaf.fact
        (ApSpec.SappExamples.newInput call.policy call.pairs call.directRecords
          call.oppositeViews call.currentRows leaf.fact) := by
  cases h : (c2Pj call.policy call.pairs leaf.fact).isEmpty <;>
    simp [savedReplies, liveReplies, eligible, startsOf, pjKeys, ApSpec.SappExamples.newInput, applyAtCallR, h]

/-- Arbitrary repartition, including permutations, duplicates and overlapping packets. -/
theorem repartition (call : Call) {left right : Packets Label} (same : SameLeaves left right) :
    (∀ start, start ∈ starts call left ↔ start ∈ starts call right) ∧
    (∀ leaf, leaf ∈ subscriptions call left ↔ leaf ∈ subscriptions call right) ∧
    (∀ effect, effect ∈ savedEffects call left ↔ effect ∈ savedEffects call right) ∧
    (∀ effect, effect ∈ liveEffects call left ↔ effect ∈ liveEffects call right) := by
  unfold SameLeaves at same
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro start
    simp only [mem_starts, same]
  · intro leaf
    simp only [mem_subscriptions, same]
  · intro effect
    simp only [mem_savedEffects, same]
  · intro effect
    simp only [mem_liveEffects, same]

/-- The legacy packet gate admits every leaf whenever the packet contains a C2 witness. -/
def packetSubscriptions (call : Call) (packets : Packets Label) : List (Leaf Label) :=
  packets.flatMap fun packet => if packet.any (eligible call) then packet else []

def packetLiveEffects (call : Call) (packets : Packets Label) : List (Effect Label) :=
  (packetSubscriptions call packets).flatMap (liveEffectsOf call)

namespace Ex

open ApSpec.AnyKindsOps.Ex

def policy : Policy := ⟨3, 2, .F, Catalog.plain⟩
def demand : List Pair := [pair (pS x []) (pS ret []) .rw]

/-- Executable NZ1 and C5 for the callee's return from a FLOW exact start. -/
def currentRows : List Row :=
  publishPj policy demand (row (pE x []) (pE ret []).n)

def call : Call := {
  policy
  callerPremise := pE x [] T
  callerLayer := .N
  pairs := demand
  currentRows
}

def root : Leaf Bool := ⟨(pE x [] T).n, false⟩
def suffix : Leaf Bool := ⟨(pE x [f] T).n, true⟩
def whole : Packets Bool := [[root, suffix]]
def separate : Packets Bool := [[root], [suffix]]

theorem f3_start_and_publication :
    startsOf call root = [(pE x []).n] ∧ startsOf call suffix = [] ∧
    currentRows = [row (pS x []) (pS ret []).n] := by decide

theorem f3_same_members : SameLeaves whole separate := by
  intro leaf
  simp [whole, separate]

theorem f3_packet_gate_counterexample :
    starts call whole = starts call separate ∧
    packetLiveEffects call whole =
      [.reply false (pE ret [] T).n, .reply true (pE ret [f] T).n] ∧
    packetLiveEffects call separate = [.reply false (pE ret [] T).n] ∧
    liveEffects call whole = [.reply false (pE ret [] T).n] ∧
    liveEffects call separate = [.reply false (pE ret [] T).n] := by decide

theorem f3_saved_replay_ungated :
    let saved := { call with pairs := [], directRecords := call.currentRows, currentRows := [] }
    starts saved [[suffix]] = [] ∧ subscriptions saved [[suffix]] = [] ∧
      savedEffects saved [[suffix]] = [.reply true (pE ret [f] T).n] := by decide

def cutCall : Call :=
  { call with pairs := [pair (pA x [f,f] none T) (pS ret [] [] T) .rw] }

def longF : Leaf Bool := ⟨(pE x [f,f,f] T).n, false⟩
def longG : Leaf Bool := ⟨(pE x [f,f,g] T).n, true⟩
def other : Leaf Bool := ⟨(pE x [g] T).n, true⟩

theorem shared_image :
    (mask cutCall [longF, longG, other]).length = 1 ∧
    startsOf cutCall longF = startsOf cutCall longG ∧
    restore cutCall [longF, longG, other] = [longF, longG] := by decide

/-- SappExamples C3 with local pairs only. No inherited static completion. -/
theorem pj_cache :
    let c := { call with policy := pol2, pairs := ApSpec.SappExamples.m1Pairs }
    let leaf : Leaf Bool := ⟨(pS ret []).n, false⟩
    startsOf c leaf = [(pE ret [f]).n] ∧
    installedKeys c leaf = [pE ret [f], pS ret [f]] ∧
    pjKeys c leaf = [pS ret [f]] := by decide

end Ex
end ApSpec.TreeCall
