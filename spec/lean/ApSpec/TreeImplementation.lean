import ApSpec.TreeRefinement
import ApSpec.ConclusionGroupingImpl
import ApSpec.TreeAdmissionImpl
import ApSpec.TreeBucketsImpl
import ApSpec.TreeTransferImpl
import ApSpec.TreeCoverImpl

/-! Composition checks for one typed segment with a fixed, leafwise decoder.
    The local search is complete. B2 completion uses the separate partial trace
    theorem and is outside this composition. -/
namespace ApSpec.TreeImplementation

open ConclusionGrouping (Context Packet Atom)
open ConclusionGroupingImpl (Typed collect)
open TreeRefinement (view links)
open AnyKindsOps (Ctx Role Row)

theorem collected_view {α : Type} (ctx : Context) (decode : Atom → List α) (ps : List Packet)
    (typed : ∀ p ∈ ps, Typed p) (v : α) :
    v ∈ (view ctx decode (collect ps).output).flatten ↔ v ∈ (view ctx decode ps).flatten := by
  simp only [TreeRefinement.view_member, ConclusionGroupingImpl.collect_membership ps typed]

open TreeAdmissionImpl in
def admitted (call : TreeCall.Call) (inputs : TreeCall.Packets Bool) :=
  inputs.flatMap fun packet =>
    let image := TreeCall.imageOf (Label := Bool) call
    let read := scalarRead call
    restore packet image (positives (localTrace read (packet.map image))) true (singleton read)

theorem admitted_eq (call : TreeCall.Call) (inputs : TreeCall.Packets Bool) :
    admitted call inputs = TreeCall.subscriptions call inputs := by
  unfold admitted TreeCall.subscriptions
  have h (packet : List (TreeCall.Leaf Bool)) :=
    (TreeAdmissionImpl.scalar_live call packet).trans (TreeCall.restore_correct call packet)
  simp only [h]

open TreeCall in
theorem collect_call (ctx : Context) (ps : List Packet) (typed : ∀ p ∈ ps, Typed p)
    (call : Call) (decode : Atom → List (Leaf Bool)) :
    let x := view ctx decode (collect ps).output
    let y := view ctx decode ps
    (∀ key, key ∈ starts call x ↔ key ∈ starts call y) ∧
    (∀ link, link ∈ links call x ↔ link ∈ links call y) ∧
    (∀ leaf, leaf ∈ admitted call x ↔ leaf ∈ subscriptions call y) ∧
    (∀ reply, reply ∈ savedEffects call x ↔ reply ∈ savedEffects call y) ∧
    (∀ reply, reply ∈ (admitted call x).flatMap (liveEffectsOf call) ↔ reply ∈ liveEffects call y) := by
  dsimp only
  rw [admitted_eq]
  have h := collected_view ctx decode ps typed
  have e := repartition call h
  exact ⟨e.1, TreeRefinement.links_congr call h, e.2⟩

open TreeKinds TreeTransferImpl in
theorem collect_transfer (c : Context) (ps : List ConclusionGrouping.Packet)
    (typed : ∀ p ∈ ps, Typed p) (decode : Atom → List Leaf) (ctx : Ctx) (role : Role)
    (row : Row) (protect : RowProtection) (k : Coordinate) :
    let x := (view c decode (collect ps).output).flatten
    let y := view c decode ps
    lookup k (rawRowOutputs protect ctx role row x) = rawRowMap protect ctx role row y k ∧
    lookup k ((typedPackets (rowOutputs protect ctx role row x)).flatMap Bucket.values) =
      rowMap protect ctx role row y k ∧
    lookup k (cutOutputs ctx.fieldLimit ctx.start ctx.run1 x) =
      cutMap ctx.fieldLimit ctx.start ctx.run1 y k := by
  dsimp only
  rw [typedPackets_lookup, rawRowOutputs_refines, rowOutputs_refines, cutOutputs_refines]
  have h := collected_view c decode ps typed
  exact ⟨rawRowMap_congr _ _ _ _ h k, rowMap_congr _ _ _ _ h k, cutMap_congr _ _ _ h k⟩

end ApSpec.TreeImplementation
