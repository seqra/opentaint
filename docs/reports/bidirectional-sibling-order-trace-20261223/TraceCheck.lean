import ApSpec.SubsumptionAcrossRuns
namespace ApSpec.SubsumptionAcrossRuns.Trace
open AnyKindsOps AnyKindsOps.Ex PointDelivery.Store PointDelivery.Witness PjPrOps StarGrouping

def actualB4 := [pair (pA ret [f,g] none T) (pE a [h] T) .wo]

def fromTrace (sent : List Member) :=
  let initial := (sent.flatMap (decode ret)).flatMap (c2Pj b4 actualB4)
  let rows := initial.flatMap fun start =>
    (backwards start copyEdge).flatMap fun value =>
      publishPj b4 actualB4 (row start.toPat value)
  (initial, rows)

theorem measured :
    fromTrace (before first) = (starts (before first), published (before first)) ∧
    fromTrace (before reverseOrder) = (starts (before reverseOrder), published (before reverseOrder)) ∧
    (pE r [h] T).n ∈ observe first ∧ (pE r [] T).n ∈ observe first ∧
    observe reverseOrder = [] := by decide
#print axioms measured
end ApSpec.SubsumptionAcrossRuns.Trace
