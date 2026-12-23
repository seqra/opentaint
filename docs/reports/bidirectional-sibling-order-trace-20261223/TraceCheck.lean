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

def reordered := [[left], [right]]

/-- Each branch sends a separate packet. Only their order changes. -/
theorem arrival :
    before scalar = [right, left] ∧ before reordered = [left, right] ∧
    schedule scalar [toRight,toLeft] = decodeTrace first ∧
    schedule reordered [toRight,toLeft] = decodeTrace reverseOrder ∧
    (current first).1 = (current reverseOrder).1 ∧
    before first = [child, parent] ∧ before reverseOrder = [parent] ∧
    guidance (before first) = [childPair, parentPair] ∧
    guidance (before reverseOrder) = [parentPair] ∧
    c2Pj f5 (guidance (before first)) actual = [actual] ∧
    c2Pj f5 (guidance (before reverseOrder)) actual = [] ∧
    (pE r [] T).n ∈ observe first ∧ observe reverseOrder = [] := by decide
#print axioms arrival
end ApSpec.SubsumptionAcrossRuns.Trace
