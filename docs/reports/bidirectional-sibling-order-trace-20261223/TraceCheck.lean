import ApSpec.SubsumptionAcrossRuns
namespace ApSpec.SubsumptionAcrossRuns.Trace
open AnyKindsOps AnyKindsOps.Ex PointDelivery.Store PointDelivery.Witness PjPrOps StarGrouping

def actualB4 := [pair (pA ret [f,g] none T) (pE a [h] T) .wo]
def wrapCopy := summaryEdge (pS a [] [] T) (pS ret [f,g] [fr] T)

def fromTrace (sent : List Member) :=
  let initial := (sent.flatMap (decode ret)).flatMap (c2Pj b4 actualB4)
  let rows := initial.flatMap fun start =>
    (backwards start wrapCopy).flatMap fun value =>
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

/- The B4 rows become the F5 pairs with their ends exchanged.
   h is value and fr is unrelated. -/
def parentRow := row parentPair.exit parentPair.entry.d
def childRow := row childPair.exit childPair.entry.d

/-- Every location copied by the child is also copied by the parent.
    In this STAR-to-STAR transfer the same suffix is kept at both ends. -/
theorem alignedSuffix (s : Path) :
    let p := summaryEdge parentRow.premise parentRow.concl.toPat
    let q := summaryEdge childRow.premise childRow.concl.toPat
    p.premiseAdmits (h :: s) = true ∧ q.premiseAdmits s = true ∧
    p.frm.path ++ (h :: s) = q.frm.path ++ s ∧
    p.to.path ++ (h :: s) = q.to.path ++ s := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

def callerRead (w : Row) :=
  ([parent, child].flatMap (decode ret)).flatMap fun c =>
    applyNew ⟨pZ, false, .B, b4.fieldLimit⟩ .current c w

/-- On A's two B4 inputs, the second read repeats one result.
    The native tree keeps a single copy of that leaf. -/
theorem bothReads :
    (fromTrace (before first)).2 = [childRow, parentRow] ∧
    (fromTrace (before reverseOrder)).2 = [parentRow] ∧
    dropsCovered parentRow childRow = false ∧
    callerRead parentRow = [(pA a [] (some .rw) T).d, (pA a [h] (some .rw) T).d] ∧
    callerRead childRow = [(pA a [h] (some .rw) T).d, (pA a [h] (some .rw) T).d] := by decide

/-- Compare a copy applied directly with the actual admission and
    publication checks on the two demand pairs. -/
theorem nextRun :
    let output := (pE ret [f,g,h] T).n
    let exactRow := row actual.toPat output
    applyEdge actual wrapCopy = [output] ∧
    applyEdge actual (summaryEdge parentPair.entry parentPair.exit) = [output] ∧
    c2Pj f5 [parentPair] actual = [] ∧ c2Pj f5 [childPair] actual = [actual] ∧
    publishPj f5 [parentPair] exactRow = [] ∧ publishPj f5 [childPair] exactRow = [exactRow] := by
  decide
#print axioms alignedSuffix
#print axioms bothReads
#print axioms nextRun
end ApSpec.SubsumptionAcrossRuns.Trace
