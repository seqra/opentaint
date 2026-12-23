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

/-- In branch B, B4 already has the exact exit. The correlated STAR
    conclusion stays whole. Test each end of the extra pair separately. -/
theorem whichEnd :
    let exactRow := row actual.toPat needed
    let withEntry := [parentPair, pair actual.toPat parentPair.exit .rw]
    let withExit := [parentPair, pair parentPair.entry needed.toPat .rw]
    restrictNew b4.cat parentRow.concl (pE a [h] T) = some parentRow.concl ∧
    c2Pj f5 withEntry actual = [actual] ∧
    publishPj f5 withEntry exactRow = [exactRow] ∧
    c2Pj f5 withExit actual = [] ∧ publishPj f5 withExit exactRow = [] := by decide
#print axioms whichEnd

/-- In the all-mark control, F3 saves this NORMAL row. The F5
    caller can read it with no new start for the callee. -/
theorem savedCopy :
    let saved := row (pS a []) (pS ret [f,g] [fr]).n
    c2Pj f5 [] actual = [] ∧
    applyNew ⟨pZ, false, .F, f5.fieldLimit⟩ .savedDirect actual saved = [needed] := by decide
#print axioms savedCopy

namespace SingleCopy
def runB2 : Policy := ⟨2, 1, .B, Catalog.plain⟩
def runF3 : Policy := ⟨3, 2, .F, Catalog.plain⟩
def toB2 := pair (pS ret [] [] T) (pS a [] [] T) .rw
def toF3 := pair toB2.exit toB2.entry .rw
def copyT := summaryEdge toF3.entry toF3.exit
def observed := pE ret [h] T
def backwardRow := row toB2.entry toB2.exit.d
def forwardRow := row actual.toPat observed.n

/-- One backward row. The caller reads an exact field, but the
    handoff uses only the two STAR ends of the published row. -/
theorem oneRow :
    c2Pj runB2 [toB2] observed.d = [toB2.entry.d] ∧
    backwards toB2.entry.d copyT = [toB2.exit.d] ∧
    publishPj runB2 [toB2] backwardRow = [backwardRow] ∧
    applyNew ⟨pZ, false, .B, 1⟩ .current observed.d backwardRow = [actual.toPat.d] ∧
    (buildNew (handoffNew .B [backwardRow.premise] backwardRow.concl.layer
      [backwardRow.concl])).filterMap HPair.toPair = [toF3] := by decide

/-- Both tests reject the descendant. Add only the pair from the read
    and keep the same run policies. -/
theorem exactRead :
    let extra := pair actual.toPat observed .rw
    insideDemand runF3.cat actual.toPat toF3.entry = true ∧
    applyEdge actual copyT = [observed.n] ∧
    c2Pj runF3 [toF3] actual = [] ∧
    publishPj runF3 [toF3] forwardRow = [] ∧
    c2Pj runF3 [toF3, extra] actual = [actual] ∧
    publishPj runF3 [toF3, extra] forwardRow = [forwardRow] := by decide
#print axioms oneRow
#print axioms exactRead
end SingleCopy
end ApSpec.SubsumptionAcrossRuns.Trace
