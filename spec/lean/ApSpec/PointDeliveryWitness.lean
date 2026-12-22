import ApSpec.PointDeliveryStore

/-! Finite regressions for PassGroupingReportTest. The comparison starts at
the B4 point. The B4 input pair and F5 actual come from the five-run trace.
All observations below are computed, including the B4 output pairs. -/

namespace ApSpec.PointDelivery.Witness
open Store

def parent : Member := ([1, 2], .an 1)
def child : Member := ([1, 2, 3], .an 1)
def sibling : Member := ([1, 2, 5], .an 1)

def first := [[child], [parent]]
def reverseOrder := [[parent], [child]]
def packed := [[child, parent]]

def current (ps : List (List Member)) :=
  FocusedTaintGroup.run FocusedTaintGroup.K true 4 [] (ps.map packet)

def before (ps : List (List Member)) := (current ps).2.flatMap positions
def after (ps : List (List Member)) := (run (steps 4 [] ps)).flatMap Delta.sent

theorem same_store_different_sends :
    (current first).1 = (current reverseOrder).1 ∧ (current first).1 = (current packed).1 ∧
    positions (current first).1 = [parent] ∧
    before first = [child, parent] ∧ before reverseOrder = [parent] ∧ before packed = [parent] := by
  decide

theorem all_orders :
    after first = [child, parent] ∧ after reverseOrder = [parent, child] ∧
    after packed = [parent, child] ∧ after [[parent, child]] = [parent, child] ∧
    after [[parent]] = [parent] ∧
    after [[parent], [child, sibling], [sibling], [child]] = [parent, child, sibling] := by
  decide

/-- One parent cannot discharge a different mark or a different full path.
Replaying the same packed members creates no additional work. -/
theorem path_and_mark :
    let other : Member := ([1, 2, 3], .an 2)
    let ps := [[parent], [child, other, sibling], [sibling, other, child]]
    before ps = [parent, other] ∧ after ps = [parent, other, child, sibling] := by
  decide

/-- Keeping only previously suppressed inputs forgets a former visible child. -/
theorem retirement :
    let replace : Step Member := ⟨[parent], [parent]⟩
    let again : Step Member := ⟨[child], [parent]⟩
    missing [child] [] replace = [] ∧ missing [parent] [] again = [child] ∧
    retire [child] [] replace = [child] ∧
    missing [parent] (retire [child] [] replace) again = [] ∧
    after [[child], [parent], [child]] = [child, parent] := by
  decide

/-- Never veto a canonical re-emission. An empty raw projection can still
change the visible RW header. -/
theorem generated :
    run [⟨[], [child]⟩, ⟨[], []⟩, ⟨[child], [child]⟩] =
      [⟨[child], []⟩, ⟨[], []⟩, ⟨[child], []⟩] := by
  decide

open AnyKindsOps AnyKindsOps.Ex PjPrOps

def b4 : Policy := ⟨4, 3, .B, Catalog.plain⟩
def f5 : Policy := ⟨5, 4, .F, Catalog.plain⟩
def incoming := [pair (pA ret [f,g] none T) (pE a [h] T) .rw]
def copyEdge := summaryEdge (pS a []) (pS ret [f,g] [fr])
def passEdge (path : Path) := summaryEdge (pS x path) (pS r [] [fr])

def applyEdge (value : Fact) (edge : Edge) : List Fact :=
  match concatProd value edge false true false with
  | .fact out => [out]
  | _ => []

def backwards (value : Fact) (edge : Edge) : List Fact :=
  (revEdge edge).toList.flatMap (applyEdge value)

/-- Check the two reversed STAR moves. The unqualified ANY from concatProd
takes the RW kind for this move. The point has limit three. -/
def offer (path : Path) : List Fact :=
  (backwards (pA r [] (some .rw) T).d (passEdge path)).map fun v =>
    limitNew b4.fieldLimit pZ false (v.withKind .rw)

def decode (base : Base) : Member → List Fact
  | (path, .an m) => [(pA base (path.map Acc.fld) (some .rw) (.conc m)).d]
  | _ => []

theorem offered :
    offer [f,g,h] = decode x child ∧ offer [f,g] = decode x parent := by
  decide

/-- The bind changes only the base from wrapped to ret. -/
def starts (sent : List Member) :=
  (sent.flatMap (decode ret)).flatMap (c2Pj b4 incoming)

def published (sent : List Member) :=
  (starts sent).flatMap fun start =>
    (backwards start copyEdge).flatMap fun value =>
      publishPj b4 incoming (row start.toPat value)

def guidance (sent : List Member) :=
  (buildNew ((published sent).flatMap fun out =>
    handoffNew .B [out.premise] out.concl.layer [out.concl])).filterMap HPair.toPair

def childPair := pair (pS a [h] [] T) (pS ret [f,g,h] [] T) .rw
def parentPair := pair (pS a [] [fr] T) (pS ret [f,g] [] T) .rw

theorem rows :
    starts (after packed) = [(pS ret [f,g] [] T).d, (pS ret [f,g,h] [] T).d] ∧
    guidance (before first) = [childPair, parentPair] ∧
    guidance (before reverseOrder) = [parentPair] ∧ guidance (before packed) = [parentPair] ∧
    guidance (after first) = [childPair, parentPair] ∧
    guidance (after reverseOrder) = [parentPair, childPair] ∧
    guidance (after packed) = [parentPair, childPair] := by
  decide

def actual := (pE a [h] T).n

theorem strict_child :
    c2Pj f5 [parentPair] actual = [] ∧ c2Pj f5 [childPair] actual = [actual] := by
  decide

/-- Execute the forward copy and C5, then the identity bind and the child
move. Observe the exact NORMAL value at the exit rule. -/
def result (sent : List Member) :=
  let pairs := guidance sent
  (c2Pj f5 pairs actual).flatMap fun start =>
    (applyEdge start copyEdge).flatMap fun raw =>
      (publishPj f5 pairs (row start.toPat raw)).flatMap fun out =>
        (applyEdge out.concl (summaryEdge (pS ret []) (pS x []))).flatMap fun wrapped =>
          applyEdge wrapped (passEdge [f,g,h])

theorem result_regression :
    result (before first) = [(pE r [] T).n] ∧ result (before reverseOrder) = [] ∧
    result (before packed) = [] ∧ result (after first) = [(pE r [] T).n] ∧
    result (after reverseOrder) = [(pE r [] T).n] ∧ result (after packed) = [(pE r [] T).n] ∧
    result (after [[parent]]) = [] := by
  decide

/-- A separate counterexample to testing C2 alone. Keep the same entry,
actual and raw result. A longer STAR exit preserves one more field. -/
def exitAt (path : Path) := pair (pA a [] none T) (pS ret path [] T) .rw
def f7 : Policy := ⟨7, 6, .F, Catalog.plain⟩
def shallow := (pE a [] T)
def deep := row shallow (pE ret [f,g] T).n

theorem budget :
    c2Pj f7 [exitAt []] shallow.n = [shallow.n] ∧
    c2Pj f7 [exitAt [f]] shallow.n = [shallow.n] ∧
    publishPj f7 [exitAt []] deep = [row shallow (pA ret [f] (some .wo) T).d] ∧
    publishPj f7 [exitAt [f]] deep = [deep] := by
  decide

end ApSpec.PointDelivery.Witness
