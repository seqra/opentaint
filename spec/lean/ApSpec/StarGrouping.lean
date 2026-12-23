import ApSpec.PointDeliveryWitness
import ApSpec.AnyKindsEmission

/-! Test whether the retained STAR pair suffices after the child has been
subsumed. Only the current delivery rule is used. The C2 and C5 switches
are independent experiments on ordinary, concrete forward entries. -/

namespace ApSpec.StarGrouping

open AnyKindsOps AnyKindsOps.Ex PjPrOps PointDelivery.Witness

def parentRow := row (pS ret [f,g] [] T) (pS a [] [fr] T).d
def childRow := row (pS ret [f,g,h] [] T) (pS a [h] [] T).d
def needed := (pE ret [f,g,h] T).n

theorem point_to_rows :
    subsumes (pA x [f,g] (some .rw) T).d (pA x [f,g,h] (some .rw) T).d = true ∧
    published [parent] = [parentRow] ∧ published [child] = [childRow] ∧
    rowCovers parentRow childRow = false ∧
    reverseRecordLeaf .B parentRow.premise parentRow.concl = none := by decide

/-- Compare the two STAR moves as path transformers only. Neither DEMAND row
is an available NORMAL record. -/
theorem same_move :
    applyEdge needed (summaryEdge parentRow.premise parentRow.concl.toPat) = [actual] ∧
    applyEdge needed (summaryEdge childRow.premise childRow.concl.toPat) = [actual] ∧
    insideDemand f5.cat actual.toPat parentPair.entry = true ∧
    applyEdge actual copyEdge = [needed] ∧
    restrictNew f5.cat needed parentPair.exit = some needed ∧
    f5.c5Budget parentPair.exit = 3 := by decide

open AnyKindsEmission in
theorem exempt : Exempt false ⟨[], .star, .taint⟩ ⟨[3], .exact, .taint⟩ :=
  .inr ⟨rfl, rfl, 3, [], rfl⟩

/-- Isolated experiment. Retain the entire exact input when its mark,
base, path, budget and exclusions fit an ordinary concrete STAR entry. -/
def grant (policy : Policy) (entry input : Pat) : Bool :=
  policy.dir == .F && policy.run > 2 && entry.base != .static && entry.base != .zero &&
  entry.tail == .star && input.tail == .exact && !entry.mark.isStar && entry.mark == input.mark &&
  entry.path.length < input.path.length && validDemand entry && policy.fitsBudget entry &&
  policy.legalInitial input && insideDemand policy.cat input entry

def admit (enabled : Bool) (policy : Policy) (pairs : List Pair) (value : Fact) :=
  let bounded := limit value policy.fieldLimit
  let extra := enabled && pairs.any fun pr => grant policy pr.entry bounded.toPat
  let old := c2Pj policy pairs value
  if extra then dedup (old ++ [bounded]) else old

/-- C5 of PjPrOps.publishPj, varying only the test on the input premise. -/
def publish (enabled : Bool) (policy : Policy) (pairs : List Pair) (out : Row) : List Row :=
  let normal := nz1 out
  let indexed := pairs.filter fun pr => lookupPrefixes pr.entry.forget normal.premise
  (indexed ++ policy.carryPairs normal.premise).flatMap fun pr =>
    let entry := pr.entry.forget
    if canStoreInitialPj policy entry normal.premise || (enabled && grant policy entry normal.premise) then
      match restrictNew policy.cat normal.concl pr.exit with
      | none => []
      | some c => [⟨normal.premise, limitNew (policy.c5Budget pr.exit) normal.premise false (normalizeFact (nz4 c))⟩]
    else []

theorem publish_off (policy : Policy) (pairs : List Pair) (out : Row) :
    publish false policy pairs out = publishPj policy pairs out := by
  simp [publish, publishPj]
  rfl

def replay (c2 c5 : Bool) (sent : List PointDelivery.Store.Member) :=
  let pairs := guidance sent
  (admit c2 f5 pairs actual).flatMap fun start =>
    (applyEdge start copyEdge).flatMap fun raw =>
      (publish c5 f5 pairs (row start.toPat raw)).flatMap fun out =>
        (applyEdge out.concl (summaryEdge (pS ret []) (pS x []))).flatMap fun wrapped =>
          applyEdge wrapped (passEdge [f,g,h])

theorem control (sent : List PointDelivery.Store.Member) :
    replay false false sent = result sent := by
  simp [replay, result, admit, publish_off]

theorem two_gates :
    c2Pj f5 [parentPair] actual = [] ∧
    admit true f5 [parentPair] actual = [actual] ∧
    publishPj f5 [parentPair] (row actual.toPat needed) = [] ∧
    publish true f5 [parentPair] (row actual.toPat needed) = [row actual.toPat needed] ∧
    replay false false (before first) = [(pE r [] T).n] ∧
    replay false false (before packed) = [] ∧
    replay true false (before packed) = [] ∧ replay false true (before packed) = [] ∧
    replay true true (before packed) = [(pE r [] T).n] ∧
    replay true true (before reverseOrder) = [(pE r [] T).n] ∧
    replay true true (before first) = [(pE r [] T).n, (pE r [] T).n] ∧
    dedup (replay true true (before first)) = replay true true (before packed) := by decide

theorem guards :
    grant f5 (pS a [] [h] T) actual.toPat = false ∧
    grant f5 (pS a [] [] S) actual.toPat = false ∧
    grant b4 parentPair.entry actual.toPat = false ∧
    grant f5 parentPair.entry (pA a [h] (some .rw) T) = false ∧
    grant f5 parentPair.entry (pE a [h,h,h,h,h] T) = false := by decide

/-- The same-path EXACT entry is a valid substitute on this input under
the old rule. With the new grant the two entries have different images. -/
def exactPair := pair (pE a [] T) parentPair.exit .rw

theorem service_key :
    c2Pj f5 [parentPair] actual = c2Pj f5 [exactPair] actual ∧
    publishPj f5 [parentPair] (row actual.toPat needed) =
      publishPj f5 [exactPair] (row actual.toPat needed) ∧
    admit true f5 [exactPair] actual = [] ∧
    admit true f5 [parentPair] actual = [actual] ∧
    publish true f5 [exactPair] (row actual.toPat needed) = [] ∧
    publish true f5 [parentPair] (row actual.toPat needed) = [row actual.toPat needed] := by decide

/- The two observed B6 pairs differ by one counted field. Supply
the recorded pairs at each barrier and evaluate both forward gates.
This does not assume that C2 equality implies C5 equality. -/
namespace Depth

def wrapPath : Path := [.fld 5, .fld 6, .fld 7, .fld 8]
def suffix : Path := [f,g,h,fr]
def input := pE a suffix T
def raw := row input (pE ret (wrapPath ++ suffix) T).n

def atDepth (n : Nat) :=
  pair (pS a (suffix.take n) (if n == 0 then [.fld 9] else []) T)
       (pS ret (wrapPath ++ suffix.take n) [] T) .rw

def cut (n : Nat) := row input (pA ret (wrapPath ++ suffix.take n) (some .wo) T).d

def advance (policy : Policy) (n : Nat) :=
  (admit true policy [atDepth n] input.n, publish true policy [atDepth n] raw)

def f9 : Policy := ⟨9, 8, .F, Catalog.plain⟩
def f11 : Policy := ⟨11, 10, .F, Catalog.plain⟩
def f13 : Policy := ⟨13, 12, .F, Catalog.plain⟩

theorem delay :
    advance f7 0 = ([input.n], [cut 1]) ∧ advance f7 1 = ([input.n], [cut 2]) ∧
    advance f9 1 = ([input.n], [cut 2]) ∧ advance f9 2 = ([input.n], [cut 3]) ∧
    advance f11 2 = ([input.n], [cut 3]) ∧ advance f11 3 = ([input.n], [raw]) ∧
    advance f13 3 = ([input.n], [raw]) := by decide

end Depth
end ApSpec.StarGrouping
