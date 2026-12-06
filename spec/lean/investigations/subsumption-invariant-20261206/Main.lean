import ApSpec.SubsumptionInvariant
import Std.Data.HashMap
open ApSpec.AnyKindsOps ApSpec.SubsumptionInvariant
open ApSpec.AnyKinds (Kind)

def showBase : Base → String
  | .var 1 => "x" | .var 3 => "p" | .var 5 => "ret" | .var n => s!"v{n}" | .static => "static" | .zero => "zero"
def showAcc : Acc → String
  | .fld 1 => "f" | .fld 2 => "g" | .fld 3 => "h" | .fld n => s!"f{n}" | .elem => "[*]" | .cls n => s!"C{n}"
def showTail : Tail → String
  | .any (some .ro) => "[ro-any]" | .any (some .wo) => "[wo-any]" | .any (some .rw) => "[rw-any]" | .any none => "[any]"
  | .star => "*" | .exact => "$" | .must => "[any-taint]"
def showMark : Mark → String
  | .star [] => "" | .star xs => s!"∖{xs}" | .conc 1 => "(T)" | .conc n => s!"(m{n})"
def showExcl (e : Excl) : String := if e.isEmpty then "" else "/{" ++ ",".intercalate (e.map showAcc) ++ "}"
def showPat (j : Pat) : String :=
  showBase j.base ++ String.join (j.path.map fun a => "." ++ showAcc a) ++ "." ++ showTail j.tail ++ showMark j.mark ++
    (if j.tail == .star || j.tail == .must || (j.tail == .exact && j.mark.isStar) then (if j.excl.isEmpty then "/∅" else showExcl j.excl) else "")
def showFact (c : Fact) : String := showPat c.toPat ++ (if c.layer == .N then " N" else " D")
def showEdge (e : Row) : String := showPat e.premise ++ " → " ++ showFact e.concl
def showWhy : Option Why → String
  | some .cover => "cover" | some .join => "join" | some .lj4 => "lj4" | some .xl => "xl" | none => "joinNew"

def tailsCur : List Tail := [.exact, .star, .any none, .must]
def cE := callerEdges tailsU startsU
def sE := summaryEdges tailsU premisesU
def cEc := callerEdges tailsCur startsU
def sEc := summaryEdges tailsCur premisesU

def tailKey (c : Fact) : String := showTail c.tail ++ (if c.mark.isStar then "F" else "T") ++ (if c.layer == .N then "N" else "D")

def dirOf (spec xl : Bool) (rc : RunCtx) (side : Side) (a b s : Row) : String :=
  let resultRules := Side.caller.rules xl
  let x' := reduce resultRules (composeAll spec rc side [a, b] [s])
  let y' := reduce resultRules (composeAll spec rc side (reduce (side.rules xl) [a, b]) [s])
  let geq (u v : Row) := u == v || dominates resultRules u v
  let loss := x'.any fun x => !y'.any (geq · x)
  let gain := y'.any fun y => !x'.any (geq · y)
  (if loss then "LOSS" else "") ++ (if gain then "GAIN" else "")

def preTag (spec xl : Bool) (rc : RunCtx) (side : Side) (a b s : Row) : String :=
  if !spec then "" else
  let a0 := a.forget; let b0 := b.forget; let s0 := s.forget
  let rel := a0 != b0 && (dominates (side.rules xl) a0 b0 || (sameList a0 b0 && (joinLeaf a0.concl b0.concl).isSome))
  if rel && !scheme false xl rc side [a0, b0] [s0] then "PRE" else "NEW"

def showRel : Option RelRule → String
  | some .cover => "cover" | some .joinPos => "joinPos" | some .lj2 => "lj2" | some .span => "span"
  | some .promote => "promote" | some .lj4 => "lj4" | some .xl => "xl" | none => "none"
def showDir : Direction → String | .loss => "LOSS" | .gain => "GAIN" | .both => "BOTH"
def showCause : Cause → String
  | .read => "read" | .key => "key" | .cut => "cut" | .kind => "kind" | .demote => "demote" | .layer => "layer" | .shape => "shape"

def classify (spec : Bool) (rc : RunCtx) (side : Side) (xl : Bool) (a b s : Row) : String :=
  let rule := relRule (side.rules xl) a b
  s!"{preTag spec xl rc side a b s} {showDir (direction spec xl rc side [a, b] [s])} {showRel rule} {showCause (cause spec xl rc side a b s)} {if reached side a b rule then "reached" else "model"} {if arrivalFree spec xl rc side a b s then "scheme-only" else "order"}"

def factSize (c : Fact) : Nat := c.path.length + c.excl.length + (markExcl c.mark).length +
  (match c.tail with | .star => 0 | .any _ => 1 | .exact => 1 | .must => 2) + (if c.layer == .N then 0 else 1)
def rowSize (r : Row) : Nat := factSize r.concl + r.premise.path.length + r.premise.excl.length + (if r.premise.mark.isStar then 0 else 1)
def triSize (t : Row × Row × Row) : Nat := rowSize t.1 + rowSize t.2.1 + rowSize t.2.2

def run (name : String) (spec xl : Bool) (rc : RunCtx) (side : Side) (origin fs : List Row) : IO Unit := do
  let vs := violations spec xl rc side origin fs
  IO.println s!"== {name}: {vs.length} violations"
  let mut keys : Std.HashMap String (Nat × (Row × Row × Row)) := {}
  for t in vs do
    let (a, b, s) := t
    let k := classify spec rc side xl a b s
    match keys.get? k with
    | some (n, ex) => keys := keys.insert k (n + 1, if triSize t < triSize ex then t else ex)
    | none => keys := keys.insert k (1, t)
  for (k, (n, (a, b, s))) in keys.toList do
    let (x', y') := sides spec xl rc side [a, b] [s]
    IO.println s!"{n}\t{k}\n\tA: {showEdge a}\n\tB: {showEdge b}\n\tF: {showEdge s}\n\tX': {x'.map (showFact ·.concl)}\n\tY': {y'.map (showFact ·.concl)}"

def showW (name : String) (w : Witness) : IO Unit := do
  let (x', y') := sides true true w.rc w.side [w.a, w.b] [w.f]
  let (o1, o2) := arrivalSets true true w.rc w.side w.a w.b w.f
  let xs := composeAll true w.rc w.side [w.a, w.b] [w.f]
  let og := reduce (w.side.rules true) [w.a, w.b]
  IO.println s!"{name} {repr w.side} run1={w.rc.run1}\n  A: {showEdge w.a}\n  B: {showEdge w.b}\n  F: {showEdge w.f}\n  X: {xs.map (showFact ·.concl)}\n  Origin': {og.map showEdge}\n  X': {x'.map (showFact ·.concl)}\n  Y': {y'.map (showFact ·.concl)}\n  A first: {o1.map (showFact ·.concl)}\n  B first: {o2.map (showFact ·.concl)}"

def witnesses : IO Unit := do
  for (n, w) in [("K1", wK1), ("K2", wK2), ("K3", wK3), ("K4", wK4), ("K5", wK5), ("K6", wK6), ("K7", wK7), ("K8", wK8), ("K9", wK9),
      ("C1", wC1), ("C2", wC2), ("C3", wC3), ("C4", wC4), ("C5", wC5), ("C6", wC6), ("C7", wC7), ("C8", wC8), ("C9", wC9),
      ("C10", wC10), ("C11", wC11), ("M1", wM1)] do
    showW n w

def main (args : List String) : IO Unit := do
  if args.contains "witnesses" then witnesses
  let spec := args.contains "new"
  let xl := args.contains "xl"
  let rc := if args.contains "B" then rcB else if args.contains "run1" then rc1 else rcF
  let real := args.contains "real"
  let (c, s) := if real then (callerEdgesR rc.run1 (if spec then tailsU else tailsCur), summaryEdgesR rc.run1 (if spec then tailsU else tailsCur))
    else if spec then (cE, sE) else (cEc, sEc)
  if args.contains "caller" then run "caller" spec xl rc .caller c s
  if args.contains "summary" then run "summary" spec xl rc .summary s c
