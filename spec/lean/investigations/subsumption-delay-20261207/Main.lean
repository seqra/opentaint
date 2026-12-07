import ApSpec.SubsumptionDelay
import Std.Data.HashMap
open ApSpec.AnyKindsOps ApSpec.SubsumptionInvariant ApSpec.SubsumptionDelay
open ApSpec.AnyKinds (Kind)

def showBase : Base → String
  | .var 1 => "x" | .var 3 => "p" | .var 5 => "ret" | .var n => s!"v{n}" | .static => "static" | .zero => "zero"
def showAcc : Acc → String
  | .fld 1 => "f" | .fld 2 => "g" | .fld 3 => "h" | .fld n => s!"f{n}" | .elem => "[*]" | .cls n => s!"C{n}"
def showTail : Tail → String
  | .any (some .ro) => "[ro-any]" | .any (some .wo) => "[wo-any]" | .any (some .rw) => "[rw-any]" | .any none => "[any]"
  | .star => "*" | .exact => "$" | .must => "[any-taint]"
def showMark : Mark → String
  | .star [] => "" | .star xs => "∖{" ++ ",".intercalate (xs.map fun m => if m == 3 then "A" else toString m) ++ "}"
  | .conc 1 => "(T)" | .conc n => s!"(m{n})"
def showExcl (e : Excl) : String := if e.isEmpty then "/∅" else "/{" ++ ",".intercalate (e.map showAcc) ++ "}"
def showPath (b : Base) (p : Path) : String := showBase b ++ String.join (p.map fun a => "." ++ showAcc a)
def showPat (j : Pat) : String :=
  showPath j.base j.path ++ "." ++ showTail j.tail ++ showMark j.mark ++
    (if j.tail == .star || j.tail == .must then showExcl j.excl else "")
def showFact (c : Fact) : String := showPat c.toPat ++ (if c.layer == .N then " N" else " D")
def showEdge (e : Row) : String := showPat e.premise ++ " → " ++ showFact e.concl
def showRows (rs : List Row) : String := "[" ++ ", ".intercalate (rs.map showEdge) ++ "]"
def showLeaves (rs : List Row) : String := "[" ++ ", ".intercalate (rs.map (showFact ·.concl)) ++ "]"
def showFlow : Flow → String
  | .copy src dst kills clean =>
    s!"{showPath (.var 5) dst} = {showPath (.var 1) src}" ++ (if kills.isEmpty then "" else " kill" ++ showExcl kills) ++
      (if clean then " clean(A)" else "")
  | .pass src dst => s!"{showPath (.var 5) dst} = pass({showPath (.var 1) src})"
def showCallee (c : Callee) : String := "{" ++ "; ".intercalate (c.map showFlow) ++ "}"
def showVerdict : Verdict → String
  | .equal => "EQUAL" | .joinOnly => "JOIN-ONLY" | .delayKind => "DELAY-KIND" | .delayCoarse => "DELAY-COARSE"
  | .loss => "LOSS"
def showRc (rc : RunCtx) : String := (if rc.run1 then "run1" else "restricted") ++ s!" {repr rc.dir} limit {rc.fieldLimit}"

def showWit (name : String) (w : Wit) : IO Unit := do
  let s := w.site.sets true spec40 w.origin
  let o' := reduceV spec40 .caller w.origin
  IO.println s!"{name}: {showRc w.rc}, callee {showCallee w.callee}, other starts {w.ext.map showFact}"
  IO.println s!"  G1 (can occur): {w.real}"
  IO.println s!"  verdict NEW {showVerdict (w.verdict true spec40)} | LF9 keep-ro {showVerdict (w.verdict true lf9ro)} | no xl {showVerdict (w.verdict true noXl)} | CURRENT {showVerdict (w.verdict false spec40)}"
  IO.println s!"  Origin  {showRows w.origin}\n  Origin' {showRows o'}"
  IO.println s!"  starts(Origin)  {(w.site.starts true w.origin).map showFact}\n  starts(Origin') {(w.site.starts true o').map showFact}"
  IO.println s!"  rows(Origin) {showRows (w.site.rows true w.origin)}"
  IO.println s!"  X'  {showLeaves s.x}\n  X+' {showLeaves s.xPlus}\n  Y'  {showLeaves s.y}\n"

def wits : List (String × Wit) :=
  [("K1", sK1), ("K2", sK2), ("K3", sK3), ("K4", sK4), ("K5", sK5), ("K6", sK6), ("K7", sK7), ("K8", sK8), ("K9", sK9),
   ("C1", sC1), ("C2", sC2), ("C3", sC3), ("C4", sC4), ("C5", sC5), ("C6", sC6), ("C7", sC7), ("C8", sC8), ("C9", sC9),
   ("C10", sC10), ("C11", sC11), ("M1", sM1)]

def factsOf (spec : Bool) (rc : RunCtx) : List Row :=
  let facts := factsR rc
  if spec then facts else dedup (facts.map Row.forget)

def report {α : Type} (label : String) (fails : List α) (showIt : α → String) : IO Unit := do
  IO.println s!"  {label}: {fails.length} counterexamples"
  for f in fails.take 3 do IO.println s!"    {showIt f}"

def checks : IO Unit := do
  for rc in runsU do
    for spec in [true, false] do
      let facts := factsOf spec rc
      IO.println s!"== {showRc rc}, {if spec then "NEW" else "CURRENT"}: {facts.length} caller facts, {flowsU.length} flows"
      report "H1 path-edge insert keeps the claims" (h1Fails spec spec40 rc.run1 facts) fun (st, n) => s!"{showRows st} + {showEdge n}"
      report "H2 caller store relation (cover, joins, SA) keeps the claims" (h2Fails spec40 .caller rc.run1 facts)
        fun (a, b) => s!"{showEdge a} / {showEdge b}"
      report "H2 result store relation (cover, joins, SA, HZ1) keeps the claims" (h2Fails spec40 .result rc.run1 facts)
        fun (a, b) => s!"{showEdge a} / {showEdge b}"
      report "info: joins that would drop a part they do not cover" (joinPartsNotCovered spec40 rc.run1 facts)
        fun (a, b) => s!"{showEdge a} / {showEdge b}"
      report "hF the composition is monotone in the claims" (hFFails rc facts flowsU)
        fun (a, b, f) => s!"{showEdge a} / {showEdge b} / {showFlow f}"
      report "H3 one fact is sound" (h3Fails spec spec40 rc facts flowsU) fun (c, f) => s!"{showEdge c} / {showFlow f}"
      let rows := rowsU spec rc facts flowsU
      IO.println s!"  {rows.length} callee rows"
      report "H6 summary insert keeps (summaryGe)" (h6Fails spec spec40 rc.run1 rows) fun (st, n) => s!"{showRows st} + {showEdge n}"
      report "H5 summary domination keeps the application" (h5Fails spec spec40 rc facts rows)
        fun (s, n, c) => s!"{showEdge s} / {showEdge n} / {showEdge c}"

def edgeSize (r : Row) : Nat := r.concl.path.length + r.concl.excl.length + (markExcl r.concl.mark).length +
  (if r.concl.layer == .N then 0 else 1) + r.premise.excl.length
def witSize (w : Wit) : Nat := w.origin.foldl (· + edgeSize ·) 0 + w.ext.length * 2 + w.callee.length * 3 +
  w.callee.foldl (fun acc f => acc + match f with | .copy s d k c => s.length + d.length + k.length + (if c then 1 else 0) | .pass s d => s.length + d.length + 1) 0

def census (name : String) (ws : List Wit) : IO Unit := do
  let mut keys : Std.HashMap String (Nat × Wit) := {}
  for w in ws do
    let k := s!"NEW {showVerdict (w.verdict true spec40)} | LF9-keep {showVerdict (w.verdict true lf9ro)} | no-xl {showVerdict (w.verdict true noXl)} | CURRENT {showVerdict (w.verdict false spec40)}"
    match keys.get? k with
    | some (n, ex) => keys := keys.insert k (n + 1, if witSize w < witSize ex then w else ex)
    | none => keys := keys.insert k (1, w)
  IO.println s!"== {name}: {ws.length} sites"
  for (k, (n, w)) in keys.toList do
    IO.println s!"{n}\t{k}"
    if !k.startsWith "NEW EQUAL | LF9-keep EQUAL | no-xl EQUAL | CURRENT EQUAL" then
      let s := w.site.sets true spec40 w.origin
      IO.println s!"\tcallee {showCallee w.callee}, other starts {w.ext.map showFact}\n\tOrigin {showRows w.origin}\n\tX' {showLeaves s.x}\n\tX+' {showLeaves s.xPlus}\n\tY' {showLeaves s.y}"

def familyI (rc : RunCtx) : List Wit :=
  let facts := factsR rc
  (relatedV spec40 facts).flatMap fun (a, b) => flowsU.flatMap fun flow =>
    (extsU rc).map fun ext => ⟨rc, [flow], ext, [a, b]⟩

def flowPairs : List Callee :=
  let indexed := flowsU.zipIdx
  indexed.flatMap fun (f, i) => indexed.filterMap fun (g, j) => if i < j then some [f, g] else none

def familyII (rc : RunCtx) (exts : List (List Fact)) : List Wit :=
  (factsR rc).flatMap fun c => flowPairs.flatMap fun callee => exts.map fun ext => ⟨rc, callee, ext, [c]⟩

/-! ## Round 41 (spec/any-kinds.md: LF9 keeps the join, DM1): the checks and the census under `spec41` -/

def checks41 : IO Unit := do
  for rc in runsU do
    let facts := factsOf true rc
    IO.println s!"== {showRc rc}, round 41: {facts.length} caller facts, {flowsU.length} flows"
    report "H1 path-edge insert keeps the claims" (h1Fails true spec41 rc.run1 facts)
      fun (st, n) => s!"{showRows st} + {showEdge n}"
    report "H2 caller store relation (cover, DM1, joins, SA) keeps the claims" (h2Fails spec41 .caller rc.run1 facts)
      fun (a, b) => s!"{showEdge a} / {showEdge b}"
    report "H2 result store relation (cover, DM1, joins, SA, HZ1) keeps the claims" (h2Fails spec41 .result rc.run1 facts)
      fun (a, b) => s!"{showEdge a} / {showEdge b}"
    report "info: joins that would drop a part they do not cover" (joinPartsNotCovered spec41 rc.run1 facts)
      fun (a, b) => s!"{showEdge a} / {showEdge b}"
    report "hF the composition is monotone in the claims" (hFFails rc facts flowsU)
      fun (a, b, f) => s!"{showEdge a} / {showEdge b} / {showFlow f}"
    report "H3 one fact is sound" (h3Fails true spec41 rc facts flowsU) fun (c, f) => s!"{showEdge c} / {showFlow f}"
    let rows := rowsU true rc facts flowsU
    IO.println s!"  {rows.length} callee rows"
    report "H6 summary insert keeps (summaryGe)" (h6Fails true spec41 rc.run1 rows)
      fun (st, n) => s!"{showRows st} + {showEdge n}"
    report "H5 summary domination keeps the application" (h5Fails true spec41 rc facts rows)
      fun (s, n, c) => s!"{showEdge s} / {showEdge n} / {showEdge c}"

def census41 (name : String) (ws : List Wit) : IO Unit := do
  let mut keys : Std.HashMap String (Nat × Wit) := {}
  for w in ws do
    let k := s!"R40 {showVerdict (w.verdict true spec40)} | R41 {showVerdict (w.verdict true spec41)} | R41-rw-only {showVerdict (w.verdict true spec41rw)} | CURRENT {showVerdict (w.verdict false spec40)}"
    match keys.get? k with
    | some (n, ex) => keys := keys.insert k (n + 1, if witSize w < witSize ex then w else ex)
    | none => keys := keys.insert k (1, w)
  IO.println s!"== round 41, {name}: {ws.length} sites"
  for (k, (n, w)) in keys.toList do
    IO.println s!"{n}\t{k}"
    if !k.startsWith "R40 EQUAL | R41 EQUAL | R41-rw-only EQUAL" then
      let s := w.site.sets true spec41 w.origin
      IO.println s!"\tcallee {showCallee w.callee}, other starts {w.ext.map showFact}\n\tOrigin {showRows w.origin}\n\tR41 X' {showLeaves s.x}\n\tR41 X+' {showLeaves s.xPlus}\n\tR41 Y' {showLeaves s.y}"

/-- Family I under round 41: the pairs that round 40 or round 41 relates (DM1 relates more pairs). -/
def familyI41 (rc : RunCtx) : List Wit :=
  let facts := factsR rc
  let pairs := dedup (relatedV spec40 facts ++ relatedV spec41 facts ++ relatedV spec41rw facts)
  pairs.flatMap fun (a, b) => flowsU.flatMap fun flow => (extsU rc).map fun ext => ⟨rc, [flow], ext, [a, b]⟩

def main (args : List String) : IO Unit := do
  let rc := if args.contains "B" then rcB else if args.contains "run1" then rc1 else rcF
  if args.contains "r41" then
    if args.contains "witnesses" then
      for (n, w) in wits do
        IO.println s!"{n}: R40 {showVerdict (w.verdict true spec40)} | R41 {showVerdict (w.verdict true spec41)} | R41-rw-only {showVerdict (w.verdict true spec41rw)} | G1 {w.real}"
    if args.contains "checks" then checks41
    if args.contains "I" then census41 s!"family I, {showRc rc}" (familyI41 rc)
    if args.contains "II" then
      census41 s!"family II, {showRc rc}" (familyII rc (if rc.run1 then [[]] else [[], [startX]]))
  else
    if args.contains "witnesses" then
      for (n, w) in wits do showWit n w
    if args.contains "checks" then checks
    if args.contains "I" then census s!"family I, {showRc rc}" (familyI rc)
    if args.contains "II" then
      census s!"family II, {showRc rc}" (familyII rc (if rc.run1 then [[]] else [[], [startX]]))
