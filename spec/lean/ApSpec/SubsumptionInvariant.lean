import ApSpec.AnyKindsOps
import ApSpec.AnyKindsOpsExamples

/-!
  ApSpec.SubsumptionInvariant — the subsumption invariant of spec/subsumption-invariant.md for spec/any-kinds.md
  (round 40) and the CURRENT engine. Round 41 changed LF9 and added DM1; this module keeps the round-40 law
  (`mergeEqual40`), so its witnesses stay the round-1 record.

  The invariant: summary application distributes over subsumption. If `A` subsumes `B`, then `f(A)` subsumes `f(B)`.
  The proof scheme (spec/subsumption-invariant.md, steps 1-11):

  1. facts and edges (§1): an edge (`Row`) = a premise and one conclusion leaf with base, path, tail, kind, mark, mark
     exclusion, field exclusion and layer (`AnyKindsOps.Row`, `Fact`);
  2. the subsumption rules as one relation (§2): `dominates`, and `reduce` applies it to a set of edges;
  3. summary application (§3): `applyEdge` (`AnyKindsOps.applyNew`, spec §2; `applyCur` for CURRENT);
  4-5. the edge universes `Origin` and `F` (§5);
  6-11. `scheme`: `X = Origin ∘ F`, `X' = reduce X`, `Origin' = reduce Origin`, `Y = Origin' ∘ F`, `Y' = reduce Y`,
     and `X' = Y'` (§4).

  The scheme runs on every pair `{A, B}` of the universe that one rule relates (A covers B, or A and B join), and on
  every `F` edge: `Origin = {A, B}`, `F = {F}`. A violation is the triple `(A, B, F)` (spec/subsumption-invariant.md:
  "provide two edges from Origin and the F edge").

  The rules (§2), each with its source:

  | Rule | Source | What |
  | --- | --- | --- |
  | `join` | spec §6 Q-A, LJ2 (`[any]`), LJ7, ST1-ST5, ST10, ST11; `FlowGroup.insert` T4, `TaintGroup.mergeHeader` | an equal position: one edge, the kinds join (K.4), `rw` where a derivation loses a mark (LF9) |
  | `lj2` | `FlowGroup.insert` `Groups.kt:37-49`, `mergeMustOverlap` `:142` | FLOW `*`, `$`, `[any-taint]` leaves of one path and tail with one exclusion equal: both exclusions intersect |
  | `span` | `TaintGroup.mergeSpanExclusions` `Groups.kt:323` (LJ6) | TAINT `*` or `[any-taint]` leaves of one coordinate: the field exclusions intersect |
  | `promote` | `FlowGroup.promotion` `Groups.kt:105`, `TaintGroup.fillMustHole` `:344` (LJ6) | `p.[any-taint]/E` with `f ∈ E` and `p.f.[any-taint]/∅`: `p.[any-taint]/(E ∖ {f})` |
  | `cover` | spec §6 `drops`, LJ1, LJ3, LJ8; `subtractSubsumed` `:183`, `:372`, `compactPacket` `:163`, `canonicalize` `:285`, `subsumeTaintLane` `:398` | a leaf covers another leaf of one tree list; round 40: only an `[rw-any]` leaf or a leaf without a kind covers another position |
  | `lj4` | spec LJ4, LJ11; `removeFlowCovered` `FlowBackedCoverage.kt:39-55`, `DiagonalRelations.compact` `:235` | in a summary store, a FLOW row of the FLOW form of a premise covers TAINT `*`/`[any]` leaves of the TAINT premise |
  | `xl` | spec LJ9, HS2 (HZ), SA; `crossLayerRemaining` `CrossLayerCover.kt:22-61` | an N leaf covers a D leaf of the same premise |

  Model limits (the scope of the bounded checks): one conclusion leaf per edge (a tree is the set of its leaves); no
  protected TAINT tree (`nonSubsumable`); the mark catalog `Catalog.plain`; the identity call binding (the caller fact
  is in callee bases, `atCall` is not applied); the summary read role `current` (no saved record read); the universes
  of §4 (two fields, paths of depth two, three exclusion sets, the marks `*`, `*∖{A}`, `T`).
-/

namespace ApSpec.SubsumptionInvariant

open ApSpec.AnyKindsOps
open ApSpec.AnyKinds (Kind)

/-! ## 1. Facts and edges -/

/-! An edge is `AnyKindsOps.Row`: a premise and one conclusion leaf. A path edge of a method (`MethodEdges`): the
  premise is the start of the method, the leaf is the fact at the statement. A summary row: the premise member and the
  conclusion leaf. The leaf has its layer, its field exclusion, its mark with the mark exclusion, its tail with the kind
  (`Fact`). (`AnyKindsOps.Edge` is another type: the compiled path edge of `concat`.) -/

/-- The mark exclusion of a FLOW mark `*∖X`. -/
def markExcl : Mark → List Nat
  | .star excluded => excluded
  | .conc _ => []

/-- The tree family of a leaf (`Facts`): 0 REACH (the ZERO base), 1 FLOW (a mark `*∖X`), 2 TAINT (a concrete mark). -/
def family (c : Fact) : Nat := if c.base == .zero then 0 else if c.mark.isStar then 1 else 2

/-- One tree list of a store: `FlowGroup.trees[layer]` or a `TaintGroup` lane (`Groups.kt:15`, `:219`) of one premise
    key (`ConclusionGroup`) and base. Every rule of one list compares leaves of one premise, base, layer and family. -/
def sameList (a b : Row) : Bool :=
  a.premise == b.premise && a.concl.base == b.concl.base && a.concl.layer == b.concl.layer &&
    family a.concl == family b.concl

def exclInter (set1 set2 : Excl) : Excl := set1.filter (set2.contains ·)

/-! ## 2. The subsumption rules -/

/-- Round 40 (spec §6 `drops`): a leaf covers another position only if it has no kind (STAR, `$`, `[any-taint]`, the
    CURRENT `[any]`) or the kind `rw`. -/
def opens (c : Fact) : Bool := c.kind == none || c.kind == some .rw

/-- Rule `cover`: the in-list cover of the leaf `n` by the leaf `s` (both of one list, `sameList`).
    FLOW (`FlowGroup.subtractSubsumed` `Groups.kt:183-202`, `compactPacket` `:163-181`): the mark exclusion of `s` is in
    that of `n`; an `[any]` leaf covers every leaf at or below; a `*` or `$` leaf covers a leaf of its tail at its path
    with a larger exclusion; an `[any-taint]` leaf covers an `[any-taint]` leaf at its path with a larger exclusion or
    below it through an admitted accessor.
    TAINT (`TaintGroup.subtractSubsumed` `:372-389`, the compaction of `canonicalize` `:290-300`, `subsumeTaintLane`
    `:398-432`): one mark; an `[any]` leaf covers every leaf at or below; a `*` leaf covers a `*` leaf at its path with a
    larger exclusion; an `[any-taint]` leaf covers `[any-taint]` leaves as FLOW and never a `$` leaf; a `$` leaf covers
    the `$` leaf at its coordinate.
    Round 40: only `opens s` covers (`drops`, LJ1, LJ3, LJ8); an `ro` or `wo` leaf meets its own position by `join`. -/
def coverLeaf (s n : Fact) : Bool :=
  opens s &&
    match family s with
    | 1 =>
      natSub (markExcl s.mark) (markExcl n.mark) &&
        match s.tail with
        | .any _ => s.path.isPrefixOf n.path
        | .star => n.tail == .star && s.path == n.path && exclSub s.excl n.excl
        | .exact => n.tail == .exact && s.path == n.path && exclSub s.excl n.excl
        | .must =>
          n.tail == .must && s.path.isPrefixOf n.path &&
            (if s.path.length == n.path.length then exclSub s.excl n.excl
             else exclAdmits s.excl (n.path.drop s.path.length))
    | 2 =>
      s.mark == n.mark && s.path.isPrefixOf n.path &&
        (let atPos := s.path.length == n.path.length
         match s.tail with
         | .any _ => true
         | .star => atPos && n.tail == .star && exclSub s.excl n.excl
         | .must =>
           n.tail == .must &&
             (if atPos then exclSub s.excl n.excl else exclAdmits s.excl (n.path.drop s.path.length))
         | .exact => atPos && n.tail == .exact)
    | _ => s == n

/-- Rule `promote`: `FlowGroup.promotion` (`Groups.kt:105-129`) and `TaintGroup.fillMustHole` (`:344-370`). A parent
    `p.[any-taint]/E` with `f ∈ E` and a child `p.f.[any-taint]/∅` (FLOW: the child mark exclusion is in the parent
    mark exclusion; TAINT: one mark) give `p.[any-taint]/(E ∖ {f})`. -/
def promote (parent child : Fact) : Option Fact :=
  if parent.tail == .must && child.tail == .must && child.excl.isEmpty &&
      child.path.length == parent.path.length + 1 && parent.path.isPrefixOf child.path then
    match child.path.getLast? with
    | some field =>
      if parent.excl.contains field &&
          (if family parent == 1 then natSub (markExcl child.mark) (markExcl parent.mark)
           else child.mark == parent.mark) then
        some { parent with excl := parent.excl.filter (· != field) }
      else none
    | none => none
  else none

/-- The joins of two leaves of one list (`sameList`): the rules `join`, `lj2`, `span`, `promote`. The result covers
    both leaves (`join_covers`). -/
def joinLeaf (a b : Fact) : Option Fact :=
  if posKey a == posKey b then
    -- `join`: one position (spec §6 Q-A; a FLOW `[any]` position ignores the mark exclusion, LJ2 ST10 ST11). Two
    -- leaves without a kind (CURRENT) give a leaf without a kind.
    let joined := (mergeEqual40 ⟨a.toPat, a⟩ ⟨a.toPat, b⟩).concl
    some (if a.kind.isNone && b.kind.isNone then joined.forget else joined)
  else if family a == 1 && !a.tail.isMay && a.tail == b.tail && a.path == b.path &&
      (a.excl == b.excl || markExcl a.mark == markExcl b.mark) then
    -- `lj2`: `FlowGroup.insert` `Groups.kt:37-49` (and `mergeMustOverlap` `:142-161` for `[any-taint]`)
    some { a with excl := exclInter a.excl b.excl, mark := .star (natInter (markExcl a.mark) (markExcl b.mark)) }
  else if family a == 2 && (a.tail == .must || a.tail == .star) && a.tail == b.tail && a.path == b.path &&
      a.mark == b.mark then
    -- `span`: `TaintGroup.mergeSpanExclusions` `Groups.kt:323-342`
    some { a with excl := exclInter a.excl b.excl }
  else
    match promote a b with
    | some joined => some joined
    | none => promote b a

/-- The FLOW form of a TAINT premise (`flowInitialForCoverage` `FlowBackedCoverage.kt:8-14`): a STAR or `[any]`
    premise with a concrete mark that is not ZERO. -/
def flowInitial (j : Pat) : Option Pat :=
  match j.mark with
  | .conc mark =>
    if j.base != .zero && mark != zeroMark && (j.tail == .star || j.tail.isMay) then some { j with mark := .STAR }
    else none
  | .star _ => none

/-- Rule `lj4` (summary stores, `replaceCovered = true`): `removeFlowCovered` (`FlowBackedCoverage.kt:39-55`,
    `DiagonalRelations.compact` `:235-261`). A FLOW row `s` of the FLOW form of the TAINT premise of `n` covers the TAINT
    leaf of `n` with the premise mark: a STAR leaf at its path (the header gate `s.excl ⊆ premiseExcl ∪ n.excl`), an
    `[any]` leaf at or below an `[any]` leaf of `s`; `s` is N or `n` is D. Round 40: only an `opens` FLOW leaf. -/
def lj4Covers (s n : Row) : Bool :=
  match flowInitial n.premise, n.premise.mark with
  | some flow, .conc mark =>
    s.premise == flow && family s.concl == 1 && family n.concl == 2 && n.concl.mark == .conc mark &&
      s.concl.base == n.concl.base && opens s.concl && !(markExcl s.concl.mark).contains mark &&
      (s.concl.layer == .N || n.concl.layer == .D) &&
      (match s.concl.tail, n.concl.tail with
       | .star, .star =>
         s.concl.path == n.concl.path && exclSub s.concl.excl (exclUnion n.premise.excl n.concl.excl)
       | .any _, .any _ => s.concl.path.isPrefixOf n.concl.path
       | _, _ => false)
  | _, _ => false

/-- Rule `xl` (`crossLayerRemaining` `CrossLayerCover.kt:22-61`, spec LJ9, HS2, SA): an N leaf `n` covers a D leaf `d` of
    the same premise and base (unprotected trees).
    TAINT, one mark: `p.[any-taint]/E` covers `d` below `p` through an admitted accessor (each tail), `p.$`, and
    `p.tail/E'` with `E ⊆ E'`; `p.$` covers `p.$`.
    FLOW, the mark exclusion of `n` in that of `d`: `p.[any-taint]/E` covers `d` at `p` (`E ⊆ E'`) and below `p`; `p.$`
    and `p.*/E` cover `d` at `p` with the same tail (`E ⊆ E'`). -/
def crossLayerLeaf (n d : Fact) : Bool :=
  n.layer == .N && d.layer == .D && n.base == d.base && family n == family d && n.path.isPrefixOf d.path &&
    (let atPos := n.path.length == d.path.length
     match family n with
     | 2 =>
       n.mark == d.mark &&
         (match n.tail with
          | .must =>
            if atPos then d.tail == .exact || exclSub n.excl d.excl
            else exclAdmits n.excl (d.path.drop n.path.length)
          | .exact => atPos && d.tail == .exact
          | _ => false)
     | 1 =>
       natSub (markExcl n.mark) (markExcl d.mark) &&
         (match n.tail with
          | .must => if atPos then exclSub n.excl d.excl else exclAdmits n.excl (d.path.drop n.path.length)
          | .exact => atPos && d.tail == .exact && exclSub n.excl d.excl
          | .star => atPos && d.tail == .star && exclSub n.excl d.excl
          | .any _ => false)
     | _ => false)

/-- Which rules a store applies. `lj4`: a summary store (`replaceCovered = true`); a path-edge store (`MethodEdges`,
    `replaceCovered = false`) does not apply it. `xl`: the cross-layer cover (the hand-off HZ, the call replies SA). -/
structure Rules where
  lj4 : Bool
  xl : Bool
  deriving DecidableEq, Repr

/-- The rule that relates two edges of one set, if one does. -/
inductive Why where
  | cover
  | join
  | lj4
  | xl
  deriving DecidableEq, Repr

/-- `s` dominates `n`: `s` covers `n`, or `s` is the join of `s` and `n` (`s ⊒ n`), by one rule. -/
def why (rules : Rules) (s n : Row) : Option Why :=
  if s == n then none
  else if sameList s n && coverLeaf s.concl n.concl then some .cover
  else if sameList s n && joinLeaf s.concl n.concl == some s.concl then some .join
  else if rules.lj4 && lj4Covers s n then some .lj4
  else if rules.xl && s.premise == n.premise && crossLayerLeaf s.concl n.concl then some .xl
  else none

/-- The single subsumption relation: `dominates rules s n` — `s` subsumes `n` by one of the rules. -/
def dominates (rules : Rules) (s n : Row) : Bool := (why rules s n).isSome

/-- The joins of a set: each pair of one list that joins into a new leaf. -/
def joinsOf (rows : List Row) : List Row :=
  rows.flatMap fun a => rows.filterMap fun b =>
    if a != b && sameList a b then (joinLeaf a.concl b.concl).map fun c => (⟨a.premise, c⟩ : Row) else none

/-- The join closure (the joins only shrink exclusions and raise kinds, so it is finite; `fuel` bounds the rounds). -/
def close : Nat → List Row → List Row
  | 0, rows => rows
  | fuel + 1, rows =>
    let next := dedup (rows ++ joinsOf rows)
    if next.length == rows.length then rows else close fuel next

/-- Step 7, 8, 10: apply the subsumption rules to a set: the join closure, then the edges that no other edge
    dominates. A function of the set: it does not read the order of arrival. -/
def reduce (rules : Rules) (rows : List Row) : List Row :=
  let all := close 8 (dedup rows)
  all.filter fun n => !all.any (dominates rules · n)

def sameSet (set1 set2 : List Row) : Bool := set1.all (set2.contains ·) && set2.all (set1.contains ·)

/-! ## 3. Summary application -/

/-- The run of a call: restricted or run 1, the direction, the field limit (the call cut). -/
structure RunCtx where
  run1 : Bool
  dir : Dir
  fieldLimit : Nat
  deriving DecidableEq, Repr

/-- The composition of a caller edge `start → c` and a summary row: the edges `start → result` for each result of the
    summary application at the call (spec §2: `applyNew`; CURRENT: `applyCur` on `forget`). -/
def applyEdge (spec : Bool) (rc : RunCtx) (caller summary : Row) : List Row :=
  let ctx : Ctx := ⟨caller.premise, rc.run1, rc.dir, rc.fieldLimit⟩
  let results :=
    if spec then applyNew ctx .current caller.concl summary
    else applyCur ctx .current caller.concl.forget summary.forget
  results.map fun result => ⟨caller.premise, result⟩

/-- Which side of the application `Origin` is: the caller path edges (the path-edge store of the caller) or the
    summary rows (the summary store of the callee). -/
inductive Side where
  | caller
  | summary
  deriving DecidableEq, Repr

def Side.rules (side : Side) (xl : Bool) : Rules := ⟨side == .summary, xl⟩

/-- Step 6 and 9: the pairwise composition of `Origin` and `F`. -/
def composeAll (spec : Bool) (rc : RunCtx) (side : Side) (origin fs : List Row) : List Row :=
  match side with
  | .caller => origin.flatMap fun o => fs.flatMap fun s => applyEdge spec rc o s
  | .summary => fs.flatMap fun c => origin.flatMap fun s => applyEdge spec rc c s

/-! ## 4. The scheme (steps 6-11) -/

/-- The scheme: `X' = reduce(Origin ∘ F)`, `Y' = reduce(reduce(Origin) ∘ F)`, and `X' = Y'`. The results are caller
    path edges: the path-edge rules apply to `X` and `Y`. -/
def scheme (spec xl : Bool) (rc : RunCtx) (side : Side) (origin fs : List Row) : Bool :=
  let resultRules := Side.caller.rules xl
  let x' := reduce resultRules (composeAll spec rc side origin fs)
  let y' := reduce resultRules (composeAll spec rc side (reduce (side.rules xl) origin) fs)
  sameSet x' y'

/-! ## 5. The universes `Origin` and `F` (steps 4-5) -/

def fF : Acc := .fld 1
def fG : Acc := .fld 2
/-- The field of a summary conclusion path: not `f`, not `g`, so a result path never repeats a field (a field occurs
    once per access-tree path in the engine). -/
def fH : Acc := .fld 3
/-- The callee parameter: the caller fact at the call (in callee bases) and the summary premise. -/
def bX : Base := .var 1
/-- The base of the start of a caller path edge. -/
def bP : Base := .var 3
/-- The summary conclusion base (`ret`). -/
def bR : Base := .var 5
def mT : Nat := 1
def mA : Nat := 3

def exclsU : List Excl := [[], [fF], [fG]]
def marksU : List Mark := [.STAR, .star [mA], .conc mT]
def tailsU : List Tail := [.exact, .star, .any (some .ro), .any (some .wo), .any (some .rw), .must]

/-- Every normal leaf (`Fact.wf`, and `normalize` keeps it) of a base on the paths. -/
def factsAt (tails : List Tail) (base : Base) (paths : List Path) : List Fact :=
  paths.flatMap fun path => tails.flatMap fun tail => marksU.flatMap fun mark => exclsU.flatMap fun excl =>
    [Layer.N, Layer.D].filterMap fun layer =>
      let c : Fact := ⟨⟨base, path, tail, mark, excl⟩, layer⟩
      if c.wf && normalizeFact c == c then some c else none

/-- The starts of caller path edges: FLOW `*`, FLOW `*/{g}`, FLOW `$`, TAINT `$`, TAINT `*`. -/
def startsU : List Pat :=
  [⟨bP, [], .star, .STAR, []⟩, ⟨bP, [], .star, .STAR, [fG]⟩, ⟨bP, [], .exact, .STAR, []⟩,
   ⟨bP, [], .exact, .conc mT, []⟩, ⟨bP, [], .star, .conc mT, []⟩]

/-- Caller path edges: a start and a fact at `x` on the paths `[]`, `[f]`, `[g]`, `[f, g]`. -/
def callerEdges (tails : List Tail) (starts : List Pat) : List Row :=
  starts.flatMap fun start =>
    (factsAt tails bX [[], [fF], [fG], [fF, fG]]).map fun c => (⟨start, c⟩ : Row)

/-- Summary premises at `x` on the paths `[]`, `[f]`: `$`, `*`, `[any-taint]`, marks `*` and `T`. -/
def premisesU : List Pat :=
  ([[], [fF]] : List Path).flatMap fun path => [Tail.exact, .star, .must].flatMap fun tail =>
    [Mark.STAR, .conc mT].flatMap fun mark => exclsU.filterMap fun excl =>
      let j : Pat := ⟨bX, path, tail, mark, excl⟩
      if j.wfPremise then some j else none

/-- Summary rows: a premise and a conclusion leaf at `ret` on the paths `[]`, `[h]`; a compiled row (`Row.wf`) that the
    publication keeps (NZ1 and NZ4 change nothing: no FLOW `$` premise, no FLOW `$` conclusion, spec §5.1). -/
def summaryEdges (tails : List Tail) (premises : List Pat) : List Row :=
  premises.flatMap fun j =>
    (factsAt tails bR [[], [fH]]).filterMap fun c =>
      let row : Row := ⟨j, c⟩
      if row.wf && nz1 row == row && nz4 c == c then some row else none

/-! ### The realistic universe

  The universe above takes every leaf under every start. The realistic universe keeps the edges that the spec can make
  (spec/any-kinds.md K.2, DS1-DS9, ES2): a FLOW start (`*`, `$`, `[any-taint]`, N, DS2) has FLOW conclusions; a TAINT
  STAR or TAINT `$` start is D (DS1, ES2), so its conclusions are D TAINT leaves of its mark; a TAINT `[any-taint]`
  premise (a TAINT must record, MD6) has TAINT leaves of its mark; the ZERO start has the TAINT leaves of a source (`$`,
  `[any-taint]`, `[any]`, DS9). A restricted run has no FLOW STAR D leaf (NZ-R1, K.2); run 1 has them (DS3-DS5). The
  witnesses of §7 come from this universe. -/

def zeroStart : Pat := ⟨.zero, [], .exact, .conc zeroMark, []⟩

/-- The spec can make the conclusion `c` under the start or premise `j` in a run (`run1`). -/
def realistic (run1 : Bool) (j : Pat) (c : Fact) : Bool :=
  (run1 || !(family c == 1 && c.tail == .star && c.layer == .D)) &&
    if j.base == .zero then family c == 2 && c.tail != .star
    else if j.mark.isStar then family c == 1
    else family c == 2 && c.mark == j.mark && (j.tail == .must || c.layer == .D)

/-- The starts of the realistic universe: `startsU`, the FLOW must start `p.[any-taint]/∅` and the ZERO start. -/
def startsR : List Pat := startsU ++ [⟨bP, [], .must, .STAR, []⟩, zeroStart]

def callerEdgesR (run1 : Bool) (tails : List Tail) : List Row :=
  (callerEdges tails startsR).filter fun row => realistic run1 row.premise row.concl

def summaryEdgesR (run1 : Bool) (tails : List Tail) : List Row :=
  (summaryEdges tails premisesU).filter fun row => realistic run1 row.premise row.concl

/-- The pairs of a universe that one rule relates: `reduce` changes `{A, B}`. -/
def relatedPairs (rules : Rules) (edges : List Row) : List (Row × Row) :=
  edges.flatMap fun a => edges.filterMap fun b =>
    if a != b && (dominates rules a b ||
        (sameList a b && (match joinLeaf a.concl b.concl with
          | some c => c != a.concl && c != b.concl
          | none => false))) then some (a, b) else none

/-- The violations: `(A, B, F)` with `scheme [A, B] [F] = false`. -/
def violations (spec xl : Bool) (rc : RunCtx) (side : Side) (origin fs : List Row) : List (Row × Row × Row) :=
  (relatedPairs (side.rules xl) origin).flatMap fun (a, b) =>
    fs.filterMap fun s => if scheme spec xl rc side [a, b] [s] then none else some (a, b, s)

/-- The two arrival orders of `A` and `B` at a store that re-delivers (the user rule of round 41: a later edge that
    dominates a stored edge drops it and is delivered; the results of the dropped edge stay).
    `A` first: `A` is delivered; then `B` is dropped under `A`, or `B` joins `A` into `J` and `J` is delivered.
    `B` first: `B` is delivered; then `A` drops `B` and is delivered, or `A` joins `B` into `J` and `J` is delivered.
    The delivered edges are `{A} ∪ reduce {A, B}` and `{B} ∪ reduce {A, B}`. For a cover, the two sets are `Y'` and `X'`
    of the scheme; for a join, both have the result of `J`. -/
def arrivalSets (spec xl : Bool) (rc : RunCtx) (side : Side) (a b s : Row) : List Row × List Row :=
  let resultRules := Side.caller.rules xl
  let reduced := reduce (side.rules xl) [a, b]
  (reduce resultRules (composeAll spec rc side (dedup (a :: reduced)) [s]),
   reduce resultRules (composeAll spec rc side (dedup (b :: reduced)) [s]))

/-- The final results do not depend on the arrival order of `A` and `B`. -/
def arrivalFree (spec xl : Bool) (rc : RunCtx) (side : Side) (a b s : Row) : Bool :=
  let (first, second) := arrivalSets spec xl rc side a b s
  sameSet first second

/-! ## 6. The rule and the cause of a violation

  A violation `(A, B, F)` has the rule that relates `A` and `B` (`relRule`), a direction and a cause.

  * Direction (`direction`): `loss` — an edge of `X'` that no edge of `Y'` dominates (the reduced set loses a fact or
    claims a smaller kind: an unsound result); `gain` — an edge of `Y'` that no edge of `X'` dominates (the reduced set
    has a fact or a kind that no derivation gives: imprecise, or an unsound must claim).
  * Cause (`cause`), the first test that holds:
    `read` — one of the two sets gives no result: the premise reads an edge and not the edge that dominates it (or
    the join and not its parts); `key` — the key rule (spec §2.3) fires for one edge and not for the other; `cut` — with
    no call cut (field limit 9) the scheme holds; `kind` — `X'` and `Y'` differ only in kinds; `demote` — `A` covers
    `B` by `xl` (N over D) and the application gives D results (a D edge or a D caller), where the in-layer cover is
    smaller; `layer` — `X'` and `Y'` are equal with every layer set to D; `shape` — another difference. -/

/-- The rule that relates two edges of one set (either order for a join). -/
inductive RelRule where
  | cover
  | joinPos
  | lj2
  | span
  | promote
  | lj4
  | xl
  deriving DecidableEq, Repr

/-- The join rule of two leaves (the branch of `joinLeaf`). -/
def joinRule (a b : Fact) : Option RelRule :=
  if posKey a == posKey b then some .joinPos
  else if family a == 1 && !a.tail.isMay && a.tail == b.tail && a.path == b.path &&
      (a.excl == b.excl || markExcl a.mark == markExcl b.mark) then some .lj2
  else if family a == 2 && (a.tail == .must || a.tail == .star) && a.tail == b.tail && a.path == b.path &&
      a.mark == b.mark then some .span
  else if (promote a b).isSome || (promote b a).isSome then some .promote
  else none

def relRule (rules : Rules) (a b : Row) : Option RelRule :=
  if a != b && sameList a b && coverLeaf a.concl b.concl then some .cover
  else if a != b && sameList a b && (joinLeaf a.concl b.concl).isSome then joinRule a.concl b.concl
  else if rules.lj4 && lj4Covers a b then some .lj4
  else if rules.xl && a.premise == b.premise && crossLayerLeaf a.concl b.concl then some .xl
  else none

inductive Direction where
  | loss
  | gain
  | both
  deriving DecidableEq, Repr

inductive Cause where
  | read
  | key
  | cut
  | kind
  | demote
  | layer
  | shape
  deriving DecidableEq, Repr

/-- `X'` and `Y'` of the scheme. -/
def sides (spec xl : Bool) (rc : RunCtx) (side : Side) (origin fs : List Row) : List Row × List Row :=
  let resultRules := Side.caller.rules xl
  (reduce resultRules (composeAll spec rc side origin fs),
   reduce resultRules (composeAll spec rc side (reduce (side.rules xl) origin) fs))

def direction (spec xl : Bool) (rc : RunCtx) (side : Side) (origin fs : List Row) : Direction :=
  let (x', y') := sides spec xl rc side origin fs
  let rules := Side.caller.rules xl
  let geq (u v : Row) : Bool := u == v || dominates rules u v
  let loss := x'.any fun x => !y'.any (geq · x)
  let gain := y'.any fun y => !x'.any (geq · y)
  if loss && gain then .both else if loss then .loss else .gain

/-- The key rule fires for an origin edge and the `F` edge. -/
def keyOf (rc : RunCtx) (side : Side) (o s : Row) : Bool :=
  match side with
  | .caller => keyFires ⟨o.premise, rc.run1, rc.dir, rc.fieldLimit⟩ o.concl s
  | .summary => keyFires ⟨s.premise, rc.run1, rc.dir, rc.fieldLimit⟩ s.concl o

def setLayerD (rows : List Row) : List Row := rows.map fun row => { row with concl := { row.concl with layer := .D } }

def cause (spec xl : Bool) (rc : RunCtx) (side : Side) (a b s : Row) : Cause :=
  let origin := [a, b]
  let rules := Side.caller.rules xl
  let reduced := reduce (side.rules xl) origin
  let (x', y') := sides spec xl rc side origin [s]
  let xs := composeAll spec rc side origin [s]
  let ys := composeAll spec rc side reduced [s]
  let keys := (origin ++ reduced).map fun o => keyOf rc side o s
  if xs.isEmpty != ys.isEmpty then .read
  else if spec && keys.any id && keys.any (!·) then .key
  else if scheme spec xl { rc with fieldLimit := 9 } side origin [s] then .cut
  else if sameSet (reduce rules (x'.map Row.forget)) (reduce rules (y'.map Row.forget)) then .kind
  else if relRule (side.rules xl) a b == some .xl && (xs ++ ys).all (·.concl.layer == .D) then .demote
  else if sameSet (reduce rules (setLayerD x')) (reduce rules (setLayerD y')) then .layer
  else .shape

/-- The engine applies the rule to the edges before the summary application: the path-edge store (`MethodEdges`) and
    the summary store apply `cover` and the joins; only a summary store applies `lj4` (`replaceCovered`); `xl` drops
    an edge only as SA (a D TAINT call reply under an N TAINT result of a saved record, `RunMethodCallServices.kt:657-677`):
    HZ (`RunSummaries.demandEdges`) changes only the hand-off, the summary row stays and is applied. -/
def reached (side : Side) (a b : Row) (rule : Option RelRule) : Bool :=
  match side, rule with
  | .caller, some .xl => family a.concl == 2 && family b.concl == 2
  | .caller, some .lj4 => false
  | .summary, some .xl => false
  | _, _ => true

/-! ## 7. The witnesses

  One witness `(A, B, F)` per root cause of spec/subsumption-invariant-violations.md (the IDs are the report IDs).
  Each theorem states, by `decide +kernel`:
  * `fails`: the scheme fails on `Origin = {A, B}`, `F = {F}` (NEW, F run unless the witness names another run);
  * `currentHolds`: the CURRENT scheme on the `forget` edges holds (a NEW cause, from the kinds) or fails (a PRE cause,
    CURRENT has it too);
  * `orderFree`: the two arrival orders of `A` and `B` give one final set (`arrivalFree`) or not.
  `reached`: the engine applies the rule that relates `A` and `B` before the application (`reached`). -/

def pStar (base : Base) (path : Path) (excl : Excl := []) (mark : Mark := .STAR) : Pat := ⟨base, path, .star, mark, excl⟩
def pMust (base : Base) (path : Path) (excl : Excl := []) (mark : Mark := .STAR) : Pat := ⟨base, path, .must, mark, excl⟩
def pAny (base : Base) (path : Path) (kind : Option Kind) (mark : Mark := .STAR) : Pat := ⟨base, path, .any kind, mark, []⟩
-- `Pat.n`, `Pat.d` (an N or D leaf of a pattern): `ApSpec.AnyKindsOpsExamples`.
def mkT : Mark := .conc mT
def mkNotA : Mark := .star [mA]

/-- The starts of the caller path edges of the witnesses (the realistic universe, §5): the FLOW STAR start `p.*/∅` (N,
    DS2), the FLOW must start `p.[any-taint]/∅` (a must fact at a call, K12), the TAINT STAR start `p.*(T)/∅` (D, DS1)
    and the ZERO start (the source facts, DS9). -/
def startP : Pat := pStar bP []
def startM : Pat := pMust bP []
def startT : Pat := pStar bP [] [] mkT
def callerE (c : Fact) : Row := ⟨startP, c⟩
def mustE (c : Fact) : Row := ⟨startM, c⟩
def taintE (c : Fact) : Row := ⟨startT, c⟩
def zeroE (c : Fact) : Row := ⟨zeroStart, c⟩
def calleeE (premise : Pat) (c : Fact) : Row := ⟨premise, c⟩

def rcF : RunCtx := ⟨false, .F, 2⟩
def rcB : RunCtx := ⟨false, .B, 2⟩
def rc1 : RunCtx := ⟨true, .F, 2⟩

/-- The CURRENT scheme on the `forget` edges. -/
def schemeCur (rc : RunCtx) (side : Side) (a b s : Row) : Bool := scheme false true rc side [a.forget, b.forget] [s.forget]

structure Witness where
  side : Side
  rc : RunCtx
  a : Row
  b : Row
  f : Row

def Witness.fails (w : Witness) : Bool := !scheme true true w.rc w.side [w.a, w.b] [w.f]
def Witness.currentHolds (w : Witness) : Bool := schemeCur w.rc w.side w.a w.b w.f
def Witness.orderFree (w : Witness) : Bool := arrivalFree true true w.rc w.side w.a w.b w.f
def Witness.rule (w : Witness) : Option RelRule := relRule (w.side.rules true) w.a w.b
def Witness.reached (w : Witness) : Bool := ApSpec.SubsumptionInvariant.reached w.side w.a w.b w.rule
/-- The edges are in the realistic universe of the run. -/
def Witness.real (w : Witness) : Bool :=
  [w.a, w.b, w.f].all fun row => realistic w.rc.run1 row.premise row.concl

/-! ### NEW causes (the kinds of spec/any-kinds.md) -/

/-- K1: the STAR cover `x.*/∅` over `x.*/{f}`; the call reads `ro` from the cover (CA1), `rw` from the covered fact
    (CA2). -/
def wK1 : Witness := ⟨.caller, rcF, callerE (pStar bX []).n, callerE (pStar bX [] [fF]).n,
  calleeE (pStar bX []) (pAny bR [] (some .ro)).d⟩
/-- K2: the LJ2 join of `x.*/{f}` and `x.*/{g}` gives `x.*/∅`, inside the row premise `x.*/{f}`; `x.*/{g}` is not. -/
def wK2 : Witness := ⟨.caller, rcF, callerE (pStar bX [] [fF]).n, callerE (pStar bX [] [fG]).n,
  calleeE (pStar bX [] [fF]) (pAny bR [] (some .ro)).d⟩
/-- K3: the STAR cover of summary rows: the covered row `ret.*/{f}` moves an `ro` caller fact to `rw` (`moveKind`). -/
def wK3 : Witness := ⟨.summary, rcF, calleeE (pStar bX []) (pStar bR []).n,
  calleeE (pStar bX []) (pStar bR [] [fF]).n, callerE (pAny bX [] (some .ro)).d⟩
/-- K4: LJ4: the FLOW form row `x.*/∅ → ret.*/∅` N covers the TAINT row `x.*(T)/∅ → ret.*(T)/{f}` D. -/
def wK4 : Witness := ⟨.summary, rcF, calleeE (pStar bX []) (pStar bR []).n,
  calleeE (pStar bX [] [] mkT) (pStar bR [] [fF] mkT).d, taintE (pAny bX [] (some .ro) mkT).d⟩
/-- K5: the STAR cover and the call cut (CT1): the cut kind of the cover is `wo`, of the covered fact `rw`. -/
def wK5 : Witness := ⟨.caller, rcF, callerE (pStar bX [fF, fG]).n, callerE (pStar bX [fF, fG] [fF]).n,
  calleeE (pStar bX []) (pStar bR [fH]).n⟩
/-- K6: the kind join `ro ⊔ wo = rw` (Q-A, ST2) at `ret.h` and the key rule (DV1). -/
def wK6 : Witness := ⟨.summary, rcF, calleeE (pStar bX []) (pAny bR [fH] (some .ro)).d,
  calleeE (pStar bX []) (pAny bR [fH] (some .wo)).d, mustE (pMust bX []).n⟩
/-- K7: the `rw` row over the `ro` row (ST3) and the key rule (DV1). -/
def wK7 : Witness := ⟨.summary, rcF, calleeE (pStar bX []) (pAny bR [] (some .rw)).d,
  calleeE (pStar bX []) (pAny bR [] (some .ro)).d, mustE (pMust bX []).n⟩
/-- K8: the promotion of `x.[any-taint]/{f}` and `x.f.[any-taint]/∅` gives `x.[any-taint]/∅`; the key rule fires for
    the join, not for the parts. -/
def wK8 : Witness := ⟨.caller, rcF, mustE (pMust bX [] [fF]).n, mustE (pMust bX [fF]).n,
  calleeE (pStar bX []) (pAny bR [] (some .ro)).d⟩
/-- K9: LF9: `ro` and `ro∖{A}` join to `rw` (ST10, ST11); each part gives `ro∖{A}`. -/
def wK9 : Witness := ⟨.caller, rcF, callerE (pAny bX [] (some .ro)).d, callerE (pAny bX [] (some .ro) mkNotA).d,
  calleeE (pStar bX []) (pStar bR [] [] mkNotA).n⟩

/-! ### PRE causes (CURRENT has them) -/

/-- C1: an `[any]` leaf covers a must leaf; a must premise reads the must leaf, not the `[any]` leaf. -/
def wC1 : Witness := ⟨.caller, rcF, zeroE (pAny bX [] (some .rw) mkT).d, zeroE (pMust bX [] [] mkT).d,
  calleeE (pMust bX []) (pStar bR []).n⟩
/-- C2: the promotion gives a must leaf that a must premise reads; the parts are not read. -/
def wC2 : Witness := ⟨.caller, rcF, mustE (pMust bX [] [fF]).n, mustE (pMust bX [fF]).n,
  calleeE (pMust bX []) (pStar bR []).n⟩
/-- C3: the must cover below the call cut: the covered leaf is cut to `[rw-any]` D, which the must result with its
    exclusion does not cover. -/
def wC3 : Witness := ⟨.caller, rcF, zeroE (pMust bX [fF] [fF] mkT).n, zeroE (pMust bX [fF, fG] [] mkT).n,
  calleeE (pStar bX []) (pStar bR [fH]).n⟩
/-- C4: the promotion below the call cut (as C3). -/
def wC4 : Witness := ⟨.caller, rcF, zeroE (pMust bX [fF] [fG] mkT).d, zeroE (pMust bX [fF, fG] [] mkT).d,
  calleeE (pStar bX []) (pStar bR [fH]).n⟩
/-- C5: SA (an N must leaf over a D `$` leaf) and a D row: both results are D; the D rules do not relate them. -/
def wC5 : Witness := ⟨.caller, rcF, zeroE (pMust bX [] [] mkT).n, zeroE (⟨bX, [], .exact, mkT, []⟩ : Pat).d,
  calleeE (pStar bX [] [] mkT) (pStar bR [] [] mkT).d⟩
/-- C6: SA and a row exclusion: the must result keeps `/{f}`; the `[any]` D result has no exclusion slot. -/
def wC6 : Witness := ⟨.caller, rcF, zeroE (pMust bX [] [] mkT).n, zeroE (pAny bX [] (some .rw) mkT).d,
  calleeE (pStar bX []) (pStar bR [] [fF]).n⟩
/-- C7: SA below the call cut. -/
def wC7 : Witness := ⟨.caller, rcF, zeroE (pMust bX [fF] [fF] mkT).n, zeroE (⟨bX, [fF, fG], .exact, mkT, []⟩ : Pat).d,
  calleeE (pStar bX []) (pStar bR [fH]).n⟩
/-- C8: run 1: the must cover; the run-1 cover (DS4) makes the result of the cover D, the result of the covered leaf
    stays N. -/
def wC8 : Witness := ⟨.caller, rc1, zeroE (pMust bX [] [] mkT).n, zeroE (pMust bX [fF] [] mkT).n,
  calleeE (pStar bX []) (pStar bR [] [fG]).n⟩
/-- C9: run 1: the promotion (as C8). -/
def wC9 : Witness := ⟨.caller, rc1, zeroE (pMust bX [] [fF] mkT).n, zeroE (pMust bX [fF] [] mkT).n,
  calleeE (pStar bX []) (pStar bR [] [fG]).n⟩
/-- C10: run 1: the must cover below the call cut: the run-1 cover makes the must result D; a D must leaf does not
    cover the cut `[rw-any]` D leaf below it. -/
def wC10 : Witness := ⟨.caller, rc1, zeroE (pMust bX [] [] mkT).n, zeroE (pMust bX [fF, fG] [] mkT).n,
  calleeE (pStar bX []) (pStar bR [fH] [fG]).n⟩
/-- C11: run 1: the LJ2 join of summary rows gives an N result; the parts give D results (DS4). -/
def wC11 : Witness := ⟨.summary, rc1, calleeE (pStar bX []) (pStar bR [] [fF]).n,
  calleeE (pStar bX []) (pStar bR [] [fG]).n, callerE (pStar bX []).n⟩
/-- M1: the cross-layer rule on FLOW STAR leaves (run 1); the engine does not drop a caller edge by it (model only). -/
def wM1 : Witness := ⟨.caller, rc1, callerE (pStar bX []).n, callerE (pStar bX []).d,
  calleeE (pStar bX []) (pMust bR [] [fF]).n⟩

/-! ### The theorems -/

theorem k1_star_cover_kind : wK1.fails ∧ wK1.currentHolds ∧ !wK1.orderFree ∧ wK1.reached ∧ wK1.real := by decide +kernel
theorem k2_lj2_kind : wK2.fails ∧ wK2.currentHolds ∧ !wK2.orderFree ∧ wK2.reached ∧ wK2.real := by decide +kernel
theorem k3_summary_star_cover_kind :
    wK3.fails ∧ wK3.currentHolds ∧ !wK3.orderFree ∧ wK3.reached ∧ wK3.real := by decide +kernel
theorem k4_lj4_kind : wK4.fails ∧ wK4.currentHolds ∧ !wK4.orderFree ∧ wK4.reached ∧ wK4.real := by decide +kernel
theorem k5_star_cover_cut : wK5.fails ∧ wK5.currentHolds ∧ !wK5.orderFree ∧ wK5.reached ∧ wK5.real := by decide +kernel
theorem k6_join_key : wK6.fails ∧ wK6.currentHolds ∧ !wK6.orderFree ∧ wK6.reached ∧ wK6.real := by decide +kernel
theorem k7_rw_cover_key : wK7.fails ∧ wK7.currentHolds ∧ !wK7.orderFree ∧ wK7.reached ∧ wK7.real := by decide +kernel
theorem k8_promote_key : wK8.fails ∧ wK8.currentHolds ∧ wK8.orderFree ∧ wK8.reached ∧ wK8.real := by decide +kernel
theorem k9_lf9_join : wK9.fails ∧ wK9.currentHolds ∧ wK9.orderFree ∧ wK9.reached ∧ wK9.real := by decide +kernel

theorem c1_any_over_must_read :
    wC1.fails ∧ !wC1.currentHolds ∧ !wC1.orderFree ∧ wC1.reached ∧ wC1.real := by decide +kernel
theorem c2_promote_read : wC2.fails ∧ !wC2.currentHolds ∧ wC2.orderFree ∧ wC2.reached ∧ wC2.real := by decide +kernel
theorem c3_must_cover_cut :
    wC3.fails ∧ !wC3.currentHolds ∧ !wC3.orderFree ∧ wC3.reached ∧ wC3.real := by decide +kernel
theorem c4_promote_cut : wC4.fails ∧ !wC4.currentHolds ∧ !wC4.orderFree ∧ wC4.reached ∧ wC4.real := by decide +kernel
theorem c5_sa_demote : wC5.fails ∧ !wC5.currentHolds ∧ !wC5.orderFree ∧ wC5.reached ∧ wC5.real := by decide +kernel
theorem c6_sa_shape : wC6.fails ∧ !wC6.currentHolds ∧ !wC6.orderFree ∧ wC6.reached ∧ wC6.real := by decide +kernel
theorem c7_sa_cut : wC7.fails ∧ !wC7.currentHolds ∧ !wC7.orderFree ∧ wC7.reached ∧ wC7.real := by decide +kernel
theorem c8_run1_cover_layer :
    wC8.fails ∧ !wC8.currentHolds ∧ !wC8.orderFree ∧ wC8.reached ∧ wC8.real := by decide +kernel
theorem c9_run1_promote_layer :
    wC9.fails ∧ !wC9.currentHolds ∧ !wC9.orderFree ∧ wC9.reached ∧ wC9.real := by decide +kernel
theorem c10_run1_cover_shape :
    wC10.fails ∧ !wC10.currentHolds ∧ !wC10.orderFree ∧ wC10.reached ∧ wC10.real := by decide +kernel
theorem c11_run1_lj2_layer :
    wC11.fails ∧ !wC11.currentHolds ∧ wC11.orderFree ∧ wC11.reached ∧ wC11.real := by decide +kernel
theorem m1_xl_flow : wM1.fails ∧ !wM1.reached ∧ wM1.real := by decide +kernel

/-! ### A bounded positive result

  The fragment of the `[any]` caller facts: the round-40 store law alone (the kind join Q-A and the `rw` cover of
  `[any]` leaves) distributes over the application of every summary row of the premise `x.*/∅`. The violations of the
  report need a leaf without a kind (STAR, `$`, `[any-taint]`) in `Origin`, or the key rule. -/

/-- The caller path edges `p.*/∅ → x·path.[kind-any]` D (FLOW and TAINT marks, no mark exclusion). -/
def anyCallerEdges : List Row :=
  (factsAt [.any (some .ro), .any (some .wo), .any (some .rw)] bX [[], [fF], [fG], [fF, fG]]).filterMap fun c =>
    if markExcl c.mark == [] then some (callerE c) else none

/-- Every summary row of the premise `x.*/∅` in the universe (§5). -/
def starPremiseRows : List Row := summaryEdges tailsU [pStar bX []]

/-- 56 related pairs × 48 rows: no violation (F run). -/
theorem any_fragment_distributes : violations true true rcF .caller anyCallerEdges starPremiseRows = [] := by
  decide +kernel

end ApSpec.SubsumptionInvariant
