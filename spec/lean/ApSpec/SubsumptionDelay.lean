import ApSpec.SubsumptionInvariant

/-!
  ApSpec.SubsumptionDelay — round 2 of the subsumption invariant (spec/subsumption-invariant.md): the scheme at a call
  site with the summary-edge emission, the location claims of an edge, and the categories "termination delay" and
  "finding loss".

  Round 1 (`ApSpec.SubsumptionInvariant`) ran the scheme on a pair `{A, B}` and one arbitrary row `F`. The modelling gaps
  (G1, G2: user review, 7 Dec 2026; G3: found in round 2):
  * G1. Run 1 has no exclusions: no run-1 row and no run-1 fact has a field exclusion (spec Y2; the run-1 cover DS4 drops
    each one at once).
  * G2. Summary-edge emission: the rows of a callee exist per emitted start, and one callee code gives the rows of every
    start. A caller fact that the store drops emits no start; a fact that the store keeps emits its own start, and the
    callee gives that start its own rows.
  * G3. A B run has no must start and no must fact (spec K13, EX5).

  Model of G2 (§2, §3). A callee is a program of flows (`Flow`): `copy src dst kills clean` (`ret.dst.rest := x.src.rest`
  for `rest` admitted by `kills`; `clean` removes the mark A) and `pass src dst` (`CopyAllMarks(x.src → ret.dst.<any>)`,
  TR10). The rows of one start follow the transfer rows of the spec (`flowLeaves`: TR1-TR3c, TR6-TR9, TR10, CT1-CT7,
  DS4), then the publication normalization (NZ1, NZ4, `normalize`). A caller fact emits its starts by C2 at the FLOW and
  the TAINT `[rw-any]` entries of the callee parameter (`emitOf`: NEW `emitNew`, CURRENT `c2CurCell`); run 1 gives every
  input the FLOW policy start `x.*/∅` N (PO4-1). Other callers can add starts (`Site.ext`).

  The scheme at a site (§4): `X'` (step 7, no store rule before the application), `X⁺'` (every edge that a store can
  deliver: the join closure of both stores), `Y'` (steps 8-10: the reduced caller store, its starts, the reduced summary
  store). `Y'` is the result of the arrival order that delivers the least; `X⁺'` of the order that delivers the most.

  The location claims (§5): an edge `start → leaf` claims triples (source, target, mark): a STAR leaf claims the identity
  (`y·rest` holds `premisePath·rest`, K.2), a `$` leaf its root, an `[any]` or must leaf every source of the instance (a
  run-1 D STAR leaf too, K.2). The precise composition of the caller facts with the callee flows gives the triples that
  the call makes (`truthItems`). A final set loses a finding when it does not cover such a triple (`noLoss`).

  The verdict of a site (`Site.verdict`): `equal` (the scheme holds), `joinOnly` (every arrival order gives `Y'`),
  `delayKind` or `delayCoarse` (the arrival orders give different sets, every one covers every triple: a termination
  delay), `loss`.

  §6: the universes of round 2 (G1: run 1 without exclusions; G3: a B run without must edges) and the local checks
  H1-H6, hF that discharge the hypotheses of T5 (the explorer `spec/lean/investigations/subsumption-delay-20261207`
  runs them). §7: the general theorems T1-T5 (no `decide`): `holds_mono`, `join_per_mark`, `lf9_keep_ro`,
  `ro_union_regions`, `fold_keeps`, `Chain.claims`, `no_loss`. §8: the round-1 witnesses at a call site (kernel).
  The results: spec/subsumption-invariant-proof.md §R1-§R8.

  Round 41 (spec/any-kinds.md: LF9 keeps the join, DM1): the variant `spec41` (and `spec41rw`, DM1 for `[rw-any]` leaves
  only, for comparison). `spec40`, `lf9ro` and `noXl` keep the round-40 law (`mergeEqual40`, `insertNew40`), so the
  round-2 witnesses and records hold. The results: spec/subsumption-invariant-proof.md §R9.
-/

namespace ApSpec.SubsumptionDelay

open ApSpec.AnyKindsOps ApSpec.SubsumptionInvariant
open ApSpec.AnyKinds (Kind)

/-! ## 1. The stores: their rules, and the LF9 variant -/

/-- The store law under test: `spec40` is spec/any-kinds.md round 40; `lf9ro` keeps `ro` where a derivation only loses
    a mark (the user question on K9: LF9 without `rw`); `spec41` is round 41 (LF9 keeps the join, and DM1). -/
structure Variant where
  lf9Keep : Bool
  /-- the result store applies `xl` (SA at a ZERO premise, HZ1 at the hand-off for a non-ZERO premise) -/
  resultXl : Bool
  /-- DM1 (round 41): a D must leaf covers the `[any]` D leaves strictly below it -/
  dMust : Bool
  /-- with `dMust`: only the `[rw-any]` leaves (the form of the question O3; not the law: its store depends on the
      order, `AnyKindsOps.Ex.dm1_rw_only_order_vector`) -/
  dMustRw : Bool
  deriving DecidableEq, Repr

def spec40 : Variant := ⟨false, true, false, false⟩
def lf9ro : Variant := ⟨true, true, false, false⟩
/-- the result store without `xl`: the call results only meet the in-list rules -/
def noXl : Variant := ⟨false, false, false, false⟩
def spec41 : Variant := ⟨true, true, true, false⟩
/-- round 41 with the `rw`-only DM1 (for comparison) -/
def spec41rw : Variant := ⟨true, true, true, true⟩

/-- `mergeEqual` (Q-A, ST10, ST11): with `lf9Keep` the round-41 join (`mergeEqual`: the mark exclusions intersect and
    the kinds join, no `rw` for a lost mark), else the round-40 join (`mergeEqual40`). -/
def mergeEqualV (v : Variant) (stored row : Row) : Row :=
  if v.lf9Keep then mergeEqual stored row else mergeEqual40 stored row

/-- The engine store insert of the variant: round 41 (`insertNew`) for `spec41`, else round 40 (`insertNew40`). -/
def insertV (v : Variant) (run1 : Bool) : List Row → Row → List Row :=
  if v.lf9Keep && v.dMust then insertNew run1 else insertNew40 run1

/-- `joinLeaf` of round 1 with `mergeEqualV`. -/
def joinLeafV (v : Variant) (a b : Fact) : Option Fact :=
  if posKey a == posKey b then
    let joined := (mergeEqualV v ⟨a.toPat, a⟩ ⟨a.toPat, b⟩).concl
    some (if a.kind.isNone && b.kind.isNone then joined.forget else joined)
  else joinLeaf a b

/-- The three stores of a call site. -/
inductive Store where
  /-- the path-edge store of the caller (`MethodEdges`): cover, joins, SA (`xl` at a ZERO premise, TAINT) -/
  | caller
  /-- the summary store of the callee: cover, joins, LJ4 -/
  | summary
  /-- the results of the call: cover, joins, `xl` (SA at a ZERO premise; HZ1 removes the `[any]` part of a non-ZERO D
      leaf under an N leaf of its premise from the hand-off) -/
  | result
  deriving DecidableEq, Repr

/-- SA acts on TAINT leaves at a ZERO caller premise (`RunMethodCallServices.kt:657-677`). -/
def saPair (s n : Row) : Bool := s.premise.base == .zero && family s.concl == 2 && family n.concl == 2

/-- HZ1 (HS2) acts on the `[any]` part of a non-ZERO D row under the N rows of its premise (`crossLayerRemainingAny`
    `CrossLayerCover.kt:64-67`). -/
def hzPair (s n : Row) : Bool := s.premise.base != .zero && n.concl.tail.isMay

/-- The relation of one store: `s` dominates `n`. -/
def domV (v : Variant) (store : Store) (s n : Row) : Bool :=
  s != n &&
    ((sameList s n && (coverLeaf s.concl n.concl ||
        (v.dMust && (if v.dMustRw then dMustCoversRw s.concl n.concl else dMustCovers s.concl n.concl)) ||
        joinLeafV v s.concl n.concl == some s.concl)) ||
     (store == .summary && lj4Covers s n) ||
     (store != .summary && s.premise == n.premise && crossLayerLeaf s.concl n.concl &&
       ((store == .result && v.resultXl && hzPair s n) || saPair s n)))

def joinsV (v : Variant) (rows : List Row) : List Row :=
  rows.flatMap fun a => rows.filterMap fun b =>
    if a != b && sameList a b then (joinLeafV v a.concl b.concl).map fun c => (⟨a.premise, c⟩ : Row) else none

def closeV (v : Variant) : Nat → List Row → List Row
  | 0, rows => rows
  | fuel + 1, rows =>
    let next := dedup (rows ++ joinsV v rows)
    if next.length == rows.length then rows else closeV v fuel next

/-- The store rules applied to a set: the join closure, then the edges that no edge dominates. -/
def reduceV (v : Variant) (store : Store) (rows : List Row) : List Row :=
  let all := closeV v 8 (dedup rows)
  all.filter fun n => !all.any (domV v store · n)

/-! ## 2. The callee: flows and the rows of a start -/

/-- One flow of the callee from its parameter `x` to its result `ret`. -/
inductive Flow where
  /-- `ret.dst.rest := x.src.rest` for every `rest` that `kills` admits (`t = x.src; t.k = z` for `k ∈ kills`;
      `return t` under `dst`); `clean`: the mark A is removed (`RemoveMark(markA, ...)`) -/
  | copy (src dst : Path) (kills : Excl) (clean : Bool)
  /-- `ret.dst := r(x.src)` with `// rule: CopyAllMarks(arg(0) → result.<any>)` (TR10) -/
  | pass (src dst : Path)
  deriving DecidableEq, Repr

/-- A callee: its flows (branches). -/
abbrev Callee := List Flow

def cleanMark (clean : Bool) (mark : Mark) : Option Mark :=
  if !clean then some mark
  else match mark with
    | .star excluded => some (.star (natInsert mA excluded))
    | .conc k => if k == mA then none else some (.conc k)

/-- The run-1 cover (DS4, `run1CoverFacts`: a result with an exclusion becomes D with `∅`, the tail kept), then the field
    limit cut of the callee relative to its start (`limitNew`, CT1-CT7). -/
def finishLeaf (rc : RunCtx) (start c : Fact) : Fact :=
  let covered : Fact := if rc.run1 && !c.excl.isEmpty then ⟨{ c.toPat with excl := [] }, .D⟩ else c
  limitNew rc.fieldLimit start.toPat rc.run1 covered

/-- The leaves at `ret` of one flow from one start (the rows of spec §1).
    * The start at or below `x.src`: a move (TR8, TR6', TR9: the kills of `ret.dst` join the exclusion at `dst`; a moved
      part below a killed field is gone); the tail, the layer and the exclusion stay; a `$` leaf has no exclusion.
    * The start above `x.src` (a read below the start): none for a `$` start or an excluded first accessor (TR2); a must
      start gives the must leaf `ret.dst.[any-taint]/kills` in its layer; a STAR start gives `ret.dst.[ro-any]` D (TR1,
      TR3, TR3c), or `[rw-any]` after a kill (TR7) or from a run-1 D STAR start (TR3a').
    * `pass`: every start that overlaps `x.src` gives `ret.dst.[rw-any]` D (TR10, DS7). -/
def flowLeaves (rc : RunCtx) (start : Fact) : Flow → List Fact
  | .copy src dst kills clean =>
    match cleanMark clean start.mark with
    | none => []
    | some mark =>
      let raw : Option Fact :=
        match relPos src start.path with
        | .atPos =>
          some ⟨⟨bR, dst, start.tail, mark, if start.tail == .exact then [] else exclUnion start.excl kills⟩,
            start.layer⟩
        | .belowBy rest =>
          if kills.any (rest.head? == some ·) then none
          else some ⟨⟨bR, dst ++ rest, start.tail, mark, start.excl⟩, start.layer⟩
        | .aboveBy rest =>
          if start.tail == .exact || !exclAdmits start.excl rest then none
          else if start.tail == .must then some ⟨⟨bR, dst, .must, mark, kills⟩, start.layer⟩
          else
            let kind : Kind := if kills.isEmpty && (start.layer == .N || !rc.run1) then .ro else .rw
            some ⟨⟨bR, dst, .any (some kind), mark, []⟩, .D⟩
        | .apart => none
      raw.toList.map (finishLeaf rc start)
  | .pass src dst =>
    let overlaps : Bool := match relPos src start.path with
      | .atPos => true
      | .belowBy _ => true
      | .aboveBy rest => start.tail != .exact && exclAdmits start.excl rest
      | .apart => false
    if overlaps then [finishLeaf rc start ⟨⟨bR, dst, .any (some .rw), start.mark, []⟩, .D⟩] else []

/-- The published row of a start and a leaf: NZ1, NZ4, `normalize` (LD1 gives `[any]`; NEW gives it `rw`); CURRENT
    forgets the kinds (R0). -/
def publishRow (spec : Bool) (start c : Fact) : Row :=
  let normal := nz1 ⟨start.toPat, c⟩
  let leaf := normalizeFact (nz4 normal.concl)
  let leaf : Fact := if spec && leaf.tail == .any none then { leaf with tail := .any (some .rw) } else leaf
  if spec then ⟨normal.premise, leaf⟩ else Row.forget ⟨normal.premise, leaf⟩

/-- The rows of one start of a callee. -/
def rowsOf (spec : Bool) (rc : RunCtx) (callee : Callee) (start : Fact) : List Row :=
  dedup (callee.flatMap fun flow => (flowLeaves rc start flow).map (publishRow spec start))

/-! ## 3. Emission: the starts of a caller fact -/

/-- The callee demand entries at the parameter: FLOW and TAINT `[rw-any]` (the widest entries; ES1-ES3 act at `ro` or
    `wo` entries, which the model does not take). -/
def entryF : Pat := ⟨bX, [], .any (some .rw), .STAR, []⟩
def entryT : Pat := ⟨bX, [], .any (some .rw), .conc mT, []⟩

def policyOf (rc : RunCtx) : Policy := ⟨if rc.run1 then 1 else 3, rc.fieldLimit, rc.dir, Catalog.plain⟩

/-- The starts that a delivered caller fact emits in the callee. Run 1: the FLOW policy start `x.*/∅` N for every input,
    and the TAINT STAR start for a TAINT input (PO4-1: run 1 starts the callee with the FLOW policy start, then gives the
    concrete answers). A restricted run: C2 at the two entries (NEW `emitNew` with NF1 and CP1; CURRENT `c2CurCell` with
    the FLOW form). -/
def emitOf (spec : Bool) (rc : RunCtx) (c : Row) : List Fact :=
  if rc.run1 then
    (⟨pStar bX [], .N⟩ : Fact) ::
      (match c.concl.mark with
       | .conc mark => [(⟨pStar bX [] [] (.conc mark), .D⟩ : Fact)]
       | .star _ => [])
  else if spec then [entryF, entryT].flatMap fun entry => (policyOf rc).emitNew entry .rw c.concl
  else [entryF, entryT].flatMap fun entry => (policyOf rc).c2CurCell entry c.concl

/-! ## 4. The scheme at a call site -/

/-- A call site: the run, the callee, and the starts that other callers emitted (`ext`). -/
structure Site where
  rc : RunCtx
  callee : Callee
  ext : List Fact

def Site.starts (spec : Bool) (site : Site) (facts : List Row) : List Fact :=
  dedup (facts.flatMap (emitOf spec site.rc) ++ site.ext)

def Site.rows (spec : Bool) (site : Site) (facts : List Row) : List Row :=
  dedup ((site.starts spec facts).flatMap (rowsOf spec site.rc site.callee))

/-- Every fact meets every row (`applyEdge` of round 1: NEW `applyNew`, CURRENT `applyCur`). -/
def applyAll (spec : Bool) (rc : RunCtx) (facts rows : List Row) : List Row :=
  dedup (facts.flatMap fun c => rows.flatMap fun row => applyEdge spec rc c row)

/-- The three result sets of a site and an origin (the caller facts at the call). -/
structure Sets where
  /-- `X'`: no store rule before the application (steps 6-7) -/
  x : List Row
  /-- `X⁺'`: every edge that the two stores can deliver (the join closures) meets every row -/
  xPlus : List Row
  /-- `Y'`: the reduced caller store, its starts, the reduced summary store (steps 8-10) -/
  y : List Row
  deriving Repr

def Site.sets (spec : Bool) (v : Variant) (site : Site) (origin : List Row) : Sets :=
  let origin := if spec then origin else origin.map Row.forget
  let result := reduceV v .result
  let originAll := closeV v 8 (dedup origin)
  let origin' := reduceV v .caller origin
  ⟨result (applyAll spec site.rc origin (site.rows spec origin)),
   result (applyAll spec site.rc originAll (closeV v 8 (site.rows spec originAll))),
   result (applyAll spec site.rc origin' (reduceV v .summary (site.rows spec origin')))⟩

/-! ## 5. Location claims, the precise composition, and the verdict -/

/-- The source of a claimed triple, relative to the start: one path (the identity of a STAR leaf, the root of a `$` leaf)
    or every source of the instance. -/
inductive Src where
  | all
  | at (path : Path)
  deriving DecidableEq, Repr

def markHas : Mark → Nat → Bool
  | .star excluded, m => !excluded.contains m
  | .conc k, m => k == m

/-- The source that a leaf claims for a target path and a mark (K.1, K.2): a STAR leaf the identity (a run-1 D STAR leaf
    claims nothing specific: every source), a `$` leaf its root, an `[any]` or must leaf every source of the instance.
    The layer and the kind are not read: a claim is a MAY claim. -/
def claimSrc (run1 : Bool) (c : Fact) (tgt : Path) (m : Nat) : Option Src :=
  if !c.path.isPrefixOf tgt || !markHas c.mark m then none
  else
    let rest := tgt.drop c.path.length
    match c.tail with
    | .exact => if rest.isEmpty then some (.at []) else none
    | .star => if !exclAdmits c.excl rest then none else if run1 && c.layer == .D then some .all else some (.at rest)
    | .any _ => some .all
    | .must => if exclAdmits c.excl rest then some .all else none

abbrev Item := Src × Path × Nat

/-- A leaf covers a triple (any base). -/
def leafCovers (run1 : Bool) (c : Fact) (item : Item) : Bool :=
  match claimSrc run1 c item.2.1 item.2.2 with
  | some .all => true
  | some (.at path) => item.1 == .at path
  | none => false

/-- A result edge covers a triple. -/
def coversItem (run1 : Bool) (e : Row) (item : Item) : Bool := e.concl.base == bR && leafCovers run1 e.concl item

def fieldsU : List Acc := [fF, fG, fH]

def pathsUpTo : Nat → List Path
  | 0 => [[]]
  | n + 1 => [] :: fieldsU.flatMap fun a => (pathsUpTo n).map (a :: ·)

/-- The bound of the location checks: target paths of at most two fields (`depthT`), source paths of at most three
    (a flow reads at most one field below its target); three marks (T, another mark, A). -/
def depthT : Nat := 2
def depthU : Nat := 3
def marksD : List Nat := [mT, 2, mA]

/-- The precise composition of one caller fact with one flow: the triples that the call makes (targets in the bound). -/
def flowTruth (run1 : Bool) (c : Fact) : Flow → List Item
  | .copy src dst kills clean =>
    (pathsUpTo depthT).flatMap fun tgt =>
      if !dst.isPrefixOf tgt then []
      else
        let rest := tgt.drop dst.length
        if !exclAdmits kills rest then []
        else marksD.filterMap fun m =>
          if clean && m == mA then none
          else (claimSrc run1 c (src ++ rest) m).map fun s => (s, tgt, m)
  | .pass src dst =>
    let srcs : List (Src × Nat) := dedup ((pathsUpTo (depthU - src.length)).flatMap fun rest =>
      marksD.filterMap fun m => (claimSrc run1 c (src ++ rest) m).map fun s => (s, m))
    (pathsUpTo depthT).flatMap fun tgt =>
      if dst.isPrefixOf tgt then srcs.map fun (s, m) => (s, tgt, m) else []

/-- The precise composition of the caller facts with the callee flows. -/
def truthItems (run1 : Bool) (origin : List Row) (callee : Callee) : List Item :=
  dedup (origin.flatMap fun c => callee.flatMap (flowTruth run1 c.concl))

/-- No finding is lost: every triple is covered by an edge of the set. -/
def noLoss (run1 : Bool) (final : List Row) (items : List Item) : Bool :=
  items.all fun item => final.any (coversItem run1 · item)

/-- The triples that a leaf claims (bounded: targets of at most three fields). -/
def leafClaims (run1 : Bool) (c : Fact) : List Item :=
  (pathsUpTo depthU).flatMap fun tgt => marksD.filterMap fun m => (claimSrc run1 c tgt m).map fun s => (s, tgt, m)

/-- The triples that a set of result edges claims (bounded). -/
def claimsOf (run1 : Bool) (rows : List Row) : List Item :=
  dedup (rows.flatMap fun e => if e.concl.base != bR then [] else leafClaims run1 e.concl)

/-- Every claim of `small` is a claim of `big`. -/
def claimSub (run1 : Bool) (small big : List Row) : Bool := noLoss run1 big (claimsOf run1 small)

inductive Verdict where
  /-- `X' = Y'`: the scheme holds -/
  | equal
  /-- `X' ≠ Y'`, `X⁺' = Y'`: a join gives more than its parts, but every arrival order delivers the join -/
  | joinOnly
  /-- the arrival orders differ; the sets claim the same triples (layer, kind, must or not); no loss -/
  | delayKind
  /-- the arrival orders differ; one set claims more triples (a coarser leaf); no loss -/
  | delayCoarse
  /-- an arrival order loses a triple of the precise composition -/
  | loss
  deriving DecidableEq, Repr

def Site.verdict (spec : Bool) (v : Variant) (site : Site) (origin : List Row) : Verdict :=
  let s := site.sets spec v origin
  let run1 := site.rc.run1
  let items := truthItems run1 origin site.callee
  if !noLoss run1 s.y items || !noLoss run1 s.xPlus items then .loss
  else if sameSet s.x s.y then .equal
  else if sameSet s.xPlus s.y then .joinOnly
  else if claimSub run1 s.xPlus s.y && claimSub run1 s.y s.xPlus then .delayKind
  else .delayCoarse

/-- The application of one fact with the rows of its own starts covers its precise composition (H3). -/
def Site.soundFor (spec : Bool) (v : Variant) (site : Site) (c : Row) : Bool :=
  let c := if spec then c else c.forget
  noLoss site.rc.run1 (reduceV v .result (applyAll spec site.rc [c] (site.rows spec [c])))
    (truthItems site.rc.run1 [c] site.callee)

/-! ## 6. The universes of round 2 and the local checks -/

/-- G1: run 1 has no field exclusion (spec Y2: "run 1 has no exclusions") and no must start (C2 runs after run 1). -/
def run1Real (row : Row) : Bool := row.premise.excl.isEmpty && row.concl.excl.isEmpty && row.premise.tail != .must

/-- G3: a B run has no must start and no must fact (spec K13, EX5: `legalInitial` `:147`). -/
def bReal (row : Row) : Bool := row.premise.tail != .must && row.concl.tail != .must

/-- The edges of a run that can occur: G1 in run 1, G3 in a B run. -/
def runReal (rc : RunCtx) (row : Row) : Bool := (!rc.run1 || run1Real row) && (rc.dir != .B || bReal row)

/-- The caller facts of a run: the realistic caller edges of round 1 (`callerEdgesR`) that can occur in the run. -/
def factsR (rc : RunCtx) : List Row := (callerEdgesR rc.run1 tailsU).filter (runReal rc)

/-- The flows of the callee universe: a copy from `x`, `x.f`, `x.g` to `ret`, `ret.h`, with no kill or a kill of `f`,
    with or without the cleaner of A; CopyAllMarks from `x` and `x.f` to `ret`. -/
def flowsU : List Flow :=
  (([[], [fF], [fG]] : List Path).flatMap fun src => ([[], [fH]] : List Path).flatMap fun dst =>
    ([[], [fF]] : List Excl).flatMap fun kills => [false, true].map fun clean => Flow.copy src dst kills clean) ++
  [.pass [] [], .pass [fF] []]

/-- The starts that other callers emit (`Site.ext`): none, the FLOW STAR start, the must start (F only), the TAINT STAR
    start, a FLOW STAR start below the entry. Run 1: none, the TAINT STAR start (the FLOW policy start is always
    there). -/
def extsU (rc : RunCtx) : List (List Fact) :=
  if rc.run1 then [[], [(⟨pStar bX [] [] (.conc mT), .D⟩ : Fact)]]
  else
    [[], [(pStar bX []).n], [(⟨pStar bX [] [] (.conc mT), .D⟩ : Fact)], [(pStar bX [fF]).n]] ++
      (if rc.dir == .B then [] else [[(pMust bX []).n]])

def runsU : List RunCtx := [rcF, rcB, rc1]

/-- The related pairs of caller facts (family I): one dominates the other in the caller store, or they join into a third
    leaf (each unordered pair once). -/
def relatedV (v : Variant) (rows : List Row) : List (Row × Row) :=
  let indexed := rows.zipIdx
  indexed.flatMap fun (a, i) => indexed.filterMap fun (b, j) =>
    if i < j && (domV v .caller a b || domV v .caller b a ||
        (sameList a b && (match joinLeafV v a.concl b.concl with
          | some c => c != a.concl && c != b.concl
          | none => false))) then some (a, b) else none

/-- One triple dominates another: the same target and mark, and every source or the same source. -/
def itemGe (big small : Item) : Bool := big.2 == small.2 && (big.1 == .all || big.1 == small.1)

def itemsSub (small big : List Item) : Bool := small.all fun i => big.any (itemGe · i)

/-- The claims of a leaf are claims of another leaf (any base). -/
def leafSub (run1 : Bool) (small big : Fact) : Bool := (leafClaims run1 small).all (leafCovers run1 big ·)

/-- The relation `RF` (`RE`) of T5 for caller facts (results): one premise, and every claim of `n` is a claim of `s`. -/
def claimsGe (run1 : Bool) (s n : Row) : Bool := s.premise == n.premise && leafSub run1 n.concl s.concl

/-- H1 counterexamples: the engine path-edge insert (`insertV`: round 40 or 41; CURRENT `insertCur`) on a store of up to
    two rows of one list and a new row of that list loses an edge: no row of the new store has its claims
    (`claimsGe`). -/
def h1Fails (spec : Bool) (v : Variant) (run1 : Bool) (rows : List Row) : List (List Row × Row) :=
  let ins := fun (st : List Row) (r : Row) => if spec then insertV v run1 st r else insertCur st r
  let rows := if spec then rows else dedup (rows.map Row.forget)
  let stores : List (List Row) := [] :: (rows.map fun r => [r]) ++
    (rows.flatMap fun a => rows.filterMap fun b => if a != b && sameList a b then some (ins [a] b) else none)
  stores.flatMap fun st => (rows.filter fun n => st.all (sameList · n)).filterMap fun n =>
    let after := ins st n
    if (n :: st).all fun e => after.any (claimsGe run1 · e) then none else some (st, n)

/-- H2 counterexamples: a pair of the model relation of a store (`domV`: the cover, the joins at a position, `lj4`,
    `xl` as SA and HZ1) where the dominator loses a claim of the dominated edge. -/
def h2Fails (v : Variant) (store : Store) (run1 : Bool) (rows : List Row) : List (Row × Row) :=
  rows.flatMap fun s => rows.filterMap fun n =>
    if domV v store s n && !leafSub run1 n.concl s.concl then some (s, n) else none

/-- Information: the joins whose result does not hold every claim of a part. Such a part is not dropped by the join
    (the engine promotion inserts the promoted parent and keeps the child, `FlowGroup.promotion` `Groups.kt:105-129`);
    a part leaves the store only under `domV`. -/
def joinPartsNotCovered (v : Variant) (run1 : Bool) (rows : List Row) : List (Row × Row) :=
  rows.flatMap fun a => rows.filterMap fun b =>
    if a != b && sameList a b then
      match joinLeafV v a.concl b.concl with
      | some c =>
        if leafSub run1 a.concl c && leafSub run1 b.concl c then none
        else if domV v .caller ⟨a.premise, c⟩ a && domV v .caller ⟨a.premise, c⟩ b then some (a, b) else none
      | none => none
    else none

/-- H3 counterexamples: one fact with the rows of its own starts loses a triple of its precise composition. -/
def h3Fails (spec : Bool) (v : Variant) (rc : RunCtx) (facts : List Row) (flows : List Flow) : List (Row × Flow) :=
  facts.flatMap fun c => flows.filterMap fun flow =>
    if (⟨rc, [flow], []⟩ : Site).soundFor spec v c then none else some (c, flow)

/-- The rows of the callee universe in a run: every start that a fact of the universe or another caller emits, every
    flow. -/
def rowsU (spec : Bool) (rc : RunCtx) (facts : List Row) (flows : List Flow) : List Row :=
  let starts := dedup (facts.flatMap (emitOf spec rc) ++ (extsU rc).flatten)
  dedup (starts.flatMap (rowsOf spec rc flows))

/-- The relation `RW` of T5 for summary rows: the model relation (`domV`: cover, joins, `lj4`), the engine cover
    (`rowCovers`), and the merge at a position (`mergeEqualV`). -/
def summaryGe (v : Variant) (s n : Row) : Bool :=
  domV v .summary s n || (s != n && (rowCovers s n || (samePos s n && mergeEqualV v s n == s)))

/-- H5 counterexamples: a summary row `s` dominates `n` (`summaryGe`), and a fact meets `n` with a claim that its
    meeting with `s` does not make. -/
def h5Fails (spec : Bool) (v : Variant) (rc : RunCtx) (facts rows : List Row) : List (Row × Row × Row) :=
  let pairs := rows.flatMap fun s => rows.filterMap fun n => if summaryGe v s n then some (s, n) else none
  pairs.flatMap fun (s, n) => facts.filterMap fun c =>
    let fromN := applyEdge spec rc c n
    if fromN.isEmpty then none
    else if itemsSub (claimsOf rc.run1 fromN) (claimsOf rc.run1 (applyEdge spec rc c s)) then none
    else some (s, n, c)

/-- H6 counterexamples (the summary store keeps): the engine insert of summary rows loses a row: no row of the new
    store equals it or dominates it by `summaryGe`. -/
def h6Fails (spec : Bool) (v : Variant) (run1 : Bool) (rows : List Row) : List (List Row × Row) :=
  let ins := fun (st : List Row) (r : Row) => if spec then insertV v run1 st r else insertCur st r
  let stores : List (List Row) := [] :: (rows.map fun r => [r]) ++
    (rows.flatMap fun a => rows.filterMap fun b => if a != b && a.premise == b.premise then some (ins [a] b) else none)
  stores.flatMap fun st => (rows.filter fun n => st.all (·.premise == n.premise)).filterMap fun n =>
    let after := ins st n
    if (n :: st).all fun e => after.any fun t => t == e || summaryGe v t e then none else some (st, n)

/-- hF counterexamples: a caller fact `a` has every claim of `b` (`claimsGe`), and the precise composition of `b` has a
    triple that the composition of `a` does not dominate. -/
def hFFails (rc : RunCtx) (facts : List Row) (flows : List Flow) : List (Row × Row × Flow) :=
  (facts.flatMap fun a => facts.filterMap fun b => if a != b && claimsGe rc.run1 a b then some (a, b) else none).flatMap
    fun (a, b) => flows.filterMap fun flow =>
      if itemsSub (flowTruth rc.run1 b.concl flow) (flowTruth rc.run1 a.concl flow) then none else some (a, b, flow)

/-! ## 7. General theorems: every store keeps every claim, so no arrival order loses a finding -/

section General

variable {α : Type}

/-- `Chain R t e`: `t` subsumes `e` by a chain of the store relation (`R a b`: `a` dominates `b`). -/
inductive Chain (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Chain R a a
  | step {a b c : α} : R a b → Chain R b c → Chain R a c

theorem Chain.trans {R : α → α → Prop} {a b c : α} (h1 : Chain R a b) (h2 : Chain R b c) : Chain R a c := by
  induction h1 with
  | refl => exact h2
  | step hab _ ih => exact Chain.step hab (ih h2)

/-- T4. A relation that keeps the claims keeps them along a chain. -/
theorem Chain.claims {ι : Type} {R : α → α → Prop} (cl : α → ι → Prop) (hR : ∀ a b, R a b → ∀ i, cl b i → cl a i)
    {t e : α} (h : Chain R t e) : ∀ i, cl e i → cl t i := by
  induction h with
  | refl => intro i hi; exact hi
  | step hab _ ih => intro i hi; exact hR _ _ hab i (ih i hi)

/-- A set keeps an edge: an edge of the set subsumes it by a chain. -/
def Keeps (R : α → α → Prop) (set : List α) (e : α) : Prop := ∃ t ∈ set, Chain R t e

/-- T3. A store whose every step keeps the stored edges and the new edge (H1) keeps every edge offered to it, in every
    arrival order. -/
theorem fold_keeps (R : α → α → Prop) (step : List α → α → List α)
    (hstep : ∀ store new, ∀ e ∈ new :: store, Keeps R (step store new) e) :
    ∀ (offers store : List α), ∀ e ∈ offers ++ store, Keeps R (offers.foldl step store) e := by
  intro offers
  induction offers with
  | nil => intro store e he; exact ⟨e, by simpa using he, Chain.refl e⟩
  | cons new rest ih =>
    intro store e he
    simp only [List.foldl]
    rw [List.cons_append] at he
    have lift : ∀ x ∈ new :: store, Keeps R (rest.foldl step (step store new)) x := by
      intro x hx
      obtain ⟨t, ht, hchain⟩ := hstep store new x hx
      obtain ⟨u, hu, hchain2⟩ := ih (step store new) t (List.mem_append_right _ ht)
      exact ⟨u, hu, hchain2.trans hchain⟩
    rcases List.mem_cons.mp he with hnew | hrest
    · exact lift e (hnew ▸ List.mem_cons_self ..)
    · rcases List.mem_append.mp hrest with hr | hs
      · exact ih (step store new) e (List.mem_append_left _ hr)
      · exact lift e (List.mem_cons_of_mem _ hs)

/-- T5 (no loss in any arrival order). A call site: `origin` the caller facts that reach the call; `facts` the facts
    that the caller store delivered (each delivered fact emits its starts and meets the rows); `rowsOf c` the rows of the
    starts that `c` emits; `rows` the rows that the summary store delivered; `app c w` the results of a fact and a row;
    `final` the result store.
    Hypotheses: the stores keep (`kF`, `kW`, `kE`, from `fold_keeps` with H1); every delivered fact meets every delivered
    row (`kE`); domination keeps the claims (`hF`, `hW` = H5, `hE` = H2); one fact with the rows of its own starts is
    sound (`hSound` = H3). Conclusion: every triple of the precise composition of every origin fact is a claim of
    `final`. The order of arrival is not read: `facts`, `rows` and `final` are the sets of any order. -/
theorem no_loss {F W E ι : Type} (RF : F → F → Prop) (RW : W → W → Prop) (RE : E → E → Prop)
    (truth : F → ι → Prop) (cl : E → ι → Prop) (rowsOf : F → List W) (app : F → W → List E)
    (hF : ∀ a b, RF a b → ∀ i, truth b i → truth a i)
    (hW : ∀ c a b, RW a b → ∀ i, (∃ e ∈ app c b, cl e i) → ∃ e ∈ app c a, cl e i)
    (hE : ∀ a b, RE a b → ∀ i, cl b i → cl a i)
    (hSound : ∀ c i, truth c i → ∃ w ∈ rowsOf c, ∃ e ∈ app c w, cl e i)
    (origin facts : List F) (rows : List W) (final : List E)
    (kF : ∀ o ∈ origin, Keeps RF facts o)
    (kW : ∀ c ∈ facts, ∀ w ∈ rowsOf c, Keeps RW rows w)
    (kE : ∀ c ∈ facts, ∀ w ∈ rows, ∀ e ∈ app c w, Keeps RE final e) :
    ∀ o ∈ origin, ∀ i, truth o i → ∃ e ∈ final, cl e i := by
  intro o ho i hi
  obtain ⟨c, hc, hchainF⟩ := kF o ho
  have hci : truth c i := hchainF.claims truth hF i hi
  obtain ⟨w, hw, e, he, hei⟩ := hSound c i hci
  obtain ⟨w', hw', hchainW⟩ := kW c hc w hw
  have along : ∀ {a b : W}, Chain RW a b → (∃ e ∈ app c b, cl e i) → ∃ e ∈ app c a, cl e i := by
    intro a b h
    induction h with
    | refl => exact id
    | step hab _ ih => intro hx; exact hW c _ _ hab i (ih hx)
  obtain ⟨e', he', he'i⟩ := along hchainW ⟨e, he, hei⟩
  obtain ⟨t, ht, hchainE⟩ := kE c hc w' hw' e' he'
  exact ⟨t, ht, hchainE.claims cl hE i he'i⟩

end General

/-! ### The kind claims on the union of derivations -/

section Kinds

open ApSpec.AnyKinds (Region Conn RoOn WoOn)

/-- T1. A kind claim is monotone in the flow relation: K.1 reads `conn` as the may union of the derivations, so a kind
    that holds on one derivation holds on every union with it. -/
theorem holds_mono (kind : Kind) (region inst : Region) (conn conn' : Conn) (hsub : ∀ t s, conn t s → conn' t s)
    (h : kind.Holds region inst conn) : kind.Holds region inst conn' := by
  cases kind with
  | ro => intro t ht; obtain ⟨s, hs, hc⟩ := h t ht; exact ⟨s, hs, hsub t s hc⟩
  | wo => intro s hs; obtain ⟨t, ht, hc⟩ := h s hs; exact ⟨t, ht, hsub t s hc⟩
  | rw => trivial

theorem holds_union_left (kind : Kind) (region inst : Region) (conn1 conn2 : Conn)
    (h : kind.Holds region inst conn1) : kind.Holds region inst (fun t s => conn1 t s ∨ conn2 t s) :=
  holds_mono kind region inst conn1 _ (fun _ _ hc => Or.inl hc) h

/-- A kind per mark: `conn m` is the flow of the mark `m`. -/
def MarkedHolds (kind : Kind) (marks : Nat → Prop) (region inst : Region) (conn : Nat → Conn) : Prop :=
  ∀ m, marks m → kind.Holds region inst (conn m)

/-- The union of two derivations per mark: a derivation adds flow only for its own marks. -/
def unionConn (marks1 : Nat → Prop) (conn1 : Nat → Conn) (marks2 : Nat → Prop) (conn2 : Nat → Conn) : Nat → Conn :=
  fun m t s => (marks1 m ∧ conn1 m t s) ∨ (marks2 m ∧ conn2 m t s)

/-- T2 (LF9 keeps the join). The join of the kinds holds for every mark of the joined mark set on the union of the two
    derivations. A mark that one derivation lost (`markA` of `ro∖{markA}`) has the flow of the other derivation only, and
    that derivation holds its kind there: the join `ro ⊔ ro = ro` is sound, `rw` is not needed. -/
theorem join_per_mark (kind1 kind2 : Kind) (marks1 marks2 : Nat → Prop) (region inst : Region)
    (conn1 conn2 : Nat → Conn) (h1 : MarkedHolds kind1 marks1 region inst conn1)
    (h2 : MarkedHolds kind2 marks2 region inst conn2) :
    MarkedHolds (kind1.join kind2) (fun m => marks1 m ∨ marks2 m) region inst (unionConn marks1 conn1 marks2 conn2) := by
  intro m hm
  cases hm with
  | inl hm1 =>
    exact Kind.join_holds_left kind1 kind2 region inst _
      (holds_mono kind1 region inst (conn1 m) _ (fun _ _ hc => Or.inl ⟨hm1, hc⟩) (h1 m hm1))
  | inr hm2 =>
    exact Kind.join_holds_right kind1 kind2 region inst _
      (holds_mono kind2 region inst (conn2 m) _ (fun _ _ hc => Or.inr ⟨hm2, hc⟩) (h2 m hm2))

/-- The K9 instance of T2: `x.[ro-any]` (every mark) and `x.[ro-any]∖{markA}` give `ro` for every mark. -/
theorem lf9_keep_ro (region inst : Region) (conn1 conn2 : Nat → Conn) (markA : Nat)
    (h1 : MarkedHolds .ro (fun _ => True) region inst conn1)
    (h2 : MarkedHolds .ro (fun m => m ≠ markA) region inst conn2) :
    MarkedHolds .ro (fun _ => True) region inst (unionConn (fun _ => True) conn1 (fun m => m ≠ markA) conn2) := by
  intro m _
  exact join_per_mark .ro .ro _ _ region inst conn1 conn2 h1 h2 m (Or.inl trivial)

/-- The union of two `ro` derivations on two regions is `ro` on the union of the regions (the joins `lj2`, `span`,
    `promote` of must leaves). -/
theorem ro_union_regions (region1 region2 inst : Region) (conn1 conn2 : Conn) (h1 : RoOn region1 inst conn1)
    (h2 : RoOn region2 inst conn2) :
    RoOn (fun t => region1 t ∨ region2 t) inst (fun t s => conn1 t s ∨ conn2 t s) := by
  intro t ht
  cases ht with
  | inl ht1 => obtain ⟨s, hs, hc⟩ := h1 t ht1; exact ⟨s, hs, Or.inl hc⟩
  | inr ht2 => obtain ⟨s, hs, hc⟩ := h2 t ht2; exact ⟨s, hs, Or.inr hc⟩

end Kinds

/-! ## 8. The witnesses of round 1 at a call site

  Each witness of spec/subsumption-invariant-violations.md with the callee code of its Java snippet (§2 flows), the
  caller facts `A`, `B` (or one fact for a summary-side witness), and the starts of other callers. -/

/-- A call-site witness. -/
structure Wit where
  rc : RunCtx
  callee : Callee
  ext : List Fact
  origin : List Row

def Wit.site (w : Wit) : Site := ⟨w.rc, w.callee, w.ext⟩
def Wit.verdict (w : Wit) (spec : Bool) (v : Variant) : Verdict := w.site.verdict spec v w.origin
/-- G1, G3: every caller fact of the witness can occur (run 1: no exclusion; B: no must fact). -/
def Wit.real (w : Wit) : Bool := w.origin.all (runReal w.rc)

def rcF1 : RunCtx := ⟨false, .F, 1⟩
def startX : Fact := (pStar bX []).n
def startMX : Fact := (pMust bX []).n
def startTX : Fact := ⟨pStar bX [] [] (.conc mT), .D⟩

def sK1 : Wit := ⟨rcF, [.copy [fF] [] [] false], [], [callerE (pStar bX []).n, callerE (pStar bX [] [fF]).n]⟩
def sK2 : Wit := ⟨rcF, [.copy [fG] [] [] false], [], [callerE (pStar bX [] [fF]).n, callerE (pStar bX [] [fG]).n]⟩
def sK3 : Wit := ⟨rcF, [.copy [] [] [] false, .copy [] [] [fF] false], [], [callerE (pAny bX [] (some .ro)).d]⟩
def sK4 : Wit := ⟨rcF, [.copy [] [] [] false, .copy [] [] [fF] false], [startX], [taintE (pAny bX [] (some .ro) mkT).d]⟩
def sK5 : Wit := ⟨rcF, [.copy [] [fH] [] false], [],
  [callerE (pStar bX [fF, fG]).n, callerE (pStar bX [fF, fG] [fF]).n]⟩
def sK6 : Wit := ⟨rcF1, [.copy [fF] [fH] [] false, .copy [] [fH, fG] [] false], [startX], [mustE (pMust bX []).n]⟩
def sK7 : Wit := ⟨rcF, [.copy [fF] [] [] false, .pass [] []], [startX], [mustE (pMust bX []).n]⟩
def sK8 : Wit := ⟨rcF, [.copy [fF] [] [] false], [startX], [mustE (pMust bX [] [fF]).n, mustE (pMust bX [fF]).n]⟩
def sK9 : Wit := ⟨rcF, [.copy [] [] [] true], [],
  [callerE (pAny bX [] (some .ro)).d, callerE (pAny bX [] (some .ro) mkNotA).d]⟩
def sC1 : Wit := ⟨rcF, [.copy [] [] [] false], [startMX],
  [zeroE (pAny bX [] (some .rw) mkT).d, zeroE (pMust bX [] [] mkT).d]⟩
def sC2 : Wit := ⟨rcF, [.copy [] [] [] false], [startMX], [mustE (pMust bX [] [fF]).n, mustE (pMust bX [fF]).n]⟩
def sC3 : Wit := ⟨rcF, [.copy [] [fH] [] false], [],
  [zeroE (pMust bX [fF] [fF] mkT).n, zeroE (pMust bX [fF, fG] [] mkT).n]⟩
def sC4 : Wit := ⟨rcF, [.copy [] [fH] [] false], [],
  [zeroE (pMust bX [fF] [fG] mkT).d, zeroE (pMust bX [fF, fG] [] mkT).d]⟩
def sC5 : Wit := ⟨rcF, [.copy [] [] [] false], [],
  [zeroE (pMust bX [] [] mkT).n, zeroE (⟨bX, [], .exact, mkT, []⟩ : Pat).d]⟩
def sC6 : Wit := ⟨rcF, [.copy [] [] [fF] false], [],
  [zeroE (pMust bX [] [] mkT).n, zeroE (pAny bX [] (some .rw) mkT).d]⟩
def sC7 : Wit := ⟨rcF, [.copy [] [fH] [] false], [],
  [zeroE (pMust bX [fF] [fF] mkT).n, zeroE (⟨bX, [fF, fG], .exact, mkT, []⟩ : Pat).d]⟩
def sC8 : Wit := ⟨rc1, [.copy [] [] [fG] false], [], [zeroE (pMust bX [] [] mkT).n, zeroE (pMust bX [fF] [] mkT).n]⟩
def sC9 : Wit := ⟨rc1, [.copy [] [] [fG] false], [],
  [zeroE (pMust bX [] [fF] mkT).n, zeroE (pMust bX [fF] [] mkT).n]⟩
def sC10 : Wit := ⟨rc1, [.copy [] [fH] [fG] false], [],
  [zeroE (pMust bX [] [] mkT).n, zeroE (pMust bX [fF, fG] [] mkT).n]⟩
def sC11 : Wit := ⟨rc1, [.copy [] [] [fF] false, .copy [] [] [fG] false], [], [callerE (pStar bX []).n]⟩
def sM1 : Wit := ⟨rc1, [.copy [] [] [fF] false], [], [callerE (pStar bX []).n, callerE (pStar bX []).d]⟩

/-! ### The verdicts of the witnesses (kernel) -/

/-- K1-K5: a termination delay. Every arrival order covers the precise composition; the orders give `ro` or `wo` (the
    reduced caller or summary store) or `rw` (the other order) on the same locations. CURRENT has no kinds: equal. -/
theorem k1_k5_delay :
    sK1.verdict true spec40 = .delayKind ∧ sK2.verdict true spec40 = .delayKind ∧
    sK3.verdict true spec40 = .delayKind ∧ sK4.verdict true spec40 = .delayKind ∧
    sK5.verdict true spec40 = .delayKind ∧
    sK1.verdict false spec40 = .equal ∧ sK2.verdict false spec40 = .equal ∧ sK3.verdict false spec40 = .equal ∧
    sK4.verdict false spec40 = .equal ∧ sK5.verdict false spec40 = .equal := by
  decide +kernel

/-- K6, K7: with the must start of the caller fact (K12) the call gives `ret.h.[any-taint]/∅` N; it covers the
    `[rw-any]` D result of the STAR start (SA, HZ1; K6 also without them): the scheme holds. -/
theorem k6_k7_equal :
    sK6.verdict true spec40 = .equal ∧ sK7.verdict true spec40 = .equal ∧ sK6.verdict true noXl = .equal ∧
    sK6.verdict false spec40 = .equal ∧ sK7.verdict false spec40 = .equal := by
  decide +kernel

/-- K8: the scheme holds with HZ1; without the cross-layer rule it is a termination delay. -/
theorem k8_equal : sK8.verdict true spec40 = .equal ∧ sK8.verdict true noXl = .delayKind := by
  decide +kernel

/-- K9: LF9 gives `rw` to the join of `x.[ro-any]` and `x.[ro-any]∖{A}`: every order gives the join (JOIN-ONLY). With
    the join of the kinds (`lf9ro`, T2 `lf9_keep_ro`) the scheme holds. -/
theorem k9_lf9 : sK9.verdict true spec40 = .joinOnly ∧ sK9.verdict true lf9ro = .equal := by
  decide +kernel

/-- C1, C2: the emission. The covered must fact emits the must start; the cover or the join emits it too, and its
    result covers. The scheme holds. -/
theorem c1_c2_equal :
    sC1.verdict true spec40 = .equal ∧ sC2.verdict true spec40 = .equal ∧
    sC1.verdict false spec40 = .equal ∧ sC2.verdict false spec40 = .equal := by
  decide +kernel

/-- C3, C6, C7: a termination delay with a coarser leaf: the order without the cover adds a cut or `[any]` D leaf that
    claims locations outside the composition; the must result covers every triple. C4: a delay with the same claims.
    C5: the scheme holds. NEW and CURRENT. -/
theorem c3_c7 :
    sC3.verdict true spec40 = .delayCoarse ∧ sC4.verdict true spec40 = .delayKind ∧
    sC5.verdict true spec40 = .equal ∧ sC6.verdict true spec40 = .delayCoarse ∧
    sC7.verdict true spec40 = .delayCoarse ∧
    sC3.verdict false spec40 = .delayCoarse ∧ sC4.verdict false spec40 = .delayKind ∧
    sC5.verdict false spec40 = .equal ∧ sC6.verdict false spec40 = .delayCoarse ∧
    sC7.verdict false spec40 = .delayCoarse := by
  decide +kernel

/-- C8-C11, M1 (run 1, G1): C9 does not occur (its fact has an exclusion). With the callee code, the run-1 kill gives a
    D row without an exclusion: C8, C11, M1 hold; C10 is a delay with the same claims (a D must leaf does not cover the
    `[rw-any]` D leaf below it). -/
theorem c8_c11_run1 :
    sC9.real = false ∧ sC8.real ∧ sC10.real ∧ sC11.real ∧ sM1.real ∧
    sC8.verdict true spec40 = .equal ∧ sC10.verdict true spec40 = .delayKind ∧
    sC11.verdict true spec40 = .equal ∧ sM1.verdict true spec40 = .equal := by
  decide +kernel

end ApSpec.SubsumptionDelay

#print axioms ApSpec.SubsumptionDelay.fold_keeps
#print axioms ApSpec.SubsumptionDelay.Chain.claims
#print axioms ApSpec.SubsumptionDelay.no_loss
#print axioms ApSpec.SubsumptionDelay.holds_mono
#print axioms ApSpec.SubsumptionDelay.join_per_mark
#print axioms ApSpec.SubsumptionDelay.lf9_keep_ro
#print axioms ApSpec.SubsumptionDelay.ro_union_regions
#print axioms ApSpec.SubsumptionDelay.k1_k5_delay
#print axioms ApSpec.SubsumptionDelay.k6_k7_equal
#print axioms ApSpec.SubsumptionDelay.k8_equal
#print axioms ApSpec.SubsumptionDelay.k9_lf9
#print axioms ApSpec.SubsumptionDelay.c1_c2_equal
#print axioms ApSpec.SubsumptionDelay.c3_c7
#print axioms ApSpec.SubsumptionDelay.c8_c11_run1
