import ApSpec.PjPrOps

/-!
  ApSpec.SappExamples — the examples table of the summary application at a call (spec/pj-pr.md §3.5, §3.6).

  One row of the table is one caller leaf and one summary edge. Each row has two checks: `sapp_<id>_cur` (the head,
  any-kinds.md round 43) and `sapp_<id>_new` (pj-pr.md rev 5). Every value is computed by the operations of
  `ApSpec.AnyKindsOps` and `ApSpec.PjPrOps` and pinned by `decide`.

  The two arms.
  * CURRENT (the head): C2 with EA1 (`Policy.c2New`); A1 by `SAVED_DIRECT`; A2 by `SAVED_OPPOSITE`; A3 the saved
    targets; A5 the CURRENT read of the run rows when C2 gives the leaf a start. No PR link, no K8 (`applyAtCall` with
    no link).
  * NEW: C2 with PJ (`c2Pj`), no EA1; K8 in the role form (`applyAtCallR`, `readRecordR`); A2, A3, A5 as CURRENT; A6
    (PR) on the PJ links, for rows and for target rows (`targetPr`).

  The model takes the records, the views and the run rows as inputs. The starts of the leaf come from the C2 function
  of each arm, on the callee pairs that the row gives. A result is the list of caller facts after `atCall`, or the
  list of binding layers for a target row. `[]` is "none".

  Conventions (as `ApSpec.AnyKindsOpsExamples`). B: `r = m(a)` in `k`; the call maps `ret` to `r` and `y` to `a`
  (`bindM`). F: `y = w(x)`; the call maps `a` to `x` and `ret` to `y` (`callW x y`). Fields `f g h fr`; `T` is a
  concrete mark; `*` is the mark `*`. B run 2 is `pol2`/`ctxB`, F run 3 is `polF`/`ctxF`, run 1 is `ctxRun1`.
-/

namespace ApSpec.SappExamples

open ApSpec.AnyKindsOps
open ApSpec.AnyKinds (Kind)
open ApSpec.PjPrOps
open ApSpec.AnyKindsOps.Ex
open ApSpec.PjPrOps.Ex (bindM)

/-! ## 1. The two arms -/

/-- The NZ1 key of a start: a FLOW `$` start is stored under the STAR premise of its path. A TAINT start keeps its
    key. -/
def startKey (start : Pat) : Pat :=
  if start.mark.isStar && start.tail == .exact then { start with tail := .star } else start

/-- The PR links of one added fact at the callee base: the keys of the starts that PJ made. PJ makes a start at each
    entry where `pjApplies` holds (§3.5 A4, `PR(c)`). -/
def pjLinks (pol : Policy) (pairs : List Pair) (added : Fact) : List Pat :=
  let cut := limit added pol.fieldLimit
  dedup ((entriesOf pairs).flatMap fun entry =>
    if pjApplies pol entry.forget cut.toPat.forget then
      (emitPj pol entry (entryKindOf pairs entry) cut).map fun start => startKey start.toPat
    else [])

/-- The head input: the starts of C2 with EA1, and no PR link. -/
def headInput (pol : Policy) (pairs : List Pair) (records views rows : List Row) (leaf : Fact) : CallInput :=
  ⟨records, views, (pol.c2New pairs leaf).map (·.toPat), [], rows⟩

/-- The NEW input: the starts of C2 with PJ, and the PR links of PJ. -/
def newInput (pol : Policy) (pairs : List Pair) (records views rows : List Row) (leaf : Fact) : CallInput :=
  ⟨records, views, (c2Pj pol pairs leaf).map (·.toPat), pjLinks pol pairs leaf, rows⟩

/-- CURRENT at a call: A1 by `SAVED_DIRECT`, A2 by `SAVED_OPPOSITE`, A5 when C2 (with EA1) gives a start. -/
def sappCur (pol : Policy) (ctx : Ctx) (bind : Bind) (pairs : List Pair) (records views rows : List Row)
    (leaf : Fact) : List Fact :=
  atCall (fun calleeLeaf => applyAtCall ctx calleeLeaf (headInput pol pairs records views rows calleeLeaf)) bind leaf

/-- NEW at a call: A1 with K8 in the role form, A2, A5 when C2 (with PJ) gives a start, A6 (PR) on the PJ links. -/
def sappNew (pol : Policy) (ctx : Ctx) (bind : Bind) (pairs : List Pair) (records views rows : List Row)
    (leaf : Fact) : List Fact :=
  atCall (fun calleeLeaf => applyAtCallR ctx calleeLeaf (newInput pol pairs records views rows calleeLeaf)) bind leaf

/-- Run 1, CURRENT: no C2 and no record. The leaf subscribes at every call; its start is given (the leaf itself). -/
def run1Cur (ctx : Ctx) (bind : Bind) (rows : List Row) (leaf : Fact) : List Fact :=
  atCall (fun calleeLeaf => applyAtCall ctx calleeLeaf ⟨[], [], [calleeLeaf.toPat], [], rows⟩) bind leaf

/-- Run 1, NEW: the same inputs, read by `applyAtCallR`. -/
def run1New (ctx : Ctx) (bind : Bind) (rows : List Row) (leaf : Fact) : List Fact :=
  atCall (fun calleeLeaf => applyAtCallR ctx calleeLeaf ⟨[], [], [calleeLeaf.toPat], [], rows⟩) bind leaf

/-- A target row: its premise; a sink (`NormalTarget`) or a `DemandTarget`; saved (A3) or of the run (A5t, A6t). -/
structure Tgt where
  premise : Pat
  normal : Bool
  saved : Bool

/-- A3: a saved target is read by `SAVED_DIRECT`, as a record unless its premise is must (`targetFires`). The caller
    layer is N. -/
def bindSaved (ctx : Ctx) (tgt : Tgt) (leaf : Fact) : List Layer :=
  (targetBind ctx .savedDirect (tgt.premise.tail != .must) .N tgt.normal tgt.premise leaf).toList

/-- CURRENT binding at the callee base: A3, or A5t when C2 (with EA1) gives a start. -/
def bindCur (pol : Policy) (ctx : Ctx) (pairs : List Pair) (tgt : Tgt) (leaf : Fact) : List Layer :=
  if tgt.saved then bindSaved ctx tgt leaf
  else if (pol.c2New pairs leaf).isEmpty then []
  else (targetBind ctx .current false .N tgt.normal tgt.premise leaf).toList

/-- NEW binding at the callee base: A3, or A5t when C2 (with PJ) gives a start, and A6t on a PJ link. -/
def bindNew (pol : Policy) (ctx : Ctx) (pairs : List Pair) (tgt : Tgt) (leaf : Fact) : List Layer :=
  if tgt.saved then bindSaved ctx tgt leaf
  else if (c2Pj pol pairs leaf).isEmpty then []
  else
    (targetBind ctx .current false .N tgt.normal tgt.premise leaf).toList ++
      (if (pjLinks pol pairs leaf).contains tgt.premise then (targetPr ctx .N tgt.normal tgt.premise leaf).toList
       else [])

/-! ## 2. The shapes -/

/-- B, `m1`: the entry `ret.f.[ro-any]` (M1, `call_m1`). -/
def m1Pairs : List Pair := [pair (pA ret [f]) (pS y []) .ro]

/-- F, `w`: the entry `a.[rw-any]` (X3, `ca13_pj`). -/
def wPairs : List Pair := [pair (pA a []) (pS ret []) .rw]

/-- B: the TAINT entry `ret.[rw-any](T)` (E2V1). -/
def tPairs : List Pair := [pair (pA ret [] none T) (pS y [] [] T) .rw]

/-- B: the FLOW entry `ret.[rw-any]`. -/
def retPairs : List Pair := [pair (pA ret []) (pS y []) .rw]

/-- F, `s`: the TAINT entry `a.f.$(T)` of `sink(a.f)` (X5). -/
def sPairs : List Pair := [pair (pE a [f] T) (pS ret [] [] T) .rw]

/-- The B row `ret.f.*/∅ → y.h.*/∅` N: the record R1 of X4, and the row of the PJ start `ret.f.$` of M1. -/
def rowF : Row := row (pS ret [f]) (pS y [h]).n

/-- The canonical ZERO fact. -/
def zeroFact : Fact := ⟨⟨.zero, [], .exact, ZERO, []⟩, .N⟩

/-- B run 2 with the field limit 1 (the call cut). -/
def ctxB1 : Ctx := ⟨pS y [], false, .B, 1⟩

/-- Every row and pair of the table passes the engine checks. -/
theorem sapp_wf :
    ([rowF, row (pS ret []) (pS y [h]).n, row (pS a [f]) (pS ret [h]).n, row (pM a [] [] T) (pM ret [f] [] T).n,
      row (pE a [f] T) (pE ret [] T).n, row (pS a []) (pS ret []).n, row (pS a [fr]) (pS ret [fr]).n,
      row (pS ret []) (pA y [h] (some .ro)).d, row (pS a [f]) (pS ret [f]).n, row (pS a [f]) (pA ret [] (some .ro)).d,
      row (pS ret [] [] T) zeroFact, row (pS a [f]) (pS ret []).n, row (pM a [f] [] T) (pM ret [] [] T).n].all Row.wf) ∧
    ([m1Pairs, wPairs, tPairs, retPairs, sPairs].all fun pairs => pairs.all Pair.wf) ∧
    [pol2, polF, pol2L1].all Policy.wf := by
  decide

/-! ## 3. Records (A1; NEW also A1', K8 in the role form)

  Same-direction records, read on every offer; no start is needed. The head reads them by `SAVED_DIRECT`. NEW reads a
  record strictly below a STAR leaf by `SAVED_OPPOSITE` (K8, D3); every other record as the head. -/

/-- R1 (B). Leaf `r.*/∅` N. Record `ret.*/∅ → y.h.*/∅` N, AT. CURRENT `a.h.*/∅` N. Why: applicable (a STAR premise
    at the path) and inside at the path. -/
theorem sapp_r1_cur : sappCur pol2 ctxB bindM [] [row (pS ret []) (pS y [h]).n] [] [] (pS r []).n = [(pS a [h]).n] := by
  decide

/-- R1, NEW: `a.h.*/∅` N, the same. -/
theorem sapp_r1_new : sappNew pol2 ctxB bindM [] [row (pS ret []) (pS y [h]).n] [] [] (pS r []).n = [(pS a [h]).n] := by
  decide

/-- R2 (B, X4). Leaf `r.*/∅` N. Record `ret.f.*/∅ → y.h.*/∅` N, BELOW, `f` admitted. CURRENT none. Why: `SAVED_DIRECT`
    selects no STAR leaf strictly above a premise (`direct_star_above_none`). -/
theorem sapp_r2_cur : sappCur pol2 ctxB bindM [] [rowF] [] [] (pS r []).n = [] := by
  decide

/-- R2, NEW: `a.h.[ro-any]` D. Why: K8 reads the record as a view (inside from above); the result is the MAY-form
    result, `ro` by the ABOVE clause of `moveKind` (`readRecordR_below`). -/
theorem sapp_r2_new : sappNew pol2 ctxB bindM [] [rowF] [] [] (pS r []).n = [(pA a [h] (some .ro)).d] := by
  decide

/-- R3 (B). Leaf `r.*/{f}` N. Record `ret.f.*/∅ → y.h.*/∅` N, BELOW; the leaf excludes `f`. CURRENT none. Why: as
    R2. -/
theorem sapp_r3_cur : sappCur pol2 ctxB bindM [] [rowF] [] [] (pS r [] [f]).n = [] := by
  decide

/-- R3, NEW: none. Why: the role read needs the exclusion of the leaf to admit `f` (`readRecordR_excluded`). The rev-4
    MAY-form model `applyAtCallB` gives `a.h.[ro-any]` D here (`call_excl_role`). -/
theorem sapp_r3_new : sappNew pol2 ctxB bindM [] [rowF] [] [] (pS r [] [f]).n = [] := by
  decide

/-- R4 (B). Leaf `r.f.*/∅` N. Record `ret.*/∅ → y.h.*/∅` N, ABOVE. CURRENT `a.h.f.*/∅` N. Why: applicable; the rest
    `f` goes below the target path. -/
theorem sapp_r4_cur :
    sappCur pol2 ctxB bindM [] [row (pS ret []) (pS y [h]).n] [] [] (pS r [f]).n = [(pS a [h, f]).n] := by
  decide

/-- R4, NEW: `a.h.f.*/∅` N, the same (K8 reads only records below a STAR leaf). -/
theorem sapp_r4_new :
    sappNew pol2 ctxB bindM [] [row (pS ret []) (pS y [h]).n] [] [] (pS r [f]).n = [(pS a [h, f]).n] := by
  decide

/-- R5 (B). Leaf `r.[ro-any]` D. Record `ret.f.*/∅ → y.h.*/∅` N, BELOW. CURRENT `a.h.[ro-any]` D. Why: inside from
    above (an `[any]` leaf, every read); `ro` stays `ro` above a move. -/
theorem sapp_r5_cur : sappCur pol2 ctxB bindM [] [rowF] [] [] (pA r [] (some .ro)).d = [(pA a [h] (some .ro)).d] := by
  decide

/-- R5, NEW: `a.h.[ro-any]` D, the same (K8 changes no `[any]` leaf). -/
theorem sapp_r5_new : sappNew pol2 ctxB bindM [] [rowF] [] [] (pA r [] (some .ro)).d = [(pA a [h] (some .ro)).d] := by
  decide

/-- R6 (F). Leaf `x.[any-taint]` N. Record `a.f.*/∅ → ret.h.*/∅` N, BELOW. CURRENT `y.h.[any-taint]` N. Why: inside
    from above (a must leaf); `above` keeps the must tail and the layer N. -/
theorem sapp_r6_cur :
    sappCur polF ctxF (callW x y) [] [row (pS a [f]) (pS ret [h]).n] [] [] (pM x []).n = [(pM y [h]).n] := by
  decide

/-- R6, NEW: `y.h.[any-taint]` N, the same. -/
theorem sapp_r6_new :
    sappNew polF ctxF (callW x y) [] [row (pS a [f]) (pS ret [h]).n] [] [] (pM x []).n = [(pM y [h]).n] := by
  decide

/-- R7 (F). Leaf `x.g.[any-taint](T)` N. Record `a.[any-taint](T) → ret.f.[any-taint](T)` N (a must premise), ABOVE.
    CURRENT `y.f.[any-taint](T)` D. Why: the CURRENT read does not select the leaf (a concrete must premise has no
    applicable part there); `SAVED_DIRECT` selects it by the applicable part: the provisional lane, D. -/
theorem sapp_r7_cur :
    sappCur polF ctxF (callW x y) [] [row (pM a [] [] T) (pM ret [f] [] T).n] [] [] (pM x [g] [] T).n =
      [(pM y [f] [] T).d] ∧
    selects Catalog.plain false false .current (pM a [] [] T) (pM a [g] [] T).n = false ∧
    selects Catalog.plain false true .savedDirect (pM a [] [] T) (pM a [g] [] T).n = true := by
  decide

/-- R7, NEW: `y.f.[any-taint](T)` D, the same (the leaf is not STAR). -/
theorem sapp_r7_new :
    sappNew polF ctxF (callW x y) [] [row (pM a [] [] T) (pM ret [f] [] T).n] [] [] (pM x [g] [] T).n =
      [(pM y [f] [] T).d] := by
  decide

/-- R7b (F, the other lane). Leaf `x.[any-taint](T)` N. The same must record, AT. CURRENT `y.f.[any-taint](T)` N.
    Why: the CURRENT read selects the leaf (inside at the path): the definite lane, N. -/
theorem sapp_r7b_cur :
    sappCur polF ctxF (callW x y) [] [row (pM a [] [] T) (pM ret [f] [] T).n] [] [] (pM x [] [] T).n =
      [(pM y [f] [] T).n] := by
  decide

/-- R7b, NEW: `y.f.[any-taint](T)` N, the same. -/
theorem sapp_r7b_new :
    sappNew polF ctxF (callW x y) [] [row (pM a [] [] T) (pM ret [f] [] T).n] [] [] (pM x [] [] T).n =
      [(pM y [f] [] T).n] := by
  decide

/-- R8 (F). Leaf `x.f.$(T)` N. Record `a.f.$(T) → ret.$(T)` N, AT. CURRENT `y.$(T)` N. Why: a `$` leaf at a `$`
    premise: inside at the path (and applicable). -/
theorem sapp_r8_cur :
    sappCur polF ctxF (callW x y) [] [row (pE a [f] T) (pE ret [] T).n] [] [] (pE x [f] T).n = [(pE y [] T).n] := by
  decide

/-- R8, NEW: `y.$(T)` N, the same. -/
theorem sapp_r8_new :
    sappNew polF ctxF (callW x y) [] [row (pE a [f] T) (pE ret [] T).n] [] [] (pE x [f] T).n = [(pE y [] T).n] := by
  decide

/-- R9 (B). Leaf `r.g.*/∅` N. Record `ret.f.*/∅ → y.h.*/∅` N, APART. CURRENT none. Why: no path is a prefix of the
    other. -/
theorem sapp_r9_cur : sappCur pol2 ctxB bindM [] [rowF] [] [] (pS r [g]).n = [] := by
  decide

/-- R9, NEW: none. -/
theorem sapp_r9_new : sappNew pol2 ctxB bindM [] [rowF] [] [] (pS r [g]).n = [] := by
  decide

/-- R10 (F). Leaf `x.*(T)/∅` N. Record `a.f.[any-taint](T) → ret.[any-taint](T)` N (a must premise
    with a concrete mark), BELOW. CURRENT none. Why: `SAVED_DIRECT` selects no STAR leaf above the premise. -/
theorem sapp_r10_cur :
    sappCur polF ctxF (callW x y) [] [row (pM a [f] [] T) (pM ret [] [] T).n] [] [] (pS x [] [] T).n = [] := by
  decide

/-- R10, NEW: `y.[rw-any](T)` D. Why: `readRecordR` reads every same-direction record below a STAR leaf as a view,
    also one with a must premise. The engine arm Y1R gives the same value (MEASURED, `SappY1rMustRecordTest`,
    `a4c3c5afd`): there the CURRENT read selects nothing, so the whole leaf is the pending-demotion lane, applied with
    the role CURRENT. -/
theorem sapp_r10_new :
    sappNew polF ctxF (callW x y) [] [row (pM a [f] [] T) (pM ret [] [] T).n] [] [] (pS x [] [] T).n =
      [(pA y [] (some .rw) T).d] := by
  decide

/-! ## 4. Views (A2)

  Views of the records of the other direction, read on every offer by `SAVED_OPPOSITE`. A STAR leaf reads them also
  from above (`allowStarInside`). The same in both arms. -/

/-- V1 (B). Leaf `r.*/∅` N. View `ret.f.*/∅ → y.h.*/∅` N, BELOW. CURRENT `a.h.[ro-any]` D. Why: inside from above
    (`allowStarInside`); `ro` by the ABOVE clause (`cover_above`); D (TR1). -/
theorem sapp_v1_cur : sappCur pol2 ctxB bindM [] [] [rowF] [] (pS r []).n = [(pA a [h] (some .ro)).d] := by
  decide

/-- V1, NEW: `a.h.[ro-any]` D, the same. -/
theorem sapp_v1_new : sappNew pol2 ctxB bindM [] [] [rowF] [] (pS r []).n = [(pA a [h] (some .ro)).d] := by
  decide

/-- V2 (B). Leaf `r.f.*/∅` N. View `ret.f.*/∅ → y.h.*/∅` N, AT. CURRENT `a.h.*/∅` N. Why: applicable and inside at
    the path. -/
theorem sapp_v2_cur : sappCur pol2 ctxB bindM [] [] [rowF] [] (pS r [f]).n = [(pS a [h]).n] := by
  decide

/-- V2, NEW: `a.h.*/∅` N, the same. -/
theorem sapp_v2_new : sappNew pol2 ctxB bindM [] [] [rowF] [] (pS r [f]).n = [(pS a [h]).n] := by
  decide

/-- V3 (B). Leaf `r.[wo-any]` D. View `ret.f.*/∅ → y.h.*/∅` N, BELOW. CURRENT `a.h.[rw-any]` D. Why: inside from
    above; a `wo` leaf read from above is not `wo` (`sub_read_not_wo`): `moveKind` gives `rw`. -/
theorem sapp_v3_cur : sappCur pol2 ctxB bindM [] [] [rowF] [] (pA r [] (some .wo)).d = [(pA a [h] (some .rw)).d] := by
  decide

/-- V3, NEW: `a.h.[rw-any]` D, the same. -/
theorem sapp_v3_new : sappNew pol2 ctxB bindM [] [] [rowF] [] (pA r [] (some .wo)).d = [(pA a [h] (some .rw)).d] := by
  decide

/-- V4 (B). Leaf `r.*/{f}` N. View `ret.f.*/∅ → y.h.*/∅` N, BELOW; the leaf excludes `f`. CURRENT none. Why: the
    exclusion of the leaf holds the first accessor below it. -/
theorem sapp_v4_cur : sappCur pol2 ctxB bindM [] [] [rowF] [] (pS r [] [f]).n = [] := by
  decide

/-- V4, NEW: none. -/
theorem sapp_v4_new : sappNew pol2 ctxB bindM [] [] [rowF] [] (pS r [] [f]).n = [] := by
  decide

/-! ## 5. Run rows (A5; NEW also A6, PR)

  Rows of the callee in this run. A leaf reads them only when C2 gives it a start. The head reads every offered row
  by the CURRENT read. NEW reads them the same way, and the rows of a PJ start of the leaf also by the MAY form (PR).
  Each check also pins the starts of the leaf at the callee. -/

/-- C1 (F, X3). Leaf `x.*/∅` N; `w` has the entry `a.[rw-any]`. Row `a.*/∅ → ret.*/∅` N of the own start, AT.
    CURRENT: start `a.*/∅` N; `y.*/∅` N. Why: applicable and inside at the path. -/
theorem sapp_c1_cur :
    polF.c2New wPairs (pS a []).n = [(pS a []).n] ∧
    sappCur polF ctxF (callW x y) wPairs [] [] [row (pS a []) (pS ret []).n] (pS x []).n = [(pS y []).n] := by
  decide

/-- C1, NEW: start `a.*/∅` N, no PJ link; `y.*/∅` N, the same. -/
theorem sapp_c1_new :
    c2Pj polF wPairs (pS a []).n = [(pS a []).n] ∧ pjLinks polF wPairs (pS a []).n = [] ∧
    sappNew polF ctxF (callW x y) wPairs [] [] [row (pS a []) (pS ret []).n] (pS x []).n = [(pS y []).n] := by
  decide

/-- C2 (F, CA13). Leaf `x.*/∅` N; entry `a.[rw-any]`. Row `a.fr.*/∅ → ret.fr.*/∅` N of the start `a.fr.*/∅` of
    another caller, BELOW. CURRENT: start `a.*/∅` N; none. Why: the CURRENT read gives a STAR leaf nothing below it
    (CA13, `pr_current_none`). -/
theorem sapp_c2_cur :
    sappCur polF ctxF (callW x y) wPairs [] [] [row (pS a [fr]) (pS ret [fr]).n] (pS x []).n = [] := by
  decide

/-- C2, NEW: none. Why: the row is not a PJ link (no entry below the leaf), so PR does not read it. -/
theorem sapp_c2_new :
    pjLinks polF wPairs (pS a []).n = [] ∧
    sappNew polF ctxF (callW x y) wPairs [] [] [row (pS a [fr]) (pS ret [fr]).n] (pS x []).n = [] := by
  decide

/-- C3 (B, M1). Leaf `r.*/∅` N; `m1` has the entry `ret.f.[ro-any]`. Row `ret.f.*/∅ → y.h.*/∅` N of the PJ start
    `ret.f.$`, BELOW. CURRENT: start `ret.*/∅` N (EA1); none from this row. Why: CA13. -/
theorem sapp_c3_cur :
    pol2.c2New m1Pairs (pS ret []).n = [(pS ret []).n] ∧
    sappCur pol2 ctxB bindM m1Pairs [] [] [rowF] (pS r []).n = [] := by
  decide

/-- C3, NEW: start `ret.f.$` N (PJ), link `ret.f.*/∅`; `a.h.[ro-any]` D. Why: PR (A6) reads the row by the MAY form
    `ret.[ro-any]` D; this is the read of `SAVED_OPPOSITE` (`pr_eq_may_form`). -/
theorem sapp_c3_new :
    c2Pj pol2 m1Pairs (pS ret []).n = [(pE ret [f]).n] ∧ pjLinks pol2 m1Pairs (pS ret []).n = [pS ret [f]] ∧
    sappNew pol2 ctxB bindM m1Pairs [] [] [rowF] (pS r []).n = [(pA a [h] (some .ro)).d] := by
  decide

/-- C4 (B, M1). Leaf `r.*/∅` N. Row `ret.*/∅ → y.h.[ro-any]` D of the EA1 start `ret.*/∅` (C5 stores it by IA1), AT.
    CURRENT `a.h.[ro-any]` D. Why: inside at the path; `ro` by the AT clause of `callKind`. -/
theorem sapp_c4_cur :
    pol2.publishNew m1Pairs (row (pS ret []) (pA y [h] (some .ro)).d) = [row (pS ret []) (pA y [h] (some .ro)).d] ∧
    sappCur pol2 ctxB bindM m1Pairs [] [] [row (pS ret []) (pA y [h] (some .ro)).d] (pS r []).n =
      [(pA a [h] (some .ro)).d] := by
  decide

/-- C4, NEW: no row. Why: C2 gives no start `ret.*/∅` (no EA1), and C5 without IA stores no row of `ret.*/∅` for this
    entry. The same fact comes from the PJ row by PR (C3). -/
theorem sapp_c4_new :
    c2Pj pol2 m1Pairs (pS ret []).n = [(pE ret [f]).n] ∧
    publishPj pol2 m1Pairs (row (pS ret []) (pA y [h] (some .ro)).d) = [] ∧
    sappNew pol2 ctxB bindM m1Pairs [] [] [rowF] (pS r []).n = [(pA a [h] (some .ro)).d] := by
  decide

/-- C5 (B, M1 entry). Leaf `r.[ro-any]` D. Row `ret.f.*/∅ → y.h.*/∅` N of the own start `ret.f.$` (ES1), BELOW.
    CURRENT: start `ret.f.$` N; `a.h.[ro-any]` D. Why: inside from above (an `[any]` leaf, every read); `ro` by the
    ABOVE clause of `moveKind`. -/
theorem sapp_c5_cur :
    pol2.c2New m1Pairs (pA ret [] (some .ro)).d = [(pE ret [f]).n] ∧
    sappCur pol2 ctxB bindM m1Pairs [] [] [rowF] (pA r [] (some .ro)).d = [(pA a [h] (some .ro)).d] := by
  decide

/-- C5, NEW: start `ret.f.$` N, no PJ link (PJ needs a STAR leaf); `a.h.[ro-any]` D, the same. -/
theorem sapp_c5_new :
    c2Pj pol2 m1Pairs (pA ret [] (some .ro)).d = [(pE ret [f]).n] ∧ pjLinks pol2 m1Pairs (pA ret [] (some .ro)).d = [] ∧
    sappNew pol2 ctxB bindM m1Pairs [] [] [rowF] (pA r [] (some .ro)).d = [(pA a [h] (some .ro)).d] := by
  decide

/-- C6 (F, D7). Leaf `x.[any-taint]` N; entry `a.[rw-any]`. Row `a.f.*/∅ → ret.f.*/∅` N of the start `a.f.*/∅` of
    another caller, BELOW. CURRENT: start `a.[any-taint]` N; `y.f.[any-taint]` N. Why: inside from above (a must
    leaf); `above` keeps the must tail, N. -/
theorem sapp_c6_cur :
    polF.c2New wPairs (pM a []).n = [(pM a []).n] ∧
    sappCur polF ctxF (callW x y) wPairs [] [] [row (pS a [f]) (pS ret [f]).n] (pM x []).n = [(pM y [f]).n] := by
  decide

/-- C6, NEW: the same start; `y.f.[any-taint]` N, the same. -/
theorem sapp_c6_new :
    c2Pj polF wPairs (pM a []).n = [(pM a []).n] ∧
    sappNew polF ctxF (callW x y) wPairs [] [] [row (pS a [f]) (pS ret [f]).n] (pM x []).n = [(pM y [f]).n] := by
  decide

/-- C7 (F, the key rule). Leaf `x.[any-taint]` N; entry `a.[rw-any]`. FLOW row `a.f.*/∅ → ret.[ro-any]` D of a STAR
    start, BELOW. CURRENT `y.[any-taint]` N. Why: the key rule fires (F, an N must leaf that holds the premise
    instance `a.f`): `[any-taint]/∅` N. A STAR leaf gets nothing from this row (CA13). -/
theorem sapp_c7_cur :
    keyFires ctxF (pM a []).n (row (pS a [f]) (pA ret [] (some .ro)).d) = true ∧
    sappCur polF ctxF (callW x y) wPairs [] [] [row (pS a [f]) (pA ret [] (some .ro)).d] (pM x []).n = [(pM y []).n] ∧
    sappCur polF ctxF (callW x y) wPairs [] [] [row (pS a [f]) (pA ret [] (some .ro)).d] (pS x []).n = [] := by
  decide

/-- C7, NEW: `y.[any-taint]` N, the same. -/
theorem sapp_c7_new :
    sappNew polF ctxF (callW x y) wPairs [] [] [row (pS a [f]) (pA ret [] (some .ro)).d] (pM x []).n = [(pM y []).n] ∧
    sappNew polF ctxF (callW x y) wPairs [] [] [row (pS a [f]) (pA ret [] (some .ro)).d] (pS x []).n = [] := by
  decide

/-- C8 (B, a source). Leaf `r.*(T)/∅` D; entry `ret.[rw-any](T)`. Row `ret.*(T)/∅ → ZERO` (a source in `m`), AT.
    CURRENT: start `ret.*(T)/∅` D; none. Why: in B a ZERO result of a non-ZERO premise is a source discharge: a
    target, no fact. In F the same read gives `zero.$(ZERO)` D. -/
theorem sapp_c8_cur :
    pol2.c2New tPairs (pS ret [] [] T).d = [(pS ret [] [] T).d] ∧
    sappCur pol2 ctxB bindM tPairs [] [] [row (pS ret [] [] T) zeroFact] (pS r [] [] T).d = [] ∧
    applyRaw { ctxB with dir := .F } .current (pS ret [] [] T).d (row (pS ret [] [] T) zeroFact) =
      [⟨zeroFact.toPat, .D⟩] := by
  decide

/-- C8, NEW: the same start; none. -/
theorem sapp_c8_new :
    c2Pj pol2 tPairs (pS ret [] [] T).d = [(pS ret [] [] T).d] ∧
    sappNew pol2 ctxB bindM tPairs [] [] [row (pS ret [] [] T) zeroFact] (pS r [] [] T).d = [] := by
  decide

/-- C9 (B run 2, field limit 1). Leaf `r.g.*/∅` N; entry `ret.[rw-any]`. Row `ret.*/∅ → y.h.*/∅` N of the own
    companion start `ret.$` (key `ret.*/∅`), ABOVE. CURRENT: starts `ret.g.*/∅` N, `ret.$` N; `a.h.[wo-any]` D. Why:
    `a.h.g.*/∅` N is over the limit; the call cut keeps `a.h` and gives `wo` (CT1). With the limit 5: `a.h.g.*/∅` N. -/
theorem sapp_c9_cur :
    pol2L1.c2New retPairs (pS ret [g]).n = [(pS ret [g]).n, (pE ret []).n] ∧
    sappCur pol2L1 ctxB1 bindM retPairs [] [] [row (pS ret []) (pS y [h]).n] (pS r [g]).n =
      [(pA a [h] (some .wo)).d] ∧
    sappCur pol2 ctxB bindM retPairs [] [] [row (pS ret []) (pS y [h]).n] (pS r [g]).n = [(pS a [h, g]).n] := by
  decide

/-- C9, NEW: the same starts; `a.h.[wo-any]` D, the same. -/
theorem sapp_c9_new :
    c2Pj pol2L1 retPairs (pS ret [g]).n = [(pS ret [g]).n, (pE ret []).n] ∧
    sappNew pol2L1 ctxB1 bindM retPairs [] [] [row (pS ret []) (pS y [h]).n] (pS r [g]).n =
      [(pA a [h] (some .wo)).d] := by
  decide

/-- C10a (F run 1). Leaf `x.f.*/{g}` N. Row `a.*/∅ → ret.*/∅` N, ABOVE. CURRENT `y.f.*/∅` D. Why: the applicable
    read of run 1; the run-1 cover drops the exclusion and gives D. The leaf `x.f.*/∅` N gives `y.f.*/∅` N. -/
theorem sapp_c10a_cur :
    run1Cur ctxRun1 (callW x y) [row (pS a []) (pS ret []).n] (pS x [f] [g]).n = [(pS y [f]).d] ∧
    run1Cur ctxRun1 (callW x y) [row (pS a []) (pS ret []).n] (pS x [f]).n = [(pS y [f]).n] := by
  decide

/-- C10a, NEW: the same (run 1 has no PJ, no PR, no record). -/
theorem sapp_c10a_new :
    run1New ctxRun1 (callW x y) [row (pS a []) (pS ret []).n] (pS x [f] [g]).n = [(pS y [f]).d] ∧
    run1New ctxRun1 (callW x y) [row (pS a []) (pS ret []).n] (pS x [f]).n = [(pS y [f]).n] := by
  decide

/-- C10b (F run 1). Leaf `x.*/∅` N. Row `a.f.*/∅ → ret.*/∅` N, BELOW. CURRENT none. Why: the applicable part takes
    only leaves at or below the premise; a STAR leaf is inside from above only for `SAVED_OPPOSITE`. -/
theorem sapp_c10b_cur : run1Cur ctxRun1 (callW x y) [row (pS a [f]) (pS ret []).n] (pS x []).n = [] := by
  decide

/-- C10b, NEW: none, the same. -/
theorem sapp_c10b_new : run1New ctxRun1 (callW x y) [row (pS a [f]) (pS ret []).n] (pS x []).n = [] := by
  decide

/-! ## 6. Targets (A3; A5t; NEW also A6t)

  A target row binds the caller premise; the result is the binding layer. The model reads the leaf at the callee base.
  The caller layer is N. A `NormalTarget` (a sink) binds only N, and never in B. -/

/-- T1 (F). Leaf `a.[any-taint](T)` N. Saved sink `a.f.$(T) → sink`, BELOW. CURRENT N. Why: inside from above (a must
    leaf); an N leaf binds N (D4a). -/
theorem sapp_t1_cur : bindCur polF ctxF [] ⟨pE a [f] T, true, true⟩ (pM a [] [] T).n = [.N] := by
  decide

/-- T1, NEW: N, the same (A3 does not change). -/
theorem sapp_t1_new : bindNew polF ctxF [] ⟨pE a [f] T, true, true⟩ (pM a [] [] T).n = [.N] := by
  decide

/-- T2 (F). Leaf `a.[rw-any](T)` D. Saved sink `a.f.$(T) → sink`, BELOW. CURRENT none. Why: the leaf is selected (a
    `DemandTarget` there binds D), but its binding is D, and a sink binds only N: dropped. -/
theorem sapp_t2_cur :
    bindCur polF ctxF [] ⟨pE a [f] T, true, true⟩ (pA a [] (some .rw) T).d = [] ∧
    bindCur polF ctxF [] ⟨pE a [f] T, false, true⟩ (pA a [] (some .rw) T).d = [.D] := by
  decide

/-- T2, NEW: none, the same. -/
theorem sapp_t2_new : bindNew polF ctxF [] ⟨pE a [f] T, true, true⟩ (pA a [] (some .rw) T).d = [] := by
  decide

/-- T3 (F). Leaf `a.*(T)/∅` N. Saved sink `a.f.$(T) → sink`, BELOW. CURRENT none. Why: `SAVED_DIRECT` selects no STAR
    leaf strictly above the premise; a `DemandTarget` there does not bind either. -/
theorem sapp_t3_cur :
    bindCur polF ctxF [] ⟨pE a [f] T, true, true⟩ (pS a [] [] T).n = [] ∧
    bindCur polF ctxF [] ⟨pE a [f] T, false, true⟩ (pS a [] [] T).n = [] := by
  decide

/-- T3, NEW: none. Why: K8 changes the read of records only, not of saved targets (D4a). -/
theorem sapp_t3_new : bindNew polF ctxF [] ⟨pE a [f] T, true, true⟩ (pS a [] [] T).n = [] := by
  decide

/-- T4a (F, X5). Leaf `a.*(T)/∅` N; `s` has the entry `a.f.$(T)`. Run sink row `a.f.$(T) → sink` of the PJ start
    `a.f.$(T)`, BELOW. CURRENT: start `a.*(T)/∅` D (EA1); none from this row. Why: the CURRENT read selects no STAR
    leaf above the premise. -/
theorem sapp_t4a_cur :
    polF.c2New sPairs (pS a [] [] T).n = [(pS a [] [] T).d] ∧
    bindCur polF ctxF sPairs ⟨pE a [f] T, true, false⟩ (pS a [] [] T).n = [] := by
  decide

/-- T4a, NEW: start `a.f.$(T)` N (PJ), link `a.f.$(T)`; none. Why: PR selects the premise (the MAY form), but its
    binding is D, and a sink binds only N: dropped (`target_pr_demand_only`). No report from above. -/
theorem sapp_t4a_new :
    c2Pj polF sPairs (pS a [] [] T).n = [(pE a [f] T).n] ∧ pjLinks polF sPairs (pS a [] [] T).n = [pE a [f] T] ∧
    selects Catalog.plain false false .current (pE a [f] T) (mayForm (pS a [] [] T).n).forget = true ∧
    bindNew polF ctxF sPairs ⟨pE a [f] T, true, false⟩ (pS a [] [] T).n = [] := by
  decide

/-- T4b (F, X5). Leaf `a.*(T)/∅` N. Run row `a.f.$(T) → DemandTarget` of the PJ start `a.f.$(T)`, BELOW. CURRENT
    none. Why: as T4a. -/
theorem sapp_t4b_cur : bindCur polF ctxF sPairs ⟨pE a [f] T, false, false⟩ (pS a [] [] T).n = [] := by
  decide

/-- T4b, NEW: D. Why: PR on a target row (A6t): the MAY form binds the `DemandTarget` as D. -/
theorem sapp_t4b_new : bindNew polF ctxF sPairs ⟨pE a [f] T, false, false⟩ (pS a [] [] T).n = [.D] := by
  decide

/-- T4c (B, M1, PR-T1). Leaf `ret.*/∅` N. Run row `ret.f.*/∅ → DemandTarget` of the PJ start `ret.f.$`, BELOW.
    CURRENT: start `ret.*/∅` N (EA1); none. Why: as T4a. -/
theorem sapp_t4c_cur :
    pol2.c2New m1Pairs (pS ret []).n = [(pS ret []).n] ∧
    bindCur pol2 ctxB m1Pairs ⟨pS ret [f], false, false⟩ (pS ret []).n = [] := by
  decide

/-- T4c, NEW: link `ret.f.*/∅`; D. Why: PR binds the `DemandTarget` as D. -/
theorem sapp_t4c_new :
    pjLinks pol2 m1Pairs (pS ret []).n = [pS ret [f]] ∧
    bindNew pol2 ctxB m1Pairs ⟨pS ret [f], false, false⟩ (pS ret []).n = [.D] := by
  decide

/-- T5 (B). Leaf `ret.*(T)/∅` D; entry `ret.[rw-any](T)`, start `ret.*(T)/∅` D. A sink row at `ret.*(T)/∅`, AT, of the
    run and saved. CURRENT none. Why: in B a `NormalTarget` does not bind. A `DemandTarget` there binds D. -/
theorem sapp_t5_cur :
    bindCur pol2 ctxB tPairs ⟨pS ret [] [] T, true, false⟩ (pS ret [] [] T).d = [] ∧
    bindCur pol2 ctxB tPairs ⟨pS ret [] [] T, true, true⟩ (pS ret [] [] T).d = [] ∧
    bindCur pol2 ctxB tPairs ⟨pS ret [] [] T, false, false⟩ (pS ret [] [] T).d = [.D] := by
  decide

/-- T5, NEW: none, the same. -/
theorem sapp_t5_new :
    bindNew pol2 ctxB tPairs ⟨pS ret [] [] T, true, false⟩ (pS ret [] [] T).d = [] ∧
    bindNew pol2 ctxB tPairs ⟨pS ret [] [] T, true, true⟩ (pS ret [] [] T).d = [] ∧
    bindNew pol2 ctxB tPairs ⟨pS ret [] [] T, false, false⟩ (pS ret [] [] T).d = [.D] := by
  decide

end ApSpec.SappExamples

/-! ## Axioms -/

#print axioms ApSpec.SappExamples.sapp_wf
#print axioms ApSpec.SappExamples.sapp_r1_cur
#print axioms ApSpec.SappExamples.sapp_r1_new
#print axioms ApSpec.SappExamples.sapp_r2_cur
#print axioms ApSpec.SappExamples.sapp_r2_new
#print axioms ApSpec.SappExamples.sapp_r3_cur
#print axioms ApSpec.SappExamples.sapp_r3_new
#print axioms ApSpec.SappExamples.sapp_r4_cur
#print axioms ApSpec.SappExamples.sapp_r4_new
#print axioms ApSpec.SappExamples.sapp_r5_cur
#print axioms ApSpec.SappExamples.sapp_r5_new
#print axioms ApSpec.SappExamples.sapp_r6_cur
#print axioms ApSpec.SappExamples.sapp_r6_new
#print axioms ApSpec.SappExamples.sapp_r7_cur
#print axioms ApSpec.SappExamples.sapp_r7_new
#print axioms ApSpec.SappExamples.sapp_r7b_cur
#print axioms ApSpec.SappExamples.sapp_r7b_new
#print axioms ApSpec.SappExamples.sapp_r8_cur
#print axioms ApSpec.SappExamples.sapp_r8_new
#print axioms ApSpec.SappExamples.sapp_r9_cur
#print axioms ApSpec.SappExamples.sapp_r9_new
#print axioms ApSpec.SappExamples.sapp_r10_cur
#print axioms ApSpec.SappExamples.sapp_r10_new
#print axioms ApSpec.SappExamples.sapp_v1_cur
#print axioms ApSpec.SappExamples.sapp_v1_new
#print axioms ApSpec.SappExamples.sapp_v2_cur
#print axioms ApSpec.SappExamples.sapp_v2_new
#print axioms ApSpec.SappExamples.sapp_v3_cur
#print axioms ApSpec.SappExamples.sapp_v3_new
#print axioms ApSpec.SappExamples.sapp_v4_cur
#print axioms ApSpec.SappExamples.sapp_v4_new
#print axioms ApSpec.SappExamples.sapp_c1_cur
#print axioms ApSpec.SappExamples.sapp_c1_new
#print axioms ApSpec.SappExamples.sapp_c2_cur
#print axioms ApSpec.SappExamples.sapp_c2_new
#print axioms ApSpec.SappExamples.sapp_c3_cur
#print axioms ApSpec.SappExamples.sapp_c3_new
#print axioms ApSpec.SappExamples.sapp_c4_cur
#print axioms ApSpec.SappExamples.sapp_c4_new
#print axioms ApSpec.SappExamples.sapp_c5_cur
#print axioms ApSpec.SappExamples.sapp_c5_new
#print axioms ApSpec.SappExamples.sapp_c6_cur
#print axioms ApSpec.SappExamples.sapp_c6_new
#print axioms ApSpec.SappExamples.sapp_c7_cur
#print axioms ApSpec.SappExamples.sapp_c7_new
#print axioms ApSpec.SappExamples.sapp_c8_cur
#print axioms ApSpec.SappExamples.sapp_c8_new
#print axioms ApSpec.SappExamples.sapp_c9_cur
#print axioms ApSpec.SappExamples.sapp_c9_new
#print axioms ApSpec.SappExamples.sapp_c10a_cur
#print axioms ApSpec.SappExamples.sapp_c10a_new
#print axioms ApSpec.SappExamples.sapp_c10b_cur
#print axioms ApSpec.SappExamples.sapp_c10b_new
#print axioms ApSpec.SappExamples.sapp_t1_cur
#print axioms ApSpec.SappExamples.sapp_t1_new
#print axioms ApSpec.SappExamples.sapp_t2_cur
#print axioms ApSpec.SappExamples.sapp_t2_new
#print axioms ApSpec.SappExamples.sapp_t3_cur
#print axioms ApSpec.SappExamples.sapp_t3_new
#print axioms ApSpec.SappExamples.sapp_t4a_cur
#print axioms ApSpec.SappExamples.sapp_t4a_new
#print axioms ApSpec.SappExamples.sapp_t4b_cur
#print axioms ApSpec.SappExamples.sapp_t4b_new
#print axioms ApSpec.SappExamples.sapp_t4c_cur
#print axioms ApSpec.SappExamples.sapp_t4c_new
#print axioms ApSpec.SappExamples.sapp_t5_cur
#print axioms ApSpec.SappExamples.sapp_t5_new
