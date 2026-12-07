import ApSpec.AnyKindsOps

/-!
  ApSpec.AnyKindsOpsExamples — the examples of spec/any-kinds.md checked against the operations of
  `ApSpec.AnyKindsOps`: one theorem per example row or matrix cell, named by its spec id. A theorem states the CURRENT
  result and the NEW result that the definitions compute; where the spec says something else, the theorem states the
  computed value and its docstring names the difference (`MISMATCH`).

  Conventions: a callee formal and a caller variable are different bases; a call maps them with a binding
  (`atCall`). C2 reads the added fact after the call maps its base to the callee formal, so the C2 theorems state the
  added fact on the callee base. Fields `f g h`, marks `T` (`markT`), `S`, `U`, `A`, `B`; `*` is `Mark.STAR`.
-/

namespace ApSpec.AnyKindsOps.Ex

open ApSpec.AnyKindsOps
open ApSpec.AnyKinds (Kind)

/-! ## Names -/

def x : Base := .var 1
def a : Base := .var 2
def y : Base := .var 3
def r : Base := .var 4
def ret : Base := .var 5
def p : Base := .var 6
def b : Base := .var 7
def c : Base := .var 8
def z : Base := .var 9
def s : Base := .var 10
def t : Base := .var 11
def q : Base := .var 12

def f : Acc := .fld 1
def g : Acc := .fld 2
def h : Acc := .fld 3
def fr : Acc := .fld 4
def fp : Acc := .fld 5
def el : Acc := .elem
def C : Acc := .cls 1

def T : Mark := .conc 1
def S : Mark := .conc 2
def U : Mark := .conc 3
def markA : Nat := 4
def markB : Nat := 5
def ZERO : Mark := .conc zeroMark

/-- `b.path.*/excl (mark)`. -/
def pS (base : Base) (path : Path) (excl : Excl := []) (mark : Mark := .STAR) : Pat := ⟨base, path, .star, mark, excl⟩
/-- `b.path.$/excl (mark)`. -/
def pE (base : Base) (path : Path) (mark : Mark := .STAR) (excl : Excl := []) : Pat := ⟨base, path, .exact, mark, excl⟩
/-- `b.path.[kind-any] (mark)`; `none`: a pattern `[any]`. -/
def pA (base : Base) (path : Path) (kind : Option Kind := none) (mark : Mark := .STAR) : Pat :=
  ⟨base, path, .any kind, mark, []⟩
/-- `b.path.[any-taint]/excl (mark)`. -/
def pM (base : Base) (path : Path) (excl : Excl := []) (mark : Mark := .STAR) : Pat := ⟨base, path, .must, mark, excl⟩

def _root_.ApSpec.AnyKindsOps.Pat.n (pattern : Pat) : Fact := ⟨pattern, .N⟩
def _root_.ApSpec.AnyKindsOps.Pat.d (pattern : Pat) : Fact := ⟨pattern, .D⟩

/-- Restricted runs: F run 3, B run 4, B run 2 (the run of a STAR entry's start below it); field limit 5. -/
def polF : Policy := ⟨3, 5, .F, Catalog.plain⟩
def polB : Policy := ⟨4, 5, .B, Catalog.plain⟩
def pol2 : Policy := ⟨2, 5, .B, Catalog.plain⟩

def pair (entry exit : Pat) (kind : Kind) : Pair := ⟨entry, exit, kind⟩

/-- A row `premise → concl`. -/
def row (premise : Pat) (concl : Fact) : Row := ⟨premise, concl⟩

/-- The callee of `res = w(arg)`: formal `a`, result `ret`. -/
def callW (arg res : Base) : Bind := [(a, arg), (ret, res)]
/-- The callee of `res = m(arg)`: formal `x`, result `ret`. -/
def callM (arg res : Base) : Bind := [(x, arg), (ret, res)]

/-- Caller contexts: the start of the caller fact. -/
def ctxF : Ctx := ⟨pS p [], false, .F, 5⟩
def ctxB : Ctx := ⟨pS y [], false, .B, 5⟩
def ctxRun1 : Ctx := ⟨pS p [], true, .F, 5⟩
def ctxFlowDollar : Ctx := ⟨pE p [], false, .F, 5⟩
def ctxTaintDollar : Ctx := ⟨pE p [] T, false, .F, 5⟩
def ctxTaintStar : Ctx := ⟨pS p [] [] T, false, .F, 5⟩

def callNew (ctx : Ctx) (role : Role) (bind : Bind) (fact : Fact) (summary : Row) : List Fact :=
  atCall (applyNew ctx role · summary) bind fact

def callCur (ctx : Ctx) (role : Role) (bind : Bind) (fact : Fact) (summary : Row) : List Fact :=
  atCall (applyCur ctx role · summary) bind fact

/-! ## §4 C2: the matrix at equal paths, FLOW entries -/

/-- The FLOW columns: `x.$`, `x.[ro-any]` (ES1), `x.[wo-any]`, `x.[rw-any]`, `x.*/demandExcl` (`demandExcl = {g}`). -/
def flowCols : List (Pat × Kind) := [(pE x [], .rw), (pA x [], .ro), (pA x [], .wo), (pA x [], .rw), (pS x [] [g], .rw)]

def cellsCur (policy : Policy) (cols : List (Pat × Kind)) (added : Fact) : List (List Fact) :=
  cols.map fun col => policy.c2CurCell col.1 added

def cellsNew (policy : Policy) (cols : List (Pat × Kind)) (added : Fact) : List (List Fact) :=
  cols.map fun col => policy.emitNew col.1 col.2 added

/-- Row `a.$` (N or D): `x.$` in every column (ES1a). -/
theorem flow_at_dollar :
    cellsCur polF flowCols (pE x []).d = [[(pE x []).n], [(pE x []).n], [(pE x []).n], [(pE x []).n], [(pE x []).n]] ∧
    cellsNew polF flowCols (pE x []).d = [[(pE x []).n], [(pE x []).n], [(pE x []).n], [(pE x []).n], [(pE x []).n]] := by
  decide

/-- Row `a.*/excl`: `x.*/∅` N → `x.$` N at `x.[ro-any]` (ES1b). -/
theorem flow_at_star :
    cellsCur polF flowCols (pS x [] [g]).n =
      [[(pE x []).n], [(pS x []).n], [(pS x []).n], [(pS x []).n], [(pE x []).n]] ∧
    cellsNew polF flowCols (pS x [] [g]).n =
      [[(pE x []).n], [(pE x []).n], [(pS x []).n], [(pS x []).n], [(pE x []).n]] := by
  decide

/-- Row `a.[ro-any]`, `a.[wo-any]`, `a.[rw-any]` (D): none at `x.$` (`:22`); `x.*/∅` N → `x.$` N at `x.[ro-any]`
    (ES1c). -/
theorem flow_at_any :
    (([Kind.ro, .wo, .rw].map fun kind => cellsCur polF flowCols (pA x [] (some kind)).d) =
      List.replicate 3 [[], [(pS x []).n], [(pS x []).n], [(pS x []).n], [(pE x []).n]]) ∧
    (([Kind.ro, .wo, .rw].map fun kind => cellsNew polF flowCols (pA x [] (some kind)).d) =
      List.replicate 3 [[], [(pE x []).n], [(pS x []).n], [(pS x []).n], [(pE x []).n]]) := by
  decide

/-- Row `a.[any-taint]/excl` (F): the must start → `x.$` N at `x.[ro-any]` (ES1d). -/
theorem flow_at_must :
    cellsCur polF flowCols (pM x [] [g]).n =
      [[(pE x []).n], [(pM x [] [g]).n], [(pM x [] [g]).n], [(pM x [] [g]).n], [(pE x []).n]] ∧
    cellsNew polF flowCols (pM x [] [g]).n =
      [[(pE x []).n], [(pE x []).n], [(pM x [] [g]).n], [(pM x [] [g]).n], [(pE x []).n]] := by
  decide


/-! ## §4 C2: the matrix at equal paths, TAINT entries -/

/-- The TAINT columns: `x.$(T)`, `x.[ro-any](T)` (ES2), `x.[wo-any](T)`, `x.[rw-any](T)`, `x.*(T)/{g}`. -/
def taintCols : List (Pat × Kind) :=
  [(pE x [] T, .rw), (pA x [] none T, .ro), (pA x [] none T, .wo), (pA x [] none T, .rw), (pS x [] [g] T, .rw)]

/-- Row `a.$(T)` (N or D): `x.$(T)` in the layer of the added fact, every column (ES2a). -/
theorem taint_at_dollar :
    cellsCur polF taintCols (pE x [] T).n = List.replicate 5 [(pE x [] T).n] ∧
    cellsNew polF taintCols (pE x [] T).n = List.replicate 5 [(pE x [] T).n] ∧
    cellsCur polF taintCols (pE x [] T).d = List.replicate 5 [(pE x [] T).d] ∧
    cellsNew polF taintCols (pE x [] T).d = List.replicate 5 [(pE x [] T).d] := by
  decide

/-- Row `a.*(T)/excl` (N or D): ES2b gives `x.$(T)` in the layer of the added fact; NF1 drops the FLOW form at the
    `wo` and `rw` columns. -/
theorem taint_at_star :
    cellsCur polF taintCols (pS x [] [g] T).d =
      [[(pE x [] T).d], [(pS x [] [] T).d, (pS x []).n], [(pS x [] [] T).d, (pS x []).n],
       [(pS x [] [] T).d, (pS x []).n], [(pE x [] T).d]] ∧
    cellsNew polF taintCols (pS x [] [g] T).d =
      [[(pE x [] T).d], [(pE x [] T).d], [(pS x [] [] T).d], [(pS x [] [] T).d], [(pE x [] T).d]] ∧
    cellsNew polF taintCols (pS x [] [g] T).n =
      [[(pE x [] T).n], [(pE x [] T).n], [(pS x [] [] T).d], [(pS x [] [] T).d], [(pE x [] T).n]] := by
  decide

/-- Row `a.[…-any](T)` (D): `x.$(T)` D at `x.$(T)` (`:22` is for mark `*` only); ES2c; NF1. -/
theorem taint_at_any :
    (([Kind.ro, .wo, .rw].map fun kind => cellsCur polF taintCols (pA x [] (some kind) T).d) =
      List.replicate 3 [[(pE x [] T).d], [(pS x [] [] T).d, (pS x []).n], [(pS x [] [] T).d, (pS x []).n],
        [(pS x [] [] T).d, (pS x []).n], [(pE x [] T).d]]) ∧
    (([Kind.ro, .wo, .rw].map fun kind => cellsNew polF taintCols (pA x [] (some kind) T).d) =
      List.replicate 3 [[(pE x [] T).d], [(pE x [] T).d], [(pS x [] [] T).d], [(pS x [] [] T).d], [(pE x [] T).d]]) := by
  decide

/-- Row `a.[any-taint](T)/excl` (F): the must start → `x.$(T)` in the layer of the added fact (ES2d). -/
theorem taint_at_must :
    cellsCur polF taintCols (pM x [] [g] T).n =
      [[(pE x [] T).n], [(pM x [] [g] T).n], [(pM x [] [g] T).n], [(pM x [] [g] T).n], [(pE x [] T).n]] ∧
    cellsNew polF taintCols (pM x [] [g] T).n =
      [[(pE x [] T).n], [(pE x [] T).n], [(pM x [] [g] T).n], [(pM x [] [g] T).n], [(pE x [] T).n]] ∧
    cellsNew polF taintCols (pM x [] [g] T).d =
      [[(pE x [] T).d], [(pE x [] T).d], [(pM x [] [g] T).d], [(pM x [] [g] T).d], [(pE x [] T).d]] := by
  decide

/-! ## §4 C2: other positions, FLOW entries (`p = f`) -/

/-- The columns: `x.f.[ro-any]` (ES1), `x.f.[wo-any]` (ES3), `x.f.[rw-any]`, `x.f.*/{h}`, `x.f.$`. -/
def flowColsF : List (Pat × Kind) :=
  [(pA x [f], .ro), (pA x [f], .wo), (pA x [f], .rw), (pS x [f] [h], .rw), (pE x [f], .rw)]

/-- Above, an `[any]` added fact at `x`: ES1e at `x.f.[ro-any]`. The `x.p.$` column: none, since `:22` (a FLOW `$`
    entry takes no `[any]` added fact) is checked before the position. None misses the common location `x.f` (C2K);
    INV-F$ (§4.6): a FLOW `$` entry meets no `[any]` added fact in a run. -/
theorem flow_above_any :
    cellsCur polF flowColsF (pA x [] (some .rw)).d =
      [[(pS x [f]).n], [(pS x [f]).n], [(pS x [f]).n], [(pE x [f]).n], []] ∧
    cellsNew polF flowColsF (pA x [] (some .rw)).d =
      [[(pE x [f]).n], [(pS x [f]).n], [(pS x [f]).n], [(pE x [f]).n], []] := by
  decide

/-- Above, an `[any-taint]/excl` added fact at `x` that admits `f`: the must start `x.f.[any-taint]/∅` → `x.f.$` N
    (ES1e). -/
theorem flow_above_must :
    cellsCur polF flowColsF (pM x [] [g]).n =
      [[(pM x [f]).n], [(pM x [f]).n], [(pM x [f]).n], [(pE x [f]).n], [(pE x [f]).n]] ∧
    cellsNew polF flowColsF (pM x [] [g]).n =
      [[(pE x [f]).n], [(pM x [f]).n], [(pM x [f]).n], [(pE x [f]).n], [(pE x [f]).n]] := by
  decide

/-- Above, a STAR added fact `x.*/{g}` that admits `f`: CURRENT none; NEW `x.*/∅` N in every column (EA1a, EA1c). -/
theorem flow_above_star_ea1 :
    cellsCur polF flowColsF (pS x [] [g]).n = List.replicate 5 [] ∧
    cellsNew polF flowColsF (pS x [] [g]).n = List.replicate 5 [(pS x []).n] := by
  decide

/-- Above, a `$` added fact (EA1e) or a STAR added fact that excludes `f` (EA1d): none. -/
theorem flow_above_none :
    cellsCur polF flowColsF (pE x []).n = List.replicate 5 [] ∧
    cellsNew polF flowColsF (pE x []).n = List.replicate 5 [] ∧
    cellsCur polF flowColsF (pS x [] [f]).n = List.replicate 5 [] ∧
    cellsNew polF flowColsF (pS x [] [f]).n = List.replicate 5 [] := by
  decide

/-- Below, an added fact at `x.f.g`: the primary at the first field end and the companion; ES1f the companion only,
    ES3a the primary only; a STAR entry gives a start below it in run 2 only; none at `x.f.$`. -/
theorem flow_below :
    cellsCur polF flowColsF (pS x [f, g]).n =
      [[(pS x [f, g]).n, (pE x [f]).n], [(pS x [f, g]).n, (pE x [f]).n], [(pS x [f, g]).n, (pE x [f]).n], [], []] ∧
    cellsNew polF flowColsF (pS x [f, g]).n =
      [[(pE x [f]).n], [(pS x [f, g]).n], [(pS x [f, g]).n, (pE x [f]).n], [], []] := by
  decide

/-- Run 2, below a FLOW STAR entry `x.f.*/{h}` (EE1): an added fact through an admitted field gets `x.f.*/∅` (CURRENT
    the same: `normalizeDemandFieldExclusion` drops the exclusion of a FLOW STAR entry, `emit` `:17`); through the
    excluded field `h`: CURRENT `x.f.*/∅`, NEW none. Two pairs of the path `x.f` with `{h}` and `{g}`: `entryExcl = ∅`,
    so `x.f.h` gets the start; two pairs with `{h}`: none. A TAINT STAR entry keeps its exclusion in CURRENT
    (`taint_below_run2`). -/
theorem flow_below_run2 :
    pol2.c2CurCell (pS x [f] [h]) (pS x [f, g]).n = [(pS x [f]).n] ∧
    pol2.emitNew (pS x [f] [h]) .rw (pS x [f, g]).n = [(pS x [f]).n] ∧
    pol2.c2CurCell (pS x [f] [h]) (pS x [f, h]).n = [(pS x [f]).n] ∧
    pol2.emitNew (pS x [f] [h]) .rw (pS x [f, h]).n = [] ∧
    pol2.emitNew (pS x [f] [h]) .rw (pA x [f, h] (some .rw)).d = [] ∧
    pol2.c2New [pair (pS x [f] [h]) (pS ret []) .rw, pair (pS x [f] [g]) (pS y []) .rw] (pS x [f, h]).n =
      [(pS x [f]).n] ∧
    pol2.c2New [pair (pS x [f] [h]) (pS ret []) .rw, pair (pS x [f] [h]) (pS y []) .rw] (pS x [f, h]).n = [] ∧
    pol2.emitNew (pS x [f] [h] T) .rw (pS x [f, h] [] T).d = [] := by
  decide

/-- Another base: none. -/
theorem flow_apart :
    cellsCur polF flowColsF (pS y []).n = List.replicate 5 [] ∧
    cellsNew polF flowColsF (pS y []).n = List.replicate 5 [] := by
  decide

/-! ## §4 C2: other positions, TAINT entries (`p = f`) -/

def taintColsF : List (Pat × Kind) :=
  [(pA x [f] none T, .ro), (pA x [f] none T, .wo), (pA x [f] none T, .rw), (pS x [f] [h] T, .rw), (pE x [f] T, .rw)]

/-- Above, `[any](T)` D at `x`: ES2e `x.f.$(T)` D; NF1 at `wo`, `rw`. -/
theorem taint_above_any :
    cellsCur polF taintColsF (pA x [] (some .rw) T).d =
      [[(pS x [f] [] T).d, (pS x [f]).n], [(pS x [f] [] T).d, (pS x [f]).n], [(pS x [f] [] T).d, (pS x [f]).n],
       [(pE x [f] T).d], [(pE x [f] T).d]] ∧
    cellsNew polF taintColsF (pA x [] (some .rw) T).d =
      [[(pE x [f] T).d], [(pS x [f] [] T).d], [(pS x [f] [] T).d], [(pE x [f] T).d], [(pE x [f] T).d]] := by
  decide

/-- Above, `[any-taint](T)/{g}` N at `x`: ES2d `x.f.$(T)` N. -/
theorem taint_above_must :
    cellsCur polF taintColsF (pM x [] [g] T).n =
      [[(pM x [f] [] T).n], [(pM x [f] [] T).n], [(pM x [f] [] T).n], [(pE x [f] T).n], [(pE x [f] T).n]] ∧
    cellsNew polF taintColsF (pM x [] [g] T).n =
      [[(pE x [f] T).n], [(pM x [f] [] T).n], [(pM x [f] [] T).n], [(pE x [f] T).n], [(pE x [f] T).n]] := by
  decide

/-- Above, `*(T)/{g}` D at `x`: EA1b, EA1c `x.*(T)/∅` D in every column. -/
theorem taint_above_star_ea1 :
    cellsCur polF taintColsF (pS x [] [g] T).d = List.replicate 5 [] ∧
    cellsNew polF taintColsF (pS x [] [g] T).d = List.replicate 5 [(pS x [] [] T).d] := by
  decide

/-- Above: a `$` added fact (EA1e), a STAR added fact that excludes `f` (EA1d), the mark `*` (EA1f): none. -/
theorem taint_above_none :
    cellsNew polF taintColsF (pE x [] T).d = List.replicate 5 [] ∧
    cellsNew polF taintColsF (pS x [] [f] T).d = List.replicate 5 [] ∧
    cellsNew polF taintColsF (pS x [] [g]).n = List.replicate 5 [] ∧
    cellsCur polF taintColsF (pS x [] [g]).n = List.replicate 5 [] := by
  decide

/-- Below, `x.f.g.*(T)/∅` D: ES2f none; ES3b the primary; NF1 and CP1 at `rw`: the primary; a later run gives none
    below a STAR entry. -/
theorem taint_below :
    cellsCur polF taintColsF (pS x [f, g] [] T).d =
      [[(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n], [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n],
       [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n], [], []] ∧
    cellsNew polF taintColsF (pS x [f, g] [] T).d =
      [[], [(pS x [f, g] [] T).d], [(pS x [f, g] [] T).d], [], []] := by
  decide

/-- Below, a `$(T)` added fact whose path ends at the first field end: `x.f.g.$(T)`; ES3c; ES2f none; CP1 at `rw`. -/
theorem taint_below_dollar :
    cellsCur polF taintColsF (pE x [f, g] T).n =
      [[(pE x [f, g] T).n, (pE x [f]).n], [(pE x [f, g] T).n, (pE x [f]).n], [(pE x [f, g] T).n, (pE x [f]).n], [], []] ∧
    cellsNew polF taintColsF (pE x [f, g] T).n =
      [[], [(pE x [f, g] T).n], [(pE x [f, g] T).n], [], []] := by
  decide

/-- Run 2, below a TAINT STAR entry `x.f.*(T)/{h}`: `x.f.*(T)/{h}` D and its FLOW form → the primary (NF1). -/
theorem taint_below_run2 :
    pol2.c2CurCell (pS x [f] [h] T) (pS x [f, g] [] T).d = [(pS x [f] [h] T).d, (pS x [f] [h]).n] ∧
    pol2.emitNew (pS x [f] [h] T) .rw (pS x [f, g] [] T).d = [(pS x [f] [h] T).d] := by
  decide

/-- Another base: none. -/
theorem taint_apart :
    cellsCur polF taintColsF (pS y [] [] T).d = List.replicate 5 [] ∧
    cellsNew polF taintColsF (pS y [] [] T).d = List.replicate 5 [] := by
  decide

/-! ## §4 C2 against the pairs of a store: EA1g, EA1h, EAV1, ESE, ES2E, ES3E, MA, VK, DS1, DS2, W8 -/

/-- EA1g: two entries below one added fact `x.*`: one start `x.*/∅` N. -/
theorem ea1g :
    polF.c2Cur [pair (pA x [f]) (pS ret []) .ro, pair (pA x [g]) (pS ret []) .rw] (pS x []).n = [] ∧
    polF.c2New [pair (pA x [f]) (pS ret []) .ro, pair (pA x [g]) (pS ret []) .rw] (pS x []).n = [(pS x []).n] := by
  decide

/-- EA1h: an `ro` entry at `x` and an entry `x.f`: the cell at `x` (`x.$` N, ES1b) and the EA1 start `x.*/∅` N. -/
theorem ea1h :
    polF.c2Cur [pair (pA x []) (pS ret []) .ro, pair (pA x [f]) (pS ret []) .rw] (pS x []).n = [(pS x []).n] ∧
    polF.c2New [pair (pA x []) (pS ret []) .ro, pair (pA x [f]) (pS ret []) .rw] (pS x []).n =
      [(pE x []).n, (pS x []).n] := by
  decide

/-- EAV1: the added fact `r.*/∅` N above `m3`'s entry `ret.f.[ro-any]` (B): EA1 gives `ret.*/∅` N, no `$` start. -/
theorem eav1 :
    polB.c2Cur [pair (pA ret [f]) (pS y []) .ro] (pS ret []).n = [] ∧
    polB.c2New [pair (pA ret [f]) (pS y []) .ro] (pS ret []).n = [(pS ret []).n] := by
  decide

/-- ESE1: B, `r.*/∅` N at the entry `ret.[ro-any]`: `ret.*/∅` N → `ret.$` N; NZ1 makes `ret.$ → x.f.$` the row
    `ret.*/∅ → x.f.*/∅` N. -/
theorem ese1 :
    polB.c2Cur [pair (pA ret []) (pS x []) .ro] (pS ret []).n = [(pS ret []).n] ∧
    polB.c2New [pair (pA ret []) (pS x []) .ro] (pS ret []).n = [(pE ret []).n] ∧
    nz1 (row (pE ret []) (pE x [f]).n) = row (pS ret []) (pS x [f]).n := by
  decide

/-- ESE2 (and ESE5): F, `a.*/∅` N at `x.[ro-any]`: `x.*/∅` N → `x.$` N; NZ1 `x.$ → ret.f.$` → `x.*/∅ → ret.f.*/∅` N. -/
theorem ese2 :
    polF.c2Cur [pair (pA x []) (pS ret []) .ro] (pS x []).n = [(pS x []).n] ∧
    polF.c2New [pair (pA x []) (pS ret []) .ro] (pS x []).n = [(pE x []).n] ∧
    nz1 (row (pE x []) (pE ret [f]).n) = row (pS x []) (pS ret [f]).n := by
  decide

/-- ESE3: an `rw` entry: CURRENT. ESE4: `entryKind = ro ⊔ rw = rw`: CURRENT. -/
theorem ese3_ese4 :
    polB.c2New [pair (pA ret []) (pS x []) .rw] (pS ret []).n = [(pS ret []).n] ∧
    polB.c2New [pair (pA ret []) (pS x []) .ro, pair (pA ret []) (pS z []) .rw] (pS ret []).n = [(pS ret []).n] ∧
    entryKindOf [pair (pA ret []) (pS x []) .ro, pair (pA ret []) (pS z []) .rw] (pA ret []) = .rw := by
  decide

/-- The TAINT pair and the FLOW pair at `ret` of ES2E1-ES2E4 (B consumer). -/
def es2Pairs : List Pair := [pair (pA ret [] none T) (pS x [] [] T) .ro, pair (pA ret []) (pS x []) .ro]

/-- ES2E1: `r.g.*(T)/∅` D below `ret` (ES2f): CURRENT three starts; NEW the companion `ret.$` N of the FLOW entry
    (ES1f); its NZ1 row `ret.*/∅ → x.f.*/∅` N carries `markT` from `r.g` to `a.f.g`. -/
theorem es2e1 :
    polB.c2Cur es2Pairs (pS ret [g] [] T).d = [(pS ret [g] [] T).d, (pS ret [g]).n, (pE ret []).n] ∧
    polB.c2New es2Pairs (pS ret [g] [] T).d = [(pE ret []).n] ∧
    callNew ctxB .current [(ret, r), (x, a)] (pS r [g] [] T).d (row (pS ret []) (pS x [f]).n) =
      [(pS a [f, g] [] T).d] := by
  decide

/-- ES2E2: `r.*(T)/∅` D (ES2b): `ret.$(T)` D and the FLOW entry's `ret.$` N (ES1b). -/
theorem es2e2 :
    polB.c2Cur es2Pairs (pS ret [] [] T).d = [(pS ret [] [] T).d, (pS ret []).n] ∧
    polB.c2New es2Pairs (pS ret [] [] T).d = [(pE ret [] T).d, (pE ret []).n] := by
  decide

/-- ES2E3: `r.$(T)` N (ES2a): `ret.$(T)` N, and `ret.$` N from the FLOW entry (ES1a; CURRENT the same). -/
theorem es2e3 :
    polB.c2Cur es2Pairs (pE ret [] T).n = [(pE ret [] T).n, (pE ret []).n] ∧
    polB.c2New es2Pairs (pE ret [] T).n = [(pE ret [] T).n, (pE ret []).n] := by
  decide

/-- ES2E4: F, `a.[any-taint](T)/∅` N above `x.f` (ES2d): `x.f.$(T)` N and the FLOW entry's `x.f.$` N (ES1e).
    CURRENT: the TAINT must start and the FLOW must start `x.f.[any-taint]/∅` N of the FLOW entry. -/
theorem es2e4 :
    polF.c2Cur [pair (pA x [f] none T) (pS ret [] [] T) .ro, pair (pA x [f]) (pS ret []) .ro] (pM x [] [] T).n =
      [(pM x [f] [] T).n, (pM x [f]).n] ∧
    polF.c2New [pair (pA x [f] none T) (pS ret [] [] T) .ro, pair (pA x [f]) (pS ret []) .ro] (pM x [] [] T).n =
      [(pE x [f] T).n, (pE x [f]).n] := by
  decide

/-- ES2E5: an `ro` and an `rw` pair of one TAINT entry: `entryKind = rw`. NEW: the primary only (NF1 drops the FLOW
    form, CP1 the companion `ret.$` N, which is not in the C5 image of these pairs: `companion_taint_not_in_image`). -/
theorem es2e5 :
    polB.c2Cur [pair (pA ret [] none T) (pS x [] [] T) .ro, pair (pA ret [] none T) (pS x [g] [] T) .rw]
        (pS ret [g] [] T).d = [(pS ret [g] [] T).d, (pS ret [g]).n, (pE ret []).n] ∧
    polB.c2New [pair (pA ret [] none T) (pS x [] [] T) .ro, pair (pA ret [] none T) (pS x [g] [] T) .rw]
        (pS ret [g] [] T).d = [(pS ret [g] [] T).d] := by
  decide

/-- The callee rows of MA1-MA5 (`m` is `ret = x.f;`). -/
def maTaintDollarRow : Row := row (pE x [f] T) (pE ret [] T).n
def maFlowRow : Row := nz1 (row (pE x [f]) (pE ret []).n)

theorem ma_flow_row : maFlowRow = row (pS x [f]) (pS ret []).n := by decide

/-- MA1: `a.[any-taint](T)/{g}` N above `x.f`. -/
theorem ma1 :
    polF.c2CurCell (pA x [f] none T) (pM x [] [g] T).n = [(pM x [f] [] T).n] ∧
    polF.emitNew (pA x [f] none T) .ro (pM x [] [g] T).n = [(pE x [f] T).n] ∧
    polF.emitNew (pA x [f]) .ro (pM x [] [g] T).n = [(pE x [f]).n] ∧
    callCur ctxF .current (callM a r) (pM a [] [g] T).n (row (pM x [f] [] T) (pM ret [] [] T).n) =
      [(pM r [] [] T).n] ∧
    callNew ctxF .current (callM a r) (pM a [] [g] T).n maTaintDollarRow = [(pE r [] T).n] ∧
    callNew ctxF .current (callM a r) (pM a [] [g] T).n maFlowRow = [(pM r [] [] T).n] := by
  decide

/-- MA2: `a.f.[any-taint](T)/{g}` N at `x.f`; K12 at keeps `E`. -/
theorem ma2 :
    polF.c2CurCell (pA x [f] none T) (pM x [f] [g] T).n = [(pM x [f] [g] T).n] ∧
    polF.emitNew (pA x [f] none T) .ro (pM x [f] [g] T).n = [(pE x [f] T).n] ∧
    polF.emitNew (pA x [f]) .ro (pM x [f] [g] T).n = [(pE x [f]).n] ∧
    callCur ctxF .current (callM a r) (pM a [f] [g] T).n (row (pM x [f] [g] T) (pM ret [] [g] T).n) =
      [(pM r [] [g] T).n] ∧
    callNew ctxF .current (callM a r) (pM a [f] [g] T).n maTaintDollarRow = [(pE r [] T).n] ∧
    callNew ctxF .current (callM a r) (pM a [f] [g] T).n maFlowRow = [(pM r [] [g] T).n] := by
  decide

/-- MA3: `a.[any-taint](T)/{f}` N above `x.f`: no start. -/
theorem ma3 :
    polF.c2CurCell (pA x [f] none T) (pM x [] [f] T).n = [] ∧
    polF.emitNew (pA x [f] none T) .ro (pM x [] [f] T).n = [] ∧
    polF.emitNew (pA x [f]) .ro (pM x [] [f] T).n = [] := by
  decide

/-- MA4: `a.f.[any-taint](T)/∅` D at `x.f`: every result keeps the D layer of the must fact. -/
theorem ma4 :
    polF.c2CurCell (pA x [f] none T) (pM x [f] [] T).d = [(pM x [f] [] T).d] ∧
    polF.emitNew (pA x [f] none T) .ro (pM x [f] [] T).d = [(pE x [f] T).d] ∧
    polF.emitNew (pA x [f]) .ro (pM x [f] [] T).d = [(pE x [f]).n] ∧
    callCur ctxF .current (callM a r) (pM a [f] [] T).d (row (pM x [f] [] T) (pM ret [] [] T).n) =
      [(pM r [] [] T).d] ∧
    callNew ctxF .current (callM a r) (pM a [f] [] T).d maTaintDollarRow = [(pE r [] T).d] ∧
    callNew ctxF .current (callM a r) (pM a [f] [] T).d maFlowRow = [(pM r [] [] T).d] := by
  decide

/-- MA5: `a.f.g.[any-taint](T)/∅` N below `x.f` (ES2f): CURRENT reads the FLOW-form row; NEW the NZ1 row of the
    companion. -/
theorem ma5 :
    polF.c2CurCell (pA x [f] none T) (pM x [f, g] [] T).n = [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n] ∧
    polF.emitNew (pA x [f] none T) .ro (pM x [f, g] [] T).n = [] ∧
    polF.emitNew (pA x [f]) .ro (pM x [f, g] [] T).n = [(pE x [f]).n] ∧
    callCur ctxF .current (callM a r) (pM a [f, g] [] T).n (row (pS x [f, g]) (pS ret [g]).n) =
      [(pM r [g] [] T).n] ∧
    callNew ctxF .current (callM a r) (pM a [f, g] [] T).n maFlowRow = [(pM r [g] [] T).n] := by
  decide

/-- ES3E1: F, `a.f.*/∅` N at the entry `x.[wo-any]`: CURRENT `x.f.*/∅` N and `x.$` N, both give `r.f.*/∅` N; ES3
    keeps the primary. -/
theorem es3e1 :
    polF.c2Cur [pair (pA x []) (pS ret []) .wo] (pS x [f]).n = [(pS x [f]).n, (pE x []).n] ∧
    polF.c2New [pair (pA x []) (pS ret []) .wo] (pS x [f]).n = [(pS x [f]).n] ∧
    callNew ctxF .current (callM a r) (pS a [f]).n (row (pS x [f]) (pS ret [f]).n) = [(pS r [f]).n] ∧
    callNew ctxF .current (callM a r) (pS a [f]).n (nz1 (row (pE x []) (pE ret []).n)) = [(pS r [f]).n] := by
  decide

/-- ES3E2: the TAINT form: `x.f.*(T)/∅` D (NF1); caller `r.f.*(T)/∅` D from the TAINT row and from the FLOW row. -/
theorem es3e2 :
    polF.c2Cur [pair (pA x [] none T) (pS ret [] [] T) .wo] (pS x [f] [] T).d =
      [(pS x [f] [] T).d, (pS x [f]).n, (pE x []).n] ∧
    polF.c2New [pair (pA x [] none T) (pS ret [] [] T) .wo] (pS x [f] [] T).d = [(pS x [f] [] T).d] ∧
    callNew ctxF .current (callM a r) (pS a [f] [] T).d (row (pS x [f] [] T) (pS ret [f] [] T).d) =
      [(pS r [f] [] T).d] ∧
    callNew ctxF .current (callM a r) (pS a [f] [] T).d (row (pS x [f]) (pS ret [f]).n) = [(pS r [f] [] T).d] := by
  decide

/-- ES3E3: `entryKind = wo ⊔ ro = rw`: both starts. -/
theorem es3e3 :
    polF.c2New [pair (pA x []) (pS ret []) .wo, pair (pA x []) (pS z []) .ro] (pS x [f]).n =
      [(pS x [f]).n, (pE x []).n] := by
  decide

/-- VK1-VK4 (K.4): `a.*(T)/∅` D at `x.[any](T)`. VK1, VK3, VK4: `entryKind = ro`, `x.$(T)` D. VK2: `ro ⊔ wo = rw`,
    `x.*(T)/∅` D (NF1). -/
theorem vk :
    polF.c2New [pair (pA x [] none T) (pS ret [] [] T) .ro] (pS x [] [] T).d = [(pE x [] T).d] ∧
    polF.c2New [pair (pA x [] none T) (pS ret [] [] T) .ro, pair (pA x [] none T) (pS ret [g] [] T) .wo]
      (pS x [] [] T).d = [(pS x [] [] T).d] ∧
    entryKindOf [pair (pA x [] none T) (pS ret [] [] T) .ro, pair (pA x [] none T) (pS ret [g] [] T) .wo]
      (pA x [] none T) = .rw := by
  decide

/-- DS1: `a.[any](T)` D at `x.[rw-any](T)`: `x.*(T)` D (CURRENT and its FLOW form `x.*` N); at `x.[ro-any](T)` ES2
    gives `x.$(T)` D. DS2: `a.*/∅` N at `x.[rw-any]`: `x.*/∅` N. W8: `a.*/{g}` at `x.[any]`: `x.*/∅`. -/
theorem ds1_ds2_w8 :
    polF.c2CurCell (pA x [] none T) (pA x [] (some .rw) T).d = [(pS x [] [] T).d, (pS x []).n] ∧
    polF.emitNew (pA x [] none T) .rw (pA x [] (some .rw) T).d = [(pS x [] [] T).d] ∧
    polF.emitNew (pA x [] none T) .ro (pA x [] (some .rw) T).d = [(pE x [] T).d] ∧
    polF.emitNew (pA x []) .rw (pS x []).n = [(pS x []).n] ∧
    polF.c2CurCell (pA x []) (pS x [] [g]).n = [(pS x []).n] ∧
    polF.emitNew (pA x []) .rw (pS x [] [g]).n = [(pS x []).n] := by
  decide

/-! ## §4 EX1-EX5 -/

def polL1 : Policy := ⟨3, 1, .F, Catalog.plain⟩

/-- EX1: an entry or an added fact over the field limit: none (EA1 too). -/
theorem ex1 :
    polL1.c2CurCell (pA x [f, g]) (pS x [f, g]).n = [] ∧ polL1.emitNew (pA x [f, g]) .rw (pS x [f, g]).n = [] ∧
    polL1.c2CurCell (pA x []) (pS x [f, g]).n = [] ∧ polL1.emitNew (pA x []) .rw (pS x [f, g]).n = [] ∧
    polL1.emitNew (pA x [f, g]) .rw (pS x []).n = [] := by
  decide

/-- EX2: STATIC base, an added fact below the entry whose first counted accessor below the class is not a field: no
    primary, so no companion. Contrast: a field gives the primary and the companion. -/
theorem ex2 :
    polF.c2CurCell (pA .static [C]) (pS .static [C, el]).n = [] ∧
    polF.emitNew (pA .static [C]) .rw (pS .static [C, el]).n = [] ∧
    polF.c2CurCell (pA .static [C]) (pS .static [C, fp]).n = [(pS .static [C, fp]).n, (pE .static [C]).n] := by
  decide

/-- EX3: ZERO base: only the canonical zero start; an `[any]` entry has no ZERO base. -/
theorem ex3 :
    polF.c2CurCell (pE .zero [] ZERO) (pE .zero [] ZERO).n = [(pE .zero [] ZERO).n] ∧
    polF.emitNew (pE .zero [] ZERO) .rw (pE .zero [] ZERO).n = [(pE .zero [] ZERO).n] ∧
    polF.c2CurCell (pA .zero []) (pE .zero [] ZERO).n = [] ∧
    polF.emitNew (pA .zero []) .rw (pE .zero [] ZERO).n = [] := by
  decide

/-- A catalog with the group mark `9` that covers `T`. -/
def catG : Catalog := ⟨fun mark => mark == 9, fun required actual => actual == required || (required == 9 && actual == 1)⟩
def polG : Policy := ⟨3, 5, .F, catG⟩
def G : Mark := .conc 9

/-- EX4: a group-mark entry: the start takes the mark of the added fact (`boundMark`). -/
theorem ex4 :
    polG.c2CurCell (pA x [] none G) (pS x [] [] T).d = [(pS x [] [] T).d, (pS x []).n] ∧
    polG.emitNew (pA x [] none G) .rw (pS x [] [] T).d = [(pS x [] [] T).d] := by
  decide

/-- EX5: a B run and a must added fact: no must start. -/
theorem ex5 :
    polB.c2CurCell (pA x []) (pM x []).n = [] ∧ polB.emitNew (pA x []) .rw (pM x []).n = [] := by
  decide

/-! ## §7.4 The static carry (SC) -/

/-- Run 2 (B) with field limit 1, as E19. -/
def pol2L1 : Policy := ⟨2, 1, .B, Catalog.plain⟩

/-- SC1a: `S.p.[any](T)` D: CURRENT `S.p.*(T)/∅` D and the FLOW form; NEW (SC1) `S.p.*/∅` N. -/
theorem sc1a :
    pol2L1.c2CurCell (carryEntryCur (pA .static [C, fp] (some .rw) T)) (pA .static [C, fp] (some .rw) T).d =
      [(pS .static [C, fp] [] T).d, (pS .static [C, fp]).n] ∧
    pol2L1.emitNew (carryEntryNew (pA .static [C, fp] (some .rw) T)) .rw (pA .static [C, fp] (some .rw) T).d =
      [(pS .static [C, fp]).n] := by
  decide

/-- SC1b: `S.p.$(T)` D: CURRENT `S.p.$(T)` D; NEW `S.p.$` N. SC1c: a FLOW fact: the same in both. -/
theorem sc1b_sc1c :
    pol2L1.c2CurCell (carryEntryCur (pE .static [C, fp] T)) (pE .static [C, fp] T).d = [(pE .static [C, fp] T).d] ∧
    pol2L1.emitNew (carryEntryNew (pE .static [C, fp] T)) .rw (pE .static [C, fp] T).d = [(pE .static [C, fp]).n] ∧
    pol2L1.c2CurCell (carryEntryCur (pS .static [C, fp])) (pS .static [C, fp]).d = [(pE .static [C, fp]).n] ∧
    pol2L1.emitNew (carryEntryNew (pS .static [C, fp])) .rw (pS .static [C, fp]).d = [(pE .static [C, fp]).n] := by
  decide

/-- SC-C2: C5 route 3 (`staticCarry`) admits `S.p.*/∅` by the EXACT image and rejects the concrete `S.p.*(T)/∅` (the
    run-2 STAR/STAR clause needs `1 < 1`). -/
theorem sc_c2 :
    pol2L1.canStoreInitial (guidancePattern (pS .static [C, fp])) (pS .static [C, fp]) = true ∧
    pol2L1.canStoreInitial (guidancePattern (pS .static [C, fp] [] T)) (pS .static [C, fp] [] T) = false := by
  decide

/-! ## §5.1 NZE6c, §9 E16: C2 cells named there -/

/-- NZE6c: the STAR added fact `r.*/∅` D above the entry `z.g.[any]`: CURRENT none, which misses the common region
    `z.g` (C2K; the gap EA-S5). NEW, for this input: the EA1 start `z.*/∅` N (§4.4). From `r.[any]` D: `z.g.*/∅` N in
    both. NEW has no `r.*/∅` D input (NZ-R1): the same code gives `r.$(T)` D,
    which has no location in `z.g` (`nze6c_new`). -/
theorem nze6c :
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pS z []).d = [] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pS z []).d = [(pS z []).n] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pA z [] (some .rw)).d = [(pS z [g]).n] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pA z [] (some .rw)).d = [(pS z [g]).n] := by
  decide

/-- NZE6c, NEW: the same code gives the caller `r.$(T)` D (NZE8: the TAINT row `x.*(T)/∅ → ret.$(T)` D is not
    re-keyed); at `n(r);` a `$` added fact above the entry `z.g.[any]` gets no start (EA1e), CURRENT and NEW: the `$`
    fact holds the root of `r` only, which is not in the region `z.g` (C2K holds). -/
theorem nze6c_new :
    callNew ctxTaintStar .current (callM p r) (pS p [] [] T).d (row (pS x [] [] T) (pE ret [] T).d) =
      [(pE r [] T).d] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pE z [] T).d = [] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pE z [] T).d = [] := by
  decide

/-- E16 (and E1, last row): `b.f.[any-taint]/∅` N below the entry `x.[any]`: the STAR start `x.f.*/∅` and `x.$`, no
    must start; at `k(s);` the `[any]` added fact gives `x.*/∅`, the must added fact the must start. -/
theorem e16_c2 :
    polF.c2Cur [pair (pA x []) (pS ret []) .rw] (pM x [f]).n = [(pS x [f]).n, (pE x []).n] ∧
    polF.c2New [pair (pA x []) (pS ret []) .rw] (pM x [f]).n = [(pS x [f]).n, (pE x []).n] ∧
    polF.c2New [pair (pA x []) (pS ret []) .rw] (pA x [] (some .rw)).d = [(pS x []).n] ∧
    polF.c2New [pair (pA x []) (pS ret []) .rw] (pM x []).n = [(pM x []).n] := by
  decide

/-! ## §2.1 Call kind: CA1-CA20 (`y = w(x);`: callee formal `a`, result `ret`) -/

def roRow : Row := row (pS a []) (pA ret [] (some .ro)).d
def woCutRow : Row := row (pS a []) (pA ret [f] (some .wo)).d

/-- CA1: `x.*/∅` N at `a`, `ro` row: `y.[ro-any]`. -/
theorem ca1 :
    callCur ctxF .current (callW x y) (pS x []).n roRow = [(pA y []).d] ∧
    callNew ctxF .current (callW x y) (pS x []).n roRow = [(pA y [] (some .ro)).d] := by
  decide

/-- CA2: `x.*/{g}` N: `{g} ⊄ ∅`: `y.[rw-any]`. -/
theorem ca2 : callNew ctxF .current (callW x y) (pS x [] [g]).n roRow = [(pA y [] (some .rw)).d] := by decide

/-- The view of CA3: the F record `a.[any-taint]/∅ → ret.f.[any-taint]/∅` N read in B: `ret.f.*/∅ → a.[wo-any]` D. -/
def ca3View : Row := row (pS ret [f]) (pA a [] (some .wo)).d

/-- CA3: B, `y.*/∅` N above the view premise `ret.f.*/∅` (`SAVED_OPPOSITE`): `x.[rw-any]`. -/
theorem ca3 :
    viewNew .F (pM a []) (pM ret [f]).n = some ca3View ∧
    callCur ctxB .savedOpposite (callW x y) (pS y []).n ca3View = [(pA x []).d] ∧
    callNew ctxB .savedOpposite (callW x y) (pS y []).n ca3View = [(pA x [] (some .rw)).d] := by
  decide

/-- CA4: `t.[ro-any]` at `a`: `y.[ro-any]`. CA5: `t.[rw-any]`, `t.[wo-any]`: `y.[rw-any]`. -/
theorem ca4_ca5 :
    callNew ctxF .current (callW t y) (pA t [] (some .ro)).d roRow = [(pA y [] (some .ro)).d] ∧
    callNew ctxF .current (callW t y) (pA t [] (some .rw)).d roRow = [(pA y [] (some .rw)).d] ∧
    callNew ctxF .current (callW t y) (pA t [] (some .wo)).d roRow = [(pA y [] (some .rw)).d] := by
  decide

/-- CA6: `p.f.*/∅` N below `a`: `y.[rw-any]`. -/
theorem ca6 : callNew ctxF .current (callW p y) (pS p [f]).n roRow = [(pA y [] (some .rw)).d] := by decide

/-- CA7 (at), CA8 (below), CA9 (`b.f.[wo-any]` below): `y.f.[wo-any]`. -/
theorem ca7_ca8_ca9 :
    callCur ctxF .current (callW x y) (pS x []).n woCutRow = [(pA y [f]).d] ∧
    callNew ctxF .current (callW x y) (pS x []).n woCutRow = [(pA y [f] (some .wo)).d] ∧
    callNew ctxF .current (callW p y) (pS p [f]).n woCutRow = [(pA y [f] (some .wo)).d] ∧
    callNew ctxF .current (callW b y) (pA b [f] (some .wo)).d woCutRow = [(pA y [f] (some .wo)).d] := by
  decide

/-- CA10: an `rw` row: `y.[rw-any]` for `x.*/∅` N and for `x.[ro-any]`. -/
theorem ca10 :
    callNew ctxF .current (callW x y) (pS x []).n (row (pS a []) (pA ret [] (some .rw)).d) = [(pA y [] (some .rw)).d] ∧
    callNew ctxF .current (callW x y) (pA x [] (some .ro)).d (row (pS a []) (pA ret [] (some .rw)).d) =
      [(pA y [] (some .rw)).d] := by
  decide

/-- CA11: a STAR row: `y.*/excl` N, no kind. -/
theorem ca11 :
    callCur ctxF .current (callW x y) (pS x [] [g]).n (row (pS a []) (pS ret []).n) = [(pS y [] [g]).n] ∧
    callNew ctxF .current (callW x y) (pS x [] [g]).n (row (pS a []) (pS ret []).n) = [(pS y [] [g]).n] := by
  decide

/-- CA12: `a.[any-taint]/{g}` N at `x`, `ro` row: no key rule (K2), `r.[rw-any]`. -/
theorem ca12 :
    callCur ctxF .current (callM a r) (pM a [] [g]).n (row (pS x []) (pA ret [] (some .ro)).d) = [(pA r []).d] ∧
    callNew ctxF .current (callM a r) (pM a [] [g]).n (row (pS x []) (pA ret [] (some .ro)).d) =
      [(pA r [] (some .rw)).d] := by
  decide

/-- CA13: the row of `a.*` is `rw`; the STAR caller fact does not read the deeper start `a.r.*`. -/
theorem ca13 :
    callNew ctxF .current (callW x y) (pS x []).n (row (pS a []) (pA ret [] (some .rw)).d) = [(pA y [] (some .rw)).d] ∧
    callNew ctxF .current (callW x y) (pS x []).n (row (pS a [fr]) (pS ret [] [g]).n) = [] := by
  decide

/-- CA15 (at), CA16 (below): a FLOW `$/∅` caller fact of the FLOW `$` start `p.$`: `y.f.[wo-any]`. CA19: `x.$/{h}`:
    the exclusion is lost, `y.f.[rw-any]`. -/
theorem ca15_ca16_ca19 :
    callCur ctxFlowDollar .current (callW x y) (pE x []).n woCutRow = [(pA y [f]).d] ∧
    callNew ctxFlowDollar .current (callW x y) (pE x []).n woCutRow = [(pA y [f] (some .wo)).d] ∧
    callNew ctxFlowDollar .current (callW q y) (pE q [f]).n woCutRow = [(pA y [f] (some .wo)).d] ∧
    callNew ctxFlowDollar .current (callW x y) (pE x [] .STAR [h]).n woCutRow = [(pA y [f] (some .rw)).d] := by
  decide

/-- CA17: `x.$(T)` D of the STAR start `p.*(T)`: one premise location, `y.f.[rw-any](T)`. -/
theorem ca17 :
    callCur ctxTaintStar .current (callW x y) (pE x [] T).d (row (pS a [] [] T) (pA ret [f] (some .wo) T).d) =
      [(pA y [f] none T).d] ∧
    callNew ctxTaintStar .current (callW x y) (pE x [] T).d (row (pS a [] [] T) (pA ret [f] (some .wo) T).d) =
      [(pA y [f] (some .rw) T).d] := by
  decide

/-- CA18: `x.$/∅` N of the FLOW `$` start `p.$`, `ro` row: `y.[ro-any]` (LX). -/
theorem ca18 : callNew ctxFlowDollar .current (callW x y) (pE x []).n roRow = [(pA y [] (some .ro)).d] := by decide

/-- CA18': `x.$(T)` of the TAINT `$` start `p.$(T)`, `ro` row: `y.[rw-any](T)`. CA20: the `wo` cut row:
    `y.f.[wo-any](T)` (`exact_into`). -/
theorem ca18'_ca20 :
    callNew ctxTaintDollar .current (callW x y) (pE x [] T).d (row (pS a [] [] T) (pA ret [] (some .ro) T).d) =
      [(pA y [] (some .rw) T).d] ∧
    callNew ctxTaintDollar .current (callW x y) (pE x [] T).d (row (pS a [] [] T) (pA ret [f] (some .wo) T).d) =
      [(pA y [f] (some .wo) T).d] := by
  decide

/-- MV1-MV4 (§2.1, `moveKind`): an `[any]` caller fact through a STAR-target row keeps its kind at `src` with no row
    exclusion (MV1 `ro`, MV2 `wo`), below `src` (MV3), and through a move below a field (MV4). CURRENT: `[any]` D. -/
theorem mv1_mv4 :
    callCur ctxF .current (callW x y) (pA x [] (some .ro)).d (row (pS a []) (pS ret []).n) = [(pA y []).d] ∧
    callNew ctxF .current (callW x y) (pA x [] (some .ro)).d (row (pS a []) (pS ret []).n) =
      [(pA y [] (some .ro)).d] ∧
    callNew ctxF .current (callW x y) (pA x [] (some .wo)).d (row (pS a []) (pS ret []).n) =
      [(pA y [] (some .wo)).d] ∧
    callNew ctxF .current (callW x y) (pA x [f] (some .ro)).d (row (pS a []) (pS ret []).n) =
      [(pA y [f] (some .ro)).d] ∧
    callNew ctxF .current (callW x y) (pA x [] (some .ro)).d (row (pS a []) (pS ret [h]).n) =
      [(pA y [h] (some .ro)).d] := by
  decide

/-- MV5-MV7: a row exclusion at `src` gives `rw` (MV5); the excluded field gives no result (MV6, CURRENT); above
    `src` `ro` stays and `wo` does not (MV7). -/
theorem mv5_mv7 :
    callNew ctxF .current (callW x y) (pA x [] (some .ro)).d (row (pS a []) (pS ret [] [g]).n) =
      [(pA y [] (some .rw)).d] ∧
    callNew ctxF .current (callW x y) (pA x [] (some .wo)).d (row (pS a []) (pS ret [] [g]).n) =
      [(pA y [] (some .rw)).d] ∧
    callNew ctxF .current (callW x y) (pA x [g] (some .ro)).d (row (pS a []) (pS ret [] [g]).n) = [] ∧
    callNew ctxF .current (callW x y) (pA x [] (some .ro)).d (row (pS a [f]) (pS ret []).n) =
      [(pA y [] (some .ro)).d] ∧
    callNew ctxF .current (callW x y) (pA x [] (some .wo)).d (row (pS a [f]) (pS ret []).n) =
      [(pA y [] (some .rw)).d] := by
  decide

/-- MV8: a TAINT D STAR row keeps its identity in a restricted run (`ro`), not in run 1 (`rw`, K.2). MV9: a STAR caller
    fact above the premise of a saved record read in the other direction: `ro` (`cover_above`). A FLOW D STAR row in
    run 1 claims nothing: `rw` (a restricted run has none, NZ-R1). -/
theorem mv8_mv9 :
    callNew ctxF .current (callW x y) (pA x [] (some .ro) T).d (row (pS a [] [] T) (pS ret [] [] T).d) =
      [(pA y [] (some .ro) T).d] ∧
    callNew ctxRun1 .current (callW x y) (pA x [] (some .ro) T).d (row (pS a [] [] T) (pS ret [] [] T).d) =
      [(pA y [] (some .rw) T).d] ∧
    callCur ctxF .savedOpposite (callW x y) (pS x []).n (row (pS a [f]) (pS ret []).n) = [(pA y []).d] ∧
    callNew ctxF .savedOpposite (callW x y) (pS x []).n (row (pS a [f]) (pS ret []).n) = [(pA y [] (some .ro)).d] ∧
    callNew ctxRun1 .current (callW x y) (pA x [] (some .ro)).d (row (pS a []) (pS ret []).d) =
      [(pA y [] (some .rw)).d] := by
  decide

/-! ## §2.2 CA14 -/

def ca14Row : Row := row (pS a [] [] T) (pS ret [] [] T).d

/-- CA14, CA14': `below` keeps the must tail of the caller fact at a STAR target and `normalize` keeps a concrete-mark
    must fact in D (`Reference.kt:376`, LD1 is FLOW only), so the result is `r.[any-taint](T)/∅` D (with `/{g}`:
    `r.[any-taint](T)/{g}` D; run 1: `/∅` D by the cover), a must fact with no kind (MD8), in CURRENT and in NEW. -/
theorem ca14 :
    callCur ctxF .current (callW x r) (pM x [] [] T).n ca14Row = [(pM r [] [] T).d] ∧
    callNew ctxF .current (callW x r) (pM x [] [] T).n ca14Row = [(pM r [] [] T).d] ∧
    callNew ctxF .current (callW x r) (pM x [] [g] T).n ca14Row = [(pM r [] [g] T).d] ∧
    callNew ctxRun1 .current (callW x r) (pM x [] [] T).n ca14Row = [(pM r [] [] T).d] ∧
    callNew ctxRun1 .current (callW x r) (pM x [] [g] T).n ca14Row = [(pM r [] [] T).d] := by
  decide

/-- CA14b: an `[ro-any](T)` caller fact through the D row of the TAINT STAR start: restricted `r.[ro-any](T)`
    (`moveKind`), run 1 `r.[rw-any](T)`. CA14c: after the CL10 cleaner in `w`, the must fact gives
    `r.[any-taint](T)/{f}` D through `a.*(T)/∅ → ret.*(T)/{f}` D and `r.f.[rw-any](T)` D through the residual row. -/
theorem ca14b_ca14c :
    callCur ctxF .current (callW x r) (pA x [] (some .ro) T).d ca14Row = [(pA r [] none T).d] ∧
    callNew ctxF .current (callW x r) (pA x [] (some .ro) T).d ca14Row = [(pA r [] (some .ro) T).d] ∧
    callNew ctxRun1 .current (callW x r) (pA x [] (some .ro) T).d ca14Row = [(pA r [] (some .rw) T).d] ∧
    callNew ctxF .current (callW x r) (pM x [] [] T).n (row (pS a [] [] T) (pS ret [] [f] T).d) =
      [(pM r [] [f] T).d] ∧
    callNew ctxF .current (callW x r) (pM x [] [] T).n (row (pS a [] [] T) (pA ret [f] (some .rw) T).d) =
      [(pA r [f] (some .rw) T).d] := by
  decide

/-! ## §2.3 The key rule: K1-K13 (`r = m(a);`: callee formal `x`) -/

def kRow : Row := row (pS x []) (pA ret [] (some .ro)).d

/-- K1: at, `∅ ⊆ ∅`: the produced fact `r.[any-taint]/∅` N. K2: `{g}`: `r.[rw-any]` D. -/
theorem k1_k2 :
    callCur ctxF .current (callM a r) (pM a []).n kRow = [(pA r []).d] ∧
    callNew ctxF .current (callM a r) (pM a []).n kRow = [(pM r []).n] ∧
    callNew ctxF .current (callM a r) (pM a [] [g]).n kRow = [(pA r [] (some .rw)).d] := by
  decide

/-- K3: above `x.f`, `f ∉ {g}`: produced. K4: `f ∈ {f}`: no read. -/
theorem k3_k4 :
    callCur ctxF .current (callM a r) (pM a [] [g]).n (row (pS x [f]) (pA ret [] (some .ro)).d) = [(pA r []).d] ∧
    callNew ctxF .current (callM a r) (pM a [] [g]).n (row (pS x [f]) (pA ret [] (some .ro)).d) = [(pM r []).n] ∧
    callCur ctxF .current (callM a r) (pM a [] [f]).n (row (pS x [f]) (pA ret [] (some .ro)).d) = [] ∧
    callNew ctxF .current (callM a r) (pM a [] [f]).n (row (pS x [f]) (pA ret [] (some .ro)).d) = [] := by
  decide

/-- K5: below (overlap): `r.[rw-any]` D. -/
theorem k5 : callNew ctxF .current (callM p r) (pM p [f]).n kRow = [(pA r [] (some .rw)).d] := by decide

/-- K6: run 1: no key rule; the must fact `r.[rw-any]` D, the STAR fact `r.[ro-any]`. -/
theorem k6 :
    callNew ctxRun1 .current (callM a r) (pM a []).n kRow = [(pA r [] (some .rw)).d] ∧
    callNew ctxRun1 .current (callM a r) (pS a []).n kRow = [(pA r [] (some .ro)).d] := by
  decide

/-- K7: a D TAINT must caller fact on the FLOW row: no produce, `r.[rw-any](T)` D. -/
theorem k7 :
    callCur ctxF .current (callM a r) (pM a [] [] T).d kRow = [(pA r [] none T).d] ∧
    callNew ctxF .current (callM a r) (pM a [] [] T).d kRow = [(pA r [] (some .rw) T).d] := by
  decide

/-- K8: a `wo` row: not `ro`, `r.f.[rw-any]` D. -/
theorem k8 :
    callNew ctxF .current (callM a r) (pM a []).n (row (pS x []) (pA ret [f] (some .wo)).d) =
      [(pA r [f] (some .rw)).d] := by
  decide

/-- K9: the row restricted by the exit `ret.*(T)/{h}` keeps `ro` (§5), and the key rule fires. -/
theorem k9 :
    restrictNew Catalog.plain (pA ret [] (some .ro)).d (pS ret [] [h] T) = some (pA ret [] (some .ro)).d ∧
    callNew ctxF .current (callM a r) (pM a []).n (row (pS x []) (pA ret [] (some .ro)).d) = [(pM r []).n] := by
  decide

/-- K10: not a must added fact: `y.[ro-any]` (`cover_at`); `x.[wo-any]` under an `ro` row: `y.[rw-any]`. -/
theorem k10 :
    callNew ctxF .current (callM x y) (pS x []).n kRow = [(pA y [] (some .ro)).d] ∧
    callNew ctxF .current (callM x y) (pA x [] (some .wo)).d kRow = [(pA y [] (some .rw)).d] := by
  decide

/-- K11: a STAR N row: `r.[any-taint]/∅` N. K12: the row of the must start: the same. -/
theorem k11_k12 :
    callNew ctxF .current (callM a r) (pM a []).n (row (pS x []) (pS ret []).n) = [(pM r []).n] ∧
    callNew ctxF .current (callM a r) (pM a []).n (row (pM x []) (pM ret []).n) = [(pM r []).n] := by
  decide

/-- K13: B, `y.*/∅` N at `ret`, the B row `ret.*/∅ → a.[ro-any]` D: `x.[ro-any]`. -/
theorem k13 :
    callNew ctxB .current (callW x y) (pS y []).n (row (pS ret []) (pA a [] (some .ro)).d) =
      [(pA x [] (some .ro)).d] := by
  decide

/-! ## §2.4 Record views: RV1, RV2 (and E15) -/

/-- RV1 (E15): the view `ret.*/∅ → a.[wo-any]` D; `y = w(x);` in B: `x.[wo-any]`. -/
theorem rv1 :
    viewNew .F (pM a []) (pM ret []).n = some (row (pS ret []) (pA a [] (some .wo)).d) ∧
    callCur ctxB .savedOpposite (callW x y) (pS y []).n (row (pS ret []) (pA a [] (some .wo)).d) = [(pA x []).d] ∧
    callNew ctxB .savedOpposite (callW x y) (pS y []).n (row (pS ret []) (pA a [] (some .wo)).d) =
      [(pA x [] (some .wo)).d] := by
  decide

/-- RV2: the TAINT record `a.[any-taint](U)/∅ → ret.[any-taint](T)/∅` N: the view `ret.*(T)/∅ → a.[wo-any](U)` D;
    `y.*(T)` D gives `x.[wo-any](U)`. -/
theorem rv2 :
    viewNew .F (pM a [] [] U) (pM ret [] [] T).n = some (row (pS ret [] [] T) (pA a [] (some .wo) U).d) ∧
    callCur ctxB .savedOpposite (callW x y) (pS y [] [] T).d (row (pS ret [] [] T) (pA a [] (some .wo) U).d) =
      [(pA x [] none U).d] ∧
    callNew ctxB .savedOpposite (callW x y) (pS y [] [] T).d (row (pS ret [] [] T) (pA a [] (some .wo) U).d) =
      [(pA x [] (some .wo) U).d] := by
  decide

/-! ## §9 Principal examples: the call rows -/

/-- E1, `r = m(a);` with `a.[any-taint]/∅` N: the must start row and the STAR row: `r.[any-taint]/∅` N twice (K1, K12). -/
theorem e1_call_empty :
    callCur ctxF .current (callM a r) (pM a []).n (row (pM x []) (pM ret []).n) = [(pM r []).n] ∧
    callCur ctxF .current (callM a r) (pM a []).n kRow = [(pA r []).d] ∧
    callNew ctxF .current (callM a r) (pM a []).n kRow = [(pM r []).n] := by
  decide

/-- E1, `a.[any-taint]/{g}` N: `r.[any-taint]/∅` N + `r.[rw-any]` D (K2); `a.[any-taint]/{f}` N: `r.[rw-any]` D. -/
theorem e1_call_excl :
    callNew ctxF .current (callM a r) (pM a [] [g]).n (row (pM x [] [g]) (pM ret []).n) = [(pM r []).n] ∧
    callNew ctxF .current (callM a r) (pM a [] [g]).n kRow = [(pA r [] (some .rw)).d] ∧
    callNew ctxF .current (callM a r) (pM a [] [f]).n kRow = [(pA r [] (some .rw)).d] := by
  decide

/-- E1, `a.f.[any-taint]/∅` N below the entry: `r.[any-taint]/∅` N (K11) + the overlap reply `r.[rw-any]` D (K5). -/
theorem e1_call_below :
    callNew ctxF .current (callM a r) (pM a [f]).n (row (pS x [f]) (pS ret []).n) = [(pM r []).n] ∧
    callCur ctxF .current (callM a r) (pM a [f]).n kRow = [(pA r []).d] ∧
    callNew ctxF .current (callM a r) (pM a [f]).n kRow = [(pA r [] (some .rw)).d] := by
  decide

/-- E2: the cuts at field limit 1 (CT1 `wo`, CT7 `rw`), then `m(a, b);` with `a.[any-taint]/∅` N: `b.f.[rw-any]` D
    from both rows (K8). -/
theorem e2 :
    limitNew 1 (pS x []) false (pS y [f, g]).n = (pA y [f] (some .wo)).d ∧
    limitNew 1 (pM x []) false (pM y [f, g]).n = (pA y [f] (some .rw)).d ∧
    callCur ctxF .current [(x, a), (y, b)] (pM a []).n (row (pS x []) (pA y [f] (some .wo)).d) = [(pA b [f]).d] ∧
    callNew ctxF .current [(x, a), (y, b)] (pM a []).n (row (pS x []) (pA y [f] (some .wo)).d) =
      [(pA b [f] (some .rw)).d] ∧
    callNew ctxF .current [(x, a), (y, b)] (pM a []).n (row (pM x []) (pA y [f] (some .rw)).d) =
      [(pA b [f] (some .rw)).d] := by
  decide

/-- E4: the must row `x.[any-taint]/∅ → ret.[any-taint]/{g}` N and the `rw` STAR row: no produce. With a wrong `ro`
    row the key rule would produce `r.[any-taint]/∅` N (the vector of the row). -/
theorem e4 :
    callNew ctxF .current (callM a r) (pM a []).n (row (pM x []) (pM ret [] [g]).n) = [(pM r [] [g]).n] ∧
    callNew ctxF .current (callM a r) (pM a []).n (row (pS x []) (pA ret [] (some .rw)).d) =
      [(pA r [] (some .rw)).d] ∧
    callNew ctxF .current (callM a r) (pM a []).n kRow = [(pM r []).n] := by
  decide

/-- E11: `r.[any-taint]/{g}` N + `r.g.[any-taint]/{[*]}` N + `r.[rw-any]` D. -/
theorem e11 :
    callNew ctxF .current (callM a r) (pM a []).n (row (pM x []) (pM ret [] [g]).n) = [(pM r [] [g]).n] ∧
    callNew ctxF .current (callM a r) (pM a []).n (row (pM x []) (pM ret [g] [el]).n) = [(pM r [g] [el]).n] ∧
    callNew ctxF .current (callM a r) (pM a []).n (row (pS x []) (pA ret [] (some .rw)).d) =
      [(pA r [] (some .rw)).d] := by
  decide

/-- E12: `r1 = m1(a);` `r1.[any-taint]/∅` N + `r1.[rw-any]` D; `r2 = m2(a);` `r2.[rw-any]` D. -/
theorem e12 :
    callNew ctxF .current (callM a r) (pM a [] [g]).n (row (pM x [] [g]) (pM ret []).n) = [(pM r []).n] ∧
    callNew ctxF .current (callM a r) (pM a [] [g]).n kRow = [(pA r [] (some .rw)).d] := by
  decide

/-- E13: the added fact above the STAR premise `x.f.*`: the must start result and the produced fact are one fact
    (SB2); with `{f}` no read (K4). -/
theorem e13 :
    dedup (callNew ctxF .current (callM a r) (pM a [] [g]).n (row (pM x [] [g]) (pM ret []).n) ++
      callNew ctxF .current (callM a r) (pM a [] [g]).n (row (pS x [f]) (pA ret [] (some .ro)).d)) = [(pM r []).n] ∧
    callCur ctxF .current (callM a r) (pM a [] [g]).n (row (pS x [f]) (pA ret [] (some .ro)).d) = [(pA r []).d] := by
  decide

/-- E16: `s = m2(b);` with `b.f.[any-taint]/∅` N and the row `x.f.* → ret.[ro-any]` D: the K1 form at `x.f`. -/
theorem e16_call :
    callCur ctxF .current (callM b s) (pM b [f]).n (row (pS x [f]) (pA ret [] (some .ro)).d) = [(pA s []).d] ∧
    callNew ctxF .current (callM b s) (pM b [f]).n (row (pS x [f]) (pA ret [] (some .ro)).d) = [(pM s []).n] := by
  decide

/-! ## §5 The restriction cells -/

/-- The exit columns, exit path `ret.f`: `$`, `[ro-any]`, `[wo-any]`, `[rw-any]`, `*/∅`, `*/{h}` (concrete mark). -/
def exitsF : List Pat :=
  [pE ret [f] T, pA ret [f] (some .ro), pA ret [f] (some .wo), pA ret [f] (some .rw), pS ret [f], pS ret [f] [h] T]

def restrictRow (concl : Fact) : List (Option Fact) := exitsF.map (restrictNew Catalog.plain concl)

/-- At: `$` at a `$` exit, no kind; the kind kept at every other exit. -/
theorem cells_at :
    ([Kind.ro, .wo, .rw].map fun kind => restrictRow (pA ret [f] (some kind)).d) =
      [Kind.ro, .wo, .rw].map fun kind => some (pE ret [f]).d :: List.replicate 5 (some (pA ret [f] (some kind)).d) := by
  decide

/-- Above: `$` at a `$` exit; `ro → ro`, `wo`, `rw` → `rw` at every other exit. -/
theorem cells_above :
    restrictRow (pA ret [] (some .ro)).d = some (pE ret [f]).d :: List.replicate 5 (some (pA ret [f] (some .ro)).d) ∧
    restrictRow (pA ret [] (some .wo)).d = some (pE ret [f]).d :: List.replicate 5 (some (pA ret [f] (some .rw)).d) ∧
    restrictRow (pA ret [] (some .rw)).d = some (pE ret [f]).d :: List.replicate 5 (some (pA ret [f] (some .rw)).d) := by
  decide

/-- Below, the exit admits the rest: none at a `$` exit; kept with its kind otherwise. -/
theorem cells_below :
    ([Kind.ro, .wo, .rw].map fun kind => restrictRow (pA ret [f, g] (some kind)).d) =
      [Kind.ro, .wo, .rw].map fun kind => none :: List.replicate 5 (some (pA ret [f, g] (some kind)).d) := by
  decide

/-- Below, a STAR exit with a concrete mark that excludes the rest: none; a FLOW STAR exit loses its exclusion (NZ2):
    kept. Apart, or marks that do not meet: none. -/
theorem cells_none :
    restrictNew Catalog.plain (pA ret [f, h] (some .ro)).d (pS ret [f] [h] T) = none ∧
    restrictNew Catalog.plain (pA ret [f, h] (some .ro)).d (pS ret [f] [h]) = some (pA ret [f, h] (some .ro)).d ∧
    restrictRow (pA ret [g] (some .ro)).d = List.replicate 6 none ∧
    restrictNew Catalog.plain (pA ret [f] (some .ro) U).d (pS ret [f] [] T) = none := by
  decide

/-- RF1: F, the consumer row `a.*/∅ → ret.[rw-any]` D under the pair (`a.[wo-any]`, `ret.*/∅`): kept, `rw`. RF2: B,
    `ret.*/∅ → a.[rw-any]` D under (`ret.[ro-any]`, `a.[any]`): kept, `rw`. The pair kind is not read. -/
theorem rf1_rf2 :
    polF.publishNew [pair (pA a []) (pS ret []) .wo] (row (pS a []) (pA ret [] (some .rw)).d) =
      [row (pS a []) (pA ret [] (some .rw)).d] ∧
    polB.publishNew [pair (pA ret []) (pA a []) .ro] (row (pS ret []) (pA a [] (some .rw)).d) =
      [row (pS ret []) (pA a [] (some .rw)).d] := by
  decide

/-! ## §5.1 NZ1-NZ6, LX1-LX7, NZE1-NZE8 -/

/-- NZ1, NZ1b, NZ1c, NZ1': the FLOW `$` premise and a FLOW `$` conclusion get `*`; the kind is kept. -/
theorem nz1_rows :
    nz1 (row (pE x []) (pA ret [f] (some .wo)).d) = row (pS x []) (pA ret [f] (some .wo)).d ∧
    nz1 (row (pE x []) (pA ret [f] (some .rw)).d) = row (pS x []) (pA ret [f] (some .rw)).d ∧
    nz1 (row (pE x []) (pA ret [] (some .ro)).d) = row (pS x []) (pA ret [] (some .ro)).d ∧
    nz1 (row (pE x []) (pE ret []).n) = row (pS x []) (pS ret []).n ∧
    nz1 (row (pE x [] T) (pA ret [f] (some .wo) T).d) = row (pE x [] T) (pA ret [f] (some .wo) T).d := by
  decide

/-- NZ2, NZ3a-NZ3f: the restriction of one leaf. -/
theorem nz2_nz3 :
    restrictNew Catalog.plain (pA ret [g] (some .ro)).d (pS ret []) = some (pA ret [g] (some .ro)).d ∧
    restrictNew Catalog.plain (pA ret [] (some .ro)).d (pS ret []) = some (pA ret [] (some .ro)).d ∧
    restrictNew Catalog.plain (pA ret [] (some .ro)).d (pS ret [g]) = some (pA ret [g] (some .ro)).d ∧
    restrictNew Catalog.plain (pA ret [] (some .wo)).d (pS ret [g]) = some (pA ret [g] (some .rw)).d ∧
    restrictNew Catalog.plain (pA ret [f] (some .wo)).d (pS ret []) = some (pA ret [f] (some .wo)).d ∧
    restrictNew Catalog.plain (pA ret [f] (some .ro) T).d (pS ret [] [f] T) = none ∧
    restrictNew Catalog.plain (pA ret [] (some .rw)).d (pE ret [] T) = some (pE ret []).d := by
  decide

/-- NZ4: a FLOW `$` conclusion becomes `*/∅`; a TAINT `$` stays (NZE8). -/
theorem nz4_rows : nz4 (pE ret []).d = (pS ret []).d ∧ nz4 (pE ret [] T).d = (pE ret [] T).d := by decide

/-- NZ5: two leaves at two positions: both kept, kinds kept. -/
theorem nz5 :
    insertNew false (insertNew false [] (row (pS x []) (pA ret [g] (some .ro)).d)) (row (pS x []) (pA ret [h] (some .ro)).d) =
      [row (pS x []) (pA ret [g] (some .ro)).d, row (pS x []) (pA ret [h] (some .ro)).d] := by
  decide

/-- NZ6a: an equal position: `ro ⊔ wo = rw`. NZ6b (round 40): a row below an `ro` row: both rows stay. -/
theorem nz6 :
    insertNew false [row (pS x []) (pA ret [] (some .ro)).d] (row (pS x []) (pA ret [] (some .wo)).d) =
      [row (pS x []) (pA ret [] (some .rw)).d] ∧
    insertCur [row (pS x []) (pA ret [] (some .ro)).d] (row (pS x []) (pA ret [] (some .wo)).d) =
      [row (pS x []) (pA ret []).d] ∧
    insertNew false [row (pS x []) (pA ret [] (some .ro)).d] (row (pS x []) (pA ret [f] (some .ro)).d) =
      [row (pS x []) (pA ret [] (some .ro)).d, row (pS x []) (pA ret [f] (some .ro)).d] := by
  decide

/-- LX1, LX2, LX6: the cut at field limit 1 under a `$` start (the CT rows): `wo` for `$/∅` and for a TAINT `$` start
    (LX6: `c.g.$(markT)`; a TAINT `$` fact has no exclusion, `normalize` `Reference.kt:380`, `below` `:281`), `rw`
    where `{h}` is lost. -/
theorem lx_cuts :
    limitNew 1 (pE x []) false (pE ret [f, g]).n = (pA ret [f] (some .wo)).d ∧
    limitNew 1 (pE x []) false (pE ret [f, g] .STAR [h]).n = (pA ret [f] (some .rw)).d ∧
    limitNew 1 (pE x [] T) false (pE ret [f, g] T).n = (pA ret [f] (some .wo) T).d := by
  decide

/-- LX3, LX4, LX5, LX7: `ret = w(c);` in the FLOW `$` start `x.$`. -/
theorem lx_calls :
    callNew ctxFlowDollar .current [(a, c), (ret, ret)] (pE c []).n woCutRow = [(pA ret [f] (some .wo)).d] ∧
    callNew ctxFlowDollar .current [(a, c), (ret, ret)] (pE c [] .STAR [h]).n woCutRow = [(pA ret [f] (some .rw)).d] ∧
    callNew ctxFlowDollar .current [(a, c), (ret, ret)] (pE c []).n (row (pS a [] [g]) (pA ret [f] (some .wo)).d) =
      [(pA ret [f] (some .rw)).d] ∧
    callNew ctxFlowDollar .current [(a, c), (ret, ret)] (pE c []).n roRow = [(pA ret [] (some .ro)).d] := by
  decide

/-- NZE1, NZE2, NZE4, NZE5: NZ1. -/
theorem nze_nz1 :
    nz1 (row (pE x []) (pE ret []).n) = row (pS x []) (pS ret []).n ∧
    nz1 (row (pE x []) (pE ret [] .STAR [f]).n) = row (pS x []) (pS ret [] [f]).n ∧
    nz1 (row (pE x []) (pA ret [f] (some .wo)).d) = row (pS x []) (pA ret [f] (some .wo)).d ∧
    nz1 (row (pE x []) (pA ret [f] (some .rw)).d) = row (pS x []) (pA ret [f] (some .rw)).d := by
  decide

/-- NZE6, NZE7 (NZ4 at and above a `$` exit), NZE8 (a TAINT row: no NZ4). -/
theorem nze6_nze8 :
    ((restrictConclusionOnly Catalog.plain (pA ret []).d (pE ret [] T)).map nz4) = some (pS ret []).d ∧
    ((restrictConclusionOnly Catalog.plain (pA ret []).d (pE ret [g] T)).map nz4) = some (pS ret [g]).d ∧
    ((restrictConclusionOnly Catalog.plain (pA ret [] none T).d (pE ret [] T)).map nz4) = some (pE ret [] T).d := by
  decide

/-- The NZE readers at a call: NZE1 (`p.f.*/∅` N below the premise: `r.f.*/∅` N; the `x.$` premise would not read it),
    NZE4 (`y.f.[wo-any]`), NZE5 (`y.f.[rw-any]`). -/
theorem nze_readers :
    callCur ctxF .current (callM p r) (pS p [f]).n (row (pS x []) (pS ret []).n) = [(pS r [f]).n] ∧
    callCur ctxF .current (callM p r) (pS p [f]).n (row (pE x []) (pE ret []).n) = [] ∧
    callNew ctxF .current (callM p y) (pS p []).n (row (pS x []) (pA ret [f] (some .wo)).d) = [(pA y [f] (some .wo)).d] ∧
    callNew ctxF .current (callM p y) (pS p []).n (row (pS x []) (pA ret [f] (some .rw)).d) =
      [(pA y [f] (some .rw)).d] := by
  decide

/-- DS15 (and NZE6 through C5): the FLOW-form row `a.*/∅ → ret.[rw-any]` D under the TAINT pair
    (`a.[rw-any](T)`, `ret.$(S)`): CURRENT admits the FLOW start by the FLOW-form clause and stores `a.*/∅ → ret.*/∅` D
    (NZ4); NEW admits no FLOW start under a TAINT entry (NF1): no row (NZ-R1). -/
theorem ds15 :
    polF.publishCur [pair (pA a [] none T) (pE ret [] S) .rw] (row (pS a []) (pA ret [] (some .rw)).d) =
      [row (pS a []) (pS ret []).d] ∧
    polF.publishNew [pair (pA a [] none T) (pE ret [] S) .rw] (row (pS a []) (pA ret [] (some .rw)).d) = [] := by
  decide

/-! ## §5.2 IAE1-IAE3 -/

/-- IAE1: B run 2, the EA1 start `ret.*/∅` N under (`ret.f.[ro-any]`, `y.*/∅`): the row is kept (IA1-IA3); CURRENT
    stores no row of it (`ea1_not_in_current_image`). The next pair has the entry `guidancePattern(y.h.[any])`. -/
theorem iae1 :
    pol2.publishNew [pair (pA ret [f]) (pS y []) .ro] (row (pS ret []) (pA y [h] (some .ro)).d) =
      [row (pS ret []) (pA y [h] (some .ro)).d] ∧
    pol2.publishCur [pair (pA ret [f]) (pS y []) .ro] (row (pS ret []) (pA y [h] (some .ro)).d) = [] ∧
    guidancePattern (pA y [h]) = pA y [h] := by
  decide

/-- IAE2: the exit `y.g.*/∅`: `y.h` is apart, none. -/
theorem iae2 :
    pol2.publishNew [pair (pA ret [f]) (pS y [g]) .ro] (row (pS ret []) (pA y [h] (some .ro)).d) = [] := by
  decide

/-- IAE3: one start bound to two pairs; each row under the pair whose exit it meets. -/
theorem iae3 :
    pol2.publishNew [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS z []) .rw]
        (row (pS ret []) (pA y [h] (some .ro)).d) = [row (pS ret []) (pA y [h] (some .ro)).d] ∧
    pol2.publishNew [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS z []) .rw]
        (row (pS ret []) (pA z [] (some .rw)).d) = [row (pS ret []) (pA z [] (some .rw)).d] := by
  decide

/-- NZ5c (§5.1), C5C1-C5C7: the exit-depth cut of C5 (`DemandStore.offerDataPair` `:277-291`): a kept row is cut at
    the counted depth of the exit plus one, with the CT kinds and the row premise as the start (`cutC5`). -/
theorem c5_cut :
    polF.publishCur [pair (pA x []) (pS ret []) .rw] (row (pS x []) (pS ret [f, g]).n) =
      [row (pS x []) (pA ret [f]).d] ∧
    polF.publishNew [pair (pA x []) (pS ret []) .rw] (row (pS x []) (pS ret [f, g]).n) =
      [row (pS x []) (pA ret [f] (some .wo)).d] ∧
    polF.publishNew [pair (pA x []) (pS ret []) .rw] (row (pS x []) (pS ret [f, g] [h]).n) =
      [row (pS x []) (pA ret [f] (some .rw)).d] ∧
    polF.publishNew [pair (pA x []) (pS ret []) .rw] (row (pS x []) (pA ret [f, g] (some .ro)).d) =
      [row (pS x []) (pA ret [f] (some .rw)).d] ∧
    polF.publishNew [pair (pA x []) (pS ret []) .rw] (row (pM x []) (pM ret [f, g]).n) =
      [row (pM x []) (pA ret [f] (some .rw)).d] ∧
    polF.publishNew [pair (pA x [] none T) (pS ret [] [] T) .rw] (row (pE x [] T) (pE ret [f, g] T).n) =
      [row (pE x [] T) (pA ret [f] (some .wo) T).d] ∧
    polF.publishNew [pair (pA x []) (pS ret [f]) .rw] (row (pS x []) (pS ret [f, g, h]).n) =
      [row (pS x []) (pA ret [f, g] (some .wo)).d] ∧
    polF.publishNew [pair (pA x []) (pS ret []) .rw] (row (pS x []) (pS ret [f]).n) =
      [row (pS x []) (pS ret [f]).n] := by
  decide

/-! ## §6 Subsumption: LF1-LF9, ST1-ST12 (round 41: LF9, ST10, ST11, DM1) -/

/-- LF1-LF9: the lift of a covered row (premise `x.*/∅`, or `x.*(T)/∅` for the TAINT rows); `none`: the covering kind
    stays. LF9 (round 41): the row that excludes `markA` gives its own kind `ro`. -/
theorem lf :
    lift false (pS x []) (pA ret [] (some .ro)).d (pA ret [f] (some .wo)).d = some .wo ∧
    lift false (pS x []) (pA ret [] (some .ro)).d (pA ret [f] (some .ro)).d = some .rw ∧
    lift false (pS x []) (pA ret [] (some .ro)).d (pA ret [f] (some .rw)).d = some .rw ∧
    lift false (pS x [] [] T) (pA ret [] (some .ro) T).d (pS ret [f] [] T).d = some .wo ∧
    lift false (pS x [] [] T) (pA ret [] (some .ro) T).d (pS ret [f] [g] T).d = some .rw ∧
    lift false (pS x [] [] T) (pA ret [] (some .ro) T).d (pS ret [] [] T).d = none ∧
    lift false (pS x [] [] T) (pA ret [] (some .ro) T).d (pS ret [] [g] T).d = some .rw ∧
    lift false (pS x [] [] T) (pA ret [] (some .ro) T).d (pE ret [] T).d = some .rw ∧
    lift false (pS x [] [] T) (pA ret [] (some .ro) S).d (pM ret [] [] S).d = some .rw ∧
    lift false (pS x []) (pA ret [] (some .ro)).d (pA ret [] (some .ro) (.star [markA])).d = some .ro := by
  decide

def rk (path : Path) (kind : Kind) : Row := row (pS x []) (pA ret path (some kind)).d

/-- ST1-ST5: equal positions join. -/
theorem st1_st5 :
    insertNew false [rk [] .ro] (rk [] .ro) = [rk [] .ro] ∧
    insertNew false [rk [] .ro] (rk [] .rw) = [rk [] .rw] ∧ insertNew false [rk [] .ro] (rk [] .wo) = [rk [] .rw] ∧
    insertNew false [rk [] .rw] (rk [] .ro) = [rk [] .rw] ∧ insertNew false [rk [] .rw] (rk [] .wo) = [rk [] .rw] ∧
    insertNew false [rk [] .rw] (rk [] .rw) = [rk [] .rw] ∧
    insertNew false [rk [] .wo] (rk [] .wo) = [rk [] .wo] ∧
    insertNew false [rk [] .wo] (rk [] .ro) = [rk [] .rw] ∧ insertNew false [rk [] .wo] (rk [] .rw) = [rk [] .rw] ∧
    insertCur [rk [] .ro] (rk [] .wo) = [row (pS x []) (pA ret []).d] := by
  decide

/-- ST6-ST6d (round 40): a row below an `ro` or `wo` row: both rows stay (Q-B, Z1); below an `rw` row: dropped. -/
theorem st6 :
    insertNew false [rk [] .ro] (rk [f] .rw) = [rk [] .ro, rk [f] .rw] ∧
    insertNew false [rk [] .ro] (rk [f] .ro) = [rk [] .ro, rk [f] .ro] ∧
    insertNew false [rk [] .wo] (rk [f] .wo) = [rk [] .wo, rk [f] .wo] ∧
    insertNew false [rk [] .ro] (rk [f] .wo) = [rk [] .ro, rk [f] .wo] ∧
    insertNew false [rk [] .rw] (rk [f] .ro) = [rk [] .rw] ∧ insertNew false [rk [] .rw] (rk [f] .wo) = [rk [] .rw] ∧
    insertNew false [rk [] .rw] (rk [f] .rw) = [rk [] .rw] := by
  decide

/-- ST7-ST7c (round 40): a new `ro` or `wo` row above: both rows stay; a new `rw` row above drops the stored row. -/
theorem st7 :
    insertNew false [rk [f] .rw] (rk [] .ro) = [rk [f] .rw, rk [] .ro] ∧
    insertNew false [rk [f] .wo] (rk [] .wo) = [rk [f] .wo, rk [] .wo] ∧
    insertNew false [rk [f] .wo] (rk [] .ro) = [rk [f] .wo, rk [] .ro] ∧
    insertNew false [rk [f] .ro] (rk [] .rw) = [rk [] .rw] ∧
    insertCur [rk [f] .wo] (rk [] .ro) = [row (pS x []) (pA ret []).d] := by
  decide

/-- ST7d (round 40, Q-A then the re-check): a join to `rw` drops the rows below that the `ro` row kept. -/
theorem st7d :
    insertNew false (insertNew false [rk [] .ro] (rk [f] .ro)) (rk [] .wo) = [rk [] .rw] := by
  decide

/-- ST8: an N STAR row and a D `[any]` row: two rows. -/
theorem st8 :
    insertNew false [row (pS x []) (pS ret []).n] (rk [] .ro) = [row (pS x []) (pS ret []).n, rk [] .ro] := by
  decide

/-- ST9: TAINT STAR leaves under an `[rw-any](T)` row: covered, `rw` stays. ST9a (round 40): under `[ro-any](T)`: both
    rows stay. -/
theorem st9 :
    insertNew false [row (pS x [] [] T) (pA ret [] (some .rw) T).d] (row (pS x [] [] T) (pS ret [] [] T).d) =
      [row (pS x [] [] T) (pA ret [] (some .rw) T).d] ∧
    insertNew false [row (pS x [] [] T) (pA ret [] (some .rw) T).d] (row (pS x [] [] T) (pS ret [f] [] T).d) =
      [row (pS x [] [] T) (pA ret [] (some .rw) T).d] ∧
    insertNew false [row (pS x [] [] T) (pA ret [] (some .ro) T).d] (row (pS x [] [] T) (pS ret [f] [] T).d) =
      [row (pS x [] [] T) (pA ret [] (some .ro) T).d, row (pS x [] [] T) (pS ret [f] [] T).d] := by
  decide

/-- VECTOR Z2: a STAR row holds the derivations of the STAR rows that it covers (CURRENT `subsumes`: `∅ ⊆ {g}`). The
    round-39 law then gives `ro` in one order, although `lift` of the `{g}` derivation is `rw` (LF5), and `rw` in the
    other order. The round-40 law gives one store in both orders. -/
theorem z2_vector :
    subsumes (pS ret [] [] T).d (pS ret [] [g] T).d = true ∧
    lift false (pS x [] [] T) (pA ret [] (some .ro) T).d (pS ret [] [g] T).d = some .rw ∧
    [row (pS x [] [] T) (pS ret [] [g] T).d, row (pS x [] [] T) (pS ret [] [] T).d,
        row (pS x [] [] T) (pA ret [] (some .ro) T).d].foldl (insertLift39 false) [] =
      [row (pS x [] [] T) (pA ret [] (some .ro) T).d] ∧
    [row (pS x [] [] T) (pA ret [] (some .ro) T).d, row (pS x [] [] T) (pS ret [] [g] T).d,
        row (pS x [] [] T) (pS ret [] [] T).d].foldl (insertLift39 false) [] =
      [row (pS x [] [] T) (pA ret [] (some .rw) T).d] ∧
    [row (pS x [] [] T) (pS ret [] [g] T).d, row (pS x [] [] T) (pS ret [] [] T).d,
        row (pS x [] [] T) (pA ret [] (some .ro) T).d].foldl (insertNew false) [] =
      [row (pS x [] [] T) (pS ret [] [] T).d, row (pS x [] [] T) (pA ret [] (some .ro) T).d] ∧
    [row (pS x [] [] T) (pA ret [] (some .ro) T).d, row (pS x [] [] T) (pS ret [] [g] T).d,
        row (pS x [] [] T) (pS ret [] [] T).d].foldl (insertNew false) [] =
      [row (pS x [] [] T) (pA ret [] (some .ro) T).d, row (pS x [] [] T) (pS ret [] [] T).d] := by
  decide

/-- ST10 (round 41): other mark exclusions at one root and tail: one row, the intersection, the join of the kinds
    (LF9: `ro`). ST11: more excluded marks at: the stored row stays `ro`. A join of `ro` and `wo` is `rw` (K.4). The
    round-40 join gave `rw` in each case (`mergeEqual40`). -/
theorem st10_st11 :
    insertNew false [row (pS x []) (pA ret [] (some .ro) (.star [markA])).d]
        (row (pS x []) (pA ret [] (some .ro) (.star [markB])).d) = [rk [] .ro] ∧
    insertNew false [rk [] .ro] (row (pS x []) (pA ret [] (some .ro) (.star [markA])).d) = [rk [] .ro] ∧
    insertNew false [row (pS x []) (pA ret [] (some .ro) (.star [markA])).d]
        (row (pS x []) (pA ret [] (some .wo) (.star [markB])).d) = [rk [] .rw] ∧
    insertNew40 false [rk [] .ro] (row (pS x []) (pA ret [] (some .ro) (.star [markA])).d) = [rk [] .rw] := by
  decide

/-- The TAINT rows of DM1: premise `x.*(T)/∅`; D must leaves and `[ro|rw-any](T)` leaves. -/
def tM (path : Path) (excl : Excl := []) : Row := row (pS x [] [] T) (pM ret path excl T).d
def tA (path : Path) (kind : Kind) : Row := row (pS x [] [] T) (pA ret path (some kind) T).d

/-- ST12 (round 41, DM1): a D must leaf drops an `[any]` D leaf strictly below it through an admitted accessor, of
    every kind, in both orders. ST12a: an excluded first accessor: both rows stay. ST12b: the N layer: both rows stay.
    ST12c: at the same path the `[rw-any]` leaf covers the must leaf (LJ3, CURRENT); an `[ro-any]` leaf there: both rows
    stay. ST12d: another mark: both rows stay. ST12e: CURRENT and round 40 keep both rows. -/
theorem st12 :
    insertNew false [tM []] (tA [f] .rw) = [tM []] ∧
    insertNew false [tA [f] .rw] (tM []) = [tM []] ∧
    insertNew false [tM []] (tA [f] .ro) = [tM []] ∧
    insertNew false [tA [f] .wo] (tM []) = [tM []] ∧
    insertNew false [tM [] [g]] (tA [f, g] .rw) = [tM [] [g]] ∧
    insertNew false [tM [] [f]] (tA [f] .rw) = [tM [] [f], tA [f] .rw] ∧
    insertNew false [tM []] (tA [] .ro) = [tM [], tA [] .ro] ∧
    insertNew false [row (pS x [] [] T) (pM ret [] [] T).n] (row (pS x [] [] T) (pA ret [f] (some .rw) T).n) =
      [row (pS x [] [] T) (pM ret [] [] T).n, row (pS x [] [] T) (pA ret [f] (some .rw) T).n] ∧
    insertNew false [tM []] (tA [] .rw) = [tA [] .rw] ∧
    insertNew false [tM []] (row (pS x [] [] T) (pA ret [f] (some .rw) S).d) =
      [tM [], row (pS x [] [] T) (pA ret [f] (some .rw) S).d] ∧
    insertCur [tM []] (tA [f] .rw) = [(tM []).forget, (tA [f] .rw).forget] ∧
    insertNew40 false [tM []] (tA [f] .rw) = [tM [], tA [f] .rw] := by
  decide

/-! ### Order checks of the round-40 store law (bounded) -/

def orders3 {α : Type} (a b c : α) : List (List α) := [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]

def kindLeOpt : Option Kind → Option Kind → Bool
  | some kind1, some kind2 => kind1.le kind2
  | _, _ => true

/-- `stored` gives at least the claim of `other`: the same row, a drop by the round-41 cover (`dropsCovered`, with
    DM1), or the same position with a kind at least as weak and no more excluded marks. -/
def claimCovers (stored other : Row) : Bool :=
  stored == other || dropsCovered stored other ||
    (samePos stored other && kindLeOpt other.concl.kind stored.concl.kind &&
      match stored.concl.mark, other.concl.mark with
      | .star excluded1, .star excluded2 => excluded1.all (excluded2.contains ·)
      | _, _ => true)

/-- Two stores with the same claims. (CURRENT itself keeps a row below a merged mark exclusion in one order only.) -/
def sameClaims (store1 store2 : List Row) : Bool :=
  store1.all (fun row => store2.any (claimCovers · row)) && store2.all (fun row => store1.any (claimCovers · row))

def orderFree (insert : List Row → Row → List Row) (rows : List Row) : Bool :=
  rows.all fun row1 => rows.all fun row2 => rows.all fun row3 =>
    (orders3 row1 row2 row3).all fun order => sameClaims (order.foldl insert []) ([row1, row2, row3].foldl insert [])

/-- TAINT rows of one premise: `[ro|wo|rw-any](T)` at and below `ret`, STAR leaves with `∅` and `{g}` at and below. -/
def orderRowsTaint : List Row :=
  ([[], [f]].flatMap fun path => [Kind.ro, .wo, .rw].map fun kind => row (pS x [] [] T) (pA ret path (some kind) T).d) ++
    [row (pS x [] [] T) (pS ret [] [] T).d, row (pS x [] [] T) (pS ret [] [g] T).d,
      row (pS x [] [] T) (pS ret [f] [] T).d, row (pS x [] [] T) (pS ret [f] [g] T).d]

/-- FLOW rows of one premise: `[ro|wo|rw-any]` at and below `ret`, mark exclusions at `ret`, a STAR leaf below. -/
def orderRowsFlow : List Row :=
  ([[], [f]].flatMap fun path => [Kind.ro, .wo, .rw].map fun kind => row (pS x []) (pA ret path (some kind)).d) ++
    [row (pS x []) (pA ret [] (some .ro) (.star [markA])).d, row (pS x []) (pA ret [] (some .wo) (.star [markB])).d,
      row (pS x []) (pS ret [f] []).d]

/-- TAINT rows with D must leaves (round 41, DM1): must leaves at `ret` with `∅` and `{f}`, at `ret.f`, and
    `[ro|rw-any](T)` leaves at `ret`, `ret.f` and `ret.f.g`. -/
def orderRowsTaintMust : List Row :=
  [tM [], tM [] [f], tM [f], tA [] .rw, tA [f] .rw, tA [f] .ro, tA [f, g] .rw, tA [f, g] .ro]

/-- CHECK (bounded): the round-41 law gives the same claims in each order of each three rows (round 41: LF9 and DM1;
    the round-40 law: `insertNew40`). -/
theorem insertNew_order_taint : orderFree (insertNew false) orderRowsTaint = true := by decide
theorem insertNew_order_flow : orderFree (insertNew false) orderRowsFlow = true := by decide
theorem insertNew_order_taint_must : orderFree (insertNew false) orderRowsTaintMust = true := by decide

/-- VECTOR (Z1 for DM1): a DM1 that drops only `[rw-any]` leaves depends on the order: `ret.f.[ro-any]` then
    `ret.f.[rw-any]` join into `ret.f.[rw-any]`, which the must leaf drops; the must leaf first drops `ret.f.[rw-any]`,
    and the later `ret.f.[ro-any]` stays. -/
theorem dm1_rw_only_order_vector :
    [tA [f] .ro, tA [f] .rw, tM []].foldl (insertWith mergeEqual dropsCoveredRw) [] = [tM []] ∧
    [tM [], tA [f] .rw, tA [f] .ro].foldl (insertWith mergeEqual dropsCoveredRw) [] = [tM [], tA [f] .ro] := by
  decide
theorem insertNew40_order : orderFree (insertNew40 false) orderRowsTaint = true ∧
    orderFree (insertNew40 false) orderRowsFlow = true := by decide

/-- The per-pair permission (not the round-40 law): a stored row drops a row that it covers where the lift of the
    covered row is at most its kind (`lift = none`: any kind); an equal position joins as `insertNew`. -/
def permitsPair (stored row : Row) : Bool :=
  rowCovers stored row && (stored.concl.kind == none || stored.concl.kind == some .rw ||
    match lift false stored.premise stored.concl row.concl, stored.concl.kind with
    | none, _ => true
    | some kind, some storedKind => kind.le storedKind
    | some _, none => true)

def insertPermitted (store : List Row) (row : Row) : List Row :=
  if store.any (samePos · row) then
    let merged := store.map fun stored => if samePos stored row then mergeEqual40 stored row else stored
    let raised := (store.filter fun stored => samePos stored row &&
        (mergeEqual40 stored row).concl.kind != stored.concl.kind).map fun stored => (stored, mergeEqual40 stored row)
    merged.filter fun other => !raised.any fun (before, after) =>
      other != after && rowCovers before other && permitsPair after other
  else if store.any (permitsPair · row) then store
  else store.filter (fun stored => !permitsPair row stored) ++ [row]

/-- VECTOR (Z1): the per-pair permission depends on the order on the TAINT and on the FLOW rows. -/
theorem insertPermitted_order_vector :
    orderFree insertPermitted orderRowsTaint = false ∧ orderFree insertPermitted orderRowsFlow = false := by decide

/-- VECTOR (Z1, Z2): the round-39 law depends on the order on the TAINT rows. -/
theorem insertLift39_order_vector : orderFree (insertLift39 false) orderRowsTaint = false := by decide

/-! ## The engine trees: leaf views, group keys, NZ5 -/

/-- One leaf as a tree and back (`factsOf`, `leafViews`): a FLOW `[ro-any]` leaf, a TAINT STAR D leaf (the CA14 row),
    a TAINT `$` leaf (no exclusion, default `anyTail`), the ZERO fact. -/
theorem trees_one_leaf :
    factsOf (pA ret [f] (some .ro)).d = .flow ret .D [] [] (.any none) [[f]] [([f], .ro)] ∧
    (factsOf (pA ret [f] (some .ro)).d).leafFacts = [(pA ret [f] (some .ro)).d] ∧
    factsOf (pS ret [] [] T).d = .taint ret .D [] .star [([], ⟨[], [1]⟩)] false [] ∧
    factsOf (pE ret [g] T).n = .taint ret .N [] .must [([g], ⟨[1], []⟩)] false [] ∧
    (factsOf (pE ret [g] T).n).leafFacts = [(pE ret [g] T).n] ∧
    factsOf (pE .zero [] ZERO).n = .reach .N ∧
    (Facts.reach .D).leafFacts = [(pE .zero [] ZERO).d] := by
  decide

/-- A TAINT tree with a `$` mark and an `[any-taint]` mark at one node: two leaves; the exclusion only on the must
    leaf. -/
theorem trees_taint_node :
    (Facts.taint r .N [g] .must [([], ⟨[1], [1]⟩)] false []).leafFacts = [(pE r [] T).n, (pM r [] [g] T).n] ∧
    (Facts.taint r .N [g] .must [([], ⟨[1], [1]⟩)] false []).wf = true ∧
    (Facts.taint r .N [g] .must [([], ⟨[1], []⟩)] false []).wf = false := by
  decide

/-- NZ5 as trees: the two restricted leaves `ret.g.[ro-any]` D and `ret.h.[ro-any]` D are one tree; a FLOW N STAR
    leaf has another group key. -/
theorem trees_nz5 :
    packFacts [(pA ret [g] (some .ro)).d, (pA ret [h] (some .ro)).d] =
      [.flow ret .D [] [] (.any none) [[g], [h]] [([g], .ro), ([h], .ro)]] ∧
    (packFacts [(pA ret [g] (some .ro)).d, (pA ret [h] (some .ro)).d]).flatMap Facts.leafFacts =
      [(pA ret [g] (some .ro)).d, (pA ret [h] (some .ro)).d] ∧
    (packFacts [(pA ret [g] (some .ro)).d, (pS ret []).n]).length = 2 ∧
    packFacts [(pA ret [] (some .ro)).d, (pA ret [] (some .wo)).d] = [.flow ret .D [] [] (.any none) [[]] [([], .rw)]] := by
  decide

/-- IAE3 as published trees: one tree per pair. -/
theorem trees_iae3 :
    pol2.publishFactsNew [pair (pA ret [f]) (pS y []) .ro, pair (pA ret [g]) (pS z []) .rw]
        (row (pS ret []) (pA y [h] (some .ro)).d) =
      [(pS ret [], [.flow y .D [] [] (.any none) [[h]] [([h], .ro)]])] := by
  decide

/-! ## §8.3 SB3, DV-N2; §5 XR1 and the §7.3 pattern normalizations that the model uses (`guidancePattern`) -/

/-- SB3, DV-N2: the row of the must start `x.[any-taint]/∅ → ret.[any-taint]/∅` N restricted by the exit: `/∅` kept at
    an `[any]` or `*/∅` exit and below it; at a concrete `*(T)/{h}` exit the result is `ret.[any-taint]/{h}` (DV-N2),
    which does not cover the produced `/∅`. -/
theorem sb3_dvn2 :
    restrictNew Catalog.plain (pM ret []).n (pA ret []) = some (pM ret []).n ∧
    restrictNew Catalog.plain (pM ret []).n (pS ret []) = some (pM ret []).n ∧
    restrictNew Catalog.plain (pM ret [f]).n (pS ret []) = some (pM ret [f]).n ∧
    restrictNew Catalog.plain (pM ret []).n (pS ret [] [h] T) = some (pM ret [] [h]).n := by
  decide

/-- XR1, HN1, HN2, HN3, HN5: `guidancePattern` drops a must tail with its exclusion, a mark exclusion, and the
    exclusion of a FLOW STAR pattern; a concrete STAR pattern keeps its exclusion. -/
theorem guidance_patterns :
    guidancePattern (pM x [] [g]) = pA x [] ∧
    guidancePattern (pM ret [] [] T) = pA ret [] none T ∧
    guidancePattern (pA ret [] none (.star [markA])) = pA ret [] ∧
    guidancePattern (pS x [f] [g]) = pS x [f] ∧
    guidancePattern (pS x [f] [g] T) = pS x [f] [g] T := by
  decide

/-! ## INV-F$ (§4.6), CP1 (§4.3) and the EA1 cases by added fact (§4.4): the examples -/

/-- INV-F$, XF2-XF7 (§4.6): where a FLOW `$` fact meets C2. XF2: at a call it is the ADDED fact (`a.$` N against the
    entry `a.[rw-any]`: the start `a.$` N). XF3: through a D row a FLOW `$` caller fact gives `[any]` D (CURRENT) or
    `[rw-any]` D (NEW); through an N row it stays `$` N. XF4: before the store NZ1 re-keys a FLOW `$` premise and an EXACT
    FLOW result to STAR. XF5: `guidancePattern` keeps the `[any]` leaf, so the hand-off entry is `ret.[any]`. XF6: the
    static carry offers the entry `guidancePattern(leaf)` against its own `$` leaf only (the `$`-at-`$` cell): the run-2
    static FLOW `$` fact `S.C.fp.$` N gives the start `S.C.fp.$` N through the carry of `c2Cur`/`c2New` (round 38: the
    carry, not a stored pair). XF7: the cell that INV-F$ rules out, a FLOW `$` entry with an `[any]` added fact (`:22`,
    none); the pair is not one `Builder.add` accepts (`Pair.wf`, `wf_examples`). -/
theorem flow_dollar_entry_life :
    polF.c2Cur [pair (pA a []) (pS ret []) .rw] (pE a []).n = [(pE a []).n] ∧
    polF.c2New [pair (pA a []) (pS ret []) .rw] (pE a []).n = [(pE a []).n] ∧
    callCur ctxFlowDollar .current (callW x y) (pE x []).n (row (pS a []) (pS ret []).d) = [(pA y []).d] ∧
    callNew ctxFlowDollar .current (callW x y) (pE x []).n (row (pS a []) (pS ret []).d) = [(pA y [] (some .rw)).d] ∧
    callCur ctxFlowDollar .current (callW x y) (pE x []).n (row (pS a []) (pS ret []).n) = [(pE y []).n] ∧
    nz1 (row (pE x []) (pE ret []).n) = row (pS x []) (pS ret []).n ∧
    nz1 (row (pE x []) (pA ret []).d) = row (pS x []) (pA ret []).d ∧
    guidancePattern (pA ret []) = pA ret [] ∧
    pol2L1.c2Cur [] (pE .static [C, fp]).n = [(pE .static [C, fp]).n] ∧
    pol2L1.c2New [] (pE .static [C, fp]).n = [(pE .static [C, fp]).n] ∧
    polF.c2Cur [pair (pE z [g]) (pS ret []) .rw] (pA z [] (some .rw)).d = [] := by
  decide

/-- NF1 alone, without CP1: the NEW starts of round 35 (spec §4.3 compares them with CP1). -/
def c2NF1 (policy : Policy) (pairs : List Pair) (added : Fact) : List Fact :=
  dedup ((entriesOf pairs).flatMap fun entry => policy.emitNew entry (entryKindOf pairs entry) added (cp1 := false))

/-- CP1 (§4.3), CP-E1: a TAINT-only entry `x.f.[rw-any](T)`, the added fact `x.f.g.*(T)/∅` D below it. CURRENT: the
    primary, its FLOW form and the companion `x.f.$` N; NF1 alone: the primary and the companion; NEW (CP1): the primary.
    The companion row `x.f.$ → ret.$` N reaches C5 as `x.f.*/∅ → ret.*/∅` N (NZ1): CURRENT stores it under the TAINT
    pair (the FLOW-form clause of `canStoreInitial`); NF1 alone drops it; with CP1 it is not made. The primary row is
    kept in every form. -/
theorem cp1_taint_only :
    polF.c2Cur [pair (pA x [f] none T) (pS ret [] [] T) .rw] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n] ∧
    c2NF1 polF [pair (pA x [f] none T) (pS ret [] [] T) .rw] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pE x [f]).n] ∧
    polF.c2New [pair (pA x [f] none T) (pS ret [] [] T) .rw] (pS x [f, g] [] T).d = [(pS x [f, g] [] T).d] ∧
    polF.publishCur [pair (pA x [f] none T) (pS ret [] [] T) .rw] (row (pE x [f]) (pE ret []).n) =
      [row (pS x [f]) (pS ret []).n] ∧
    polF.publishNew [pair (pA x [f] none T) (pS ret [] [] T) .rw] (row (pE x [f]) (pE ret []).n) = [] ∧
    polF.publishNew [pair (pA x [f] none T) (pS ret [] [] T) .rw] (row (pS x [f, g] [] T) (pS ret [g] [] T).d) =
      [row (pS x [f, g] [] T) (pS ret [g] [] T).d] := by
  decide

/-- CP1 (§4.3), CP-E2-CP-E7: with a FLOW entry at the same path (CP-E2) the FLOW entry emits the same companion, so
    CP1 changes no start (the same three starts in another order); with a FLOW entry above (CP-E3) CP1 drops `x.f.$` N,
    and the FLOW start `x.f.*/∅` N stays and gives the same stored row; a FLOW-only entry keeps its companion (CP-E4);
    ES2f and ES3b have none (CP-E5, CP-E6); a `$` added fact (CP-E7). Under a FLOW pair NEW stores the companion row. -/
theorem cp1_cases :
    c2NF1 polF [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x [f]) (pS ret []) .rw] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pE x [f]).n, (pS x [f, g]).n] ∧
    polF.c2New [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x [f]) (pS ret []) .rw] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n] ∧
    c2NF1 polF [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x []) (pS ret []) .rw] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pE x [f]).n, (pS x [f]).n, (pE x []).n] ∧
    polF.c2New [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x []) (pS ret []) .rw] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pS x [f]).n, (pE x []).n] ∧
    polF.c2New [pair (pA x [f]) (pS ret []) .rw] (pS x [f, g] [] T).d = [(pS x [f, g]).n, (pE x [f]).n] ∧
    polF.c2New [pair (pA x [f] none T) (pS ret [] [] T) .ro] (pS x [f, g] [] T).d = [] ∧
    polF.c2New [pair (pA x [f] none T) (pS ret [] [] T) .wo] (pS x [f, g] [] T).d = [(pS x [f, g] [] T).d] ∧
    c2NF1 polF [pair (pA x [f] none T) (pS ret [] [] T) .rw] (pE x [f, g] T).n = [(pE x [f, g] T).n, (pE x [f]).n] ∧
    polF.c2New [pair (pA x [f] none T) (pS ret [] [] T) .rw] (pE x [f, g] T).n = [(pE x [f, g] T).n] ∧
    polF.publishNew [pair (pA x [f]) (pS ret []) .rw] (row (pE x [f]) (pE ret []).n) =
      [row (pS x [f]) (pS ret []).n] ∧
    polF.publishNew [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x [f]) (pS ret []) .rw]
      (row (pE x [f]) (pE ret []).n) = [row (pS x [f]) (pS ret []).n] ∧
    polF.publishNew [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x []) (pS ret []) .rw]
      (row (pE x [f]) (pE ret []).n) = [row (pS x [f]) (pS ret []).n] ∧
    polF.publishNew [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x []) (pS ret []) .rw]
      (row (pS x [f]) (pS ret []).n) = [row (pS x [f]) (pS ret []).n] := by
  decide

/-- CP1 (§4.3): the CURRENT column of CP-E3-CP-E7 and the primary row in CURRENT. -/
theorem cp1_current :
    polF.c2Cur [pair (pA x [f] none T) (pS ret [] [] T) .rw, pair (pA x []) (pS ret []) .rw] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n, (pS x [f]).n, (pE x []).n] ∧
    polF.c2Cur [pair (pA x [f]) (pS ret []) .rw] (pS x [f, g] [] T).d = [(pS x [f, g]).n, (pE x [f]).n] ∧
    polF.c2Cur [pair (pA x [f] none T) (pS ret [] [] T) .ro] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n] ∧
    polF.c2Cur [pair (pA x [f] none T) (pS ret [] [] T) .wo] (pS x [f, g] [] T).d =
      [(pS x [f, g] [] T).d, (pS x [f, g]).n, (pE x [f]).n] ∧
    polF.c2Cur [pair (pA x [f] none T) (pS ret [] [] T) .rw] (pE x [f, g] T).n = [(pE x [f, g] T).n, (pE x [f]).n] ∧
    polF.publishCur [pair (pA x [f] none T) (pS ret [] [] T) .rw] (row (pS x [f, g] [] T) (pS ret [g] [] T).d) =
      [row (pS x [f, g] [] T) (pS ret [g] [] T).d] := by
  decide

/-- EA1 (§4.4), EAC1-EAC10: added facts above the entry `z.g` (F). A STAR added fact whose exclusion admits `g`: CURRENT none
    (EA-S5), NEW the EA1 start at its own path; a STAR added fact that excludes `g`, a `$` added fact: none, as C2K
    allows; an `[any]` added fact: `z.g.*/∅` N (`:53-61`); a TAINT STAR added fact above a FLOW entry: the EA1 start
    binds `*`; above a TAINT entry: `z.*(T)/∅` D; two entries below one added fact: one start; B, EAE1: `ret.*/∅` N
    above `ret.f.[ro-any]`. -/
theorem eac_above_cases :
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pS z []).n = [] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pS z []).n = [(pS z []).n] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pS z [] [h]).n = [(pS z []).n] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pS z [] [g]).n = [] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pE z [] T).d = [] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pA z [] (some .rw)).d = [(pS z [g]).n] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pA z [] (some .rw)).d = [(pS z [g]).n] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pS z [] [] T).d = [] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pS z [] [] T).d = [(pS z []).n] ∧
    polF.c2Cur [pair (pA z [g] none T) (pS ret [] [] T) .rw] (pS z [] [] T).d = [] ∧
    polF.c2New [pair (pA z [g] none T) (pS ret [] [] T) .rw] (pS z [] [] T).d = [(pS z [] [] T).d] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw, pair (pA z [h]) (pS y []) .rw] (pS z []).n = [(pS z []).n] ∧
    polB.c2Cur [pair (pA ret [f] (some .ro)) (pS y []) .ro] (pS ret []).n = [] ∧
    polB.c2New [pair (pA ret [f] (some .ro)) (pS y []) .ro] (pS ret []).n = [(pS ret []).n] := by
  decide

/-- EA1 (§4.4): the CURRENT column of EAC2-EAC5 and EAC9, and C5 of the EA1 rows: NEW stores the row of the EA1 start
    (IA1), CURRENT does not (EAD4). -/
theorem eac_current_and_rows :
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pS z [] [h]).n = [] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pS z [] [g]).n = [] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pE z []).n = [] ∧
    polF.c2New [pair (pA z [g]) (pS ret []) .rw] (pE z []).n = [] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw] (pE z [] T).d = [] ∧
    polF.c2Cur [pair (pA z [g]) (pS ret []) .rw, pair (pA z [h]) (pS y []) .rw] (pS z []).n = [] ∧
    polF.publishNew [pair (pA z [g]) (pS ret []) .rw] (row (pS z []) (pS ret []).n) = [row (pS z []) (pS ret []).n] ∧
    polF.publishCur [pair (pA z [g]) (pS ret []) .rw] (row (pS z []) (pS ret []).n) = [] ∧
    polB.publishNew [pair (pA ret [f] (some .ro)) (pS y []) .ro] (row (pS ret []) (pA y [h] (some .ro)).d) =
      [row (pS ret []) (pA y [h] (some .ro)).d] ∧
    polB.publishCur [pair (pA ret [f] (some .ro)) (pS y []) .ro] (row (pS ret []) (pA y [h] (some .ro)).d) = [] := by
  decide

/-! ## §7 The hand-off projection: HS1, DC1-DC14, PD1, PD2, H4, H5, XR1 -/

def pZ : Pat := pE .zero [] ZERO

def hp (entry exit : Pat) (kind : Option Kind) : HPair := ⟨some entry, exit, kind⟩

/-- HS1: an N row with one non-ZERO member is not selected; a D row, a multi-member row and a B ZERO row are. -/
theorem hs1 :
    handoffNew .F [pS x []] .N [(pS ret []).n] = [] ∧
    handoffNew .B [pS ret []] .N [(pS a []).n] = [] ∧
    selectedForHandoff [pS x []] .D .F ∧
    selectedForHandoff [pS x [] [] T, pS z [] [] U] .N .F ∧
    selectedForHandoff [pZ] .N .B ∧ !selectedForHandoff [pZ] .N .F := by
  decide

/-- DC1, H4: `x.*/∅ → ret.[ro-any]` D (F) gives (`ret.[any]`, `x.*/∅`), pair kind `ro`; CURRENT has no kind. DC2, H5:
    `ret.*/∅ → a.[wo-any]` D (B) gives (`a.[any]`, `ret.*/∅`), `wo`; `ret.*/∅ → a.[ro-any]` D (B) gives `ro`. -/
theorem dc1_dc2 :
    handoffNew .F [pS x []] .D [(pA ret [] (some .ro)).d] = [hp (pA ret []) (pS x []) (some .ro)] ∧
    handoffCur .F [pS x []] .D [(pA ret [] (some .ro)).d] = [hp (pA ret []) (pS x []) none] ∧
    handoffNew .B [pS ret []] .D [(pA a [] (some .wo)).d] = [hp (pA a []) (pS ret []) (some .wo)] ∧
    handoffNew .B [pS ret []] .D [(pA a [] (some .ro)).d] = [hp (pA a []) (pS ret []) (some .ro)] := by
  decide

/-- DC3 (HN3): `x.*/∅ → ret.[ro-any]∖{markA}` D gives (`ret.[any]`, `x.*/∅`), `rw`. DC4-DC6 (HN2, XR1): the must
    premise `x.[any-taint]/{g}` gives the exit `x.[any]`; `ro` stays (DC4), `wo → rw` (DC5); with `∅` `wo` stays
    (DC6). -/
theorem dc3_dc6 :
    handoffNew .F [pS x []] .D [(pA ret [] (some .ro) (.star [markA])).d] = [hp (pA ret []) (pS x []) (some .rw)] ∧
    handoffNew .F [pM x [] [g]] .D [(pA ret [] (some .ro)).d] = [hp (pA ret []) (pA x []) (some .ro)] ∧
    handoffNew .F [pM x [] [g]] .D [(pA ret [] (some .wo)).d] = [hp (pA ret []) (pA x []) (some .rw)] ∧
    handoffNew .F [pM x [] []] .D [(pA ret [] (some .wo)).d] = [hp (pA ret []) (pA x []) (some .wo)] := by
  decide

/-- DC7 (`k1`): two TAINT members, `ro → rw`. DC8, DC9 (HN1): a must leaf gives the entry `ret.[any](markS)`, `rw`.
    DC10: a STAR leaf has no pair kind. -/
theorem dc7_dc10 :
    handoffNew .F [pS x [] [] T, pS z [] [] U] .D [(pA ret [] (some .ro) S).d] =
      [hp (pA ret [] none S) (pS x [] [] T) (some .rw), hp (pA ret [] none S) (pS z [] [] U) (some .rw)] ∧
    handoffNew .F [pS x [] [] T, pS z [] [] U] .N [(pM ret [] [g] S).n] =
      [hp (pA ret [] none S) (pS x [] [] T) (some .rw), hp (pA ret [] none S) (pS z [] [] U) (some .rw)] ∧
    handoffNew .F [pS x [] [] S] .D [(pM ret [] [] T).d] = [hp (pA ret [] none T) (pS x [] [] S) (some .rw)] ∧
    handoffNew .F [pS x [] [] T] .D [(pS ret [] [] T).d] = [hp (pS ret [] [] T) (pS x [] [] T) none] := by
  decide

/-- DC11: the B ZERO row `ZERO → a.[ro-any](markT)` D gives the control pair (`a.[any](markT)`, ZERO), `rw`. DC13:
    the run-1 S1 row `static.C.f.[any](markT) → ret.[ro-any](markT)` D gives (`ret.[any](markT)`,
    `static.C.f.[any](markT)`), `ro`. DC14: a target row gives (Target, `x.*/∅`), no kind. -/
theorem dc11_dc14 :
    handoffNew .B [pZ] .D [(pA a [] (some .ro) T).d] = [hp (pA a [] none T) pZ (some .rw)] ∧
    handoffNew .F [pA .static [C, f] none T] .D [(pA ret [] (some .ro) T).d] =
      [hp (pA ret [] none T) (pA .static [C, f] none T) (some .ro)] ∧
    handoffTarget [pS x []] = [⟨none, pS x [], none⟩] := by
  decide

/-- PD1: DC4 and DC6 give one key (`ret.[any]`, `x.[any]`): `ro ⊔ wo = rw`; CURRENT keeps one pair. PD2: two equal
    control pairs: `rw`. EE1 (HN7, PD1): two FLOW STAR entries `x.f.*/{h}`, `x.f.*/{g}` of one key meet to `x.f.*/∅`.
    Every pair is accepted by `Builder.add` (`HPair.wf`). -/
theorem pd1_pd2 :
    buildNew (handoffNew .F [pM x [] [g]] .D [(pA ret [] (some .ro)).d] ++
      handoffNew .F [pM x [] []] .D [(pA ret [] (some .wo)).d]) = [hp (pA ret []) (pA x []) (some .rw)] ∧
    buildCur (handoffCur .F [pM x [] [g]] .D [(pA ret [] (some .ro)).d] ++
      handoffCur .F [pM x [] []] .D [(pA ret [] (some .wo)).d]) = [hp (pA ret []) (pA x []) none] ∧
    buildNew (handoffNew .B [pZ] .D [(pA a [] (some .ro) T).d] ++ handoffNew .B [pZ] .D [(pA a [] (some .ro) T).d]) =
      [hp (pA a [] none T) pZ (some .rw)] ∧
    buildNew (handoffNew .B [pS ret []] .D [(pS x [f] [h]).d] ++ handoffNew .B [pS ret []] .D [(pS x [f] [g]).d]) =
      [hp (pS x [f]) (pS ret []) none] ∧
    handoffNew .B [pS ret []] .D [(pS x [f] [h]).d] = [hp (pS x [f] [h]) (pS ret []) none] ∧
    ([handoffNew .F [pS x []] .D [(pA ret [] (some .ro)).d], handoffNew .F [pM x [] [g]] .D [(pA ret [] (some .wo)).d],
      handoffNew .F [pS x [] [] T, pS z [] [] U] .D [(pA ret [] (some .ro) S).d],
      handoffNew .F [pS x [] [] T] .D [(pS ret [] [] T).d], handoffNew .B [pZ] .D [(pA a [] (some .ro) T).d],
      handoffNew .B [pS ret []] .D [(pS x [f] [h]).d], handoffTarget [pS x []]].all
      fun pairs => pairs.all HPair.wf) := by
  decide

/-! ## Round 38: the production read, the record lanes, the run-1 cover, the B discharge, the cuts, the carries -/

/-- The read (`selects`, `satisfyingPart`, spec §2) against the reference `satisfies`: (1, RX1) a TAINT STAR leaf `x.*(T)/{g}` at the
    concrete must premise `x.[any-taint](T)/{g, h}`: `satisfies` reads it, the engine does not (`insidePart` needs `∅`
    for a STAR leaf at a must premise, `Summary.kt:131-134`); (2, RX2) a saved record read of a concrete must premise adds
    the applicable part: `x.[any-taint](T)/{g}` at `x.[any-taint](T)/∅` and `x.f.[any-taint](T)/∅` below it; the
    current read does not select them (the provisional lane). -/
theorem read_differs :
    satisfies (pM x [] [g, h] T) (pS x [] [g] T) true .current = true ∧
    selects Catalog.plain false false .current (pM x [] [g, h] T) (pS x [] [g] T).d = false ∧
    satisfies (pM x [] [] T) (pM x [] [g] T) true .savedDirect = false ∧
    selects Catalog.plain false true .savedDirect (pM x [] [] T) (pM x [] [g] T).n = true ∧
    selects Catalog.plain false false .current (pM x [] [] T) (pM x [] [g] T).n = false ∧
    satisfies (pM x [] [] T) (pM x [f] [] T) true .savedDirect = false ∧
    selects Catalog.plain false true .savedDirect (pM x [] [] T) (pM x [f] [] T).n = true := by
  decide

/-- DS12: `r = m(a);` with `a.[any-taint](T)/{g}` N and the saved TAINT must record
    `x.[any-taint](T)/∅ → ret.[any-taint](T)/∅` N: the provisional lane, `r.[any-taint](T)/∅` D (CURRENT and NEW); the
    caller fact `a.[any-taint](T)/∅` N is inside the premise: `r.[any-taint](T)/∅` N; the current row (not saved) does
    not read `a.[any-taint](T)/{g}` (RX2). MD6 (K.2) is this read (Y1, applied). The FLOW record
    `x.[any-taint]/∅ → ret.[any-taint]/∅` N gives `a.[any-taint](T)/{g}` no result: a `*`-mark must premise is read by
    `definiteMustPart` in every lane (`Summary.kt:42-52`), which needs `{g} ⊆ ∅`; the inside caller fact
    `a.[any-taint](T)/∅` gives N. -/
theorem ds12_md6 :
    callCur ctxF .savedDirect (callM a r) (pM a [] [g] T).n (row (pM x [] [] T) (pM ret [] [] T).n) =
      [(pM r [] [] T).d] ∧
    callNew ctxF .savedDirect (callM a r) (pM a [] [g] T).n (row (pM x [] [] T) (pM ret [] [] T).n) =
      [(pM r [] [] T).d] ∧
    callCur ctxF .savedDirect (callM a r) (pM a [] [] T).n (row (pM x [] [] T) (pM ret [] [] T).n) =
      [(pM r [] [] T).n] ∧
    callCur ctxF .current (callM a r) (pM a [] [g] T).n (row (pM x [] [] T) (pM ret [] [] T).n) = [] ∧
    callCur ctxF .savedDirect (callM a r) (pM a [] [g] T).n (row (pM x []) (pM ret []).n) = [] ∧
    callCur ctxF .savedDirect (callM a r) (pM a [] [] T).n (row (pM x []) (pM ret []).n) = [(pM r [] [] T).n] := by
  decide

/-- MA6 (MP5): `a.[any-taint](T)/∅` N above `x.f` fires the target row of the CURRENT must start `x.f.[any-taint](T)/∅`
    and the target row of the ES2 start `x.f.$(T)`; a saved target row of `x.f.$(T)` reads the same (the note under
    MA6: `applicablePart` of a `$` premise reads only `$` leaves); `/{f}` fires none (MA3). -/
theorem ma6 :
    targetFires ctxF false true (pM x [f] [] T) (pM x [] [] T).n = true ∧
    targetFires ctxF false true (pE x [f] T) (pM x [] [] T).n = true ∧
    targetFires ctxF true true (pE x [f] T) (pM x [] [] T).n = true ∧
    targetFires ctxF true true (pE x [f] T) (pM x [f] [g] T).n = true ∧
    targetFires ctxF false true (pE x [f] T) (pM x [f] [g] T).n = true ∧
    targetFires ctxF false true (pE x [f] T) (pM x [] [f] T).n = false := by
  decide

/-- E16, `k(s);` at the entry `x.[any]` of `k`: CURRENT `s.[any]` D gives the STAR start `x.*/∅` N and the `$`
    companion; NEW `s.[any-taint]/∅` N gives the must start `x.[any-taint]/∅` N. -/
theorem e16_k :
    polF.c2Cur [pair (pA x []) (pS ret []) .rw] (pA x []).d = [(pS x []).n] ∧
    polF.c2New [pair (pA x []) (pS ret []) .rw] (pM x []).n = [(pM x []).n] := by
  decide

/-- NZE6b, the input: `r = m(p);` with `p.*(T)/∅` D and the row `x.*/∅ → ret.*/∅` D: `r.*(T)/∅` D (`compose`). -/
theorem nze6b_input :
    callCur ctxF .current (callM p r) (pS p [] [] T).d (row (pS x []) (pS ret []).d) = [(pS r [] [] T).d] ∧
    callNew ctxF .current (callM p r) (pS p [] [] T).d (row (pS x []) (pS ret []).d) = [(pS r [] [] T).d] := by
  decide

/-- The run-1 cover (Y2, closed with no change): a FLOW `$` caller fact at the premise of `x.*/{g} → ret.*/{g}` keeps
    its tail, `r.$` D, through an N row and through a D row (`EdgeApplication.kt:107-108`); the reference `concat` gives
    `ret.[any]` D (`normalize`, LD1). Not a difference: `$` has no field after it, so `r.$` holds `{g}`; and run 1 has
    no exclusions, so this row does not occur. -/
theorem run1_cover_keeps_tail :
    callCur ctxRun1 .current (callM p r) (pE p []).n (row (pS x [] [g]) (pS ret [] [g]).n) = [(pE r []).d] ∧
    callCur ctxRun1 .current (callM p r) (pE p []).n (row (pS x [] [g]) (pS ret [] [g]).d) = [(pE r []).d] ∧
    concat (pE x []).n (summaryEdge (pS x [] [g]) (pS ret [] [g])) false false false true = .fact (pA ret []).d := by
  decide

/-- B source discharge (`completeBackwardSource`): the TAINT row `x.*(T)/∅ → ZERO` N (a FLOW premise has no ZERO
    target: S7) gives a Target and no fact in B; in F it gives the ZERO fact in the caller layer. The call cut (`Cut.CALL`): at field limit 1 `r.f.g.*` is cut to `r.f.[any]` D, NEW `r.f.[wo-any]`
    (CT1 against the start `p.*/∅`). -/
theorem b_discharge_call_cut :
    callCur ctxB .current [(x, p), (.zero, .zero)] (pS p [] [] T).d (row (pS x [] [] T) pZ.n) = [] ∧
    callCur ctxF .current [(x, p), (.zero, .zero)] (pS p [] [] T).d (row (pS x [] [] T) pZ.n) = [pZ.d] ∧
    callCur { ctxF with fieldLimit := 1 } .current (callM p r) (pS p []).n (row (pS x []) (pS ret [f, g]).n) =
      [(pA r [f]).d] ∧
    callNew { ctxF with fieldLimit := 1 } .current (callM p r) (pS p []).n (row (pS x []) (pS ret [f, g]).n) =
      [(pA r [f] (some .wo)).d] := by
  decide

/-- EX1: C2 cuts the added fact first (`RestrictedInitialEmission.kt:16`): at field limit 1 `x.f.g.*/∅` N is cut to
    `x.f.[any]` D, which gives `x.f.*/∅` N and `x.$` N at the entry `x.[rw-any]` (CURRENT and NEW), `x.$` N at
    `x.[ro-any]` (ES1) and `x.f.*/∅` N at `x.[wo-any]` (ES3); the uncut fact gives none. The run-2 carry inside
    `c2Cur`/`c2New` (SC1a, SC1b) and its absence in run 4. -/
theorem c2_cut_carry :
    polL1.c2Cur [pair (pA x []) (pS ret []) .rw] (pS x [f, g]).n = [(pS x [f]).n, (pE x []).n] ∧
    polL1.c2New [pair (pA x []) (pS ret []) .rw] (pS x [f, g]).n = [(pS x [f]).n, (pE x []).n] ∧
    polL1.c2New [pair (pA x []) (pS ret []) .ro] (pS x [f, g]).n = [(pE x []).n] ∧
    polL1.c2New [pair (pA x []) (pS ret []) .wo] (pS x [f, g]).n = [(pS x [f]).n] ∧
    polL1.c2CurCell (pA x []) (pS x [f, g]).n = [] ∧
    pol2L1.c2Cur [] (pA .static [C, fp] (some .rw) T).d = [(pS .static [C, fp] [] T).d, (pS .static [C, fp]).n] ∧
    pol2L1.c2New [] (pA .static [C, fp] (some .rw) T).d = [(pS .static [C, fp]).n] ∧
    pol2L1.c2Cur [] (pE .static [C, fp] T).d = [(pE .static [C, fp] T).d] ∧
    pol2L1.c2New [] (pE .static [C, fp] T).d = [(pE .static [C, fp]).n] ∧
    (⟨4, 1, .B, Catalog.plain⟩ : Policy).c2Cur [] (pA .static [C, fp] (some .rw) T).d = [] := by
  decide

/-- SC2, SC-C2, SC-C3: the C5 carry pair (route 3) keeps the identity row of a static FLOW start, cuts a deeper row at
    the exit depth plus one, rejects the concrete start `S.p.*(T)/∅`, re-keys a FLOW `$` start by NZ1, and does not
    exist in run 4. -/
theorem c5_carry :
    pol2L1.publishCur [] (row (pS .static [C, fp]) (pS .static [C, fp]).n) =
      [row (pS .static [C, fp]) (pS .static [C, fp]).n] ∧
    pol2L1.publishNew [] (row (pS .static [C, fp]) (pS .static [C, fp]).n) =
      [row (pS .static [C, fp]) (pS .static [C, fp]).n] ∧
    pol2L1.publishCur [] (row (pS .static [C, fp]) (pA .static [C, fp, g]).d) =
      [row (pS .static [C, fp]) (pA .static [C, fp]).d] ∧
    pol2L1.publishCur [] (row (pS .static [C, fp] [] T) (pS .static [C, fp] [] T).d) = [] ∧
    pol2L1.publishCur [] (row (pE .static [C, fp]) (pE .static [C, fp]).n) =
      [row (pS .static [C, fp]) (pS .static [C, fp]).n] ∧
    (⟨4, 1, .B, Catalog.plain⟩ : Policy).publishCur [] (row (pS .static [C, fp]) (pS .static [C, fp]).n) = [] := by
  decide

/-- PD5: the C2 entry index joins the pair kinds of one entry pattern: `ro ⊔ wo = rw`; one pair keeps its kind. -/
theorem pd5 :
    entryKindOf [pair (pA ret []) (pS x []) .ro, pair (pA ret []) (pS z []) .wo] (pA ret []) = .rw ∧
    entryKindOf [pair (pA ret []) (pS x []) .ro] (pA ret []) = .ro := by
  decide

/-! ## The engine checks on the examples -/

/-- Every compiled row of the examples (the summary rows that a call applies and that C5 publishes): the premise, the
    conclusion leaf and the compiled edge pass the engine checks. Left out: the raw C5 input `x.$ → ret.$/{f}` N of
    NZE (`nze_nz1`), which NZ1 re-keys before it is compiled (W1 rejects a shared E between `$` sides). -/
def exampleRows : List Row := [
  row (pE .static [C, fp]) (pE .static [C, fp]).n,
  row (pE ret []) (pE x [f]).n,
  row (pE x [] T) (pA ret [f] (some .wo) T).d,
  row (pE x [] T) (pE ret [f, g] T).n,
  row (pE x []) (pA ret [] (some .ro)).d,
  row (pE x []) (pA ret []).d,
  row (pE x []) (pA ret [f] (some .rw)).d,
  row (pE x []) (pA ret [f] (some .wo)).d,
  row (pE x []) (pE ret []).n,
  row (pE x []) (pE ret [f]).n,
  row (pE x [f] T) (pE ret [] T).n,
  row (pE x [f]) (pE ret []).n,
  row (pM x [] [] T) (pM ret [] [] T).n,
  row (pM x [] [g]) (pM ret []).n,
  row (pM x []) (pA ret [f] (some .rw)).d,
  row (pM x []) (pA y [f] (some .rw)).d,
  row (pM x []) (pM ret [] [g]).n,
  row (pM x []) (pM ret []).n,
  row (pM x []) (pM ret [f, g]).n,
  row (pM x []) (pM ret [g] [el]).n,
  row (pM x [f] [] T) (pM ret [] [] T).n,
  row (pM x [f] [g] T) (pM ret [] [g] T).n,
  row (pS .static [C, fp] [] T) (pS .static [C, fp] [] T).d,
  row (pS .static [C, fp]) (pA .static [C, fp, g]).d,
  row (pS .static [C, fp]) (pA .static [C, fp]).d,
  row (pS .static [C, fp]) (pS .static [C, fp]).n,
  row (pS a [] [] T) (pA ret [] (some .ro) T).d,
  row (pS a [] [] T) (pA ret [f] (some .rw) T).d,
  row (pS a [] [] T) (pA ret [f] (some .wo) T).d,
  row (pS a [] [] T) (pS ret [] [] T).d,
  row (pS a [] [] T) (pS ret [] [f] T).d,
  row (pS a [] [g]) (pA ret [f] (some .wo)).d,
  row (pS a []) (pA ret [] (some .ro)).d,
  row (pS a []) (pA ret [] (some .rw)).d,
  row (pS a []) (pA ret [f] (some .wo)).d,
  row (pS a []) (pS ret [] [g]).n,
  row (pS a []) (pS ret []).d,
  row (pS a []) (pS ret []).n,
  row (pS a []) (pS ret [h]).n,
  row (pS a [f]) (pS ret []).n,
  row (pS a [fr]) (pS ret [] [g]).n,
  row (pS ret [] [] T) (pA a [] (some .wo) U).d,
  row (pS ret []) (pA a [] (some .ro)).d,
  row (pS ret []) (pA a [] (some .rw)).d,
  row (pS ret []) (pA a [] (some .wo)).d,
  row (pS ret []) (pA y [h] (some .ro)).d,
  row (pS ret []) (pA z [] (some .rw)).d,
  row (pS ret []) (pS x [f]).n,
  row (pS ret [f]) (pA a [] (some .wo)).d,
  row (pS x [] [] T) (pA ret [] (some .ro) T).d,
  row (pS x [] [] T) (pA ret [] (some .rw) T).d,
  row (pS x [] [] T) (pE ret [] T).d,
  row (pS x [] [] T) (pS ret [] [] T).d,
  row (pS x [] [] T) (pS ret [f] [] T).d,
  row (pS x [] [] T) pZ.n,
  row (pS x [] [g]) (pS ret [] [g]).d,
  row (pS x [] [g]) (pS ret [] [g]).n,
  row (pS x []) (pA ret [] (some .ro) (.star [markA])).d,
  row (pS x []) (pA ret [] (some .ro) (.star [markB])).d,
  row (pS x []) (pA ret [] (some .ro)).d,
  row (pS x []) (pA ret [] (some .rw)).d,
  row (pS x []) (pA ret [] (some .wo)).d,
  row (pS x []) (pA ret []).d,
  row (pS x []) (pA ret [f, g] (some .ro)).d,
  row (pS x []) (pA ret [f, g] (some .wo)).d,
  row (pS x []) (pA ret [f] (some .ro)).d,
  row (pS x []) (pA ret [f] (some .rw)).d,
  row (pS x []) (pA ret [f] (some .wo)).d,
  row (pS x []) (pA ret [f]).d,
  row (pS x []) (pA ret [g] (some .ro)).d,
  row (pS x []) (pA ret [h] (some .ro)).d,
  row (pS x []) (pA y [f] (some .wo)).d,
  row (pS x []) (pS ret [] [f]).n,
  row (pS x []) (pS ret []).d,
  row (pS x []) (pS ret []).n,
  row (pS x []) (pS ret [f, g, h]).n,
  row (pS x []) (pS ret [f, g] [h]).n,
  row (pS x []) (pS ret [f, g]).n,
  row (pS x []) (pS ret [f]).n,
  row (pS x [f, g] [] T) (pS ret [g] [] T).d,
  row (pS x [f, g]) (pS ret [g]).n,
  row (pS x [f] [] T) (pS ret [f] [] T).d,
  row (pS x [f]) (pA ret [] (some .ro)).d,
  row (pS x [f]) (pS ret []).n,
  row (pS x [f]) (pS ret [f]).n,
  row (pS z []) (pS ret []).n]

/-- Every stored demand pair of the examples; left out: the XF7 pair `(z.g.$, ret.*/∅)` that INV-F$ rules out. -/
def examplePairs : List Pair := [
  pair (pA a [] none T) (pE ret [] S) .rw,
  pair (pA a []) (pS ret []) .rw,
  pair (pA ret [] none T) (pS x [] [] T) .rw,
  pair (pA ret [] none T) (pS x [g] [] T) .rw,
  pair (pA ret []) (pA a []) .rw,
  pair (pA ret []) (pS x []) .rw,
  pair (pA ret []) (pS z []) .rw,
  pair (pA ret [f] (some .ro)) (pS y []) .rw,
  pair (pA ret [f]) (pS y []) .rw,
  pair (pA ret [f]) (pS y [g]) .rw,
  pair (pA ret [g]) (pS z []) .rw,
  pair (pA x [] none T) (pS ret [] [] T) .rw,
  pair (pA x [] none T) (pS ret [g] [] T) .rw,
  pair (pA x []) (pS ret []) .rw,
  pair (pA x []) (pS ret [f]) .rw,
  pair (pA x []) (pS z []) .rw,
  pair (pA x [f] none T) (pS ret [] [] T) .rw,
  pair (pA x [f]) (pS ret []) .rw,
  pair (pA x [g]) (pS ret []) .rw,
  pair (pA z [g] none T) (pS ret [] [] T) .rw,
  pair (pA z [g]) (pS ret []) .rw,
  pair (pA z [h]) (pS y []) .rw,
  pair (pS x [f] [g]) (pS y []) .rw,
  pair (pS x [f] [h]) (pS ret []) .rw,
  pair (pS x [f] [h]) (pS y []) .rw]

theorem wf_examples :
    [polF, polB, pol2, polL1, pol2L1, polG].all Policy.wf ∧ exampleRows.all Row.wf ∧ examplePairs.all Pair.wf ∧
    !(Row.wf (row (pE x []) (pE ret [] .STAR [f]).n)) ∧ !(Pair.wf (pair (pE z [g]) (pS ret []) .rw)) ∧
    !(Row.wf (row (pS x []) pZ.n)) := by
  decide

/-! ## The read sweep: `satisfies` against the engine read on every small pattern -/

def sweepPats : List Pat :=
  [[], [f], [f, g]].flatMap fun path => [Tail.exact, .star, .any none, .must].flatMap fun tail =>
    [Mark.STAR, T].flatMap fun mark => [([] : Excl), [g], [g, h], [f]].map fun excl => ⟨x, path, tail, mark, excl⟩

/-- (a): a STAR leaf with `E ≠ ∅`, `E ⊆ E'` at a concrete must premise `/E'`. -/
def readClassA (j a : Pat) : Bool :=
  j.tail == .must && !j.mark.isStar && a.tail == .star && a.path == j.path && !a.excl.isEmpty && exclSub a.excl j.excl

/-- (b): an `[any]` or must leaf at or below a concrete `[any]` or must premise (the applicable part of a saved read). -/
def readClassB (j a : Pat) : Bool :=
  !j.mark.isStar && (j.tail == .must || j.tail.isMay) && (a.tail == .must || a.tail.isMay) && j.path.isPrefixOf a.path

def readAgrees (run1 : Bool) (role : Role) : Bool :=
  (sweepPats.filter fun j => j.wfPremise && !(run1 && j.tail == .must)).all fun j =>
    ((sweepPats.flatMap fun pattern => [(⟨pattern, .N⟩ : Fact), ⟨pattern, .D⟩]).filter Fact.wf).all fun a =>
      let reference := satisfies j a.toPat (!run1) role
      let engine := selects Catalog.plain run1 (role != .current) role j a
      reference == engine || (readClassA j a.toPat && reference && !engine) ||
        (role != .current && readClassB j a.toPat && !reference && engine)

set_option maxHeartbeats 4000000 in
/-- Over paths `[]`, `x.f`, `x.f.g`, the four tails, the marks `*` and `T`, the exclusions `∅`, `{g}`, `{g, h}`, `{f}`
    and both layers: the engine read (`selects`) equals the reference `satisfies` except class (a) (RX1) in a restricted
    run and class (b) (RX2) in a saved read; in run 1 (no must premise, W8) they are equal. `read_differs` gives one vector of
    each class. -/
theorem read_sweep :
    readAgrees false .current ∧ readAgrees false .savedDirect ∧ readAgrees false .savedOpposite ∧
    readAgrees true .current ∧ readAgrees true .savedDirect := by
  decide

end ApSpec.AnyKindsOps.Ex

/-! ## Axioms -/

#print axioms ApSpec.AnyKindsOps.Ex.flow_at_dollar
#print axioms ApSpec.AnyKindsOps.Ex.flow_at_star
#print axioms ApSpec.AnyKindsOps.Ex.flow_at_any
#print axioms ApSpec.AnyKindsOps.Ex.flow_at_must
#print axioms ApSpec.AnyKindsOps.Ex.taint_at_dollar
#print axioms ApSpec.AnyKindsOps.Ex.taint_at_star
#print axioms ApSpec.AnyKindsOps.Ex.taint_at_any
#print axioms ApSpec.AnyKindsOps.Ex.taint_at_must
#print axioms ApSpec.AnyKindsOps.Ex.flow_above_any
#print axioms ApSpec.AnyKindsOps.Ex.flow_above_must
#print axioms ApSpec.AnyKindsOps.Ex.flow_above_star_ea1
#print axioms ApSpec.AnyKindsOps.Ex.flow_above_none
#print axioms ApSpec.AnyKindsOps.Ex.flow_below
#print axioms ApSpec.AnyKindsOps.Ex.flow_below_run2
#print axioms ApSpec.AnyKindsOps.Ex.flow_apart
#print axioms ApSpec.AnyKindsOps.Ex.taint_above_any
#print axioms ApSpec.AnyKindsOps.Ex.taint_above_must
#print axioms ApSpec.AnyKindsOps.Ex.taint_above_star_ea1
#print axioms ApSpec.AnyKindsOps.Ex.taint_above_none
#print axioms ApSpec.AnyKindsOps.Ex.taint_below
#print axioms ApSpec.AnyKindsOps.Ex.taint_below_dollar
#print axioms ApSpec.AnyKindsOps.Ex.taint_below_run2
#print axioms ApSpec.AnyKindsOps.Ex.taint_apart
#print axioms ApSpec.AnyKindsOps.Ex.ea1g
#print axioms ApSpec.AnyKindsOps.Ex.ea1h
#print axioms ApSpec.AnyKindsOps.Ex.eav1
#print axioms ApSpec.AnyKindsOps.Ex.ese1
#print axioms ApSpec.AnyKindsOps.Ex.ese2
#print axioms ApSpec.AnyKindsOps.Ex.ese3_ese4
#print axioms ApSpec.AnyKindsOps.Ex.es2e1
#print axioms ApSpec.AnyKindsOps.Ex.es2e2
#print axioms ApSpec.AnyKindsOps.Ex.es2e3
#print axioms ApSpec.AnyKindsOps.Ex.es2e4
#print axioms ApSpec.AnyKindsOps.Ex.es2e5
#print axioms ApSpec.AnyKindsOps.Ex.ma_flow_row
#print axioms ApSpec.AnyKindsOps.Ex.ma1
#print axioms ApSpec.AnyKindsOps.Ex.ma2
#print axioms ApSpec.AnyKindsOps.Ex.ma3
#print axioms ApSpec.AnyKindsOps.Ex.ma4
#print axioms ApSpec.AnyKindsOps.Ex.ma5
#print axioms ApSpec.AnyKindsOps.Ex.es3e1
#print axioms ApSpec.AnyKindsOps.Ex.es3e2
#print axioms ApSpec.AnyKindsOps.Ex.es3e3
#print axioms ApSpec.AnyKindsOps.Ex.vk
#print axioms ApSpec.AnyKindsOps.Ex.ds1_ds2_w8
#print axioms ApSpec.AnyKindsOps.Ex.ex1
#print axioms ApSpec.AnyKindsOps.Ex.ex2
#print axioms ApSpec.AnyKindsOps.Ex.ex3
#print axioms ApSpec.AnyKindsOps.Ex.ex4
#print axioms ApSpec.AnyKindsOps.Ex.ex5
#print axioms ApSpec.AnyKindsOps.Ex.sc1a
#print axioms ApSpec.AnyKindsOps.Ex.sc1b_sc1c
#print axioms ApSpec.AnyKindsOps.Ex.sc_c2
#print axioms ApSpec.AnyKindsOps.Ex.nze6c
#print axioms ApSpec.AnyKindsOps.Ex.nze6c_new
#print axioms ApSpec.AnyKindsOps.Ex.e16_c2
#print axioms ApSpec.AnyKindsOps.Ex.ca1
#print axioms ApSpec.AnyKindsOps.Ex.ca2
#print axioms ApSpec.AnyKindsOps.Ex.ca3
#print axioms ApSpec.AnyKindsOps.Ex.ca4_ca5
#print axioms ApSpec.AnyKindsOps.Ex.ca6
#print axioms ApSpec.AnyKindsOps.Ex.ca7_ca8_ca9
#print axioms ApSpec.AnyKindsOps.Ex.ca10
#print axioms ApSpec.AnyKindsOps.Ex.ca11
#print axioms ApSpec.AnyKindsOps.Ex.ca12
#print axioms ApSpec.AnyKindsOps.Ex.ca13
#print axioms ApSpec.AnyKindsOps.Ex.ca15_ca16_ca19
#print axioms ApSpec.AnyKindsOps.Ex.ca17
#print axioms ApSpec.AnyKindsOps.Ex.ca18
#print axioms ApSpec.AnyKindsOps.Ex.ca18'_ca20
#print axioms ApSpec.AnyKindsOps.Ex.mv1_mv4
#print axioms ApSpec.AnyKindsOps.Ex.mv5_mv7
#print axioms ApSpec.AnyKindsOps.Ex.mv8_mv9
#print axioms ApSpec.AnyKindsOps.Ex.ca14
#print axioms ApSpec.AnyKindsOps.Ex.ca14b_ca14c
#print axioms ApSpec.AnyKindsOps.Ex.k1_k2
#print axioms ApSpec.AnyKindsOps.Ex.k3_k4
#print axioms ApSpec.AnyKindsOps.Ex.k5
#print axioms ApSpec.AnyKindsOps.Ex.k6
#print axioms ApSpec.AnyKindsOps.Ex.k7
#print axioms ApSpec.AnyKindsOps.Ex.k8
#print axioms ApSpec.AnyKindsOps.Ex.k9
#print axioms ApSpec.AnyKindsOps.Ex.k10
#print axioms ApSpec.AnyKindsOps.Ex.k11_k12
#print axioms ApSpec.AnyKindsOps.Ex.k13
#print axioms ApSpec.AnyKindsOps.Ex.rv1
#print axioms ApSpec.AnyKindsOps.Ex.rv2
#print axioms ApSpec.AnyKindsOps.Ex.e1_call_empty
#print axioms ApSpec.AnyKindsOps.Ex.e1_call_excl
#print axioms ApSpec.AnyKindsOps.Ex.e1_call_below
#print axioms ApSpec.AnyKindsOps.Ex.e2
#print axioms ApSpec.AnyKindsOps.Ex.e4
#print axioms ApSpec.AnyKindsOps.Ex.e11
#print axioms ApSpec.AnyKindsOps.Ex.e12
#print axioms ApSpec.AnyKindsOps.Ex.e13
#print axioms ApSpec.AnyKindsOps.Ex.e16_call
#print axioms ApSpec.AnyKindsOps.Ex.cells_at
#print axioms ApSpec.AnyKindsOps.Ex.cells_above
#print axioms ApSpec.AnyKindsOps.Ex.cells_below
#print axioms ApSpec.AnyKindsOps.Ex.cells_none
#print axioms ApSpec.AnyKindsOps.Ex.rf1_rf2
#print axioms ApSpec.AnyKindsOps.Ex.nz1_rows
#print axioms ApSpec.AnyKindsOps.Ex.nz2_nz3
#print axioms ApSpec.AnyKindsOps.Ex.nz4_rows
#print axioms ApSpec.AnyKindsOps.Ex.nz5
#print axioms ApSpec.AnyKindsOps.Ex.nz6
#print axioms ApSpec.AnyKindsOps.Ex.lx_cuts
#print axioms ApSpec.AnyKindsOps.Ex.lx_calls
#print axioms ApSpec.AnyKindsOps.Ex.nze_nz1
#print axioms ApSpec.AnyKindsOps.Ex.nze6_nze8
#print axioms ApSpec.AnyKindsOps.Ex.nze_readers
#print axioms ApSpec.AnyKindsOps.Ex.ds15
#print axioms ApSpec.AnyKindsOps.Ex.iae1
#print axioms ApSpec.AnyKindsOps.Ex.iae2
#print axioms ApSpec.AnyKindsOps.Ex.iae3
#print axioms ApSpec.AnyKindsOps.Ex.c5_cut
#print axioms ApSpec.AnyKindsOps.Ex.lf
#print axioms ApSpec.AnyKindsOps.Ex.st1_st5
#print axioms ApSpec.AnyKindsOps.Ex.st6
#print axioms ApSpec.AnyKindsOps.Ex.st7
#print axioms ApSpec.AnyKindsOps.Ex.st8
#print axioms ApSpec.AnyKindsOps.Ex.st9
#print axioms ApSpec.AnyKindsOps.Ex.st10_st11
#print axioms ApSpec.AnyKindsOps.Ex.st7d
#print axioms ApSpec.AnyKindsOps.Ex.z2_vector
#print axioms ApSpec.AnyKindsOps.Ex.insertNew_order_taint
#print axioms ApSpec.AnyKindsOps.Ex.insertNew_order_flow
#print axioms ApSpec.AnyKindsOps.Ex.insertNew_order_taint_must
#print axioms ApSpec.AnyKindsOps.Ex.insertNew40_order
#print axioms ApSpec.AnyKindsOps.Ex.st12
#print axioms ApSpec.AnyKindsOps.Ex.dm1_rw_only_order_vector
#print axioms ApSpec.AnyKindsOps.Ex.insertLift39_order_vector
#print axioms ApSpec.AnyKindsOps.Ex.insertPermitted_order_vector
#print axioms ApSpec.AnyKindsOps.Ex.trees_one_leaf
#print axioms ApSpec.AnyKindsOps.Ex.trees_taint_node
#print axioms ApSpec.AnyKindsOps.Ex.trees_nz5
#print axioms ApSpec.AnyKindsOps.Ex.trees_iae3
#print axioms ApSpec.AnyKindsOps.Ex.sb3_dvn2
#print axioms ApSpec.AnyKindsOps.Ex.guidance_patterns

#print axioms ApSpec.AnyKindsOps.Ex.flow_dollar_entry_life
#print axioms ApSpec.AnyKindsOps.Ex.cp1_taint_only
#print axioms ApSpec.AnyKindsOps.Ex.cp1_cases
#print axioms ApSpec.AnyKindsOps.Ex.eac_above_cases
#print axioms ApSpec.AnyKindsOps.Ex.cp1_current
#print axioms ApSpec.AnyKindsOps.Ex.eac_current_and_rows
#print axioms ApSpec.AnyKindsOps.Ex.hs1
#print axioms ApSpec.AnyKindsOps.Ex.dc1_dc2
#print axioms ApSpec.AnyKindsOps.Ex.dc3_dc6
#print axioms ApSpec.AnyKindsOps.Ex.dc7_dc10
#print axioms ApSpec.AnyKindsOps.Ex.dc11_dc14
#print axioms ApSpec.AnyKindsOps.Ex.pd1_pd2
#print axioms ApSpec.AnyKindsOps.Ex.read_differs
#print axioms ApSpec.AnyKindsOps.Ex.ds12_md6
#print axioms ApSpec.AnyKindsOps.Ex.ma6
#print axioms ApSpec.AnyKindsOps.Ex.e16_k
#print axioms ApSpec.AnyKindsOps.Ex.nze6b_input
#print axioms ApSpec.AnyKindsOps.Ex.run1_cover_keeps_tail
#print axioms ApSpec.AnyKindsOps.Ex.b_discharge_call_cut
#print axioms ApSpec.AnyKindsOps.Ex.c2_cut_carry
#print axioms ApSpec.AnyKindsOps.Ex.c5_carry
#print axioms ApSpec.AnyKindsOps.Ex.pd5
#print axioms ApSpec.AnyKindsOps.Ex.wf_examples
#print axioms ApSpec.AnyKindsOps.Ex.read_sweep
