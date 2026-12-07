import ApSpec.AnyKinds

/-!
  ApSpec.AnyKindsOps — the facts, the summary edges and the demand edges of spec/any-kinds.md, and its three
  operations, as executable definitions:

  1. initial fact emission (C2, spec §4, §4.4, §7.4): a demand entry and an added fact give the starts;
  2. summary intersection with the summary normalization (C5, spec §5, §5.1, §5.2, §6): a raw summary edge and the
     demand pairs of the method give the published rows, and the store keeps them;
  3. summary application (spec §2): a caller fact and a summary edge give the result facts.

  Each operation has a CURRENT form, a transcription of the reference semantics of the engine (`Reference.kt`,
  `RestrictedInitialPolicy.kt`, `AdmittedInitial.kt`, `FlowSummaryNormalization.kt`, `Demand.kt`,
  `DemandStore.intersect`, `StaticGuidance.guidancePattern`), and a NEW form, the rules of the spec. The NEW form
  computes the CURRENT shape on `forget` of its inputs and then adds what the spec adds: the kinds, EA1, ES1-ES3, NF1,
  IA1-IA4, the key rule.

  The fact (`Fact`) has every component that an engine fact has at one leaf: the base (a variable, the static base,
  ZERO), the path of accessors (a field, the array element `[*]`, a class accessor), the tail (`$`, `*`, `[any]` with
  its kind, `[any-taint]`), the mark (`*∖X` or a concrete mark), the field exclusion (a set) and the layer (N or D).
  A pattern (`Pat`) is a fact without a layer (a premise, a demand entry or exit, an added fact before its layer).

  The engine keeps the facts of one base and layer as a tree (`Facts`: `Reach`, `FlowTree`, `TaintTree`, with the
  exclusion, the mark exclusion, the tail and the protection class of the tree, and the kind of each `[any]` leaf);
  `Facts.leafFacts` gives its leaves (`leafViews`), `factsOf` builds one leaf, `Facts.groupKey` and `mergeFacts` are
  the group key and `mergeAddDelta`, and `packFacts` is NZ5 (`packRestrictedSelections`).

  Model limits (named again where they act): the operations act on leaves (a tree is the set of its leaves); a summary
  edge has one premise member in C5 and in application (a premise set, `PremiseSet`, is modeled only in the hand-off,
  `handoffNew`); the mark catalog is a parameter (`Catalog.plain`); marks are the FULL mark mode (every restricted run;
  GROUP is a run-1 mode), so a mark exclusion is a set of full marks (the group atoms of `MarkExclusions` are not
  modeled); the protection class of a TAINT leaf (`nonSubsumable`) is kept only on the tree (`Facts.taint`), not on a
  leaf: no example reads it; the run-1 static service, the mark requests of run 1, the run-2 static completion of C2
  (`StaticEntryLookup`) and of C5 (seed pairs and `StaticPairLookup`, routes 1 and 2) are not modeled (a seed pair can
  be given as a `Pair`); the pairs of a block scope are the pairs of one exit port.

  Round 38 (the precision audit, spec §11.1): `c2Cur`/`c2New` cut the added fact at the field limit before C2 and add
  the run-2 static carry; `publishCur`/`publishNew` run `normalize` (`factsOf`) between NZ4 and the cut and add the
  static carry pair (route 3); summary application reads the caller fact by the production matcher (`selects`,
  `satisfyingPart`), which differs from the reference `satisfies` for saved records and for a STAR fact under a concrete
  must premise, demotes the residual lane of a native must record to D (`nativeRecordLanes`), keeps the tail at a run-1
  cover (`run1CoverFacts`), discharges a backward ZERO result (`completeBackwardSource`) and cuts the call result at the
  field limit; the hand-off projection (`handoffCur`, `handoffNew`, `pairKind`, `builderAddNew`) makes the demand
  pairs; `Policy.wf`, `Row.wf`, `Pair.wf`, `Fact.wf` and the canonical TAINT header of `Facts.wf` are the engine checks.
-/

namespace ApSpec.AnyKindsOps

open ApSpec.AnyKinds (Kind)

/-! ## 1. Accessors, exclusion sets, marks -/

/-- An accessor (`AccessorIdx`): a field, the array element `[*]`, or a class accessor (the first accessor of a static
    path). -/
inductive Acc where
  | fld (name : Nat)
  | elem
  | cls (name : Nat)
  deriving DecidableEq, Repr

/-- `isCounted`: fields and array elements count against the field limit; a class accessor does not
    (`AccessorTable.kt:58`). -/
def Acc.counted : Acc → Bool
  | .fld _ => true
  | .elem => true
  | .cls _ => false

def Acc.isClass : Acc → Bool
  | .cls _ => true
  | _ => false

def Acc.isField : Acc → Bool
  | .fld _ => true
  | _ => false

/-- An injective key; exclusion sets are sorted by it. -/
def Acc.key : Acc → Nat
  | .elem => 0
  | .fld n => 2 * n + 1
  | .cls n => 2 * n + 2

abbrev Path := List Acc

/-- An `ExclusionSet`: the first accessors that a `*`, `[any-taint]` or FLOW `$` fact does not cover. Kept sorted by
    `Acc.key` without repeats, so that list equality is set equality. `[]` is `∅`. -/
abbrev Excl := List Acc

def exclInsert (accessor : Acc) : Excl → Excl
  | [] => [accessor]
  | head :: rest =>
    if accessor.key < head.key then accessor :: head :: rest
    else if accessor.key = head.key then head :: rest
    else head :: exclInsert accessor rest

/-- The canonical set of a list of accessors. -/
def exclOf (accessors : List Acc) : Excl := accessors.foldr exclInsert []

def exclUnion (set1 set2 : Excl) : Excl := set2.foldr exclInsert set1

def exclSub (set1 set2 : Excl) : Bool := set1.all (set2.contains ·)

/-- `ExclusionSet.admits`: the empty suffix, or a suffix whose first accessor is not excluded. -/
def exclAdmits (set : Excl) : Path → Bool
  | [] => true
  | first :: _ => !set.contains first

/-- Sorted sets of mark ids (`MarkSet`). -/
def natInsert (n : Nat) : List Nat → List Nat
  | [] => [n]
  | head :: rest => if n < head then n :: head :: rest else if n = head then head :: rest else head :: natInsert n rest

def natUnion (set1 set2 : List Nat) : List Nat := set2.foldr natInsert set1

def natSub (set1 set2 : List Nat) : Bool := set1.all (set2.contains ·)

def natInter (set1 set2 : List Nat) : List Nat := set1.filter (set2.contains ·)

/-- A mark slot: the abstract mark `*∖X` (`*` is `star []`), or a concrete mark. The mark id `0` is ZERO. -/
inductive Mark where
  | star (excluded : List Nat)
  | conc (mark : Nat)
  deriving DecidableEq, Repr

def Mark.STAR : Mark := .star []

def Mark.isStar : Mark → Bool
  | .star _ => true
  | .conc _ => false

def zeroMark : Nat := 0

/-- The mark catalog (`MarkTable`): group marks and the atom cover. `Catalog.plain` is the engine without a catalog
    (`coversAtom` is equality, no group mark). -/
structure Catalog where
  isGroup : Nat → Bool
  coversAtom : Nat → Nat → Bool

def Catalog.plain : Catalog := ⟨fun _ => false, fun required actual => actual == required⟩

/-- `markSub(i, c)`: the mark `i` admits the mark `c` (`Reference.kt:38-44`). -/
def markSub (cat : Catalog) : Mark → Mark → Bool
  | .star excluded1, .star excluded2 => natSub excluded1 excluded2
  | .star excluded, .conc mark => !excluded.contains mark
  | .conc required, .conc mark => cat.coversAtom required mark
  | .conc _, .star _ => false

/-- `marksMeet` of the restriction (`Reference.kt:215-220`). -/
def marksMeet (cat : Catalog) : Mark → Mark → Bool
  | .conc exitMark, .conc mark => cat.coversAtom exitMark mark || cat.coversAtom mark exitMark
  | .conc exitMark, .star excluded => !excluded.contains exitMark
  | .star excluded, .conc mark => !excluded.contains mark
  | .star _, .star _ => true

/-- `markSubsumes` of the store (`Reference.kt:599-602`). -/
def markSubsumes : Mark → Mark → Bool
  | .conc mark, other => other == .conc mark
  | .star excluded1, .star excluded2 => natSub excluded1 excluded2
  | .star _, .conc _ => false

/-- `compose(to, c)`: the mark of a result (`Reference.kt:367-372`). -/
def compose (to c : Mark) : Option Mark :=
  match to, c with
  | .conc mark, _ => some (.conc mark)
  | .star excluded1, .star excluded2 => some (.star (natUnion excluded1 excluded2))
  | .star excluded, .conc mark => if excluded.contains mark then none else some (.conc mark)

/-! ## 2. Tails, facts, edges -/

/-- The tail. `any kind` is `[any]`: CURRENT and a pattern carry `none`; NEW carries `[ro-any]`, `[wo-any]` or
    `[rw-any]`. The kind is a payload: no CURRENT function reads it (`forget`). -/
inductive Tail where
  | exact
  | star
  | any (kind : Option Kind)
  | must
  deriving DecidableEq, Repr

/-- `Tail.ANY`. -/
def Tail.isMay : Tail → Bool
  | .any _ => true
  | _ => false

/-- `Tail.isAny`: `[any]` or `[any-taint]` (`Facts.kt:9`). -/
def Tail.isAny : Tail → Bool
  | .any _ => true
  | .must => true
  | _ => false

def Tail.forget : Tail → Tail
  | .any _ => .any none
  | tail => tail

inductive Base where
  | var (name : Nat)
  | static
  | zero
  deriving DecidableEq, Repr

inductive Layer where
  | N
  | D
  deriving DecidableEq, Repr

/-- `Layer.or(demand)`. -/
def Layer.orD (layer : Layer) (demand : Bool) : Layer := if demand then .D else layer

inductive Dir where
  | F
  | B
  deriving DecidableEq, Repr

/-- A pattern (`Pattern`): `base.path.tail/excl (mark)`. A premise, a demand entry or exit, an added fact. -/
structure Pat where
  base : Base
  path : Path
  tail : Tail
  mark : Mark
  excl : Excl
  deriving DecidableEq, Repr

/-- A fact (`Conclusion`): a pattern in a layer. A start (`InitialEmission`) is a fact too: its pattern and its
    admitted layer. -/
structure Fact extends Pat where
  layer : Layer
  deriving DecidableEq, Repr

/-- A summary edge (a row): one premise member and one conclusion leaf; the layer of the row is the layer of its
    conclusion. -/
structure Row where
  premise : Pat
  concl : Fact
  deriving DecidableEq, Repr

/-- A demand edge (a demand pair): an entry pattern, an exit pattern, and the pair kind (a payload outside the key,
    spec §7.3). -/
structure Pair where
  entry : Pat
  exit : Pat
  kind : Kind
  deriving DecidableEq, Repr

def Pat.forget (pattern : Pat) : Pat := { pattern with tail := pattern.tail.forget }

def Fact.forget (fact : Fact) : Fact := { fact with tail := fact.tail.forget }

def Row.forget (row : Row) : Row := ⟨row.premise.forget, row.concl.forget⟩

/-- The kind of an `[any]` fact. -/
def Fact.kind (fact : Fact) : Option Kind :=
  match fact.tail with
  | .any kind => kind
  | _ => none

/-- Put a kind on an `[any]` fact; other tails have no kind. -/
def Fact.withKind (kind : Kind) (fact : Fact) : Fact :=
  if fact.tail.isMay then { fact with tail := .any (some kind) } else fact

def Fact.withKindOpt (kind : Option Kind) (fact : Fact) : Fact :=
  match kind with
  | some kind => fact.withKind kind
  | none => fact

/-! ### The engine trees (`Facts`, `Conclusions.kt:5-62`, `Trie.kt`, `LeafViews.kt`)

  The engine keeps the facts of one base and layer in a tree: `Reach` (the ZERO base), `FlowTree` (mark `*∖X`) or
  `TaintTree` (concrete marks). A trie (`TrieNode`) is a canonical form of a finite map from paths to nonempty leaf
  payloads; the model keeps the map as a list. `Fact` above is one leaf view (`leafViews`); every operation of this
  file reads leaves (`ops.leaves`), so a tree is the set of its leaf facts. NEW: the kind is a payload of each `[any]`
  leaf: per path in a FLOW tree, per path and mark in a TAINT tree. -/

/-- `TaintLeaves`: the marks of the `$` leaves and of the `anyTail` leaves at one trie node. -/
structure TaintLeaf where
  exact : List Nat
  any : List Nat
  deriving DecidableEq, Repr

inductive Facts where
  /-- `Reach`: the canonical zero fact `zero.$(ZERO)` in a layer. -/
  | reach (layer : Layer)
  /-- `FlowTree(base, layer, exclusion, markExclusion, root, tail)`: every leaf is `base.path.tail/excl (*∖markExcl)`;
      `kinds` gives the kind of each `[any]` leaf path. -/
  | flow (base : Base) (layer : Layer) (excl : Excl) (markExcl : List Nat) (tail : Tail) (leaves : List Path)
      (kinds : List (Path × Kind))
  /-- `TaintTree(base, layer, root, exclusion, anyTail, nonSubsumable)`: a node at `path` with `⟨exact, any⟩` gives the
      leaves `base.path.$(m)/∅` for `m ∈ exact` and `base.path.anyTail/excl (m)` for `m ∈ any`; `isProtected` is
      `nonSubsumable ≠ null` (`protectionClass`); `kinds` gives the kind of each `[any]` leaf (path, mark). -/
  | taint (base : Base) (layer : Layer) (excl : Excl) (anyTail : Tail) (leaves : List (Path × TaintLeaf))
      (isProtected : Bool) (kinds : List ((Path × Nat) × Kind))
  deriving DecidableEq, Repr

def kindAt {κ : Type} [BEq κ] (kinds : List (κ × Kind)) (key : κ) : Option Kind :=
  (kinds.find? (·.1 == key)).map (·.2)

/-- `leafViews`: the leaf facts of a tree, in its layer. -/
def Facts.leafFacts : Facts → List Fact
  | .reach layer => [⟨⟨.zero, [], .exact, .conc zeroMark, []⟩, layer⟩]
  | .flow base layer excl markExcl tail leaves kinds =>
    leaves.map fun path => (⟨⟨base, path, tail, .star markExcl, excl⟩, layer⟩ : Fact).withKindOpt (kindAt kinds path)
  | .taint base layer excl anyTail leaves _ kinds =>
    leaves.flatMap fun (path, leaf) =>
      leaf.exact.map (fun mark => (⟨⟨base, path, .exact, .conc mark, []⟩, layer⟩ : Fact)) ++
      leaf.any.map fun mark =>
        (⟨⟨base, path, anyTail, .conc mark, excl⟩, layer⟩ : Fact).withKindOpt (kindAt kinds (path, mark))

/-- The `init` checks of the trees: a nonempty root; a FLOW `[any]` leaf is D with `∅`; a TAINT exclusion needs an
    `[any-taint]` or `*` tail and an `any` mark; `anyTail ∈ {*, [any], [any-taint]}`; no ZERO base in a tree. -/
def Facts.wf : Facts → Bool
  | .reach _ => true
  | .flow base layer excl _ tail leaves _ =>
    base != .zero && !leaves.isEmpty && (!tail.isMay || (layer == .D && excl.isEmpty))
  | .taint base _ excl anyTail leaves _ _ =>
    let hasAny := leaves.any fun (_, leaf) => !leaf.any.isEmpty
    base != .zero && leaves.any (fun (_, leaf) => !leaf.exact.isEmpty || !leaf.any.isEmpty) &&
      (anyTail == .star || anyTail.isAny) &&
      (excl.isEmpty || (!anyTail.isMay && hasAny)) &&
      -- the canonical header of `ApManager.taintTree` (`ApManager.kt:154-158`): no `any` leaf, no `anyTail` and no E
      (hasAny || (anyTail == .must && excl.isEmpty))

/-- `GroupKey`: trees of one key merge into one (`mergeAddDelta`); `kind`: 0 REACH, 1 FLOW, 2 TAINT. -/
structure GroupKey where
  kind : Nat
  layer : Layer
  base : Base
  excl : Excl
  markExcl : List Nat
  tail : Tail
  isProtected : Bool
  deriving DecidableEq, Repr

def Facts.groupKey : Facts → GroupKey
  | .reach layer => ⟨0, layer, .zero, [], [], .exact, false⟩
  | .flow base layer excl markExcl tail _ _ => ⟨1, layer, base, excl, markExcl, tail, false⟩
  | .taint base layer excl anyTail _ isProtected _ => ⟨2, layer, base, excl, [], anyTail, isProtected⟩

def countCounted (path : Path) : Nat := path.countP Acc.counted

/-- `tailAdmits`: the suffix `rest` below the pattern path is a location of the pattern. -/
def Pat.tailAdmits (pattern : Pat) (rest : Path) : Bool :=
  match pattern.tail with
  | .star | .must => exclAdmits pattern.excl rest
  | .any _ => true
  | .exact => rest.isEmpty

def dedup {α : Type} [BEq α] (list : List α) : List α :=
  list.foldl (fun acc item => if acc.contains item then acc else acc ++ [item]) []

/-! ## 3. Reference geometry (`Reference.kt`) -/

/-- `tailSub(i, c)`. -/
def tailSub (i c : Pat) : Bool :=
  match i.tail with
  | .any _ => true
  | .exact => c.tail == .exact
  | .star | .must =>
    match c.tail with
    | .exact => true
    | .any _ => i.excl.isEmpty
    | .star | .must => exclSub i.excl c.excl

/-- `covers(i, c)`: every location of `c`, with its mark, is a location of `i`. -/
def covers (cat : Catalog) (i c : Pat) : Bool :=
  i.base == c.base && markSub cat i.mark c.mark && i.path.isPrefixOf c.path &&
    (if c.path.length == i.path.length then tailSub i c else i.tailAdmits (c.path.drop i.path.length))

def overlap (a b : Pat) : Bool :=
  if a.base != b.base then false
  else if a.path.isPrefixOf b.path then a.tailAdmits (b.path.drop a.path.length)
  else if b.path.isPrefixOf a.path then b.tailAdmits (a.path.drop b.path.length)
  else false

def applicable (j a : Pat) : Bool := covers Catalog.plain j a && (!j.tail.isAny || a.tail.isAny)

def inside (j a : Pat) : Bool := covers Catalog.plain { a with mark := .STAR } j && markSub Catalog.plain j.mark a.mark

/-- `SummaryReadRole`. -/
inductive Role where
  | current
  | savedDirect
  | savedOpposite
  deriving DecidableEq, Repr

/-- `satisfies(j, a)`: the caller fact `a` reads the premise `j` (`Reference.kt:185-201`). -/
def satisfies (j a : Pat) (restricted : Bool) (role : Role) : Bool :=
  if a.tail == .star && j.path.length > a.path.length && a.path.isPrefixOf j.path && role != .savedOpposite then false
  else if j.tail == .star && (a.tail == .star || a.tail == .must) && j.base == a.base && j.path == a.path &&
    markSub Catalog.plain j.mark a.mark then true
  else if j.tail == .must && j.mark.isStar then
    a.tail == .must && markSub Catalog.plain j.mark a.mark &&
      covers Catalog.plain { a with mark := .STAR } { j with mark := .STAR }
  else if !restricted then applicable j a || inside j a
  else if j.tail == .star && j.excl.isEmpty && j.mark == .STAR then overlap j a
  else inside j a || ((j.mark == .STAR || j.tail == .star) && applicable j a)

/-- `normalizeDemandFieldExclusion`: a FLOW STAR demand pattern has no exclusion (W7, NZ2, HN5). -/
def normalizeDemandFieldExclusion (pattern : Pat) : Pat :=
  if pattern.mark.isStar && pattern.tail == .star && !pattern.excl.isEmpty then { pattern with excl := [] }
  else pattern

def insideLoc (j d : Pat) : Bool := covers Catalog.plain { d with mark := .STAR } { j with mark := .STAR }

def insideDemand (cat : Catalog) (j d : Pat) : Bool :=
  let entry := normalizeDemandFieldExclusion d
  insideLoc j entry && markSub cat entry.mark j.mark

/-- `meetConclusion` (`Reference.kt:222-228`). -/
def meetConclusion (sc : Fact) (dp : Pat) : Fact :=
  if !sc.tail.isAny then sc
  else if dp.tail == .exact then
    { sc with tail := .exact, excl := if sc.mark.isStar && sc.tail == .must then sc.excl else [] }
  else if sc.tail == .must && dp.tail == .star then { sc with excl := exclUnion sc.excl dp.excl }
  else sc

/-- `restrictConclusionOnly(sc, exit)`: the restriction of a conclusion by the exit pattern (`Reference.kt:236-262`). -/
def restrictConclusionOnly (cat : Catalog) (sc : Fact) (exit : Pat) : Option Fact :=
  let dp := normalizeDemandFieldExclusion exit
  if !marksMeet cat dp.mark sc.mark then none
  else if sc.base != dp.base then none
  else
    let p := dp.path
    let q := sc.path
    if q == p then some (meetConclusion sc dp)
    else if p.isPrefixOf q then (if dp.tailAdmits (q.drop p.length) then some sc else none)
    else if q.isPrefixOf p then
      match sc.tail with
      | .any _ | .must =>
        if !exclAdmits sc.excl (p.drop q.length) then none
        else if dp.tail == .exact then some { sc with path := p, tail := .exact, excl := [] }
        else some { sc with path := p, excl := if sc.tail == .must && dp.tail == .star then dp.excl else [] }
      | .star => if exclAdmits sc.excl (p.drop q.length) then some sc else none
      | .exact => none
    else none

/-- `PathEdge`: `from → to` with the shared exclusion and the must exclusions of the premise and the target. The `excl`
    fields of `frm` and `to` are not read. -/
structure Edge where
  frm : Pat
  to : Pat
  excl : Excl
  fromExcl : Excl
  toExcl : Excl
  deriving DecidableEq, Repr

/-- `summaryEdge(j, g)` (`Reference.kt:82-89`). -/
def summaryEdge (j g : Pat) : Edge :=
  let jOwn := j.tail == .must
  let gOwn := g.tail == .must
  { frm := { j with excl := [] }, to := { g with excl := [] },
    excl := exclUnion (if jOwn then [] else j.excl) (if gOwn then [] else g.excl),
    fromExcl := if jOwn then j.excl else [],
    toExcl := if gOwn then g.excl else [] }

def Edge.premiseAdmits (edge : Edge) (rest : Path) : Bool :=
  match edge.frm.tail with
  | .exact => rest.isEmpty
  | .must => exclAdmits edge.fromExcl rest
  | _ => exclAdmits edge.excl rest

structure Shape where
  path : Path
  tail : Tail
  excl : Excl
  demand : Bool

/-- `below(c, edge, r)`: the fact is at or below the premise, `r` is the suffix (`Reference.kt:271-291`). -/
def below (c : Fact) (edge : Edge) (rest : Path) : Option Shape :=
  if !edge.premiseAdmits rest then none
  else
    let to := edge.to
    if to.tail == .star && !rest.isEmpty && !exclAdmits edge.excl rest then none
    else
      match to.tail with
      | .star =>
        if !rest.isEmpty then some ⟨to.path ++ rest, c.tail, c.excl, false⟩
        else if c.tail == .exact then
          some ⟨to.path, .exact, if c.mark.isStar then exclUnion c.excl edge.excl else [], false⟩
        else if c.tail.isMay then some ⟨to.path, .any none, [], true⟩
        else some ⟨to.path, c.tail, exclUnion c.excl edge.excl, false⟩
      | .any _ => some ⟨to.path, .any none, [], true⟩
      | .must => some ⟨to.path, .must, edge.toExcl, false⟩
      | .exact => some ⟨to.path, .exact, [], false⟩

def Edge.isExcludedIdentityKeep (edge : Edge) : Bool :=
  edge.frm.base == edge.to.base && edge.frm.path == edge.to.path && edge.frm.tail == .star &&
    edge.to.tail == .star && !edge.excl.isEmpty

/-- `above(c, edge, r)`: the fact is strictly above the premise, `r` is the rest of the premise path
    (`Reference.kt:297-319`). -/
def above (c : Fact) (edge : Edge) (rest : Path) : Option Shape :=
  let admitted := match c.tail with
    | .star | .must => exclAdmits c.excl rest
    | .any _ => true
    | .exact => false
  if !admitted then
    if c.tail == .exact && c.mark.isStar && edge.isExcludedIdentityKeep && exclAdmits c.excl rest then
      some ⟨edge.to.path, .any none, [], true⟩
    else none
  else
    let to := edge.to
    if c.tail != .must then some ⟨to.path, if to.tail == .exact then .exact else .any none, [], true⟩
    else
      match to.tail with
      | .exact => some ⟨to.path, .exact, if c.mark.isStar && rest.isEmpty then c.excl else [], false⟩
      | .must => some ⟨to.path, .must, edge.toExcl, false⟩
      | .any _ => some ⟨to.path, .any none, [], true⟩
      | .star => some ⟨to.path, .must, edge.excl, false⟩

/-- `normalize(f, excl, demand)`: the layer, LD1 (a FLOW `$` or must fact in D is `[any]`) and W6 (`[any]` is D)
    (`Reference.kt:374-383`). -/
def normalize (fact : Pat) (excl : Excl) (demand : Bool) : Fact :=
  let layer := if demand then Layer.D else .N
  if demand && fact.mark.isStar && (fact.tail == .exact || fact.tail == .must) then
    ⟨{ fact with tail := .any none, excl := [] }, .D⟩
  else if fact.tail.isMay then ⟨{ fact with excl := [] }, .D⟩
  else if fact.tail == .must then ⟨{ fact with excl := excl }, layer⟩
  else ⟨{ fact with excl := if fact.tail == .exact && !fact.mark.isStar then [] else excl }, layer⟩

inductive Outcome where
  | noFact
  | fact (fact : Fact)
  | request (mark : Nat)
  | positionRequest (path : Path)
  deriving DecidableEq, Repr

def rootOrClass (path : Path) : Bool :=
  match path with
  | [] => true
  | [accessor] => accessor.isClass
  | _ => false

/-- `concat(c, edge)`: one edge on one fact (`Reference.kt:330-365`). -/
def concat (c : Fact) (edge : Edge) (edgeDemand staticIdentity restricted run1 : Bool) : Outcome :=
  let frm := edge.frm
  if c.base != frm.base then .noFact
  else
    let p := frm.path
    let q := c.path
    let isAbove := p.length > q.length && q.isPrefixOf p
    let shape := if p.isPrefixOf q then below c edge (q.drop p.length)
      else if isAbove then above c edge (p.drop q.length) else none
    match shape with
    | none => .noFact
    | some shape =>
      if staticIdentity && frm.base == .static && isAbove && rootOrClass q then .positionRequest (p.take 2)
      else
        let gate : Option Outcome := match frm.mark with
          | .conc premiseMark =>
            match c.mark with
            | .conc mark => if mark != premiseMark then some .noFact else none
            | .star excluded =>
              if excluded.contains premiseMark then some .noFact
              else if restricted then some .noFact
              else some (.request premiseMark)
          | .star _ => none
        match gate with
        | some outcome => outcome
        | none =>
          match compose edge.to.mark c.mark with
          | none => .noFact
          | some mark =>
            let cover := run1 && !shape.excl.isEmpty
            .fact (normalize ⟨edge.to.base, shape.path, shape.tail, mark, []⟩ (if cover then [] else shape.excl)
              (c.layer == .D || edgeDemand || shape.demand || cover))

/-- The index of the first counted accessor beyond `budget` counted accessors. -/
def cutIndex (budget : Nat) : Nat → Nat → Path → Option Nat
  | _, _, [] => none
  | counted, index, accessor :: rest =>
    if accessor.counted then
      if counted + 1 > budget then some index else cutIndex budget (counted + 1) (index + 1) rest
    else cutIndex budget counted (index + 1) rest

/-- `limit(c, fieldLimit)`: the cut before the counted accessor past the budget: `[any]` D with `∅`
    (`Reference.kt:396-403`). -/
def limit (c : Fact) (budget : Nat) : Fact :=
  match cutIndex budget 0 0 c.path with
  | none => c
  | some index => ⟨{ c.toPat with path := c.path.take index, tail := .any none, excl := [] }, .D⟩

/-- `subsumes(s, n)`: the store cover, one layer (`Reference.kt:587-597`). -/
def subsumes (s n : Fact) : Bool :=
  if s.base != n.base || s.layer != n.layer || !markSubsumes s.mark n.mark then false
  else
    match s.tail with
    | .any _ => s.path.isPrefixOf n.path
    | .must =>
      n.tail == .must && s.path.isPrefixOf n.path &&
        (if n.path.length == s.path.length then exclSub s.excl n.excl
         else exclAdmits s.excl (n.path.drop s.path.length))
    | .star => n.tail == .star && s.path == n.path && exclSub s.excl n.excl
    | .exact => n.tail == .exact && s.path == n.path

/-- `guidancePattern`: the pattern that a leaf or a premise gives a demand pair (`StaticGuidance.kt:50-57`). -/
def guidancePattern (pattern : Pat) : Pat :=
  let located := if pattern.tail == .must then { pattern with tail := .any none, excl := [] } else pattern
  let mark := if located.mark.isStar then Mark.STAR else located.mark
  normalizeDemandFieldExclusion { located with mark := mark }

/-! ## 4. The C2 policy (`RestrictedInitialPolicy.kt`, `AdmittedInitial.kt`) -/

/-- One run's C2 policy: the run index (≥ 2), the field limit, the direction, the mark catalog. -/
structure Policy where
  run : Nat
  fieldLimit : Nat
  dir : Dir
  cat : Catalog

def Policy.fitsBudget (policy : Policy) (pattern : Pat) : Bool := countCounted pattern.path ≤ policy.fieldLimit

def canonicalZero (pattern : Pat) : Bool :=
  pattern.path.isEmpty && pattern.tail == .exact && pattern.excl.isEmpty && pattern.mark == .conc zeroMark

def validDemand (pattern : Pat) : Bool :=
  !(pattern.tail == .exact && !pattern.mark.isStar && !pattern.excl.isEmpty) &&
    (pattern.base != .zero || canonicalZero pattern)

def Policy.legalInitial (policy : Policy) (pattern : Pat) : Bool :=
  if !policy.fitsBudget pattern || pattern.tail.isMay || (pattern.tail == .must && policy.dir == .B) then false
  else if (match pattern.mark with | .conc mark => policy.cat.isGroup mark | .star _ => false) then false
  else if pattern.tail != .star && pattern.tail != .must && !pattern.excl.isEmpty then false
  else if (match pattern.mark with | .star excluded => !excluded.isEmpty | .conc _ => false) then false
  else if pattern.base == .zero then canonicalZero pattern
  else if pattern.base != .static || pattern.mark.isStar then true
  else
    match pattern.path with
    | [first] => first.isClass && pattern.tail == .exact
    | first :: second :: _ => first.isClass && second.isField
    | [] => false

def firstCountedFrom : Nat → Path → Option Nat
  | _, [] => none
  | index, accessor :: rest => if accessor.counted then some index else firstCountedFrom (index + 1) rest

/-- `firstFieldEnd(base, prefix, path)`: the end of the first counted accessor below the prefix; a static path keeps its
    class and field anchor (`:160-165`). -/
def firstFieldEnd (base : Base) (pre path : Path) : Option Nat :=
  match firstCountedFrom pre.length (path.drop pre.length) with
  | none => none
  | some index =>
    let finish := index + 1
    let anchored := match path with
      | first :: second :: _ => first.isClass && second.isField
      | _ => false
    if base == .static && (finish < 2 || !anchored) then none else some finish

def Policy.boundMark (policy : Policy) (required actual : Mark) : Mark :=
  match required, actual with
  | .conc mark, .conc _ => if policy.cat.isGroup mark then actual else required
  | _, _ => required

def Policy.renderedMark (policy : Policy) (required rendered : Mark) : Bool :=
  if required.isStar then rendered == required
  else !rendered.isStar && markSub policy.cat required rendered

/-- `emit(demand, actual)`: the primary start of C2 (`RestrictedInitialPolicy.emit`, `:15-64`). -/
def Policy.emit (policy : Policy) (demand actual : Pat) : Option Pat :=
  if !validDemand demand then none
  else
    let d := normalizeDemandFieldExclusion demand
    if d.base != actual.base || !markSub policy.cat d.mark actual.mark then none
    else if d.base == .zero && !canonicalZero actual then none
    else if !policy.fitsBudget d || !policy.fitsBudget actual then none
    else if d.tail == .exact && actual.tail.isMay && d.mark.isStar then none
    else
      let p := d.path
      let q := actual.path
      let mark := policy.boundMark d.mark actual.mark
      let result : Path → Tail → Excl → Option Pat := fun path tail excl =>
        let value : Pat := ⟨d.base, path, tail, mark, excl⟩
        if policy.legalInitial value then some value else none
      if q == p then
        match d.tail with
        | .any _ =>
          match actual.tail with
          | .star => result p .star []
          | .exact => result p .exact []
          | .any _ => result p .star []
          | .must => result p .must actual.excl
        | .star | .exact => result p .exact []
        | .must => none
      else if p.isPrefixOf q then
        if !d.tailAdmits (q.drop p.length) then none
        else
          match d.tail with
          | .star => if policy.run == 2 then result p .star d.excl else none
          | .any _ =>
            match firstFieldEnd d.base p q with
            | none => none
            | some finish =>
              let tail := if !mark.isStar && actual.tail == .exact && finish == q.length then Tail.exact else Tail.star
              result (q.take finish) tail []
          | _ => none
      else if q.isPrefixOf p && actual.tail.isAny && actual.tailAdmits (p.drop q.length) then
        match d.tail with
        | .any _ =>
          match actual.tail with
          | .any _ => result p .star []
          | .must => result p .must d.excl
          | _ => none
        | .star | .exact => result p .exact []
        | .must => none
      else none

def intrinsicLayer (tail : Tail) (mark : Mark) (zero : Bool) : Layer :=
  if zero then .N
  else if tail.isMay then .D
  else if tail == .star && !mark.isStar then .D
  else .N

/-- `admissionLayer(emitted, actual, supplied)`: the layer of a start (`AdmittedInitial.kt:25-30`). -/
def admissionLayer (emitted actual : Pat) (supplied : Layer) : Layer :=
  let intrinsic := intrinsicLayer emitted.tail emitted.mark (emitted.base == .zero)
  if emitted.base == .zero || emitted.mark.isStar then intrinsic
  else intrinsic.orD (supplied == .D || (emitted.tail == .exact && actual.tail.isMay))

def Policy.emitAdmission (policy : Policy) (demand actual : Pat) (layer : Layer) : Option Fact :=
  (policy.emit demand actual).map fun start => ⟨start, admissionLayer start actual layer⟩

/-- The companion `x.p.$` N (mark `*`) of an `[any]` entry `x.p` (`:80-84`). -/
def companion (demand : Pat) : Fact := ⟨⟨demand.base, demand.path, .exact, .STAR, []⟩, .N⟩

def companionApplies (demand actual : Pat) : Bool :=
  demand.tail.isMay && actual.path.length > demand.path.length && demand.path.isPrefixOf actual.path

/-- CURRENT `emitAdmissions`: the primary, its FLOW form (a concrete STAR primary with the mark `*`, N), the companion
    (`:73-87`). -/
def Policy.emitAdmissions (policy : Policy) (demand actual : Pat) (layer : Layer) : List Fact :=
  match policy.emitAdmission demand actual layer with
  | none => []
  | some primary =>
    let flowForm : List Fact :=
      if primary.tail == .star && !primary.mark.isStar then [⟨{ primary.toPat with mark := .STAR }, .N⟩] else []
    dedup ([primary] ++ flowForm ++ (if companionApplies demand actual then [companion demand] else []))

/-- `canEmitInitial(demand, initial)`: the C2 image (`:90-111`). -/
def Policy.canEmitInitial (policy : Policy) (demand initial : Pat) : Bool :=
  if !validDemand demand then false
  else
    let d := normalizeDemandFieldExclusion demand
    if !policy.legalInitial initial || !policy.fitsBudget d || d.base != initial.base ||
      !policy.renderedMark d.mark initial.mark then false
    else
      let p := d.path
      let q := initial.path
      if q == p then
        match initial.tail with
        | .exact => initial.excl.isEmpty && d.tail != .must
        | .any _ => false
        | .must => d.tail.isMay
        | .star =>
          (initial.excl.isEmpty && d.tail.isMay) ||
            (policy.run == 2 && d.tail == .star && initial.excl == d.excl && decide (countCounted p < policy.fieldLimit) &&
              !(initial.base == .static && p.length == 1))
      else if !d.tail.isMay || !p.isPrefixOf q || !d.tailAdmits (q.drop p.length) then false
      else
        match firstFieldEnd d.base p q with
        | none => false
        | some finish =>
          finish == q.length && initial.excl.isEmpty &&
            (initial.tail == .star || (initial.tail == .exact && !initial.mark.isStar))

/-- CURRENT `canStoreInitial(entry, stored)`: C5 binds a start to a pair only inside the C2 image of its entry; the
    FLOW-form clause admits a FLOW STAR start under a TAINT entry (`:113-127`). -/
def Policy.canStoreInitial (policy : Policy) (entry stored : Pat) : Bool :=
  let fits : Pat → Bool := fun raw => policy.canEmitInitial entry raw && insideDemand policy.cat raw entry
  let primaryImage : Pat → Bool := fun candidate =>
    fits candidate ||
      (candidate.mark.isStar && candidate.tail == .star && candidate.excl.isEmpty &&
        fits { candidate with tail := .exact })
  if !validDemand entry then false
  else if primaryImage stored then true
  else if stored.mark != .STAR || stored.tail != .star || entry.mark.isStar then false
  else primaryImage { stored with mark := entry.mark }

/-! ### The engine checks: which facts, rows, pairs and runs exist

  The engine rejects (throws on) every value outside these predicates; the operations below are defined on every value.
  `Ex.wf_examples` checks the policies, every compiled row and every stored pair of the examples, and names the inputs
  that are not compiled or stored (a raw C5 input before NZ1, the XF7 pair that INV-F$ rules out). `Row.wf` is the check
  of a compiled row: a raw C5 input is checked after NZ1. -/

/-- A restricted run (`RunConfig.kt:42`): run `k ≥ 2` is forward when `k` is odd and backward when `k` is even; the
    field limit is positive (`ApMode`). -/
def Policy.wf (policy : Policy) : Bool :=
  policy.run ≥ 2 && policy.fieldLimit ≥ 1 && (policy.dir == if policy.run % 2 == 1 then Dir.F else Dir.B)

def noMarkExcl (pattern : Pat) : Bool :=
  match pattern.mark with
  | .star excluded => excluded.isEmpty
  | .conc _ => true

/-- A fact leaf as `leafViews` gives it (`Conclusions.kt`, `LeafViews.kt`): the ZERO base has only the canonical zero
    fact; an `[any]` leaf is D with `∅` (FLOW: the tree check; TAINT: every producer, `EdgeApplication.put`,
    `Results.taint`); a concrete `$` leaf has `∅`; an exclusion only on a STAR, must or FLOW `$` leaf. -/
def Fact.wf (c : Fact) : Bool :=
  (c.base != .zero || canonicalZero c.toPat) && (!c.tail.isMay || (c.excl.isEmpty && c.layer == .D)) &&
    (c.tail != .exact || c.mark.isStar || c.excl.isEmpty)

/-- A premise member (`InitialAp`, `Premise.kt:20-33`): no mark exclusion; only a STAR or must premise excludes
    fields; the ZERO base has only the canonical zero fact. -/
def Pat.wfPremise (j : Pat) : Bool :=
  noMarkExcl j && (j.tail == .star || j.tail == .must || j.excl.isEmpty) && (j.base != .zero || canonicalZero j)

/-- `CompiledEdge.init` (`EdgeApplication.kt:22-34`; `concat` S7 `Reference.kt:333-336`). -/
def Edge.wf (edge : Edge) : Bool :=
  noMarkExcl edge.frm && (edge.to.mark.isStar || !edge.frm.mark.isStar) &&
    (edge.frm.tail != .exact || edge.to.tail != .star || edge.frm.mark.isStar) &&
    (edge.to.tail != .must || !edge.to.mark.isStar || edge.frm.mark.isStar) &&
    (edge.frm.tail == .star || edge.to.tail == .star || edge.excl.isEmpty) &&
    (edge.frm.tail == .must || edge.fromExcl.isEmpty) && (edge.to.tail == .must || edge.toExcl.isEmpty)

/-- A summary row: a premise member, a conclusion leaf, and the compiled edge of the two (`leafKinds`,
    `Summary.kt:184-221`). -/
def Row.wf (row : Row) : Bool := row.premise.wfPremise && row.concl.wf && (summaryEdge row.premise row.concl.toPat).wf

/-- A demand pair as `DemandStore.Builder.add` stores it (`DemandStore.kt:431-462`), after
    `normalizeDemandFieldExclusion`: a ZERO endpoint makes a control pair; a data pair has no must tail and no mark
    exclusion, a FLOW entry has the tail `[any]` or `*` (INV-F$), a `$` exit needs a concrete entry mark, and only a STAR
    endpoint excludes fields. The engine pair has an optional exit (`DemandPattern.exit`); the hand-off always gives one,
    and a pair without an exit feeds only the C2 entry index, so the model has none. -/
def Pair.wf (pair : Pair) : Bool :=
  let entry := normalizeDemandFieldExclusion pair.entry
  let exit := normalizeDemandFieldExclusion pair.exit
  if entry.base == .zero || exit.base == .zero then
    (entry.base != .zero || canonicalZero entry) && (exit.base != .zero || canonicalZero exit)
  else
    entry.tail != .must && exit.tail != .must && noMarkExcl entry && noMarkExcl exit &&
      (!entry.mark.isStar || entry.tail.isMay || entry.tail == .star) &&
      (exit.tail != .exact || !entry.mark.isStar) &&
      (entry.tail == .star || entry.excl.isEmpty) && (exit.tail == .star || exit.excl.isEmpty)

/-! ## 5. Operation 1: initial fact emission (C2), CURRENT and NEW (spec §4, §4.4, §7.4) -/

/-- CURRENT C2 of one entry and one added fact. -/
def Policy.c2CurCell (policy : Policy) (entry : Pat) (added : Fact) : List Fact :=
  policy.emitAdmissions entry.forget added.toPat.forget added.layer

/-- NF1: `emitAdmissions` without the FLOW form: the primary and the companion. CP1 (spec §4.3): the companion only at
    an entry with the mark `*` (a FLOW entry). `cp1 := false` is NF1 alone, for the comparison of §4.3. -/
def Policy.emitAdmissionsNF1 (policy : Policy) (demand actual : Pat) (layer : Layer) (cp1 : Bool := true) :
    List Fact :=
  match policy.emitAdmission demand actual layer with
  | none => []
  | some primary =>
    primary :: (if (!cp1 || demand.mark.isStar) && companionApplies demand actual then [companion demand] else [])

/-- EA1 (§4.4): a STAR added fact strictly above the entry, whose exclusion admits the first accessor of the rest of
    the entry path, gets the start `x.q.*(boundMark)/∅` at its own path. The guards of `emit` before the position test
    apply (EX1, EX3); `legalInitial` applies to the start (EX2, EX4). -/
def Policy.ea1 (policy : Policy) (demand actual : Pat) : Option Pat :=
  if !validDemand demand then none
  else
    let d := normalizeDemandFieldExclusion demand
    if d.base != actual.base || !markSub policy.cat d.mark actual.mark then none
    else if d.base == .zero && !canonicalZero actual then none
    else if !policy.fitsBudget d || !policy.fitsBudget actual then none
    else
      let p := d.path
      let q := actual.path
      if actual.tail == .star && q.length < p.length && q.isPrefixOf p && actual.tailAdmits (p.drop q.length) &&
        d.tail != .must then
        let start : Pat := ⟨d.base, q, .star, policy.boundMark d.mark actual.mark, []⟩
        if policy.legalInitial start then some start else none
      else none

/-- NEW C2 of one entry, its `entryKind` and one added fact (`emitNEW`, spec §4). The first case that applies:
    EA1; at an `[any]` entry with `entryKind = ro`: ES1 (mark `*`) and ES2 (concrete mark), the `$` start of a STAR entry
    at or above the entry, below it the companion only (ES1f) or nothing (ES2f); at an `[any]` entry with
    `entryKind = wo`, below it: the primary only (ES3); otherwise NF1 with CP1 (the companion only at a FLOW entry). The companion of ES1f needs the CURRENT primary,
    as every companion (E3-S2), so EX1 and EX2 keep their CURRENT result. EE1: below a STAR entry the added fact must
    pass the entry exclusion as the pair made it (`entryExcl`, §4, §7.3), also for the mark `*`, whose exclusion
    `normalizeDemandFieldExclusion` drops (`:17`); the start stays `x.p.*/∅`. The model keeps the produced exclusion in
    the pair entry, and `c2New` unions the starts of the entries of one path, which is the test against the
    intersection `entryExcl`. -/
def Policy.emitNew (policy : Policy) (entry : Pat) (entryKind : Kind) (added : Fact) (cp1 : Bool := true) :
    List Fact :=
  let d := entry.forget
  let a := added.toPat.forget
  match policy.ea1 d a with
  | some start => [⟨start, admissionLayer start a added.layer⟩]
  | none =>
    let isBelow := d.path.length < a.path.length && d.path.isPrefixOf a.path
    if d.tail == .star && isBelow && !exclAdmits d.excl (a.path.drop d.path.length) then []
    else if d.tail.isMay && entryKind == .ro then
      if isBelow then
        if !d.mark.isStar then []
        else if (policy.emitAdmission d a added.layer).isSome then [companion d] else []
      else (policy.emitAdmission { d with tail := .star, excl := [] } a added.layer).toList
    else if d.tail.isMay && entryKind == .wo && isBelow then (policy.emitAdmission d a added.layer).toList
    else policy.emitAdmissionsNF1 d a added.layer cp1

/-- `entryKind`: the join of the pair kinds of the pairs with this entry pattern (PD5). -/
def entryKindOf (pairs : List Pair) (entry : Pat) : Kind :=
  match (pairs.filter fun pair => pair.entry.forget == entry.forget).map (·.kind) with
  | [] => .rw
  | kind :: kinds => kinds.foldl Kind.join kind

def entriesOf (pairs : List Pair) : List Pat := dedup (pairs.map fun pair => pair.entry.forget)

/-- The run-2 static carry entry of a static added fact: CURRENT `guidancePattern(a)`; NEW (SC1) the same with the
    mark `*` (§7.4). The carry has no producer row, so its kind is `rw`. -/
def carryEntryCur (added : Pat) : Pat := guidancePattern added

def carryEntryNew (added : Pat) : Pat := { guidancePattern added with mark := .STAR }

/-- The shared static carry exists in run 2 only (`hasSharedStaticCarry`, `HandOff.kt:124`, `DemandStore.kt:98`) and
    only for a static leaf (`staticCarry` `DemandStore.kt:403-408`); C2 offers its entry against that leaf only
    (`:177`). -/
def Policy.carries (policy : Policy) (added : Fact) : Bool := policy.run == 2 && added.base == .static

/-- C2 of one added fact (`emitRestrictedInitials`, `RestrictedInitialEmission.kt:6-27`): the added fact is first cut
    at the field limit (`ops.limit`, `:16`); then every entry of the store (`DemandStore.initials` `:157-177`; the entry
    trie visits every entry that `emit` accepts) and the run-2 static carry; the starts without repeats (the start
    key). -/
def Policy.c2Cur (policy : Policy) (pairs : List Pair) (added : Fact) : List Fact :=
  let a := limit added policy.fieldLimit
  let carry := if policy.carries a then policy.c2CurCell (carryEntryCur a.toPat) a else []
  dedup ((entriesOf pairs).flatMap (fun entry => policy.c2CurCell entry a) ++ carry)

def Policy.c2New (policy : Policy) (pairs : List Pair) (added : Fact) : List Fact :=
  let a := limit added policy.fieldLimit
  let carry := if policy.carries a then policy.emitNew (carryEntryNew a.toPat) .rw a else []
  dedup ((entriesOf pairs).flatMap (fun entry => policy.emitNew entry (entryKindOf pairs entry) a) ++ carry)

/-! ## 6. Operation 2: summary intersection and normalization (C5), CURRENT and NEW (spec §5, §5.1, §5.2, §6) -/

/-- NZ1 (`normalizeFlowSummary`): a FLOW premise `x.$` becomes `x.*` and a FLOW `$` conclusion becomes `*`; the kind
    of an `[any]` conclusion is kept (spec §5.1). A TAINT premise is not re-keyed. -/
def nz1 (row : Row) : Row :=
  if !row.premise.mark.isStar || !row.concl.mark.isStar then row
  else
    { premise := if row.premise.tail == .exact then { row.premise with tail := .star } else row.premise,
      concl := if row.concl.tail == .exact then { row.concl with tail := .star } else row.concl }

/-- NZ4 (`normalizeFlowSummaryConclusion`): a FLOW `$` conclusion becomes `*`, no kind. -/
def nz4 (c : Fact) : Fact := if c.mark.isStar && c.tail == .exact then { c with tail := .star } else c

/-- NEW restriction (§5): `restrictConclusionOnly` on `forget`; an `[any]` result keeps the row kind at or below the
    exit, and above the exit `ro` stays `ro` and the other kinds give `rw`; a `$` result has no kind. The pair kind is
    not read. -/
def restrictNew (cat : Catalog) (sc : Fact) (exit : Pat) : Option Fact :=
  match restrictConclusionOnly cat sc.forget exit.forget with
  | none => none
  | some result =>
    match sc.tail, result.tail with
    | .any kind, .any _ =>
      let atOrBelow := (normalizeDemandFieldExclusion exit).path.isPrefixOf sc.path
      some (result.withKind (if atOrBelow then kind.getD .rw else if kind == some .ro then .ro else .rw))
    | _, _ => some result

/-- The kind of a field-limit cut (the CT rows of §1): an `[any]` fact keeps `wo` and gives `rw` otherwise (CT3-CT5);
    a STAR fact that keeps its identity claim gives `wo` if its exclusion lies in the premise exclusion, else `rw`
    (CT1, CT2; a run-1 D STAR fact claims nothing); a `$` fact gives `wo` in a TAINT `$` start (Root, LX6) and in a
    FLOW `$` start without an exclusion (CT6), else `rw` (CT6x, CT6'); a must fact gives `rw` (CT7). -/
def cutKind (premise : Pat) (run1 : Bool) (c : Fact) : Kind :=
  match c.tail with
  | .any kind => if kind == some .wo then .wo else .rw
  | .star =>
    if (c.layer == .N || !run1) && premise.tail == .star && exclSub c.excl premise.excl then .wo else .rw
  | .exact => if premise.tail == .exact && (!premise.mark.isStar || c.excl.isEmpty) then .wo else .rw
  | .must => .rw

/-- The NEW cut: `limit` with the cut kind. -/
def limitNew (budget : Nat) (premise : Pat) (run1 : Bool) (c : Fact) : Fact :=
  match cutIndex budget 0 0 c.path with
  | none => c
  | some index =>
    ⟨{ c.toPat with path := c.path.take index, tail := .any (some (cutKind premise run1 c)), excl := [] }, .D⟩

/-- The C5 cut (`DemandStore.offerDataPair`): a restricted row is cut at the counted depth of its exit plus one, at
    most the field limit. -/
def Policy.c5Budget (policy : Policy) (exit : Pat) : Nat :=
  let depth := countCounted exit.path
  if depth ≥ policy.fieldLimit then policy.fieldLimit else depth + 1

/-- CURRENT pair lookup (`byEntry.lookupPrefixes`): the entries at or above the start path. -/
def lookupPrefixes (entry start : Pat) : Bool := entry.base == start.base && entry.path.isPrefixOf start.path

/-- NEW pair lookup (IA3, `byEntry.around`): the entries at, above or below the start path. -/
def around (entry start : Pat) : Bool :=
  entry.base == start.base && (entry.path.isPrefixOf start.path || start.path.isPrefixOf entry.path)

/-- IA1: the EA1 image, a STAR `/∅` start of the same base at a strict prefix of the entry path, with a rendered mark;
    the guards of `canEmitInitial` apply, `insideDemand` is not asked. -/
def Policy.aboveImage (policy : Policy) (entry raw : Pat) : Bool :=
  let d := normalizeDemandFieldExclusion entry
  validDemand entry && policy.legalInitial raw && policy.fitsBudget d && d.base == raw.base &&
    policy.renderedMark d.mark raw.mark && raw.tail == .star && raw.excl.isEmpty &&
    raw.path.length < d.path.length && raw.path.isPrefixOf d.path && d.tail != .must

/-- NEW `canStoreInitial`: no FLOW-form clause (NF1), and the EA1 image (IA1). -/
def Policy.canStoreInitialNew (policy : Policy) (entry stored : Pat) : Bool :=
  let fits : Pat → Bool := fun raw =>
    (policy.canEmitInitial entry raw && insideDemand policy.cat raw entry) || policy.aboveImage entry raw
  let primaryImage : Pat → Bool := fun candidate =>
    fits candidate ||
      (candidate.mark.isStar && candidate.tail == .star && candidate.excl.isEmpty &&
        fits { candidate with tail := .exact })
  validDemand entry && primaryImage stored

/-- `factsOf` normalizes each selected leaf before it packs it (`packRestrictedSelections` `Demand.kt:126-128`,
    `ApManager.factsOf` `:164-185`): LD1 and W6 of `normalize`. The kind of an `[any]` leaf is kept. -/
def normalizeFact (c : Fact) : Fact := normalize c.toPat c.excl (c.layer == .D)

/-- The C5 static carry pair of a premise member (route 3, `DemandStore.intersect` `:253`, `staticCarry` `:403-408`):
    run 2, a static member: (`guidancePattern(member)`, the same), offered without the entry index. The carry has no
    producer row: kind `rw`. -/
def Policy.carryPairs (policy : Policy) (premise : Pat) : List Pair :=
  if policy.run == 2 && premise.base == .static then [⟨guidancePattern premise, guidancePattern premise, .rw⟩] else []

/-- CURRENT intersection (`DemandStore.intersect`, `offerDataPair` `:271-300`): NZ1, then for each pair that the
    entry index finds and whose entry admits the start (C5), and for the static carry pair: `restrictConclusionOnly`,
    NZ4, `normalize` (`factsOf`), the C5 cut. The premise is kept (`restrict`). -/
def Policy.publishCur (policy : Policy) (pairs : List Pair) (row : Row) : List Row :=
  let normal := nz1 row.forget
  let indexed := pairs.filter fun pair => lookupPrefixes pair.entry.forget normal.premise
  (indexed ++ policy.carryPairs normal.premise).flatMap fun pair =>
    let entry := pair.entry.forget
    if policy.canStoreInitial entry normal.premise then
      match restrictConclusionOnly policy.cat normal.concl pair.exit.forget with
      | none => []
      | some c => [⟨normal.premise, limit (normalizeFact (nz4 c)) (policy.c5Budget pair.exit)⟩]
    else []

/-- NEW intersection: NZ1 with the kind kept, the pair lookup `around` (IA3), the NEW image (NF1, IA1), the premise
    kept (IA2), the NEW restriction kinds (§5), NZ4, `normalize`, the C5 cut with its cut kind. -/
def Policy.publishNew (policy : Policy) (pairs : List Pair) (row : Row) : List Row :=
  let normal := nz1 row
  let indexed := pairs.filter fun pair => around pair.entry.forget normal.premise
  (indexed ++ policy.carryPairs normal.premise).flatMap fun pair =>
    let entry := pair.entry.forget
    if policy.canStoreInitialNew entry normal.premise then
      match restrictNew policy.cat normal.concl pair.exit with
      | none => []
      | some c => [⟨normal.premise, limitNew (policy.c5Budget pair.exit) normal.premise false (normalizeFact (nz4 c))⟩]
    else []

/-- `lift(covered)` on the region of the covering row (§6 LF1-LF9); `none`: the covered derivation is both `ro` and
    `wo` (LF5 with `∅`), so the covering kind stays. A TAINT row under a FLOW row gives `rw`. LF9 (round 41): a FLOW row
    that excludes more marks gives its own kind: per mark (K.1 on the union), an excluded mark has the flows of the
    covering row only (`SubsumptionDelay.join_per_mark`). -/
def lift (run1 : Bool) (premise : Pat) (covering covered : Fact) : Option Kind :=
  let atPosition := covered.path == covering.path
  if covering.mark.isStar && !covered.mark.isStar then some .rw
  else
    match covered.tail with
    | .any kind => if atPosition then kind else if kind == some .wo then some .wo else some .rw
    | .star =>
      if run1 then some .rw
      else if atPosition then (if covered.excl.isEmpty then none else some .rw)
      else if exclSub covered.excl premise.excl then some .wo else some .rw
    | .exact => some .rw
    | .must => some .rw

def joinOpt : Option Kind → Option Kind → Option Kind
  | some kind1, some kind2 => some (kind1.join kind2)
  | some kind, none => some kind
  | none, kind => kind

/-- The position of a row in the store: the premise and the conclusion without kind; FLOW `[any]` leaves of one root
    and tail meet whatever their mark exclusions (`FlowGroup.insert`, LJ2). -/
def posKey (c : Fact) : Fact :=
  let g := c.forget
  if g.tail.isMay && g.mark.isStar then { g with mark := .STAR } else g

def samePos (stored row : Row) : Bool := stored.premise == row.premise && posKey stored.concl == posKey row.concl

def rowCovers (stored row : Row) : Bool := stored.premise == row.premise && subsumes stored.concl.forget row.concl.forget

/-- Two rows at one position (round 41): the kinds join (Q-A, K.4); FLOW `[any]` mark exclusions intersect (LJ2). A
    derivation that excludes a mark adds no flow for it, so the mark keeps the kind of the other derivation (LF9, ST10,
    ST11; `SubsumptionDelay.join_per_mark`). -/
def mergeEqual (stored row : Row) : Row :=
  match stored.concl.mark, row.concl.mark with
  | .star excluded1, .star excluded2 =>
    { stored with
      concl := { stored.concl with mark := .star (natInter excluded1 excluded2) }.withKindOpt
        (joinOpt stored.concl.kind row.concl.kind) }
  | _, _ => { stored with concl := stored.concl.withKindOpt (joinOpt stored.concl.kind row.concl.kind) }

/-- The round-40 join (replaced in round 41): as `mergeEqual`, but a derivation that loses a mark gives `rw` (the
    round-40 LF9, ST10, ST11). Kept for the round-39 law, the Z1 vector and the records of the subsumption invariant
    (`SubsumptionInvariant`, `SubsumptionDelay`). -/
def mergeEqual40 (stored row : Row) : Row :=
  match stored.concl.mark, row.concl.mark with
  | .star excluded1, .star excluded2 =>
    let merged := natInter excluded1 excluded2
    let kind1 := if excluded1 == merged then stored.concl.kind else some .rw
    let kind2 := if excluded2 == merged then row.concl.kind else some .rw
    { stored with concl := { stored.concl with mark := .star merged }.withKindOpt (joinOpt kind1 kind2) }
  | _, _ => { stored with concl := stored.concl.withKindOpt (joinOpt stored.concl.kind row.concl.kind) }

/-- The round-39 store insert (§6 of round 39, replaced in round 40): an equal position joins; a covered row is dropped
    and lift-joins into each covering row; a new row removes the rows it covers and lift-joins their kinds. Kept for the
    Z2 vector. -/
def insertLift39 (run1 : Bool) (store : List Row) (row : Row) : List Row :=
  if store.any (samePos · row) then store.map fun stored => if samePos stored row then mergeEqual40 stored row else stored
  else if store.any (rowCovers · row) then
    store.map fun stored =>
      if rowCovers stored row then
        { stored with
          concl := stored.concl.withKindOpt (joinOpt stored.concl.kind (lift run1 stored.premise stored.concl row.concl)) }
      else stored
  else
    let kind := (store.filter (rowCovers row ·)).foldl
      (fun acc covered => joinOpt acc (lift run1 row.premise row.concl covered.concl)) row.concl.kind
    store.filter (fun stored => !rowCovers row stored) ++ [{ row with concl := row.concl.withKindOpt kind }]

/-- DM1 (round 41): in the D layer a TAINT must leaf `p.[any-taint](markT)/E` covers each `[any](markT)` leaf strictly
    below `p` through a first accessor that `E` admits, of every kind. A D must fact is a may fact (K.2): it claims
    every source of the instance at each location that `E` admits (LF8), so it claims every triple of the covered leaf.
    The must leaf has no kind, so by the round-40 law (`drops`: a row without a kind drops what it covers) it drops the
    covered leaf whatever its kind, as an `[rw-any]` row drops the `[ro-any]` rows below it (ST6d). Only `rw` would
    give an order-dependent store (Z1): an `[rw-any]` leaf that the must leaf dropped cannot join a later `[ro-any]`
    leaf at its own path (`dm1_rw_only_order_vector`). Not in the N layer: there it can lose a source/sink pair (user,
    round 41). Not at the same path: there LJ3 lets the `[rw-any]` leaf cover the must leaf. -/
def dMustCovers (covering covered : Fact) : Bool :=
  covering.layer == .D && covered.layer == .D && covering.base == covered.base && !covering.mark.isStar &&
    covering.mark == covered.mark && covering.tail == .must && covered.tail.isMay &&
    covering.path.length < covered.path.length && covering.path.isPrefixOf covered.path &&
    exclAdmits covering.excl (covered.path.drop covering.path.length)

/-- The DM1 variant with `rw` only (not the law): kept for `dm1_rw_only_order_vector`. -/
def dMustCoversRw (covering covered : Fact) : Bool :=
  dMustCovers covering covered && covered.tail == .any (some .rw)

/-- The round-40 cover (Q-B, Z1, Z2): a stored row drops another row only where it covers it (CURRENT) and it has no
    `ro` or `wo` kind: an `[rw-any]` leaf, or a leaf without a kind (STAR, `$`, `[any-taint]`, as CURRENT). -/
def dropsCovered40 (stored row : Row) : Bool :=
  rowCovers stored row && (stored.concl.kind == none || stored.concl.kind == some .rw)

/-- The round-41 cover: the round-40 cover, and DM1 at one premise. -/
def dropsCovered (stored row : Row) : Bool :=
  dropsCovered40 stored row || (stored.premise == row.premise && dMustCovers stored.concl row.concl)

/-- The cover with the `rw`-only DM1 variant (not the law). -/
def dropsCoveredRw (stored row : Row) : Bool :=
  dropsCovered40 stored row || (stored.premise == row.premise && dMustCoversRw stored.concl row.concl)

/-- The store insert for a join and a cover. An equal position joins (Q-A, `merge`); where the join gives `rw` to a
    row that had `ro` or `wo`, the row drops the rows that it covers. A new row that a stored row drops is dropped.
    Otherwise the new row is stored and drops the rows that it covers. An `ro` or `wo` row drops no row: both rows stay
    (Q-B). -/
def insertWith (merge : Row → Row → Row) (drops : Row → Row → Bool) (store : List Row) (row : Row) : List Row :=
  if store.any (samePos · row) then
    let merged := store.map fun stored => if samePos stored row then merge stored row else stored
    let raised := (store.filter fun stored => samePos stored row && stored.concl.kind != some .rw &&
        (merge stored row).concl.kind == some .rw).map fun stored => (stored, merge stored row)
    merged.filter fun other => !raised.any fun (before, after) =>
      other != after && rowCovers before other && drops after other
  else if store.any (drops · row) then store
  else store.filter (fun stored => !drops row stored) ++ [row]

/-- NEW store insert (round 41, §6 `insertNEW`): the round-41 join (`mergeEqual`, LF9) and cover (`dropsCovered`,
    DM1). -/
def insertNew (run1 : Bool) (store : List Row) (row : Row) : List Row :=
  let _ := run1
  insertWith mergeEqual dropsCovered store row

/-- The round-40 store insert (replaced in round 41): `mergeEqual40`, `dropsCovered40`. Kept for the records of the
    subsumption invariant (`SubsumptionInvariant`, `SubsumptionDelay`). -/
def insertNew40 (run1 : Bool) (store : List Row) (row : Row) : List Row :=
  let _ := run1
  insertWith mergeEqual40 dropsCovered40 store row

/-- CURRENT insert (`FlowGroup`, `TaintGroup`): no kinds; an equal position merges, a covered row is dropped, a new row
    removes the rows that it covers. -/
def insertCur (store : List Row) (row : Row) : List Row :=
  let store := store.map Row.forget
  let row := row.forget
  if store.any (samePos · row) then
    store.map fun stored => if samePos stored row then (mergeEqual stored row).forget else stored
  else if store.any (rowCovers · row) then store
  else store.filter (fun stored => !rowCovers row stored) ++ [row]

/-- The published summary: the restricted rows inserted into the store. -/
def Policy.storeNew (policy : Policy) (pairs : List Pair) (store : List Row) (row : Row) : List Row :=
  (policy.publishNew pairs row).foldl (insertNew false) store

def Policy.storeCur (policy : Policy) (pairs : List Pair) (store : List Row) (row : Row) : List Row :=
  (policy.publishCur pairs row).foldl insertCur store

/-! ### The engine trees of a published summary (`factsOf`, `packRestrictedSelections`, `mergeAddDelta`) -/

def kindList {κ : Type} (key : κ) : Option Kind → List (κ × Kind)
  | some kind => [(key, kind)]
  | none => []

/-- `ApManager.factsOf(f, exclusion, layer)` (`ApManager.kt:164-185`): one leaf as a tree, after `normalize`. A TAINT
    `$` leaf goes to `exact` with the default `anyTail` `[any-taint]`. -/
def factsOf (c : Fact) : Facts :=
  if c.base == .zero then .reach c.layer
  else
    let n := normalize c.toPat c.excl (c.layer == .D)
    match n.mark with
    | .star markExcl => .flow n.base n.layer n.excl markExcl n.tail.forget [n.path] (kindList n.path n.kind)
    | .conc mark =>
      if n.tail == .exact then .taint n.base n.layer n.excl .must [(n.path, ⟨[mark], []⟩)] false []
      else .taint n.base n.layer n.excl n.tail.forget [(n.path, ⟨[], [mark]⟩)] false (kindList (n.path, mark) n.kind)

def joinKinds {κ : Type} [BEq κ] (old new : List (κ × Kind)) : List (κ × Kind) :=
  new.foldl (fun acc (key, kind) =>
    if acc.any (·.1 == key) then acc.map fun (key', kind') => if key' == key then (key', kind'.join kind) else (key', kind')
    else acc ++ [(key, kind)]) old

def mergeTaintLeaves (old new : List (Path × TaintLeaf)) : List (Path × TaintLeaf) :=
  new.foldl (fun acc (path, leaf) =>
    if acc.any (·.1 == path) then
      acc.map fun (path', leaf') =>
        if path' == path then (path', ⟨natUnion leaf'.exact leaf.exact, natUnion leaf'.any leaf.any⟩) else (path', leaf')
    else acc ++ [(path, leaf)]) old

/-- `mergeAddDelta(old, new)` for one group key (`TrieOps.kt:149-165`): the union of the tries; NEW: the kinds of a
    leaf join (K.4). -/
def mergeFacts : Facts → Facts → Facts
  | .flow base layer excl markExcl tail leaves kinds, .flow _ _ _ _ _ leaves' kinds' =>
    .flow base layer excl markExcl tail (dedup (leaves ++ leaves')) (joinKinds kinds kinds')
  | .taint base layer excl anyTail leaves isProtected kinds, .taint _ _ _ _ leaves' _ kinds' =>
    .taint base layer excl anyTail (mergeTaintLeaves leaves leaves') isProtected (joinKinds kinds kinds')
  | old, _ => old

/-- `packRestrictedSelections` (`Demand.kt:122-132`): NZ4 on each selected leaf, then one tree per group key (NZ5). -/
def packFacts (selected : List Fact) : List Facts :=
  selected.foldl (fun acc c =>
    let tree := factsOf (nz4 c)
    if acc.any (·.groupKey == tree.groupKey) then
      acc.map fun old => if old.groupKey == tree.groupKey then mergeFacts old tree else old
    else acc ++ [tree]) []

/-- The published summary of one raw row as engine trees, per pair (`offerDataPair`): the NEW rows of the pair, packed. -/
def Policy.publishFactsNew (policy : Policy) (pairs : List Pair) (row : Row) : List (Pat × List Facts) :=
  pairs.filterMap fun pair =>
    match policy.publishNew [pair] row with
    | [] => none
    | rows@(first :: _) => some (first.premise, packFacts (rows.map (·.concl)))

/-! ## 7. Operation 3: summary application, CURRENT and NEW (spec §2) -/

/-- The caller side of an application: the start of the caller fact (its premise), the run, the direction, the field
    limit of the run (the call cut). -/
structure Ctx where
  start : Pat
  run1 : Bool
  dir : Dir
  fieldLimit : Nat

/-! ### The read: which caller leaves a premise selects (`ApOps.satisfying`, `satisfyingPart`, `Summary.kt:34-117`)

  The engine selects the part of the caller tree that a premise reads; a leaf is selected or not. The reference
  `satisfies` (`Reference.kt:185-201`, above) is not called by summary application; `selects` is the read the engine
  runs (spec §2, the read). They differ in two places (spec RX1, RX2; `Ex.read_differs`; on every small pattern
  `Ex.read_sweep`): a STAR leaf `x.f.*/E` with `E ≠ ∅`, `E ⊆ E'` at a concrete must
  premise `x.f.[any-taint](T)/E'` (`satisfies` reads it, `selects` does not); and a saved record read of a concrete
  premise that is not STAR, where `selects` adds the applicable part (`below`): an `[any]` or must leaf below the
  premise, or a must leaf `x.f.[any-taint](T)/E` with `E' ⊂ E` at it. The second difference is the provisional lane of
  a native must record (`applyRaw`). -/

/-- The annotation flag of a leaf (`SummaryTails.select`): a STAR leaf reads `star`, an `[any]` or must leaf reads
    `any`, a `$` leaf reads `exact`. -/
def leafFlag (a : Fact) (star any exact : Bool) : Bool :=
  match a.tail with
  | .star => star
  | .any _ | .must => any
  | .exact => exact

/-- `applicablePart`: a leaf at or below the premise path, inside the premise region. -/
def applicableLeaf (j : Pat) (a : Fact) : Bool :=
  j.path.isPrefixOf a.path &&
    (if a.path.length == j.path.length then
      match j.tail with
      | .star => true
      | .exact => leafFlag a false false true
      | .must => leafFlag a false (exclSub j.excl a.excl) false
      | .any _ => leafFlag a false true false
     else
      match j.tail with
      | .star => exclAdmits j.excl (a.path.drop j.path.length)
      | .exact => false
      | .must => exclAdmits j.excl (a.path.drop j.path.length) && leafFlag a false true false
      | .any _ => leafFlag a false true false)

/-- `insidePart`: a leaf at or above the premise path whose region holds the premise; a STAR leaf strictly above it
    only for a saved record read in the other direction (`allowStarInside`). -/
def insideLeaf (role : Role) (j : Pat) (a : Fact) : Bool :=
  a.path.isPrefixOf j.path &&
    (if a.path.length == j.path.length then
      let structural := j.tail == .exact || j.tail == .star
      leafFlag a (structural || a.excl.isEmpty) (structural || exclSub a.excl j.excl) (j.tail == .exact)
     else
      let rest := j.path.drop a.path.length
      leafFlag a (role == .savedOpposite && exclAdmits a.excl rest) (exclAdmits a.excl rest) false)

/-- `definiteMustPart`: a `*`-mark must premise reads a must leaf at or above it whose region holds the premise
    region. -/
def definiteMustLeaf (j : Pat) (a : Fact) : Bool :=
  a.tail == .must && a.path.isPrefixOf j.path &&
    (if a.path.length == j.path.length then exclSub a.excl j.excl else exclAdmits a.excl (j.path.drop a.path.length))

/-- `satisfyingPart(a, j, mode, record, role)` on one leaf: the base; the ZERO fact reads only the ZERO premise; a
    `*`-mark must premise reads `definiteMustPart`; otherwise a FLOW leaf reads only a `*`-mark premise, a TAINT leaf
    passes `markSubPart` (its mark is covered by the premise mark), and the leaf is in `applicablePart` (when `below`)
    or in `insidePart`. `below` holds in run 1, in a saved record, and for a `*`-mark or STAR premise; `inside` always
    (`record || restricted || run1`). -/
def selects (cat : Catalog) (run1 record : Bool) (role : Role) (j : Pat) (a : Fact) : Bool :=
  if a.base != j.base then false
  else if a.base == .zero then true
  else if j.tail == .must && j.mark.isStar then definiteMustLeaf j a
  else
    let markOk : Bool := match a.mark, j.mark with
      | .star _, .star _ => true
      | .star _, .conc _ => false
      | .conc _, .star _ => true
      | .conc mark, .conc required => cat.coversAtom required mark
    let below := record || run1 || j.mark.isStar || j.tail == .star
    markOk && ((below && applicableLeaf j a) || insideLeaf role j a)

/-! ### The transfer (`applySummaryPart`, `leafKinds`, `EdgeApplication`) and the call (`applyParts`, `flow`, `cut`) -/

/-- `concat` as `EdgeApplication` runs it: the reference `concat` except the run-1 cover. The engine covers a run-1
    result (`run1CoverFacts` `Conclusions.kt:104-118`, `put` `EdgeApplication.kt:176`) by D with `∅` and keeps its tail:
    no LD1 after the cover. LD1 applies when the layer before the cover is D (the inline `layer == DEMAND && (exact ||
    must)`, `:100`, `:109`), except at a STAR target on the premise path with a nonempty edge exclusion (`:107-108`),
    which keeps the caller tail in run 1 even through a D edge. -/
def concatProd (c : Fact) (edge : Edge) (edgeDemand restricted run1 : Bool) : Outcome :=
  let keepAtPremise := run1 && c.base == edge.frm.base && c.path == edge.frm.path && edge.to.tail == .star &&
    !edge.excl.isEmpty && c.mark.isStar && !c.tail.isMay
  match concat c edge edgeDemand false restricted false with
  | .fact result =>
    if keepAtPremise then .fact ⟨{ result.toPat with tail := c.tail, excl := [] }, .D⟩
    else if run1 && !result.excl.isEmpty then .fact ⟨{ result.toPat with excl := [] }, .D⟩
    else .fact result
  | other => other

/-- The results of one caller leaf and one row at a call, before the call cut. The caller leaf is read by `selects`
    (a saved record is read with `record`, `Role.savedDirect` or `Role.savedOpposite`); the row edge is
    `summaryEdge(premise, conclusion leaf)` (`leafKinds`) with the edge layer of the row. A saved record of the same
    direction with a must premise splits the caller tree into two lanes (`nativeRecordLanes`,
    `LocalRelationApplication.kt:21-29`): a leaf that the current read also selects is definite; any other leaf is
    provisional, and its results are D (`toDemand`, `RunMethodCallServices.kt:99, 623-629`). In B, a ZERO result of a
    non-ZERO premise is a source discharge (`completeBackwardSource` `:616-621`): a Target, no fact. A mark request
    (run 1) gives no fact. -/
def applyRaw (ctx : Ctx) (role : Role) (c : Fact) (row : Row) : List Fact :=
  let caller := c.forget
  let g := row.concl.forget
  if !selects Catalog.plain ctx.run1 (role != .current) role row.premise caller then []
  else
    let demote := role == .savedDirect && row.premise.tail == .must &&
      !selects Catalog.plain ctx.run1 false .current row.premise caller
    match concatProd caller (summaryEdge row.premise g.toPat) (row.concl.layer == .D) (!ctx.run1) ctx.run1 with
    | .fact result =>
      if ctx.dir == .B && row.premise.base != .zero && result.base == .zero then []
      else [if demote then { result with layer := .D } else result]
    | _ => []

/-- A target row (a sink, a DEMAND target) fires for the caller leaf (`targetArmLayer` `LocalRelationApplication.kt:133-142`,
    `applyTarget` `RunMethodCallServices.kt:513`): the read of `selects`, `record` for a saved row whose premise is not
    must; in B a NormalTarget does not fire. -/
def targetFires (ctx : Ctx) (saved normalTarget : Bool) (premise : Pat) (c : Fact) : Bool :=
  !(ctx.dir == .B && normalTarget) &&
    selects Catalog.plain ctx.run1 (saved && premise.tail != .must) (if saved then .savedDirect else .current) premise
      c.forget

/-- CURRENT application at a call: `applyRaw`, then the call cut at the field limit (`Cut.CALL`,
    `RunMethodCallServices.kt:100`, `BlockRunState.cut` `:485-495`). -/
def applyCur (ctx : Ctx) (role : Role) (c : Fact) (row : Row) : List Fact :=
  (applyRaw ctx role c row).map fun result => limit result ctx.fieldLimit

/-- The position of a caller fact relative to a row premise path. -/
inductive RelPos where
  | atPos
  | belowBy (rest : Path)
  | aboveBy (rest : Path)
  | apart

def relPos (premisePath factPath : Path) : RelPos :=
  if factPath == premisePath then .atPos
  else if premisePath.isPrefixOf factPath then .belowBy (factPath.drop premisePath.length)
  else if factPath.isPrefixOf premisePath then .aboveBy (premisePath.drop factPath.length)
  else .apart

/-- `moveKind(callerFact, row)` (§2.1): the kind of an `[any]` result of a row `src.*/E → dst.*/E'` with a STAR
    target, a move of the premise object. The row keeps its identity claim when it is N, or D in a restricted run (K.2:
    a TAINT D STAR row comes from its start, DS1; a FLOW one does not occur, NZ-R1; a run-1 D STAR row claims nothing);
    `rowExcl = E ∪ E'`. An `[any]` caller
    fact keeps its kind at or below `src` where no excluded field cuts its region (`move_keeps`, `start_identity`); above
    `src`, `ro` stays (`cover_may`) and `wo` does not (`sub_read_not_wo`); a STAR caller fact above `src` (a saved record
    read in the other direction) gives `ro` (`cover_above`). -/
def moveKind (ctx : Ctx) (role : Role) (c : Fact) (row : Row) : Kind :=
  let rowExcl := exclUnion row.premise.excl row.concl.excl
  let keepsId := row.concl.layer == .N || !ctx.run1
  let starId := c.tail == .star && (c.layer == .N || !ctx.run1)
  if !keepsId || row.premise.tail != .star then .rw
  else match relPos row.premise.path c.path, c.tail with
    | .belowBy rest, .any (some k) => if exclAdmits rowExcl rest then k else .rw
    | .atPos, .any (some k) => if rowExcl.isEmpty then k else .rw
    | .aboveBy _, .any (some .ro) => if rowExcl.isEmpty then .ro else .rw
    | .aboveBy rest, _ =>
      if starId && role == .savedOpposite && exclAdmits c.excl rest && rowExcl.isEmpty then .ro else .rw
    | _, _ => .rw

/-- `callKind(callerFact, row)` (§2.1), for a row `src.*/rowExcl → dst.[rowKind]`, and `moveKind` for a row with a STAR
    target; every other row gives `rw`.
    `a.*/callerExcl` stands for a STAR caller fact that keeps its identity claim: N, or D in a restricted run. A `$`
    caller fact is read by its start: a FLOW `$` start (LX: `$/E` is `*/E` of the re-keyed `x.*/∅`), a TAINT `$` start
    (instance `Root`), or a STAR start (one premise location: `rw`). -/
def callKind (ctx : Ctx) (role : Role) (c : Fact) (row : Row) : Kind :=
  match row.concl.tail with
  | .any (some rowKind) =>
    if row.premise.tail != .star then .rw
    else
      let rowExcl := row.premise.excl
      let premiseExcl := ctx.start.excl
      let starId := c.tail == .star && (c.layer == .N || !ctx.run1)
      let flowDollar := c.tail == .exact && ctx.start.tail == .exact && ctx.start.mark.isStar
      let taintDollar := c.tail == .exact && ctx.start.tail == .exact && !ctx.start.mark.isStar
      match rowKind with
      | .ro =>
        let holds : Bool := match relPos row.premise.path c.path with
          | .atPos => (starId && exclSub c.excl rowExcl) || c.tail == .any (some .ro) ||
              (flowDollar && exclSub c.excl rowExcl)
          | .aboveBy rest => (starId && role == .savedOpposite && exclAdmits c.excl rest) || c.tail == .any (some .ro)
          | _ => false
        if holds then .ro else .rw
      | .wo =>
        let holds : Bool := match relPos row.premise.path c.path with
          | .atPos => (starId && exclSub c.excl premiseExcl && exclSub rowExcl premiseExcl) ||
              (c.tail == .any (some .wo) && rowExcl.isEmpty) || (flowDollar && c.excl.isEmpty && rowExcl.isEmpty) ||
              taintDollar
          | .belowBy rest => (starId && exclSub c.excl premiseExcl) || c.tail == .any (some .wo) ||
              (flowDollar && c.excl.isEmpty && exclAdmits rowExcl rest) || (taintDollar && exclAdmits rowExcl rest)
          | _ => false
        if holds then .wo else .rw
      | .rw => .rw
  | .star => moveKind ctx role c row
  | _ => .rw

/-- `instanceCovers` (§2.3): the added fact contains the premise instance of the row. -/
def instanceCovers (actualPath starPath : Path) (actualExcl premiseExcl : Excl) : Bool :=
  (starPath == actualPath && exclSub actualExcl premiseExcl) ||
    (actualPath.length < starPath.length && actualPath.isPrefixOf starPath &&
      exclAdmits actualExcl (starPath.drop actualPath.length))

/-- The key rule fires (§2.3): forward restricted run, an N must added fact, a FLOW row `x.starPath.* → dst.[ro-any]`
    of a STAR start, and the added fact contains the premise instance. -/
def keyFires (ctx : Ctx) (c : Fact) (row : Row) : Bool :=
  ctx.dir == .F && !ctx.run1 && c.tail == .must && c.layer == .N && row.premise.tail == .star &&
    row.premise.mark == .STAR && row.concl.tail == .any (some .ro) && row.concl.mark.isStar &&
    instanceCovers c.path row.premise.path c.excl row.premise.excl

/-- NEW application: the result of `applyRaw`; an `[any]` result is the produced fact `callerDst.[any-taint]/∅` N
    when the key rule fires, and has the kind `callKind` otherwise; then the call cut with its cut kind relative to the
    caller start (`limitNew`, CT1-CT7). -/
def applyNew (ctx : Ctx) (role : Role) (c : Fact) (row : Row) : List Fact :=
  (applyRaw ctx role c row).map fun result =>
    let kinded :=
      if !result.tail.isMay then result
      else if keyFires ctx c row then ⟨{ result.toPat with tail := .must, excl := [] }, .N⟩
      else result.withKind (callKind ctx role c row)
    limitNew ctx.fieldLimit ctx.start ctx.run1 kinded

/-- The call binding: pairs (callee base, caller base). -/
abbrev Bind := List (Base × Base)

/-- An application at a call: the caller fact moves to the callee base, the results move back to the caller bases. -/
def atCall (apply : Fact → List Fact) (bind : Bind) (c : Fact) : List Fact :=
  match bind.find? (·.2 == c.base) with
  | none => []
  | some (calleeBase, _) =>
    (apply { c with base := calleeBase }).filterMap fun result =>
      (bind.find? (·.1 == result.base)).map fun (_, callerBase) => { result with base := callerBase }

/-! ### Record views (spec §2.4) -/

/-- `mustRecordReadView(p, g)` (`Reference.kt:91-111`): the read view of a must record, as a row. -/
def mustRecordReadView (p : Pat) (g : Fact) : Option Row :=
  if g.layer == .N && p.mark.isStar && g.mark.isStar &&
    ((p.tail == .must && (g.tail == .star || g.tail == .must)) || (p.tail == .star && g.tail == .must)) then
    some ⟨{ g.toPat with tail := .star, mark := p.mark }, ⟨{ p with tail := .any none, mark := g.mark, excl := [] }, .D⟩⟩
  else
    let accepted := g.layer == .N && !p.mark.isStar && !g.mark.isStar &&
      (match p.tail with
       | .exact => p.excl.isEmpty && g.tail == .must
       | .must => g.tail == .must || (g.tail == .exact && g.excl.isEmpty)
       | _ => false)
    if !accepted then none
    else
      let readPremise : Pat := if g.tail == .must then { g.toPat with tail := .star } else { g.toPat with excl := [] }
      let demand := p.tail == .must
      let result : Pat := { (if demand then { p with tail := .any none } else p) with excl := [] }
      some ⟨readPremise, ⟨result, if demand then .D else .N⟩⟩

def revTails : Tail → Tail → Option (Tail × Tail)
  | .star, .star => some (.star, .star)
  | .star, .exact => some (.exact, .any none)
  | .star, .any _ => some (.any none, .any none)
  | .star, .must => none
  | .any _, .star => some (.star, .star)
  | .any _, .exact => some (.exact, .any none)
  | .any _, .any _ => some (.any none, .any none)
  | .any _, .must => some (.any none, .any none)
  | .exact, .star => some (.exact, .exact)
  | .exact, .exact => some (.exact, .exact)
  | .exact, .any _ => some (.any none, .exact)
  | .exact, .must => some (.any none, .exact)
  | .must, _ => none

/-- `revEdge` (`Reference.kt:553-565`). -/
def revEdge (edge : Edge) : Option Edge :=
  if edge.frm.tail == .must then none
  else if edge.to.tail == .must && (!edge.toExcl.isEmpty || !edge.excl.isEmpty) then none
  else
    let fAbstract := edge.to.mark.isStar
    if !fAbstract && edge.frm.mark.isStar then none
    else
      match revTails edge.frm.tail edge.to.tail with
      | none => none
      | some (premiseTail, conclTail) =>
        let premiseMark := if fAbstract then edge.frm.mark else edge.to.mark
        let conclMark := if fAbstract then edge.to.mark else edge.frm.mark
        some { frm := ⟨edge.to.base, edge.to.path, premiseTail, premiseMark, []⟩,
               to := ⟨edge.frm.base, edge.frm.path, conclTail, conclMark, []⟩,
               excl := if premiseTail == .star || conclTail == .star then edge.excl else [],
               fromExcl := [], toExcl := [] }

/-- `reverseRecordLeaf(direction, p, g)`: the view of a saved record `p → g` of the direction `recordDir`, read by the
    other direction (`Reference.kt:115-127`). -/
def reverseRecordLeaf (recordDir : Dir) (p : Pat) (g : Fact) : Option Row :=
  if g.layer == .D then none
  else if !p.excl.isEmpty && p.tail != .star && p.tail != .must then none
  else if recordDir == .B && (p.tail == .must || g.tail == .must) then none
  else
    match (if recordDir == .F then mustRecordReadView p g else none) with
    | some view => some view
    | none =>
      if p.tail == .must then none
      else if p.tail == .star && !p.mark.isStar then none
      else
        (revEdge (summaryEdge p g.toPat)).map fun rev =>
          ⟨{ rev.frm with excl := [] },
           ⟨{ rev.to with excl := rev.excl }, if rev.to.tail.isMay then .D else .N⟩⟩

/-- NEW view: the `[any]` result of a must-record view is `wo` (`must_view_wo`, RV1, RV2); another view with an `[any]`
    result does not occur (RV3) and is `rw`. -/
def viewNew (recordDir : Dir) (p : Pat) (g : Fact) : Option Row :=
  (reverseRecordLeaf recordDir p g).map fun view =>
    let mustView := recordDir == .F && (mustRecordReadView p g).isSome
    { view with concl := view.concl.withKind (if mustView then .wo else .rw) }

/-! ## 8. The hand-off projection: demand pairs from the selected rows (spec §7, §7.3)

  At the end of a run each selected row becomes demand pairs of the next run (`BlockHandOff.kt:39-50`). The model reads
  the rows after HS2 (`crossLayerRemainingAny`) and HS3 (`HandoffLaneNormalization`), which act on positions only
  (`handoff_forget`). A row here has a premise set (one member, or two or more TAINT members) and conclusion leaves. -/

/-- `selectedForHandoff(premise, layer, direction)` (HS1, `Demand.kt:134-138`): a D row, a row with two or more premise
    members, or a B row with the ZERO premise. -/
def selectedForHandoff (members : List Pat) (layer : Layer) (dir : Dir) : Bool :=
  layer == .D || members.length != 1 || (dir == .B && members.all (·.base == .zero))

/-- A hand-off pair (`PairedDemand`, `DemandPattern`): the entry (`none`: `DemandEntry.Target`; the canonical ZERO
    pattern: `DemandEntry.Zero`), the exit (the canonical ZERO pattern: `DemandExit.Zero`), and NEW the pair kind, a
    payload outside the pattern key (`none` where the spec has none: a STAR or `$` entry, a Target entry). NEW keeps the
    produced exclusion of a mark-`*` STAR entry in `entry` (the EE1 payload `entryExcl`, HN7); the key drops it. -/
structure HPair where
  entry : Option Pat
  exit : Pat
  kind : Option Kind
  deriving DecidableEq, Repr

/-- The pattern key of a hand-off pair (`DemandStore.Builder.add` `:443-444`, `ownDemand`): both endpoints after
    `normalizeDemandFieldExclusion`, without the kind. -/
def HPair.key (pair : HPair) : Option Pat × Pat :=
  (pair.entry.map fun entry => normalizeDemandFieldExclusion entry.forget, normalizeDemandFieldExclusion pair.exit.forget)

/-- NEW entry of a leaf: `guidancePattern(leaf)` with the produced exclusion of a mark-`*` STAR leaf kept (EE1, HN7). -/
def guidanceEntryNew (leaf : Pat) : Pat :=
  let entry := guidancePattern leaf
  if leaf.tail == .star && leaf.mark.isStar then { entry with excl := leaf.excl } else entry

/-- `pairKind(row, leaf, member)` (§7.3): none for a STAR or `$` leaf (DC10); `rw` for the ZERO member (DC11) and when
    HN1 (a must leaf) or HN3 (a mark exclusion) applies to the entry (DC3, DC8, DC9); else the leaf kind `k0`, `ro → rw`
    for two or more members (DC7), `wo → rw` where HN2 or HN5 widens the exit (DC5). -/
def pairKind (members : List Pat) (leaf : Fact) (member : Pat) : Option Kind :=
  if leaf.tail == .star || leaf.tail == .exact then none
  else if member.base == .zero then some .rw
  else if leaf.tail == .must || leaf.mark != .STAR && leaf.mark.isStar then some .rw
  else
    let k0 : Kind := match leaf.tail with
      | .any (some kind) => kind
      | _ => .rw
    let k1 := if members.length ≥ 2 && k0 == .ro then Kind.rw else k0
    let widened := !member.excl.isEmpty && (member.tail == .must || (member.tail == .star && member.mark.isStar))
    some (if widened && k1 == .wo then .rw else k1)

/-- `projectSummaryGuidance` (`HandoffCompactor.kt:111-125`): one pair per leaf and premise member; entry
    `guidancePattern(leaf)`, exit `guidancePattern(member)`; a ZERO endpoint is the control endpoint. CURRENT has no
    pair kind. -/
def handoffCur (dir : Dir) (members : List Pat) (layer : Layer) (leaves : List Fact) : List HPair :=
  if !selectedForHandoff members layer dir then []
  else leaves.flatMap fun leaf => members.map fun member =>
    ⟨some (guidancePattern leaf.toPat.forget), guidancePattern member.forget, none⟩

def handoffNew (dir : Dir) (members : List Pat) (layer : Layer) (leaves : List Fact) : List HPair :=
  if !selectedForHandoff members layer dir then []
  else leaves.flatMap fun leaf => members.map fun member =>
    ⟨some (guidanceEntryNew leaf.toPat.forget), guidancePattern member.forget, pairKind members leaf member⟩

/-- `projectTargetGuidance` (`HandoffCompactor.kt:127-131`, DC14): a DEMAND target row gives (Target, the member). -/
def handoffTarget (members : List Pat) : List HPair :=
  members.map fun member => ⟨none, guidancePattern member.forget, none⟩

/-- `DemandStore.Builder.add` of a data pair (PD1, `:431-465`): the engine checks (`Pair.wf`) and the key; NEW: equal
    keys join the pair kinds and meet the entry exclusions (∩, EE1). CURRENT keeps the first pair of a key. A control
    pair (PD2) joins the same way. -/
def dataEndpointWf (pattern : Pat) : Bool :=
  let p := normalizeDemandFieldExclusion pattern
  p.base != .zero && p.tail != .must && noMarkExcl p && (p.tail == .star || p.excl.isEmpty)

def HPair.wf (pair : HPair) : Bool :=
  match pair.entry with
  | none => canonicalZero pair.exit || dataEndpointWf pair.exit
  | some entry => Pair.wf ⟨entry, pair.exit, .rw⟩

def builderAddCur (store : List HPair) (pair : HPair) : List HPair :=
  if store.any (·.key == pair.key) then store else store ++ [{ pair with entry := pair.key.1, exit := pair.key.2 }]

def meetEntry : Option Pat → Option Pat → Option Pat
  | some entry1, some entry2 => some { entry1 with excl := entry1.excl.filter (entry2.excl.contains ·) }
  | entry, _ => entry

def builderAddNew (store : List HPair) (pair : HPair) : List HPair :=
  if store.any (·.key == pair.key) then
    store.map fun old =>
      if old.key == pair.key then { old with entry := meetEntry old.entry pair.entry, kind := joinOpt old.kind pair.kind }
      else old
  else store ++ [pair]

def buildCur (pairs : List HPair) : List HPair := pairs.foldl builderAddCur []
def buildNew (pairs : List HPair) : List HPair := pairs.foldl builderAddNew []

/-- The C2 view of the NEW pairs (PD5): a data pair with its kind (`rw` where it has none). -/
def HPair.toPair (pair : HPair) : Option Pair :=
  pair.entry.map fun entry => ⟨entry, pair.exit, pair.kind.getD .rw⟩

end ApSpec.AnyKindsOps
