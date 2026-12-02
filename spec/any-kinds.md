# `[any]` kinds: `[ro-any]`, `[wo-any]`, `[rw-any]`

Status: SPEC (review round 2), 2 Dec 2026, branch `saloed/bidirectional`. No engine change. Lean:
`spec/lean/ApSpec/AnyKinds.lean` (namespace `ApSpec.AnyKinds`, on top of `ApSpec.RoAny`), 108 theorems; `lake build`
passes; axioms: `propext`, `Quot.sound` only (no `Classical.choice`, no `sorry`). Earlier record:
`spec/next-iteration-l1-f1-o1.md` §2.12 and `docs/design/next-iteration-ro-any-20261202.md` (prototype
`proto/ro-any-20261201`, step 1).

User requirement (2 Dec 2026): "The rule can't slow down anything -- it just replace [any] with something more special.
No new propagations or edges or demand."

Round 2 (user, 2 Dec 2026): (1) no requirement `req` on `[ro-any]`; (2) "we promote * not to [any], but to the
[any-ro] ... We should carefully redesign everything wrt the new * promotion policy" (no kind by place, both
directions); (3) U-K1 = (a); (4) U-K4: keep `wo` in the implementation.

## 0. Notation

Meta-variables in rules are words. Program variables (`x`, `y`, `z`, `a`, `b`, `c`, `p`, `g`, `r`, `tmp`) and program
fields (`f`, `g`, `h`) occur only in examples and in the example columns of shape tables.

| Name | Meaning |
| --- | --- |
| fact | `base.path.tail/excl (mark)` in a layer |
| tail | `$` (EXACT), `*` (STAR), `[any]` (MAY, CURRENT), `[any-taint]` (MUST) |
| kind | NEW: `[ro-any]`, `[wo-any]`, `[rw-any]`; short `ro`, `wo`, `rw` |
| `forget` | `forget(ro) = forget(wo) = forget(rw) = [any]`; every other tail stays |
| premise | the initial pattern of a start: `premisePath.tail/premiseExcl` |
| `premiseExcl` | the exclusion of the premise; `∅` for every FLOW STAR start (§3.1) |
| instance | the premise locations that `premiseExcl` admits: `Inst(premiseExcl)` |
| region | the target locations of a fact: every location below its path |
| `conn` | the flow relation of the run (§2.1); `flip(conn)` is the same flow read in the other direction |
| direction | `F` forward run, `B` backward run |
| `excl` | an exclusion: the first accessors that a `*` or `[any-taint]` fact does not cover; `∅` is empty |
| `factExcl`, `edgeExcl`, `exitExcl`, `actualExcl`, `callerExcl`, `rowExcl`, `twinExcl` | the exclusion of a fact, an edge, the exit, an actual, a caller fact, a callee premise, the twin |
| `fromExcl`, `toExcl` | the premise and conclusion exclusions of a must record (`Ef`, `Et` in ap.md) |
| layer | `N` (NORMAL), `D` (DEMAND) |
| mark | concrete `markT`, abstract `*` (FLOW form), `*∖marks` |
| `src`, `dst`, `callerDst` | the premise path of a row, its target path, that target at the caller |
| `starPath`, `entryPath` | the premise path of a STAR start; the path of a demand entry |
| `first`, `rest` | the first accessor of a suffix; a suffix |
| demand | `(entry, exit)`: a demand entry (`entryPath.[any]`, `.*/exitExcl`, `.$`) and its exit `D-p` |
| actual | the caller fact at a call site |
| twin | the C2 must start of the same demand and actual (§3) |
| position | `at` (equal paths), `above` (the other path is longer), `below` (the other path is shorter), `apart` |

| Label | Meaning |
| --- | --- |
| CURRENT / CHANGED / NEW | the rule as now / the CURRENT rule with a kind or one changed result / a new rule |
| DECIDED | a user decision (§21) |
| PROVED / ASSUMED | a Lean theorem (name given) / an engine property used without a proof (§3.4) |
| VERIFIED / MEASURED / INFERENCE | read in code or a trace / counted in a run / derived, not checked |

## 1. Summary and requirement R0

Blurb: every CURRENT `[any]` gets the kind of its flows; one NEW rule (the key rule) reads `ro` and only removes D
replies.

| Item | CURRENT | NEW | Label |
| --- | --- | --- | --- |
| MAY tail | `[any]` | `[ro-any]`, `[wo-any]`, `[rw-any]` | NEW |
| kind meaning | — | relative to the premise instance, the same in both directions (§2.1) | NEW |
| kind sources | — | every CURRENT `[any]` site, both directions, all runs (§2.5); the `*` promotion gives `ro` | NEW |
| kind storage | none | a payload of an `[any]` fact, row leaf, record or view; not in equality, hash, `FlowGroup` or hand-off keys | NEW |
| key rule | a must actual and an `[any]` STAR row give a D reply | no D reply when the twin contains the premise instance of an `ro` row (§9) | NEW |
| all other operations | as now | read `forget`, add a kind to the CURRENT result | CHANGED |

```
-- R0.result: the forget image of a NEW result is a CURRENT result
∀ operation input.  forget(resultsNEW(operation, input)) ⊆ resultsCURRENT(operation, forget(input))
-- R0.equal: equality for every operation except the key rule
operation ≠ keyRule  →  forget(resultsNEW(operation, input)) = resultsCURRENT(operation, forget(input))
-- R0.count: facts, edges, starts, summary rows and demand rows do not grow
count(NEW) ≤ count(CURRENT)
-- R0.layer: a removed D reply has a covering N twin result (§3, §9)
```

R0 holds for the round-2 design (§13), with A1 ASSUMED for the covering twin. The key rule is the only reader of a kind.
Deviations (§19): DV1 (at most one more delivery of a row), DV2 (removed D replies remove their downstream D work and
routes).

### 1.1 Semantic scope

Blurb: proof-guide "Semantic scope": the selected changes, what stays, and the hidden-change check.

| Selected change | CURRENT | NEW | Affected invariants and proofs |
| --- | --- | --- | --- |
| C-1 kind payload on `[any]` | `[any]` | a kind on every `[any]` conclusion, both directions | W6 (`[any]` is D) kept; `step_forget`, `insert_forget`, `insert_count`, `restrict_forget`, `handoff_forget`, `emission_forget`, `transport_sound` |
| C-2 key rule | a D reply per `[any]` STAR row read by an N must actual | no D reply when `ro`, the twin condition and the exit guard hold | R0.result, D witnesses and target rows (DV2); `key_rule_R0`, `key_rule_fewer_demand`, `key_rule_covered`, `key_sound`, `ro_run_twin_normal`, `ro_run_cover_twin` (A1) |

| Unchanged behavior | Where |
| --- | --- |
| field transfer: paths, tails, exclusions, layers of every result | §4, §5, §10, §11 (`step_forget`) |
| premise matching (`satisfies`, clause 2, overlap) | §9 |
| layers: `[any]` stays D (W6); no new N fact | §1 R0.layer, §9 |
| sources, sinks, marks, mark checks | not touched |
| emission (C2, `canEmitInitial`, `canStoreInitial`) | §6 (`emission_forget`) |
| restriction (`restrict`, `restrictConclusionOnly`, `meetConclusion`, C5 cut) | §8 (`restrict_forget`) |
| hand-off form (F77, entries, C5 keys), saved records (R1) | §12 |
| equality, hash, deduplication, FL+1 caps, run order | §1 |

| Hidden-change check | Result |
| --- | --- |
| data-class equality and hash | the kind is outside `equals`, `hashCode`, `FlowGroup` and hand-off keys; with it inside, V1 happens (§14) |
| transports | every transport carries the kind (§12); a transport that loses it gives `rw` = CURRENT (the prototype had such a restriction bug) |
| reversal | a row read in the other direction has `reverse(kind)` (§2.3) |
| new events | DV1: at most one re-delivery per row (`changes_le_one`) |
| result changes | DV2: removed D replies remove routes and provisional entries (U-RO1) |
| new assumption | A1 for the covering twin (§3.4); a violation lets K5a remove a D reply without a covering N result |

## 2. Kinds

### 2.1 Meaning

Blurb: a row relates its premise instance and its target region by the flow relation of its run; the meaning does not
depend on the direction.

```
premise            = premisePath.tail/premiseExcl                       -- the initial pattern of the start
Inst(premiseExcl)  := { rest | first(rest) ∉ premiseExcl }             -- the premise instance; rest = [] is in it
region(dst.[kind]) := { rest }                                          -- every location below dst
conn(target, source)                                                    -- the flow relation of the run
  F: the value at dst·target (now) came from premisePath·source (at the start)
  B: the value at dst·target (now) flows into premisePath·source (at the start)
ro := ∀ target ∈ region. ∃ source ∈ Inst(premiseExcl). conn(target, source)   -- every target location is connected
wo := ∀ source ∈ Inst(premiseExcl). ∃ target ∈ region. conn(target, source)   -- every instance location is connected
rw := true                                                                      -- CURRENT [any]: MAY, no claim
```

`conn` carries the taint marks: a cleaner on the way cuts it (§11). A kind holds on each derivation that it joins
(§2.4).

| Theorem | Statement |
| --- | --- |
| `rw_holds` | `rw` is always sound (the CURRENT meaning) |
| `mustRec_iff_ro` | the must record of ap.md, `MustRec(fromExcl, toExcl)`, is `ro` from `Inst(fromExcl)` to `Inst(toExcl)` |
| `key_claim` | an `ro` row whose premise instance is inside a must instance taints every target location |

### 2.2 What an input fact claims

Blurb: the claim of the non-`[any]` tails, relative to the premise instance; the kind sources (§2.5) read it.

| Input fact | Claim | Source of the claim |
| --- | --- | --- |
| `y.*/factExcl` N | identity: `y·rest` holds `premisePath·rest` for `first(rest) ∉ factExcl`; `factExcl ⊇ premiseExcl` | `startFact` gives `premisePath.*/premiseExcl`; moves keep `factExcl`, writes add (`below`, `Reference.kt:276-284`) |
| `y.*/factExcl` D | none (MAY) | D comes from a may step, a concrete-mark premise, or the run-1 cover (`concat`, `Reference.kt:362`) that drops an exclusion |
| `y.[any-taint]/factExcl` N | `MustRec(premiseExcl, factExcl)`: `ro` on the admitted region | ap.md §4.1 must rows (`mustRec_iff_ro`) |
| `y.[any-taint]` D | none | a may step |
| `y.$` | one location (the root), MAY | — |
| `y.[kind]` | the kind | §2.5 |

### 2.3 Reversal

Blurb: a row read in the other direction swaps its premise instance and its target region; `ro` and `wo` swap.

```
reverse(premise → target, conn) := target → premise with flip(conn)(target', source') := conn(source', target')
reverse(ro) = wo ;  reverse(wo) = ro ;  reverse(rw) = rw
ro(region, Inst, conn)  ⇔  wo(Inst, region, flip(conn))         -- the same formula with the names swapped
wo(region, Inst, conn)  ⇔  ro(Inst, region, flip(conn))
```

Proof: `ro(region, Inst, conn) = ∀ t ∈ region. ∃ s ∈ Inst. conn(t, s)`. `wo(Inst, region, flip(conn)) = ∀ s' ∈ region.
∃ t' ∈ Inst. flip(conn)(t', s') = ∀ s' ∈ region. ∃ t' ∈ Inst. conn(s', t')`. Rename `s' := t`, `t' := s`. The `wo`
case is the same. `rw` has no claim.

| Theorem | Statement |
| --- | --- |
| `reverse_ro_iff`, `reverse_wo_iff` | the two equivalences above (`Iff.rfl`) |
| `Kind.reverse_sound`, `Kind.reverse_complete` | a row of kind `kind` is a reversed row of kind `reverse(kind)`, and back |
| `Kind.reverse_reverse`, `Kind.reverse_join`, `flip_flip` | reversal is an involution and commutes with the join |
| `wo_widen`, `ro_narrow` | a wider target region keeps `wo`; a smaller one keeps `ro` |

Where a row changes direction: record views (a forward record read by the backward run, §12 H7), reversed micro edges
(`revEdge`, `Reference.kt:553`; the backward interpreter reverses statement edges, `interp/StatementSummary.kt:88`),
hand-off rows (§12 H4, H5). Transports inside one direction keep the kind.

### 2.4 Lattice, join, re-delivery

Blurb: two derivations at one position give one row; its kind is the conservative join (U-K1 (a), DECIDED).

| join | `ro` | `wo` | `rw` |
| --- | --- | --- | --- |
| `ro` | `ro` | `rw` | `rw` |
| `wo` | `rw` | `wo` | `rw` |
| `rw` | `rw` | `rw` | `rw` |

```
ro, wo < rw                                               -- rw is the top (no claim)
kind1.Holds → (kind1 ⊔ kind2).Holds                       -- conservative: the join holds on each derivation
changes(storedRow) ≤ 1                                    -- a stored kind changes once at most: ro → rw or wo → rw
re-delivery only on ro → rw                               -- the key rule reads only ro
```

| Theorem | Statement |
| --- | --- |
| `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_rw` | a semilattice with top `rw` |
| `Kind.join_holds_left`, `Kind.join_holds_right` | the join is conservative |
| `Kind.join_change_rw`, `changes_rw`, `changes_le_one` | THE RE-DELIVERY BOUND: at most one kind change per stored row |
| `fold_perm`, `join_swap` | the joined kind does not depend on the arrival order |
| `fold_ro_iff` | the final kind is `ro` exactly when every derivation is `ro` |

### 2.5 Kind sources

Blurb: every CURRENT `[any]` site, its direction, and the kind of its flows. The `*` promotion gives `ro`, a truncation
that keeps every source gives `wo`; the other sites follow the same meaning. Rows are CHANGED (CURRENT result, NEW
kind) unless stated.

The user named two sources (the `*` promotion and the truncation). The reference and the engine have more: layer
demotion (LD1), may and rule edges (PG4, RV4), calls (PG5), cleaners (CS1-CS4), record views (RV1-RV3), starts of `[any]`
premises (S1) and run-1 static markers (S2). Keys and patterns (NK1) carry no kind.

| # | Site | Dir | CURRENT | NEW kind | Reason | Lean |
| --- | --- | --- | --- | --- | --- | --- |
| P1 | `*` promotion: `above()` `Reference.kt:308-310`; engine `EdgeApplication.kt:93` (FLOW, default tail `[any]`), `:144` (TAINT, `aboveTail` `:51`). STAR N `x.q.*/factExcl` above an identity edge `x.q.first.rest.* → y.*`, `edgeExcl = ∅`, `first ∉ factExcl` | F: `y = x.f`; B: reversed write (`y.f = x` read as `y.f.* → x.*`, fact `y.*`) | `y.[any]` D | `ro` | every target location has its source `first·rest·target` in the instance (`first ∉ factExcl ⊇ premiseExcl`) | `promotion_ro` |
| P2 | P1 with `edgeExcl ≠ ∅` (a deeper write keep `x.q.r.* → x.q.r.*/{g}`) | F, B | `[any]` D | `rw` | the excluded part of the target holds other values | `promotion_edge_exclusion_not_ro` |
| P3 | P1 with a STAR D fact | F, B | `[any]` D | `rw` | a D STAR claims nothing (§2.2) | `demand_star_read_not_ro` |
| P4 | P1 with an edge target `$`: the result `y.$` D becomes `y.[any]` in `normalize` (`Reference.kt:376-377`, mark `*`) | F, B | `[any]` D | `rw` | only the root of the target is connected | `exact_target_not_ro` |
| P5 | P1 with an edge target `[any-taint]/toExcl` | F | `[any]` D | `rw` | conservative; no reader | `rw_holds` |
| P6 | `above()` `Reference.kt:302-304`, engine `writeKeep` `EdgeApplication.kt:78-80`, applied at `:88`: EXACT `*`-mark `x.q.$` above an excluded identity keep `x.q.r.* → x.q.r.*/{g}` | F, B | `x.q.r.[any]` D | `rw` | the input claims one location (the root of `x.q`); the target lies outside it | `rw_holds` |
| PG1 | `below()` `Reference.kt:283` (`[any]` at an edge premise, STAR target, `rest = []`) | F, B | `[any]` D | `kind` if `edgeExcl = ∅`, else `rw` | an identity move keeps the relation; a keep exclusion cuts both claims | `move_keeps`, `kill_not_ro`, `kill_not_wo` |
| PG2 | `below()` `Reference.kt:280` (`[any]` below an edge premise, `rest ≠ []`) | F, B | `[any]` D | `kind` | the same relation | `move_keeps` |
| PG3 | `above()` `Reference.kt:308` with an `[any]` fact (a part of it is read) | F, B | `[any]` D | `ro → ro`, `wo → rw`, `rw → rw` | a part of an `ro` value is `ro`; a part of a `wo` value is not `wo` | `sub_read_ro`, `sub_read_not_wo` |
| PG4 | an edge to `[any]` (a rule or approximation may edge): `below()` `Reference.kt:286`, `above()` `:316`, engine `EdgeApplication.kt:114-124` (FLOW), `:161-163` (TAINT) | F, B | `[any]` D | `rw` | a rule may edge has no per-location claim | `rw_holds` |
| PG5 | a callee summary row at a call (`concat` with a summary edge) | F, B | `[any]` D | the C1 rule (§5) | composition of the row and the caller fact | `call_ro`, `call_wo`, `cover_*`, `into_*` |
| PG6 | `normalize` `Reference.kt:378` (`[any]` drops its exclusion) | F, B | `[any]` D | `kind` | no new flow | — |
| LD1 | layer demotion: `normalize` `Reference.kt:376-377`, engine `EdgeApplication.kt:90`, `:100-101`, `:109-110`, `:118`: a D `$` or D `[any-taint]` (mark `*`) becomes `[any]` D | F (must starts), B (`$`) | `[any]` D | `rw` | the D input claims nothing; a `$` region grows from the root | `rw_holds` |
| X1 | truncation `limit` `Reference.kt:396-401`: STAR N `y.p.g.h.*/factExcl` cut to `y.p`, `factExcl ⊆ premiseExcl` | F, B | `y.p.[any]` D | `wo` | every instance location lands below `y.p.g.h`; other target locations have no source | `cut_star_wo`, `cut_not_ro` |
| X2 | X1 with `factExcl ⊄ premiseExcl`, or a STAR D fact | F, B | `[any]` D | `rw` | an instance location under the extra exclusion is not mapped | `cut_star_exclusion_not_wo` |
| X3 | `limit` of `y.p.g.h.[kind]` | F, B | `[any]` D | `ro → rw`, `wo → wo`, `rw → rw` | new target locations without a source; every source stays | `cut_not_ro`, `cut_keeps_wo` |
| X4 | `limit` of `[any-taint]/factExcl` (W8) or of `$` | F (must starts), F and B (`$`) | `[any]` D | `rw` | `MustRec` gives no `wo`; `$` claims one location | `rw_holds` |
| CS1 | `wholeFlowClean` residual `Reference.kt:479` (`y.q.f.[any]` from `y.q.*` and a cleaner at `y.q.f.g…`) | F, B | `[any]` D | `rw` | the cleaned locations lose the taint (ap.md §9.2: a primitive cleaner is its own reversal, so B applies it too) | `kill_not_ro`, `kill_not_wo` |
| CS2 | `wholeFlowClean` `Reference.kt:472`: an `[any]` fact with a cleaner strictly below (kept whole) | F, B | kept | `rw` | as CS1 | as CS1 |
| CS3 | `concPart` `Reference.kt:505`, engine `Clean.kt:201` (selected mark on a STAR fact) | F, B | `[any]` D | `rw` | one mark is cleaned (marks are not modeled, M3) | as CS1 |
| CS4 | `cleanPos` FLOW branch `Reference.kt:461` (`normalize(demand = true)` of a FLOW fact that overlaps a cleaner) | F, B | `[any]` D or kept | `rw` | as CS1 | as CS1 |
| RV1 | `mustRecordReadView` `Reference.kt:92-97`: forward FLOW must record `p.[any-taint]/fromExcl → g.*` or `g.[any-taint]/toExcl`, or `p.* → g.[any-taint]/toExcl` | F record, read in B | view `g.*/toExcl → p.[any]` D | `wo` (in B) | `reverse(ro)`: the record is `ro` (`mustRec_iff_ro`); the view maps every view-instance location; a wider target keeps `wo` | `must_view_wo` |
| RV2 | `reverseRecordLeaf` `Reference.kt:111` (native concrete must view) | F record, read in B | `p.[any]` D | `wo` | as RV1 | `must_view_wo` |
| RV3 | `reverseRecordLeaf` `Reference.kt:124-126` (generic `revEdge` of an N record with a `$` conclusion: `p.* → g.$` gives `g.$ → p.[any]`) | F → B, B → F | `[any]` D | `rw` | a `$` conclusion claims one location, MAY; `reverse(rw) = rw` | `Kind.reverse_sound` |
| RV4 | `revEdge`/`revTails` `Reference.kt:553-577` (micro edges reversed for B: `x.* → y.$` gives `y.$ → x.[any]`; `x.* → y.[any]` gives `y.[any] → x.[any]`; source rows of A1) | F edge read in B | `[any]` | `reverse(edge kind) = rw` | rule edges are `rw` | `Kind.reverse_sound` |
| S1 | `startFact` `Reference.kt:389`: the initial fact of an `[any]` premise (run-1 static answers, `answer` `Reference.kt:535-540`) | F (run 1), B | `x.[any]` D | `ro` | the identity of its own instance (also `wo`; one kind per fact, U-K7) | `start_identity` |
| S2 | `Run1StaticService.kt:420` (static region marker) | F run 1 | `[any]` D | `rw` | a mark placed on a static region; no flow from the premise | `rw_holds` |
| S3 | `CaptureTree.kt:62-69` (`treeSeed`), used at `RunMethodLocalServices.kt:504-515`: the R2 seed of a B condition run, emitted at its check ("a seed starts at its check") | B condition | `[any]` D leaves | `ro` (as S1) | the seed is the start; its initial fact is the identity of its own premise; INFERENCE: the seed is used only as a start (`rw` gives the same results: no reader in B) | `start_identity` |
| S4 | `DiagonalDelta.kt:17` (a packet with an `[any]` conclusion), FLOW D tree defaults `Conclusions.kt:25,77,85`, `ApManager.kt:147,151`, `ApOut.kt:27,34` | F, B | representation of a D FLOW leaf | the kind of the carried leaf | a carrier, not a creation | — |
| NK1 | keys and patterns: demand entries, `HandoffServiceKeys.kt:72,77` (C5 alternatives), `StaticGuidance.kt:52` (`guidancePattern`), `RunMethodCallServices.kt:282` (static cleaner pattern), `answer` (a request answer pattern), sink literals, `meet` `Reference.kt:134-142` | — | `[any]` pattern | no kind | a kind is a claim of a conclusion about its premise; a premise or a key is the reference | — (CURRENT) |

### 2.6 `wo`: computed, carried, read (U-K4 DECIDED: keep `wo`)

| Step | Where |
| --- | --- |
| computed | X1 (cut of a STAR fact), X3 (cut of `wo`), RV1 and RV2 (must views, in B), CA7-CA9 `wo` call results (§5), S1 and S3 (identity; not stored, the fact is `ro`, U-K7) |
| carried | moves (W1, W2), the store join (`wo ⊔ wo = wo`), restriction at or below the exit (§8), records, prepared programs, hand-off (reversed: `ro` in the other direction, §12) |
| read | `reverse` only: a `wo` row read in the other direction is `ro`. No rule reads `wo` or a reversed `ro` yet (proposals P-K1, P-K2, §21) |

## 3. The twin and the key condition

Blurb: the key rule needs a CURRENT must start (the twin) whose instance contains the premise instance of the row.

### 3.0 User question 1: do we need `req`?

No: `ro` relative to the premise instance is sound without `req`, because a STAR run never reads an excluded first
accessor (`above()` checks `factExcl.admits`, T2 gives none); C2 gives every FLOW STAR start `premiseExcl = ∅` (§3.1),
so the initial exclusion cannot carry an actual exclusion without a new start, and the rule loses only the cases Q1
and Q5 below.

| # | Case | CURRENT | round 1 (`req`) | NEW (premise instance) | Lean |
| --- | --- | --- | --- | --- | --- |
| Q1 | E12 r1: actual `a.[any-taint]/{g}` at the entry, STAR start `x.*/∅`, row reads `f` | `r1.[any-taint]/∅` N + `r1.[any]` D | N only (`firstOf{f}` admits `{g}`) | N + D (= CURRENT): `{g} ⊄ ∅` | `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_fire` |
| Q2 | E12 r2: the row reads `g` | `r2.[any]` D | D | D | — |
| Q3 | actual `a.[any-taint]/{h}` above the entry, `first ∉ {h}` | N + D | N | N: the twin has `∅` | `twin_above_empty`, `key_sound_T1` |
| Q4 | T1c: twin at a prefix, `first ∉ twinExcl` | N + D | N | N: `premiseExcl` is not read | `t1c_ignores_premise`, `key_sound_T1c` |
| Q5 | C1: caller STAR fact `a.*/{g}` (after `a.g = z`) at a callee premise `x.*/∅`, callee row reads `f` | `[any]` D | `ro(firstOf{f})` | `rw` | `c1_lost_precision` |
| Q6 | C1: as Q5, the callee row reads `g` | `[any]` D | `rw` | `rw` | `c1_needs_cover` |
| Q7 | actual `/∅` at the entry | N + D | N | N | `key_sound_T1` |

| Check | Result |
| --- | --- |
| Does C2 or F72 give a STAR start with the actual exclusion? | No (VERIFIED, §3.1): at the entry a STAR or `[any]` actual emits `p.*` with `∅`; a FLOW STAR entry loses its exclusion (`normalizeDemandFieldExclusion`). The STAR start of Q1 has `∅`; Q5 is a caller fact, not a start |
| Can the initial exclusion handle Q1 and Q5? | Only with a STAR start `x.*/{g}` next to `x.*`: a new start, so R0.count fails (U-K8 (c)) |
| Key-rule firings with a non-empty actual exclusion (the loss) | not measured: the step-1 counters `KEY_MUST_X_RO_N` and `KEY_MUST_X_RO_ABOVE_N` do not split by the actual exclusion; `KEY_MUST_X_RO_EXCL` counts only the `req`-rejected case |

### 3.1 C2 gives FLOW STAR starts the exclusion `∅`

Blurb: VERIFIED `RestrictedInitialPolicy.emit` (`RestrictedInitialPolicy.kt:15-60`); the same code serves F and B.

| Entry (after `normalizeDemandFieldExclusion`) | Actual | Position | Start | `premiseExcl` |
| --- | --- | --- | --- | --- |
| `p.[any]` (mark `*`) | `*/actualExcl` or `[any]` | at | `p.*` (`result(p, STAR)`, default `e = Empty`) | `∅` |
| `p.[any]` | any | below | `q.take(end).*` (firstFieldEnd) | `∅` |
| `p.[any]` | `[any]` | above | `p.*` | `∅` |
| `p.[any]` | `[any-taint]/actualExcl` | at / above | `p.[any-taint]/actualExcl` / `p.[any-taint]/∅` (the twin) | — |
| `p.*/exitExcl`, mark `*` | — | — | the exclusion is dropped; at: `p.$` | — |
| `p.*/excl`, concrete mark, run 2 | — | below | `p.*/excl` | `excl`, concrete mark: no key-rule row |
| run 1, policy facts | — | — | `(x, ., *, ∅, *)` | `∅` |

### 3.2 The must start of the actual (the twin)

```
-- demand = (entry, exit), entry = base.entryPath.[any]/∅ (mark *)
-- actual = base.actualPath.[any-taint]/actualExcl, layer N, forward restricted run
twin := emit(entry, actual)                              -- C2
  = base.entryPath.[any-taint]/actualExcl     if actualPath = entryPath
  = base.entryPath.[any-taint]/∅              if actualPath above entryPath, first(entryPath − actualPath) ∉ actualExcl
  = none                                      otherwise: below, apart, D actual, run 1, B, concrete mark
twinExcl := the exclusion of the twin
```

| Theorem | Statement |
| --- | --- |
| `twin_at` | at the entry path, `twinExcl = actualExcl` |
| `twin_above_empty` | above the entry path, `twinExcl = ∅` |
| `twin_at_or_above` | a twin exists only for an actual at or above the entry path |
| `twin_below_none` (vector) | an actual below the entry gives no twin (C2 gives a STAR start) |

### 3.3 The twin condition: T1 and T1c

```
-- a STAR start base.starPath.*/premiseExcl of the same demand (canStoreInitial(entry, starPath.*))
twinCovers(entryPath, starPath, twinExcl, premiseExcl) :=
  T1:  starPath = entryPath  ∧  twinExcl ⊆ premiseExcl                       -- the twin instance contains the premise instance
  T1c: entryPath ≺ starPath  ∧  first(starPath − entryPath) ∉ twinExcl       -- the premise instance lies below an admitted accessor
⇒ ∀ location ∈ Inst(premiseExcl). (starPath − entryPath)·location ∈ Inst(twinExcl)        -- twin_covers_instance
-- with premiseExcl = ∅ (§3.1): T1 ⇔ twinExcl = ∅
```

| Theorem | Statement |
| --- | --- |
| `inst_mono`, `admits_cons` | T1: a smaller exclusion gives a larger instance; T1c: an admitted first accessor admits every location below it |
| `twin_covers_instance` | THE TWIN CONDITION IS SOUND (above) |
| `key_sound_T1`, `key_sound_T1c`, `key_sound` | an `ro` row and a twin that satisfies the condition taint every target location |
| `e12_no_fire`, `t1c_ignores_premise`, `cover_excluded_none` (vectors) | Q1 does not fire; T1c fires without reading `premiseExcl`; an excluded first accessor covers nothing |

### 3.4 ASSUMED engine property A1 (sub-instance transfer)

```
-- A1: for a T1c twin, restricted to the locations below starPath, the twin has a covering N result at every point
--     where the must start starPath.[any-taint]/∅ (the sub-instance) has [any-taint]/∅
∀ steps.  runTwin(steps, starPath.[any-taint]/∅) = [any-taint]/∅ at dst
          → the twin has callerCover.[any-taint]/excl with callerCover ≼ dst, first(dst − callerCover) ∉ excl
```

| Item | Content |
| --- | --- |
| Lean | `SubInstance` (definition), `ro_run_cover_twin` (the result under A1) |
| Why it should hold | an exclusion constrains only the first accessor below a path (W8, `ExclusionSet.admits`); a must fact above an edge gives `to.[any-taint]/edgeExcl` (`above`, ap.md §4.1), which covers the result of a deeper must fact below the same edge; cleaners give a chain (`wholeFlowClean`); `restrictConclusionOnly` and `subsumes` (`Reference.kt:587-597`) are monotone in cover; the 3-address IR reads a deep path one accessor per edge |
| What is not checked | strong writes and cleaners inside the sub-instance (the keep edges of a deep write); the field-limit cut |
| If A1 fails | K5a removes a D reply with no covering N result (`drop_without_twin_uncovered`); T1 does not need A1 |

### 3.5 The twin view

```
View(starFact, twinFact) :=                                          -- same statements, same points (F)
  starFact = dst.*/factExcl N  → twinFact = dst.[any-taint]/twinFactExcl N, twinFactExcl ⊆ factExcl
  starFact = dst.*/factExcl D  → True
  starFact = dst.[kind]        → kind = ro → twinFact = dst.[any-taint]/∅ N
```

| Theorem | Statement |
| --- | --- |
| `view_start` | T1: the STAR start `starPath.*/premiseExcl` and the twin `starPath.[any-taint]/twinExcl`, `twinExcl ⊆ premiseExcl`, are in View |
| `view_step` | every step of §4, §5, §10, §11 keeps View (move, read, may edge, cut, cleaner, D row, callee row) |
| `view_run`, `ro_run_twin_normal` | T1: an `ro` row has the twin result `dst.[any-taint]/∅` N |
| `ro_run_cover_twin` | T1c: under A1, the twin has a result that covers `dst` |

# Part A. Operations

Every table has forward (F) and backward (B) rows where the operation exists in B. B runs have no `[any-taint]` facts
and no twin; the B column "Twin" is empty.

## 4. Statement transfer

Blurb: one statement edge inside one start; F reads statement edges, B reads the reversed edges with the same `concat`.
Premise `x.*/∅` (F) or `y.*/∅` (B) unless stated.

| # | Dir | Input fact | Statement (edge) | CURRENT | NEW | Twin fact (F) | Label, site |
| --- | --- | --- | --- | --- | --- | --- | --- |
| TR1 | F | `x.*/excl` N, `f ∉ excl` | `y = x.f` (`x.f.* → y.*`) | `y.[any]` D | `y.[ro-any]` | `y.[any-taint]/∅` N | CHANGED, P1 (`promotion_ro`, `view_step`) |
| TR2 | F | `x.*/excl` N, `f ∈ excl` | `y = x.f` | none | none | none | CURRENT |
| TR3 | F | `x.*/excl` D | `y = x.f` | `y.[any]` D | `y.[rw-any]` | D | CHANGED, P3 |
| TR4 | F | `x.[ro-any]` | `y = x.f` | `y.[any]` D | `y.[ro-any]` | `y.[any-taint]/∅` | CHANGED, PG3 |
| TR5 | F | `x.[wo-any]` | `y = x.f` | `y.[any]` D | `y.[rw-any]` | — | CHANGED, PG3 (`sub_read_not_wo`) |
| TR6 | F | `x.[kind]` | `y = x` or `y.g = x` | `y….[any]` D | `y….[kind]` | same point | CHANGED, PG1, PG2 |
| TR7 | F | `x.[kind]` | `x.g = z` (keep `x.* → x.*/{g}`) | `x.[any]` D | `x.[rw-any]` | `x.[any-taint]/{g}` | CHANGED, PG1 (`kill_not_ro`, `write_keep_vector`) |
| TR8 | F | `x.*/excl` N | `y = x` | `y.*/excl` N | same | `y.[any-taint]/…` | CURRENT |
| TR9 | F | `x.*/excl` N | `x.g = z` | `x.*/(excl ∪ {g})` N | same | `x.[any-taint]/(… ∪ {g})` | CURRENT |
| TR10 | F | `x.*/excl` N or `x.[kind]` | `y = model(x)`, rule edge `x.* → y.[any]` | `y.[any]` D | `y.[rw-any]` | `y.[any]` D | CHANGED, PG4 |
| TR11 | F | `x.*/excl` N | rule edge `x.f.* → y.$` | `y.[any]` D (`normalize`) | `y.[rw-any]` | — | CHANGED, P4 |
| TR12 | F | `x.*/excl` N | a read through an edge with an exclusion (a deeper keep) | `[any]` D | `[rw-any]` | — | CHANGED, P2 |
| TR13 | F | `x.q.$` (mark `*`) | a write below `x.q.r` (excluded identity keep) | `x.q.r.[any]` D | `x.q.r.[rw-any]` | — | CHANGED, P6 |
| TR14 | F (must start) | `x.[any-taint]/excl` D (mark `*`) | any edge | `[any]` D | `[rw-any]` | — | CHANGED, LD1 |
| BR1 | B | `y.*/excl` N, `f ∉ excl` | `y.f = x` (reversed `y.f.* → x.*`) | `x.[any]` D | `x.[ro-any]` | — | CHANGED, P1: every location of `x` flows into `y.f·rest` |
| BR2 | B | `y.*/excl` N | `y.f = x` (keep `y.* → y.*/{f}`) | `y.*/(excl ∪ {f})` N | same | — | CURRENT |
| BR3 | B | `y.*/excl` N | `y = x.f` (reversed `y.* → x.f.*`) | `x.f.*/excl` N | same | — | CURRENT (identity) |
| BR4 | B | `y.[kind]` | `y = x.f` (reversed, at the premise) | `x.f.[any]` D | `x.f.[kind]` | — | CHANGED, PG1 |
| BR5 | B | `y.[kind]` | `y.f = x` (reversed `y.f.* → x.*`, the fact above) | `x.[any]` D | `ro → ro`, else `rw` | — | CHANGED, PG3 |
| BR6 | B | `y.[kind]` | `y.f = x` (keep) | `y.[any]` D | `y.[rw-any]` | — | CHANGED, PG1: the old `y.f` does not flow into the premise |
| BR7 | B | `y.*/excl` D | `y.f = x` (reversed) | `x.[any]` D | `x.[rw-any]` | — | CHANGED, P3 |
| BR8 | B | `y.$` | reversed rule edge `y.$ → x.[any]` (from `x.* → y.$`) | `x.[any]` D | `x.[rw-any]` | — | CHANGED, RV4 |
| BR9 | B | `y.[kind]` | reversed rule edge `y.[any] → x.[any]` | `x.[any]` D | `x.[rw-any]` | — | CHANGED, RV4 |

## 5. Calls (C1)

Blurb: a callee row `src.*/rowExcl → dst.[rowKind]` applied to a caller fact; the result is `ro` when the caller fact
covers the callee premise instance, `wo` when it maps the caller instance into it.

```
callKind(callerFact, row) :=
  ro  if rowKind = ro ∧ twinBacked ∧ callerFact covers Inst(rowExcl):
        src.*/callerExcl N with callerExcl ⊆ rowExcl                           (at; cover_at)
      | a.*/callerExcl N above src with first(src − a) ∉ callerExcl            (above; cover_above)
      | a.[ro-any] at or above src                                            (cover_may)
  wo  if rowKind = wo ∧ callerFact maps Inst(callerPremiseExcl) into Inst(rowExcl):
        src.*/callerExcl N with callerExcl ⊆ premiseExcl, rowExcl ⊆ premiseExcl (at; into_at)
      | a.*/callerExcl N below src with callerExcl ⊆ premiseExcl               (below; into_below; applied only if first ∉ rowExcl)
      | a.[wo-any] below src, or at src with rowExcl = ∅
  rw  otherwise
twinBacked := C2 gives the callee a must start for the twin actual       -- where a key rule reads the result (F restricted)
           := true                                                       -- in runs with no key rule (run 1, B): no reader
```

`twinBacked` is not part of the meaning. It keeps R0.layer: the key rule upstream reads the twin N result, which a
callee gives only through its own must start (`callee_without_twin_vector`). It is known at the caller from the entry of
the callee STAR start (T1 or T1c in the callee).

| # | Dir | Caller fact | Callee row | Callee twin | CURRENT | NEW | Twin result (F) | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CA1 | F | `a.*/callerExcl` N at `src`, `callerExcl ⊆ rowExcl` | `ro` | yes | `dst.[any]` D | `dst.[ro-any]` | `dst.[any-taint]/∅` | CHANGED (`call_ro`, `cover_at`, `view_step`) |
| CA2 | F | `a.*/{g}` N at `src`, `rowExcl = ∅` | `ro` | yes | `dst.[any]` D | `dst.[rw-any]` | the callee T1 fails: D | CHANGED; lost precision Q5 (`c1_lost_precision`) |
| CA3 | F | `a.*/callerExcl` N above `src`, `first ∉ callerExcl` | `ro` | yes | `dst.[any]` D | `dst.[ro-any]` | `/∅` | CHANGED (`cover_above`) |
| CA4 | F | `a.[ro-any]` at or above `src` | `ro` | yes | `dst.[any]` D | `dst.[ro-any]` | `/∅` | CHANGED (`cover_may`) |
| CA5 | F | any | `ro` | no | `dst.[any]` D | `dst.[rw-any]` | D | CHANGED (`callee_without_twin_vector`) |
| CA6 | F, B | `a.*/excl` D; `a.[wo-any]` or `a.[rw-any]` at or above `src`; any fact below `src` | `ro` | any | `dst.[any]` D | `dst.[rw-any]` | — | CHANGED: no cover (`c1_needs_cover`) |
| CA7 | F, B | `src.*/callerExcl` N, `callerExcl ⊆ premiseExcl`, `rowExcl ⊆ premiseExcl` | `wo` | — | `dst.[any]` D | `dst.[wo-any]` | — | CHANGED (`call_wo`, `into_at`) |
| CA8 | F, B | `a.src.r.*/callerExcl` N below `src`, `callerExcl ⊆ premiseExcl` | `wo` | — | `dst.[any]` D | `dst.[wo-any]` | — | CHANGED (`call_wo`, `into_below`) |
| CA9 | F, B | `a.[wo-any]` below `src`, or at `src` with `rowExcl = ∅` | `wo` | — | `dst.[any]` D | `dst.[wo-any]` | — | CHANGED |
| CA10 | F, B | any | `rw` | — | `dst.[any]` D | `dst.[rw-any]` | — | CHANGED |
| CA11 | F, B | `a.*/excl` N | `src.* → dst.*` N | — | `dst.*/excl…` N | same | same | CURRENT |
| CA12 | B | `a.*/callerExcl` N at `src` of a B callee row, `callerExcl ⊆ rowExcl` | `ro` | — (no key rule in B) | `dst.[any]` D | `dst.[ro-any]` | — | CHANGED (`call_ro`, `cover_at`) |

## 6. Initial emission (C2)

Blurb: NEW = CURRENT for every shape; C2 reads `forget`; no initial fact has a kind (`check` in `emitAdmissions`);
F and B use the same `emit`. NEW reading only: an emitted must premise is the twin of the STAR starts of its demand.

Entry `x.entryPath.[any]` with `∅` and mark `*`:

| # | Dir | Added fact | Position | CURRENT start(s) | NEW | `premiseExcl` | Twin role (§3.3) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| I1 | F, B | `x.entryPath.*/excl` (N or D) | at | `x.entryPath.*` | same | `∅` | a STAR start (T1 premise) |
| I2 | F, B | `x.entryPath.[kind]` | at | `x.entryPath.*` | same (reads `forget`) | `∅` | a STAR start |
| I3 | F | `x.entryPath.[any-taint]/actualExcl` N | at | `x.entryPath.[any-taint]/actualExcl` | same | — | the twin: T1 needs `actualExcl = ∅`; T1c for STAR starts below with `first ∉ actualExcl` |
| I4 | F | `x.entryPath.[any-taint]/actualExcl` D | at | must start (admission layer) | same | — | none: the key rule needs an N actual |
| I5 | F, B | `x.entryPath.$` | at | `x.entryPath.$` | same | — | none |
| I6 | F, B | `x.[kind]` | above, admitted | `x.entryPath.*` | same | `∅` | a STAR start |
| I7 | F | `x.[any-taint]/actualExcl` N, `first(entryPath) ∉ actualExcl` | above | `x.entryPath.[any-taint]/∅` | same | — | the twin: T1 and T1c (`twinExcl = ∅`) |
| I8 | F | `x.[any-taint]/actualExcl` N, `first(entryPath) ∈ actualExcl` | above | none | none | — | none |
| I9 | F, B | `x.*/excl` | above | none | none | — | none |
| I10 | F, B | `x.entryPath.f.…` (any tail, any kind) | below | `x.entryPath.f.*` (firstFieldEnd) + `x.entryPath.$` (`*`) | same | `∅` | a STAR start below the entry (T1c premise); not a twin (`twin_below_none`) |
| I11 | F, B | other base, or paths apart | apart | none | none | — | none |

Other entries: `x.entryPath.*/exitExcl` (ap.md §6.3, a FLOW exclusion is dropped), `x.entryPath.$`, a concrete-mark
`[any]` entry (`x.entryPath.*(markT)` + FLOW companion, mark `markT`: no twin), run-1 policy facts: NEW = CURRENT, no
twin. Demand entries carry no kind (NK1). PROVED: `emission_forget`, `twin_at`, `twin_above_empty`, `twin_at_or_above`.

## 7. Summary storage and cover

Blurb: the `FlowGroup` law of CURRENT decides on positions; at an equal position the kinds join (§2.4). The same law in F
and B.

```
insertNEW(store, row) :=
  if a stored row has position(row)      then that row gets kind(stored) ⊔ kind(row)          -- no new row
  else if a stored row covers row        then store                                         -- CURRENT
  else row :: (store without the rows that row covers)                                       -- CURRENT
positions(insertNEW(store, row)) = insertCURRENT(positions(store), position(row))            -- insert_forget
```

| # | Dir | Stored row | New row | CURRENT | NEW | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| ST1 | F, B | `dst.[ro-any]` | `dst.[ro-any]` | one row | one row `ro` | CHANGED |
| ST2 | F, B | `dst.[ro-any]` | `dst.[rw-any]` or `dst.[wo-any]` | one row | one row `rw` | CHANGED; DV1: one re-delivery (`changes_le_one`) |
| ST3 | F, B | `dst.[rw-any]` | any kind | one row | one row `rw` | CHANGED, no re-delivery |
| ST4 | F, B | `dst.[wo-any]` | `dst.[wo-any]` | one row | one row `wo` | CHANGED |
| ST5 | F, B | `dst.[wo-any]` | `dst.[ro-any]` or `dst.[rw-any]` | one row | one row `rw` | CHANGED; no re-delivery (no reader of `wo`) |
| ST6 | F, B | `dst.[kind]` | `dst.f.[any]` (below, same layer) | new row dropped | dropped with its kind | CURRENT: the stored row covers it; the twin view of the stored derivation stays |
| ST7 | F, B | `dst.f.[any]` | `dst.[any]` (above) | stored removed, new added | same; the new row keeps its kind | CURRENT |
| ST8 | F, B | `dst.*` N | `dst.[any]` D | two rows (layers differ) | same | CURRENT (`O1FlowStar.star_not_cover_may`) |
| ST9 | F, B | `dst.[any]` D | `dst.*` D or `dst.f.*` D | `[any]` covers | same | CURRENT |

PROVED: `insert_forget`, `insert_count`. Vectors: `proto_store_grows`, `proto_store_order_dependent` (§14).

## 8. Demand intersection

Blurb: `restrict` / `restrictConclusionOnly` / `meetConclusion` of a row against the exit (after
`normalizeDemandFieldExclusion`; a FLOW STAR exit has `exitExcl = ∅`); the same code in F and B. The premise side
(`canStoreInitial`, `insideDemand`, the C5 cut) has no kind.

```
restrictNEW(y.rowPath.[kind], exit) := restrictCURRENT(forget(...), exit) with
  kind              at the exit (meetConclusion keeps [any] whole) or below the exit (the row is kept)
  ro → ro, else rw  above the exit (the region shrinks to the exit path: ro_narrow; a wo claim is lost)
  no kind           if the result has the tail $
exitGuard(row, exit) := row below the exit ∨ exit tail [any] ∨ exit = y.exitPath.*/∅    -- read by the key rule
```

Cells: CURRENT → NEW kind; the twin result `[any-taint]/∅` restricted the same way in brackets (F only).

| Conclusion `y.rowPath.[kind]` | Exit `y.exitPath.$` | Exit `y.exitPath.[any]` | Exit `y.exitPath.*/∅` | Exit `y.exitPath.*/exitExcl`, `exitExcl ≠ ∅` (concrete mark) |
| --- | --- | --- | --- | --- |
| at (`rowPath = exitPath`) | `y.exitPath.$`, no kind [`$`] | `[any]`, kind kept [`/∅`] | `[any]`, kind kept [`/∅`] | `[any]`, kind kept [`/exitExcl`]: guard fails |
| above (`exitPath = rowPath·rest`) | `y.exitPath.$`, no kind [`$`] | `y.exitPath.[any]`, `ro → ro`, else `rw` [`/∅`] | same | same, [`/exitExcl`]: guard fails |
| below (`rowPath = exitPath·rest`), exit admits `rest` | none | kept, kind kept [`/∅`] | same | same, [`/∅`]: guard holds |
| below, exit does not admit `rest` | none | none | none | none |
| apart, or marks do not meet | none | none | none | none |

Round 1 made the row `rw` at a `*/exitExcl` exit; round 2 keeps `ro` (the meaning holds on the smaller region) and moves
the condition into the key rule (`exitGuard`). PROVED: `restrict_forget`, `restrict_ro_kept`, `restrict_guard_twin`;
vector `restrict_star_needs_guard`.

## 9. Summary application and the key rule

Blurb: the only NEW rule (F only); it removes the D reply of an `ro` row when the twin contains its premise instance. It
makes no fact.

```
keyRule(actual, row) :=
  actual = a.actualPath.[any-taint]/actualExcl, layer N, forward restricted run   -- reads row by clause 2 or by overlap
  row = base.starPath.*/premiseExcl → dst.[ro-any], a STAR start (mark *) of demand (entry, exit)
  twin = emit(entry, actual) = entryPath.[any-taint]/twinExcl ≠ none                 -- §3.2
  twinCovers(entryPath, starPath, twinExcl, premiseExcl) ∧ exitGuard(row, exit)       -- §3.3, §8
  ⇒ no D reply callerDst.[any]
resultsNEW = resultsCURRENT − { D replies of firing rows }                          -- key_rule_R0, key_rule_fewer_demand
covering result:  T1  callerDst.[any-taint]/∅ N, a twin result         (ro_run_twin_normal, covers_same)
                  T1c callerCover.[any-taint]/excl N, callerCover ≼ callerDst, first(callerDst − callerCover) ∉ excl
                      (ro_run_cover_twin under A1; key_rule_covered)
```

The user wording "produce `y.[any-taint]` NORMAL" gives the same store: the produced fact equals the T1 twin result, or
`subsumes` (`Reference.kt:587-597`) drops it under the T1c result. The drop form makes no fact.

| # | Dir | Actual (caller) | Row | Condition | CURRENT results | NEW results | Label, reason |
| --- | --- | --- | --- | --- | --- | --- | --- |
| K1 | F | `a.[any-taint]/∅` N at `starPath = entryPath` | `starPath.*/∅ → dst.[ro-any]` | T1 | `callerDst.[any]` D + twin `callerDst.[any-taint]/∅` N | twin result only | NEW (`key_sound_T1`, `ro_run_twin_normal`, `key_rule_covered`) |
| K2 | F | `a.[any-taint]/actualExcl` N, `actualExcl ≠ ∅`, at `starPath = entryPath` | `ro` | T1 fails (`actualExcl ⊄ ∅`) | D + twin results | same | CURRENT (Q1, `e12_no_fire`) |
| K3 | F | `a.[any-taint]/actualExcl` N above `entryPath = starPath`, `first ∉ actualExcl` | `ro` | T1 (`twinExcl = ∅`) | D + twin N | twin result only | NEW (`twin_above_empty`) |
| K4 | F | N must actual at or above `entryPath`; STAR start at `starPath` below `entryPath` (firstFieldEnd), `first(starPath − entryPath) ∉ twinExcl` | `ro` | T1c | D + a covering twin N result | covering twin result only | NEW (`key_sound_T1c`, `ro_run_cover_twin`, A1) |
| K5 | F | N must actual; STAR start of another demand, or `first(starPath − entryPath) ∈ twinExcl` | `ro` | none | `callerDst.[any]` D | same | CURRENT (`cover_excluded_none`) |
| K6 | F | `a.[any-taint]` N below `starPath` (reads by overlap) | `ro` | no twin | D | same | CURRENT (`twin_below_none`; V2 vector `unguarded_key_adds_fact`) |
| K7 | F | any, run 1 | any | no twin | as now | same | CURRENT (V2) |
| K8 | F | `a.[any-taint]/actualExcl` D | `ro` | no twin | D | same | CURRENT |
| K9 | F | N must actual, T1 or T1c | `ro`, at or above a concrete-mark exit `*/exitExcl`, `exitExcl ≠ ∅` | exit guard fails | D + twin `/exitExcl` | same | CURRENT (`restrict_star_needs_guard`) |
| K10 | F | `a.*/excl` N or `a.[kind]` | `ro` | — | `callerDst.[any]` D | `callerDst.[kind']` (§5) | CHANGED, no key rule |
| K11 | F | N must actual | `wo` or `rw` | — | D | same | CURRENT |
| K12 | F | N must actual | `starPath.* → dst.*/edgeExcl` N | — | `callerDst.[any-taint]/(actualExcl ∪ edgeExcl)` N | same | CURRENT |
| K13 | F | N must actual | a row of the twin must start | — | twin results | same | CURRENT |
| K14 | B | any | any | no `[any-taint]` in B | as now | same | CURRENT: no key rule in B (P-K1) |

## 10. Field-limit cut

Blurb: `limit` turns a fact beyond the field limit into `[any]` D with `∅` (`Reference.kt:396-401`), in F and B.

| # | Dir | Input fact | CURRENT | NEW | Twin (F) | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| CT1 | F, B | `y.f.g.h.*/factExcl` N, `factExcl ⊆ premiseExcl` (limit 1) | `y.f.[any]` D | `y.f.[wo-any]` | `y.f.[any]` D | CHANGED, X1 (`cut_star_wo`) |
| CT2 | F, B | `y.f.g.h.*/factExcl`, `factExcl ⊄ premiseExcl`, or STAR D | `y.f.[any]` D | `y.f.[rw-any]` | `[any]` D | CHANGED, X2 (`cut_star_exclusion_not_wo`) |
| CT3 | F, B | `y.f.g.h.[ro-any]` | `y.f.[any]` D | `y.f.[rw-any]` | `[any]` D | CHANGED, X3 (`cut_not_ro`) |
| CT4 | F, B | `y.f.g.h.[wo-any]` | `y.f.[any]` D | `y.f.[wo-any]` | — | CHANGED, X3 (`cut_keeps_wo`) |
| CT5 | F, B | `y.f.g.h.[rw-any]`, `y.f.g.h.$`, F: `y.f.g.h.[any-taint]/excl` | `y.f.[any]` D | `y.f.[rw-any]` | — | CHANGED, X4 |

## 11. Cleaners

Blurb: `cleanPos`, `wholeFlowClean`, `concPart`; a cleaner cuts the taint of the cleaned locations, so an `[any]` value
that it touches becomes `rw`. B applies cleaners too (ap.md §9.2: a primitive cleaner is its own reversal).

| # | Dir | Cleaner against the fact | Input | CURRENT | NEW | Twin (F) | Label, reason |
| --- | --- | --- | --- | --- | --- | --- | --- |
| CL1 | F, B | at or above the fact (inside) | any | removed | removed | removed | CURRENT |
| CL2 | F, B | apart | `y.[kind]` | unchanged | unchanged, kind kept | unchanged | CURRENT |
| CL3 | F, B | all marks, strictly below `y.[any]` (`y.g`) | `y.[kind]` | `y.[any]` D kept whole | `y.[rw-any]` | `y.[any-taint]/{g}` + chain | CHANGED, CS2 (`kill_not_ro`, `cleaner_vector`) |
| CL4 | F, B | all marks, strictly below `y.*/excl` N | `y.*/excl` | `y.*/(excl ∪ {g})` N + `y.g.[any]` D residual | residual `rw` | chain of `[any-taint]` | CHANGED, CS1 |
| CL5 | F, B | `BELOW` reach at the fact path | `y.[kind]` | `y.$` in the layer | same, no kind | — | CURRENT |
| CL6 | F, B | selected mark `markT`, overlapping | `y.[kind]` | `[any]` D | `y.[rw-any]` | — | CHANGED, CS3 (marks are not modeled) |
| CL7 | F, B | selected mark `markT`, overlapping | `y.*/excl` | `y.[any]` D | `y.[rw-any]` | — | CHANGED, CS3 |
| CL8 | F, B | FLOW fact overlapping (`cleanPos` `Reference.kt:461`) | `y.$`, `y.[any-taint]` (mark `*`) | `y.[any]` D | `y.[rw-any]` | — | CHANGED, CS4 |

## 12. Transports: hand-off, records, programs, views

Blurb: every transport carries the kind as a payload; across directions the reader sees `reverse(kind)`; a key or a
premise has no kind.

| # | Transport | Dir | CURRENT | NEW | Reason | Lean |
| --- | --- | --- | --- | --- | --- | --- |
| H1 | restriction | F, B | §8 | `ro` kept; `wo → rw` above the exit | `ro_narrow` | `restrict_ro_kept` |
| H2 | store, prepared output programs (the caller-side compiled rows) | F, B | rows | the kind of each `[any]` leaf as a payload | the same relation | `transport_sound` (same direction: identity) |
| H3 | saved records (R1 N singleton records) | F, B | no `[any]` | nothing to carry | N rows have no `[any]` (W6) | — |
| H4 | hand-off F → B (F77: D rows and multi-premise rows) | F → B | handed off as `dst.[any]` | the row keeps its kind; the B reader sees `reverse(kind)` | reversal | `transport_sound`, `handoff_forget` |
| H5 | hand-off B → F | B → F | entry `src.[any]` | the row keeps its kind; the F reader sees `reverse(kind)` | reversal | `transport_sound`, `transport_round_trip` |
| H6 | demand entries, C5 keys, guidance patterns | F, B | patterns | no kind | a premise or a key is the reference of a kind (NK1) | definition |
| H7 | record views (an F record read in B) | F → B | `p.[any]` D | `wo` (RV1, RV2), `rw` (RV3) | reversal of the record claim | `must_view_wo` |
| H8 | F77 selection, HZ1, H1S1 | F, B | read the row | read `forget` | — | `handoff_forget` |
| H9 | a D reply removed by the key rule | F | the caller D row and its D witness are made | not made | — | CHANGED (DV2) |

A kind is dropped (set to `rw`) only where a proof says so: above the exit for `wo` (H1), at a call without a callee
twin (CA5, `callee_without_twin_vector`). If the hand-off merges rows of one key, the kinds join (§2.4). The key rule
does not remove callee rows: the callee D row (H4) stays and is handed off as now.

# Part B. Analysis

## 13. R0 per operation

| Operation | Dir | Results (`forget`) | Counts | Layer change | PROVED |
| --- | --- | --- | --- | --- | --- |
| transfer (§4) | F, B | equal | equal | none | `step_forget`, `view_step` |
| calls (§5) | F, B | equal | equal | none | `step_forget`, `view_step` |
| emission (§6) | F, B | equal | equal | none | `emission_forget` |
| storage, cover (§7) | F, B | equal | equal (DV1: one more delivery of a row) | none | `insert_forget`, `insert_count`, `changes_le_one` |
| demand intersection (§8) | F, B | equal | equal | none | `restrict_forget`, `restrict_guard_twin` |
| application, key rule (§9) | F | subset | fewer D replies | none: a removed D reply has a covering twin N result | `key_rule_R0`, `key_rule_fewer_demand`, `key_rule_covered` (+ A1 for T1c) |
| cut (§10), cleaners (§11) | F, B | equal | equal | none | `step_forget`, `view_step` |
| transports (§12) | F, B | equal | equal (fewer caller D rows after the key rule) | none | `handoff_forget`, `transport_sound` |

The kind is a payload outside equality, hash, `FlowGroup` and hand-off keys; the key rule is its only reader; counts
never grow.

## 14. V1 and V2

Blurb: the two prototype defects; both are closed by the core design.

| Item | Code (`proto/ro-any-20261201`, VERIFIED) | Data (MEASURED) | Closed by | PROVED |
| --- | --- | --- | --- | --- |
| V1 store split | `Groups.kt:28,40`: the group key has `ro` (`it.ro == pending.ro`); `Groups.kt:186-189` `anyCovers`: `val need = t.ro ?: return true; val have = stored.ro ?: return false` (plain never covers ro) | Stirling-PDF b11: +117 rows, +85 kept rows | one row per position, conservative join (§7) | `insert_forget`, `insert_count`; vectors `proto_store_grows`, `proto_store_order_dependent` |
| V2 extra MUST starts | `EdgeApplication.kt:64` (`roEdge`); `:101-102` (above: `if (keyRule && roEdge != null && layer == Layer.NORMAL) results.flow(…, Tail.ANY_TAINT)`); `:147` (at the premise: `if (keyRule) { results.flow(…, Tail.ANY_TAINT) … }`); no twin check | the rule fires in run 1 (582 times on OWASP); Conductor run 7 ×3.3, b7 rows +16 %, b6 +14 %, 47,143 key N results | the twin condition and the drop form (§3, §9 K5-K8): the key rule makes no fact | `key_rule_R0`, `twin_at_or_above`; vectors `unguarded_key_adds_fact`, `twin_below_none`, `drop_without_twin_uncovered` |

V2 had three makers, all closed: an actual below the STAR premise (K6), a STAR start without a twin (K5), run 1 (K7).
The Conductor attribution to V2 is INFERENCE.

## 15. Must-record normalization (U-RO2)

Blurb: the user rule "normalize `x.[any-taint] → y.[any-taint]` FLOW to `x.* → y.[ro-any]`"; three proposals.

```
MustRec(fromExcl, toExcl, conn) ⇔ ro from Inst(fromExcl) to Inst(toExcl)          -- mustRec_iff_ro
MustRec(∅, ∅, conn) ⇔ the row src.*/∅ → dst.[ro-any]                               -- normalized_record_key
```

| Proposal | Record layer and hand-off | Effect | R0 | Decision |
| --- | --- | --- | --- | --- |
| N0 (recommended) | N record, persisted by R1, not handed off (as now) | none; the theorem is the base of N1; its B view is `wo` (RV1) | exact | U-K3 |
| N1 (record twin) | as N0 | the key rule also accepts a saved FLOW record `src.[any-taint]/fromExcl → dst.[any-taint]/∅` that the actual reads as the twin, when `fromExcl ⊆ premiseExcl` | exact: the covering result is the record result; overlaps SA1 (§20) | U-K2 |
| N2 (user text) | stored as `x.* → y.[ro-any]`; W6 makes it D, so F77 hands it off; R1 does not persist it; C2 emits a STAR start instead of a must start | no must starts for FLOW must actuals | fails, see below | U-K3 |

| # | N2 failure | Vector |
| --- | --- | --- |
| N2a | `toExcl ≠ ∅`: a write after a read; the twin gives `[any-taint]/{f}` N, the STAR start `rw`: N → D | `n2_loses_normal_exclusion` |
| N2b | two derivations at one position, one `ro` and one `rw`: the join is `rw`; CURRENT has the N result of the `ro` derivation | `n2_join_loses_disjunction` |
| N2c | a STAR start has facts that the must start does not have (a read of an excluded accessor) | `n2_star_run_extra_fact` |
| N2d | the normalized row is D: new demand rows at the hand-off | (layer law W6) |
| N2e | R1 keeps N singleton records; the D row is not kept: SA1 loses its saved cover | (R1) |

## 16. Exclusions

| Item | Rule | Label |
| --- | --- | --- |
| premise exclusion | `ro` and `wo` are relative to `Inst(premiseExcl)`; `premiseExcl = ∅` for FLOW STAR starts (§3.1) | NEW |
| STAR fact exclusion | `factExcl ⊇ premiseExcl`; a read checks `first ∉ factExcl` (P1); a cut is `wo` only if `factExcl ⊆ premiseExcl` (X1) | NEW |
| twin exclusion | T1: `twinExcl ⊆ premiseExcl`; T1c: `first(starPath − entryPath) ∉ twinExcl` | NEW |
| actual above the entry | `twinExcl = ∅` if `first(entryPath − actualPath) ∉ actualExcl`, else no twin | CURRENT (C2) |
| caller fact at a call | `ro` needs `callerExcl ⊆ rowExcl` (CA1); `wo` needs `callerExcl ⊆ premiseExcl` and `rowExcl ⊆ premiseExcl` (CA7) | NEW |
| record `fromExcl`, `toExcl` | N1 needs `fromExcl ⊆ premiseExcl`; a record view is `wo` for every pair (RV1) | NEW |
| exit `*/exitExcl`, `exitExcl ≠ ∅` (concrete mark) | the kind is kept; the key rule reads the exit guard (§8) | CHANGED |
| edge exclusion, write keep, cleaner below | the value becomes `rw` (PG1, P2, CS1-CS4) | CHANGED |

## 17. Principal examples

Blurb: one method each; caller `r = m(a)`; entry `x.[any]` (`∅`, `*`) unless stated.

**E1. `y = x.f` under `x.*`.** `m(x) { y = x.f; return y; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.*/∅` row | `x.* → ret.[any]` D | `x.* → ret.[ro-any]` D (P1) |
| twin `x.[any-taint]/∅` row | `→ ret.[any-taint]/∅` N | same |
| actual `a.[any-taint]/∅` | `r.[any-taint]/∅` N + `r.[any]` D | `r.[any-taint]/∅` N (K1) |
| actual `a.[any-taint]/{g}` | `r.[any-taint]/∅` N + `r.[any]` D | same (K2: `{g} ⊄ ∅`; round 1 removed the D reply) |
| actual `a.[any-taint]/{f}` | `r.[any]` D (the twin has no row) | same (K2) |
| actual `a.f.[any-taint]` (below) | C2: STAR start `x.f.*`, row `x.f.* → ret.*` N → `r.[any-taint]/∅` N; `x.* → ret.[any]` by overlap → `r.[any]` D | same (K6: no twin covers `x`) |

**E2. `y.f.g.h = x` at field limit 1.** `m(x, y) { y.f.g.h = x; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.*/∅` | `y.f.g.h.*/∅` → cut → row `x.* → y.f.[any]` D | row `x.* → y.f.[wo-any]` D (X1: `∅ ⊆ ∅`) |
| twin | `y.f.g.h.[any-taint]` → cut → `y.f.[any]` D | same (`rw`, X4) |
| actual `a.[any-taint]/∅` | `b.f.[any]` D | same (`wo` is not read) |

**E3. Move and STAR identity.** `m(x) { y = x; z = y.f; w = z; v.g = x; return w; }`

| Statement | CURRENT | NEW |
| --- | --- | --- |
| `y = x` | `y.*` N | same (no kind on STAR) |
| `z = y.f` | `z.[any]` D | `z.[ro-any]` (P1) |
| `w = z` | `w.[any]` D | `w.[ro-any]` (PG1) |
| `v.g = x` | `v.g.*` N | same |
| rows | `x.* → ret.[any]` D, `x.* → v.g.*` N | `x.* → ret.[ro-any]` D, `x.* → v.g.*` N |

**E4. A write into an `ro` value.** `m(x, c) { y = x.f; y.g = c; return y; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| `y = x.f` | `y.[any]` D | `y.[ro-any]` |
| `y.g = c` (keep `y.* → y.*/{g}`) | `y.[any]` D | `y.[rw-any]` (PG1) |
| twin | `y.[any-taint]/∅` → `y.[any-taint]/{g}` N | same |
| actual `a.[any-taint]/∅` | `r.[any-taint]/{g}` N + `r.[any]` D | same |
| if `ro` were kept (wrong) | — | the D reply goes; `r.g` (it holds `c`) has no N cover (`kill_not_ro`, `write_keep_vector`) |

**E11. A cleaner below an `ro` value.** `m(x) { y = x.f; clean(y.g); return y; }` (all marks)

| Step | CURRENT | NEW |
| --- | --- | --- |
| `y = x.f` | `y.[any]` D | `y.[ro-any]` |
| cleaner at `y.g` | `y.[any]` D kept whole (`wholeFlowClean`) | `y.[rw-any]` (CL3, `cleaner_vector`) |
| twin | `y.[any-taint]/{g}` N | same |
| actual `a.[any-taint]/∅` | `r.[any-taint]/{g}` N + `r.[any]` D | same |

**E12. An `[any-taint]/excl` actual with `excl ≠ ∅`.** `m1(x) { return x.f; }`, `m2(x) { return x.g; }`; actual
`a.[any-taint]/{g}` at both calls.

| Step | CURRENT | round 1 | NEW |
| --- | --- | --- | --- |
| `m1` row | `x.* → ret.[any]` D | `ret.[ro-any](firstOf{f})` | `ret.[ro-any]` |
| `m2` row | `x.* → ret.[any]` D | `ret.[ro-any](firstOf{g})` | `ret.[ro-any]` |
| twin `x.[any-taint]/{g}` | `m1`: `ret.[any-taint]/∅` N; `m2`: no row | same | same |
| `r1 = m1(a)` | `r1.[any-taint]/∅` N + `r1.[any]` D | N only | N + D (K2, Q1) |
| `r2 = m2(a)` | `r2.[any]` D | D | D |

**E13. A covering twin (T1c).** `m(x) { y = x.f.g; return y; }`; entry `x.[any]`; a deeper actual `a.f.[any-taint]` at
another call makes the STAR start `x.f.*/∅` (firstFieldEnd); now actual `a.[any-taint]/excl` at the entry.

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.f.*` row | `x.f.* → ret.[any]` D | `ret.[ro-any]` |
| twin (C2) | `x.[any-taint]/excl`, row `→ ret.[any-taint]/∅` N | same |
| actual `a.[any-taint]/excl`, `f ∉ excl` | `r.[any-taint]/∅` N + `r.[any]` D (overlap) | `r.[any-taint]/∅` N (K4: T1c ignores `premiseExcl`) |
| actual `a.[any-taint]/{f}` | none: the actual does not overlap `x.f.*` | same |

**E14. Backward: the `*` promotion and the cut.** `m(x, y) { y.f = x; z = y.f.g.h; }`; B starts at the exit of `m`
(limit 1).

| Step | CURRENT | NEW |
| --- | --- | --- |
| B start `y.*/∅`, statement `y.f = x` (reversed `y.f.* → x.*`) | `x.[any]` D + `y.*/{f}` N | `x.[ro-any]` (P1, BR1): every location of `x` flows into `y.f·rest` |
| B start `z.*/∅`, statement `z = y.f.g.h` (reversed `z.* → y.f.g.h.*`), cut | `y.f.g.h.*` → `y.f.[any]` D | `y.f.[wo-any]` (X1): every location of `z` comes from below `y.f` |
| reader | none | none (no key rule in B; §2.6) |

**E15. A record view (RV1).** The forward must record `p.[any-taint]/∅ → g.[any-taint]/∅` (E6) is read in B.

| Step | CURRENT | NEW |
| --- | --- | --- |
| forward record | N, persisted (R1) | same; its claim is `ro` (`mustRec_iff_ro`) |
| B view | `g.* → p.[any]` D | `g.* → p.[wo-any]` (`must_view_wo`) |
| hand-off of the B row back to F | entry `p.[any]` | the row keeps `wo`; an F reader sees `ro` (`transport_round_trip`); the entry has no kind |

## 18. Project examples

**E5. OWASP `Test#doSomething`, `String(byte[])` read at the MUST offer** (o1 record §1 and §6.5, VERIFIED for
CURRENT). Caller start `var(7).[any-taint]` N (block 6 of `BenchmarkTest01446#doPost` and 4 more servlets); actual
`arg(1).[any-taint]/∅` N at `doSomething(request, param)`; entry `arg(1).[any]`.

| Item | CURRENT | NEW |
| --- | --- | --- |
| coarse must start (C2, at the entry) | `arg(1).[any-taint]/∅`; it gives the N reply `ret.[any-taint]` (VERIFIED) | same; it is the T1c twin |
| finer STAR start `arg(1).String#bytes.*/∅` | made by a covered finer actual (§6.5) | same; same demand: INFERENCE (C2 below case of the entry `arg(1).[any]`) |
| its row | `→ ret.[any]` D (G-a) | `→ ret.[ro-any]`: `new String(bytes)` reads only elements (prototype census ro{11}, MEASURED) |
| replies at the offer | N `ret.[any-taint]` + D `ret.[any]` by overlap | N only (K4: `String#bytes ∉ ∅`) |
| D witness, `TARGET => var(7).MAY`, G-c rows | made in each run pair; period 2 to the run limit 11 | not made (INFERENCE) |
| prototype step 1 (no guard, MEASURED) | — | ends at run 7 (2 of 2 launches); SARIF equal (2,633); 50 routes lost (U-RO1) |

**E6. Must-record normalization at O1 step 3.** The saved FLOW must records of `doSomething` have
`fromExcl = toExcl = ∅` (census, MEASURED: all on OWASP, 68 % on Stirling-PDF, 61 % on Conductor).

| Proposal | Record | Caller at the non-ZERO premise `var(7).[any-taint]` |
| --- | --- | --- |
| CURRENT | N, persisted (R1), not handed off | N reply + D reply; SA1 does not act (D2) |
| N0 | same; `mustRec_iff_ro`: record ⇔ `src.* → dst.[ro-any]` | same as CURRENT |
| N1 | same | the saved record is a twin also in runs where C2 makes no must start for this demand |
| N2 | D row `src.* → dst.[ro-any]`, handed off, not persisted | §15 failures |

**E7. Stirling-PDF R_s / R_d at `EmlParser$EmailAttachment#getFilename()`** (offered `<this>.filename.MUST/xss`).

| Row | CURRENT | NEW (N0, N1) | N2 |
| --- | --- | --- | --- |
| R_s `<this>.filename.*/FLOW → ret.*` | STAR N | same (no `[any]`) | same |
| R_d `<this>.filename.MUST/FLOW → ret.{[], Matcher#group, Matcher#input, String#bytes}.MUST` | must record N | same; its B view is `wo` (RV1) | 4 rows `<this>.filename.* → ret.X.[ro-any]`, D |
| cover R_s over R_d | per leaf at the result; replay order matters | same | none at the record level: different layers (`O1FlowStar.star_not_cover_may`) |
| launch-dependent replay order | yes | yes | yes |

The kinds do not change F1-Stirling (§2.12 of `next-iteration-l1-f1-o1.md`).

**E8. `rootMayRenewal`** (`AcyclicTerminationBaselineTest`): producer `local0.f.[any-taint]`; two calls of `choose(x)`:
read branch `tmp = x.f.g`, write branch `tmp = new; tmp.f = x`; `ret = tmp`; sink on `local2.[any]`; entry
`arg0.[any]`.

| Item | CURRENT | NEW |
| --- | --- | --- |
| STAR start `arg0.*`: read branch | `arg0.* → ret.[any]` D | `ret.[ro-any]` |
| STAR start `arg0.*`: write branch | STAR N rows | same |
| STAR start `arg0.f.*` (firstFieldEnd, made at call 1): read branch | `arg0.f.* → ret.[any]` D | `ret.[ro-any]` |
| call 1, actual `arg0.f.[any-taint]` (below the entry) | D from `arg0.*` (overlap) and from `arg0.f.*` | both stay: no twin covers `arg0` (K6) |
| call 2, actual `local1.[any-taint]/∅` at `arg0` | twin `arg0.[any-taint]/∅`: N + D from both rows | N only: T1 for `arg0.*`, T1c for `arg0.f.*` |
| end run | 9 (MEASURED) | prototype 7 (MEASURED, no guard); NEW unknown (B3) |

**E9. O1 fixture `arrayLoopDoSome2`** (census, MEASURED on the prototype: 9 D replies per forward run).

| Row | CURRENT | NEW |
| --- | --- | --- |
| `arg(0).b.* → ret.[any]` (read), actual `arg(0).[any-taint]` | D | `ro`; twin: T1 = the must start `arg(0).b.[any-taint]` (its row is in the census, VERIFIED; same demand INFERENCE), or T1c = `arg(0).[any-taint]` (INFERENCE) |
| `ret.a.[any]`, `ret.a.b.[any]`, `ret.b.[any]` under `arg(0).b.b.*` | D (writes `r.a = p`, limit cuts) | `wo` (CT1) or `rw` (TR7, TR10) |
| `arg(0).b.[any-taint] → ret.a.[any]` | D | `rw` (CT5 or TR14: a cut or a D demotion of `[any-taint]`, INFERENCE) |
| end | POLICY run 13 | POLICY run 13 (prototype MEASURED; NEW INFERENCE) |

**E10. Conductor `replace ↔ replaceList` (L1).**

| Item | CURRENT | NEW |
| --- | --- | --- |
| loop rows over `Object` values | `[any]` D, breadth in plain rows | `rw`: not `ro` (census) |
| key-rule sites, run 7 | — | 1,281 of 24,084 D applications (prototype, MEASURED) |
| new MUST starts | — | prototype: b7 +16 %, run 7 23 s → 1 m 16 s; NEW: none (the key rule makes no fact) |
| run-8 timeout (breadth) | yes | yes |

## 19. Deviations from R0

| # | Deviation | Size | Decision |
| --- | --- | --- | --- |
| DV1 | Kind decay (conservative join): when a join lowers a stored `ro` row to `rw` (ST2), the row is delivered again to the callers that applied it, so they add the D reply that CURRENT made at the first delivery. No new fact, edge, start or demand row. | at most one re-delivery per row (`changes_le_one`); `wo → rw` needs none | U-K1 DECIDED |
| DV2 | Removed D replies remove the D work after them: D witnesses, `DemandTarget` rows, sink seeds, routes reached only in D. Results can change (provisional entries, routes). | prototype: 50 OWASP routes (40 covered by a kept route; 10 deep EXACT N leaves at `BenchmarkTest01009#doPost:45`); reports equal | U-RO1 |
| DV3 | Memory: one kind field per `[any]` leaf, both directions | bytes, not counts | none |
| DV4 | Under a time limit, a D reply can go before the covering twin result arrives | completed runs: none | none |
| A1 | K4 relies on an assumed engine property (§3.4) | — | none (check B6) |
| N2 | §15 N2a-N2e | — | U-K3 |

## 20. Overlap with landed rules

No removal is proposed. Each line is a user decision (U-K6).

| Rule | What it does | Overlap with the key rule | Proposal |
| --- | --- | --- | --- |
| SA1 | drops D replies covered by saved-record results at a ZERO caller premise, per leaf | both remove a caller D reply; prototype: disjoint replies (MEASURED); N1 removes SA1-type replies at non-ZERO premises for `ro` rows only | keep both; SA1 first (landed) |
| SA2 / SA4 | block form of SA | none: the key rule acts at a call | keep |
| SA3 | cover set | the covering result is a twin result, already in the set | keep |
| SA7 | identity order | the key rule is order-free (`fold_perm`), except DV1 timing | keep |
| HZ1 | at the hand-off, leaves out non-ZERO D rows covered by same-premise N rows | sees fewer caller D rows; callee rows unchanged (H4) | keep |
| H1S1 | lane normalization of TAINT hand-off rows | reads `forget` | keep |
| D2 | SA on ZERO only | the key rule is an SA1-type cover at a non-ZERO premise, only for `ro` rows with a twin: the kind proves the cover at the row, with no look-up of twin results | keep D2 |

## 21. User decisions

**DECIDED 2 Dec 2026.**

| # | Decision | Consequence in this spec |
| --- | --- | --- |
| U-K1 | (a) conservative join + re-delivery | lattice `ro, wo < rw`; at most one kind change per row; re-delivery only on `ro → rw` (§2.4, DV1) |
| U-K4 | keep `wo` in the implementation | computed, carried, reversed (§2.6); no reader yet |
| round 2 (1) | no requirement `req` | premise-instance meaning (§2.1); loss Q1, Q5 (§3.0) |
| round 2 (2) | kinds by the `*` promotion policy, no kind by place | kind sources (§2.5), F and B rows in every table |

**Open.**

| # | Question | Options (first = recommended) |
| --- | --- | --- |
| U-K2 | Twin sources | (a) T1 + T1c (C2 twin, A1 ASSUMED); (b) T1 only (no A1; E5 needs an entry `arg(1).String#bytes.[any]`); (c) (a) + N1 record twin (overlaps SA1) |
| U-K3 | Normalization (U-RO2) | (a) N0 (theorem only); (b) N1 (= U-K2 c); (c) N2 (user text; fails R0: N2a-N2e) |
| U-K5 | `ro` with a target exclusion (keep `ro` through writes and cleaners below) | (a) not now; (b) new kind `ro/toExcl`, new proofs needed |
| U-K6 | Overlap with SA/HZ/H1S/D2 (§20) | (a) keep all, no change; (b) other |
| U-K7 | The identity of an `[any]` premise start (S1) is `ro` and `wo` | (a) store `ro` (no reader of `wo` there); (b) a fourth kind `id` below `ro` and `wo` |
| U-K8 | The loss Q1, Q5 (§3.0) | (a) accept: NEW = CURRENT there; (b) a second payload `firstOf` (the round-1 `req`) only for the key rule; (c) C2 emits STAR starts with the actual exclusion (new starts: fails R0.count) |
| U-RO1 | Route criterion for DV2 | (a) every reached sink stays reached (reports equal); (b) all CURRENT routes stay |
| U-RO4 | O1 fixture is wo/rw-fed (E9) | (a) keep it as the O1 case and add a reduction of E5; (b) replace it |

**Proposals for new readers (not in the core rules).**

| # | Proposal | What it reads | R0 status |
| --- | --- | --- | --- |
| P-K1 | a backward key rule | a B `ro` row and a B must fact | not applicable: B runs have no `[any-taint]` facts (ap.md) |
| P-K2 | a reversed `ro` at the hand-off (an F `wo` row read in B, or a B `wo` view read in F) | `reverse(wo) = ro` | no must reader in either direction; a rule that emits must starts from `ro` entries makes new starts: fails R0.count |
| P-K3 | HZ1 with kinds: leave out `ro` D rows at the hand-off when the key rule covers them at every caller | the row kind and the twin condition | R0.count holds (fewer rows); results can change as DV2: needs U-RO1 |

## 22. Lean model

`spec/lean/ApSpec/AnyKinds.lean`, 108 theorems (round 1: 77), constructive (`#print axioms`: none, `propext`,
`Quot.sound`).

| Group | Theorems |
| --- | --- |
| meaning | `rw_holds`, `mustRec_iff_ro`, `key_claim` |
| reversal | `reverse_ro_iff`, `reverse_wo_iff`, `Kind.reverse_sound`, `Kind.reverse_complete`, `Kind.reverse_reverse`, `Kind.reverse_join`, `flip_flip`, `wo_widen`, `ro_narrow` |
| lattice, re-delivery | `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_rw`, `Kind.join_holds_left`, `Kind.join_holds_right`, `Kind.join_change_rw`, `changes_rw`, `changes_le_one`, `join_swap`, `fold_perm`, `fold_ro_iff` |
| kind sources | `promotion_ro`, `sub_read_ro`, `move_keeps`, `cut_star_wo`, `cut_keeps_wo`, `start_identity`, `call_ro`, `call_wo`, `cover_at`, `cover_above`, `cover_may`, `into_at`, `into_below`, `must_view_wo` |
| kind-source vectors | `promotion_edge_exclusion_not_ro`, `demand_star_read_not_ro`, `exact_target_not_ro`, `sub_read_not_wo`, `kill_not_ro`, `kill_not_wo`, `cut_not_ro`, `cut_star_exclusion_not_wo`, `cut_star_kinds` |
| key claim, lost precision | `key_sound_T1`, `key_sound_T1c`, `key_sound`, `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_cover`, `e12_no_fire`, `c1_lost_precision`, `c1_needs_cover`, `t1c_ignores_premise` |
| sets | `sub_refl`, `sub_trans`, `sub_nil`, `sub_append`, `inst_mono`, `admits_cons`, `admits_nil_path`, `subsetB_sub`, `sub_subsetB`, `not_mem_nil_nat`, `drop_self`, `prefixB_refl` |
| twin view | `view_start`, `view_step`, `view_run`, `ro_run_twin_normal`, `step_forget`, `callAt_d` |
| twin view vectors | `write_keep_vector`, `cleaner_vector`, `demand_row_vector`, `callee_without_twin_vector` |
| twin | `twin_at`, `twin_above_empty`, `twin_at_or_above`, `twin_below_none`, `twin_covers_instance`, `cover_excluded_none`, `ro_run_cover_twin` |
| demand intersection | `restrict_forget`, `restrict_ro_kept`, `restrict_guard_twin`, `restrict_star_needs_guard` |
| key rule | `covers_same`, `key_rule_R0`, `key_rule_fewer_demand`, `key_rule_covered`, `unguarded_key_adds_fact`, `drop_without_twin_uncovered` |
| store | `insert_forget`, `insert_count`, `proto_store_grows`, `proto_store_order_dependent` |
| transports, hand-off, emission | `transport_sound`, `transport_round_trip`, `handoff_forget`, `emission_forget` |
| normalization | `normalized_record_key`, `n2_loses_normal_exclusion`, `n2_join_loses_disjunction`, `n2_star_run_extra_fact` |

Delta from round 1: 39 removed (the requirement `Req.*`, `Kind.Same`, `Kind.Claims` and their lemmas; the precise join of
U-K1 (b); `claim_sound`, `den_forget`, `forget_any`, `dreply_final`, `dreply_perm`; `cover_same`, `cover_strict_empty`,
`cover_prefix`, `ro_claims_cover`, `sub_instance_same`, `view_start_cover`; `restrict_twin`, `restrict_star_vector`;
`key_needs_exclusion_check`; `ro_all_reversed_wo`), 70 added, 38 kept (re-proved on the new `Kind`).

Model differences:

| # | Model | Engine |
| --- | --- | --- |
| M1 | one premise instance; one target position per row | access trees, many leaves |
| M2 | callee rows carry `calleeTwin`; the callee twin result is an assumption | induction on the call depth, not mechanized |
| M3 | marks and mark exclusions are not modeled; a cleaner is a cut of the connection below one accessor (`killConn`) | both runs carry the same marks; CL6-CL8 are `rw` for this reason |
| M4 | a cleaner and a cut keep only the `[any]` residual | the STAR and `[any-taint]` parts follow ap.md §4.4, §4.7 |
| M5 | exclusion lists stand for sets (`Sub`, `subsetB`) | `ExclusionSet` |
| M6 | the store cover relation is abstract (reflexive) | `FlowGroup` `subsumes` |
| M7 | the covering twin: A1 is a hypothesis (`SubInstance`) | ASSUMED (§3.4) |
| M8 | the key rule model: rows and twin results at caller paths; the cover test follows `subsumes` (`Covers`) | the composition at the caller maps both rows by the same actual |
| M9 | regions are path sets without types: a `$` edge target is `rw` (`exact_target_not_ro`) | a primitive target has no fields |
| M10 | the step machine is the F STAR start; B and the other starts use the relation-level theorems (§2.5) | one `concat` for F and B |

## 23. Blind spots

| # | Question | How to check |
| --- | --- | --- |
| B1 | OWASP (E5): the twin exists (VERIFIED) and the row kind is ro (MEASURED); left: the same-demand condition | trace the demand of the finer start `arg(1).String#bytes.*` at the offer |
| B2 | DV1 volume | count re-deliveries per run (proto branch only) |
| B3 | `rootMayRenewal` end run (E8): the call-1 D replies stay (K6) | run the suite with the guarded rule |
| B4 | Conductor cost with the guard (E10) | b7 rows and run-7 time, solo runs |
| B5 | Routes (DV2) | route sets of 2 launches per project |
| B6 | A1 on real code | on a proto branch: for each K4 firing, check that a covering twin result exists at the caller (count misses) |
| B7 | The loss Q1 (key-rule cases with `actualExcl ≠ ∅` at the entry) | split `KEY_MUST_X_RO_N` by the actual exclusion on the proto branch |
| B8 | Kind payload in access trees (`FlowTree` leaves, hand-off records, prepared programs); `Results.flow` merges nodes under `FlowKey(layer, excl, marks, tail)` (`ApOut.kt:29`), so the kind must stay out of `FlowKey` and join at the merge | an implementation proposal: a side map per row keyed by the leaf path, outside the tree equality |
