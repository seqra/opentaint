# `[any]` kinds: `[ro-any]`, `[wo-any]`, `[rw-any]`

Status: SPEC (review round 3), 2 Dec 2026, branch `saloed/bidirectional`. No engine change. Lean:
`spec/lean/ApSpec/AnyKinds.lean` (namespace `ApSpec.AnyKinds`, on top of `ApSpec.RoAny`), 127 theorems; `lake build`
passes; axioms: `propext`, `Quot.sound` only (no `Classical.choice`, no `sorry`). Earlier record:
`spec/next-iteration-l1-f1-o1.md` §2.12 and `docs/design/next-iteration-ro-any-20261202.md` (prototype
`proto/ro-any-20261201`, step 1).

User requirement (2 Dec 2026): "The rule can't slow down anything -- it just replace [any] with something more special.
No new propagations or edges or demand."

Round 2 (user, 2 Dec 2026): (1) no requirement `req` on `[ro-any]`; (2) "we promote * not to [any], but to the
[any-ro] ... We should carefully redesign everything wrt the new * promotion policy" (no kind by place, both
directions); (3) U-K1 = (a); (4) U-K4: keep `wo` in the implementation.

Round 3 (user, 2 Dec 2026, verbatim):

| # | User text | Where |
| --- | --- | --- |
| R3-1 | "`2.5 Kind sources` -- hard to understand all rules after P1. Let's change the rules presentation -- small code sample, facts before the code and facts after the code (OLD/NEW)" | §2.5 |
| R3-2 | "TR3 -- why rw?" | §2.2, §2.6: `rw` only after a widening |
| R3-3 | "TR12 -- can't understand the edge section. Provide an example, not a text block" | §4 TR12, §5 CA13 |
| R3-4 | "We should avoid rw always when possible (sound). Also, never introduce new flags (like a proposed covered by twin)" | §2.5 (the maximal sound kind), §9 (the produce form), U-K9' |
| R3-5 | "As far as i understand, the Twin and all the connected logic answers the simple question -- how to handle MUST added fact in intial emission. If so, let's avoid new entities like Twin and simplify ste spec" | §6 (C2 as now), §9, §13.2 |

## 0. Notation

Meta-variables in rules are words. Program variables (`x`, `y`, `z`, `a`, `b`, `c`, `p`, `r`, `s`, `t`, `tmp`) and
program fields (`f`, `g`, `h`) occur only in examples and in the code columns.

| Name | Meaning |
| --- | --- |
| fact | `base.path.tail/excl (mark)` in a layer |
| tail | `$` (EXACT), `*` (STAR), `[any]` (MAY, CURRENT), `[any-taint]` (MUST) |
| kind | NEW: `[ro-any]`, `[wo-any]`, `[rw-any]`; short `ro`, `wo`, `rw` |
| `forget` | `forget(ro) = forget(wo) = forget(rw) = [any]`; every other tail stays |
| start | a summary start: its premise and its facts; a STAR start, a must start or a `$` start by the premise tail |
| premise | the initial pattern of a start: `premisePath.tail/premiseExcl` |
| `premiseExcl` | the exclusion of the premise; `∅` for every FLOW STAR start of a restricted run (§2.6 W8) |
| instance | the premise locations that `premiseExcl` admits: `Inst(premiseExcl)`; the instance of a `$` premise is its root: `Root` |
| region | the target locations of a fact: every location below its path |
| `conn` | the flow relation of the run (§2.1); `flip(conn)` is the same flow read in the other direction |
| direction | `F` forward run, `B` backward run |
| run | run 1 (forward only, policy starts) or a restricted run (F or B, after run 1) |
| FLOW, TAINT | a fact with the abstract mark `*`; a fact with a concrete mark (`markT`) |
| `excl` | an exclusion: the first accessors that a `*` or `[any-taint]` fact does not cover; `∅` is empty |
| `factExcl`, `edgeExcl`, `exitExcl`, `actualExcl`, `callerExcl`, `rowExcl` | the exclusion of a fact, an edge, the exit, the added fact, a caller fact, a callee premise |
| `fromExcl`, `toExcl` | the premise and conclusion exclusions of a must record (`Ef`, `Et` in ap.md) |
| layer | `N` (NORMAL), `D` (DEMAND) |
| `src`, `dst`, `callerDst` | the premise path of a row, its target path, that target at the caller |
| `starPath`, `entryPath`, `actualPath` | the premise path of a STAR start; the path of a demand entry; the path of the added fact after the call maps its base to the callee formal |
| `first`, `rest` | the first accessor of a suffix; a suffix |
| demand | `(entry, exit)`: a demand entry (`entryPath.[any]`, `.*/exitExcl`, `.$`) and its exit `D-p` |
| added fact | the caller fact at a call site that C2 reads against a demand entry of the callee (ap.md §6.3); it then reads the callee rows |
| must start of the added fact | the CURRENT must start `entryPath.[any-taint]/excl` that C2 emits for a must added fact at or above the entry (§6, rows I1-I3); no Part A rule reads it; Part B reads it (§13.2) |
| produced fact | the N fact `callerDst.[any-taint]/∅` of the key rule (§9) |
| position | `at` (equal paths), `above` (the other path is longer), `below` (the other path is shorter), `apart` |

| Label | Meaning |
| --- | --- |
| CURRENT / CHANGED / NEW | the rule as now / the CURRENT rule with a kind or one changed result / a new rule |
| DECIDED | a user decision (§21) |
| PROVED / ASSUMED / VECTOR | a Lean theorem (name given) / an engine property used without a proof / a Lean counterexample |
| VERIFIED / MEASURED / INFERENCE | read in code or a trace / counted in a run / derived, not checked |

## 1. Summary and requirement R0

Blurb: every CURRENT `[any]` gets the maximal sound kind of its flows; one NEW rule (the key rule) reads `ro` and
replaces one D reply by one N fact.

| Item | CURRENT | NEW | Label |
| --- | --- | --- | --- |
| MAY tail | `[any]` | `[ro-any]`, `[wo-any]`, `[rw-any]` | NEW |
| kind meaning | — | relative to the premise instance, the same in both directions (§2.1) | NEW |
| kind of each site | — | the maximal sound kind: `ro` or `wo` where the flows give it; `rw` only where both fail, with a VECTOR or a one-line counterexample (§2.5) | NEW |
| kind storage | none | a payload of an `[any]` fact, row leaf, record or view; not in equality, hash, `FlowGroup` or hand-off keys | NEW |
| key rule | an N must added fact and an `[any]` STAR row give the D reply `callerDst.[any]` | for an `ro` row whose premise instance the added fact contains: the N fact `callerDst.[any-taint]/∅` INSTEAD OF the D reply (§9) | NEW |
| all other operations | as now | read `forget`, add a kind to the CURRENT result | CHANGED |
| flags | — | none: the key rule reads the row kind, the added fact and the row premise (R3-4) | — |

```
-- R0.equal: every operation except the key rule gives the CURRENT results, with a kind
operation ≠ keyRule  →  forget(resultsNEW(operation, input)) = resultsCURRENT(operation, forget(input))
-- R0.count: per operation, facts, edges, starts, summary rows and demand rows do not grow
count(resultsNEW(operation, input)) ≤ count(resultsCURRENT(operation, forget(input)))
-- R0.key: the key rule replaces one D fact by one N fact at the same path
keyRule:  resultsNEW = resultsCURRENT − { callerDst.[any] D } + { callerDst.[any-taint]/∅ N }   per firing row
```

| Part | Status | Where |
| --- | --- | --- |
| R0.equal | holds for every operation except the key rule (PROVED per operation) | §13.1 |
| R0.count | holds; the key rule keeps the count and the paths (`key_rule_count`, `key_rule_paths`) | §9 |
| store | where the must start of the same added fact has a covering N result, the produced fact is subsumed: only the D reply goes (`key_rule_subsumed`) | §13.2 |
| layer | otherwise a layer change D → N at the caller and after it: deviation DV-N; it needs the user decision U-K9' | §19, §21 |

Deviations (§19): DV1 (at most one more delivery of a row; after it the caller keeps the produced fact and gets the D
reply), DV-N (N facts where CURRENT has D facts).

### 1.1 Semantic scope

Blurb: proof-guide "Semantic scope": the selected changes, what stays, and the hidden-change check.

| Selected change | CURRENT | NEW | Affected invariants and proofs |
| --- | --- | --- | --- |
| C-1 kind payload on `[any]` | `[any]` | the maximal sound kind on every `[any]` conclusion, both directions | W6 (`[any]` is D) kept; `step_forget`, `insert_forget`, `insert_count`, `restrict_forget`, `handoff_forget`, `emission_forget`, `transport_sound` |
| C-2 key rule (produce form) | a D reply per `[any]` STAR row read by an N must added fact | `callerDst.[any-taint]/∅` N instead of the D reply, for an `ro` row whose premise instance the added fact contains | `key_produce_sound`, `instance_covers_sound`, `key_rule_count`, `key_rule_paths`, `key_rule_subsumed`; DV-N (`key_rule_layer_change`) |

| Unchanged behavior | Where |
| --- | --- |
| field transfer: paths, tails, exclusions, layers of every result | §4, §5, §10, §11 (`step_forget`) |
| premise matching (`satisfies`, clause 2, overlap) | §5, §9 |
| layers: `[any]` stays D (W6); the only new N facts are the produced facts | §9 |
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
| result changes | DV-N: an N fact where CURRENT has a D fact, when no must start of the same added fact covers it; reports can change (U-K9') |
| new assumption | none in the rules; A1 is an assumption of the analysis only (§13.2) |
| new flag | none (R3-4) |

## 2. Kinds

### 2.1 Meaning

Blurb: a row relates its premise instance and its target region by the flow relation of its run; the meaning does not
depend on the direction.

```
premise            = premisePath.tail/premiseExcl                       -- the initial pattern of the start
Inst(premiseExcl)  := { rest | first(rest) ∉ premiseExcl }             -- the premise instance; rest = [] is in it
Root               := { [] }                                            -- the instance of a $ premise
region(dst.[kind]) := { rest }                                          -- every location below dst
conn(target, source)                                                    -- the flow relation of the run
  F: the value at dst·target (now) came from premisePath·source (at the start)
  B: the value at dst·target (now) flows into premisePath·source (at the start)
ro := ∀ target ∈ region. ∃ source ∈ instance. conn(target, source)   -- every target location is connected
wo := ∀ source ∈ instance. ∃ target ∈ region. conn(target, source)   -- every instance location is connected
rw := true                                                            -- CURRENT [any]: MAY, no claim
```

`conn` carries the taint marks: a cleaner on the way cuts it (§11). A kind holds on each derivation that it joins
(§2.4).

| Theorem | Statement |
| --- | --- |
| `rw_holds` | `rw` is always sound (the CURRENT meaning) |
| `mustRec_iff_ro` | the must record of ap.md, `MustRec(fromExcl, toExcl)`, is `ro` from `Inst(fromExcl)` to `Inst(toExcl)` |
| `key_claim` | an `ro` row whose premise instance is inside a must instance taints every target location |

### 2.2 What an input fact claims

Blurb: the claim of the non-`[any]` tails, relative to the premise instance; the kind sources (§2.5) read it. A fact
claims nothing only after a widening (§2.6).

| Input fact | Claim | Source of the claim |
| --- | --- | --- |
| `y.*/factExcl` N | identity: `y·rest` holds `premisePath·rest` for `first(rest) ∉ factExcl`; `factExcl ⊇ premiseExcl` | `startFact` gives `premisePath.*/premiseExcl`; moves keep `factExcl`, writes add (`below`, `Reference.kt:274-291`) |
| `y.*/factExcl` D, FLOW, restricted run | the same identity: the D layer is demand only | no restricted-run operation drops the exclusion of a FLOW STAR fact (§2.6) |
| `y.*/factExcl` D, run 1 | none | W1-W3 (§2.6): a D STAR fact can stand for a fact whose exclusion the run-1 cover dropped; no flag tells them apart |
| `y.*/factExcl (markT)` D, TAINT | none | W4 (§2.6): the all-marks cleaner demotes a TAINT STAR fact with no new exclusion |
| `y.[any-taint]/factExcl` N | `MustRec(premiseExcl, factExcl)`: `ro` on `Inst(factExcl)` | ap.md §4.1 must rows (`mustRec_iff_ro`) |
| `y.[any-taint]` D | FLOW: does not exist (`normalize` makes it `[any]` D, LD1); TAINT: none | `normalize` `Reference.kt:375-377` |
| `y.$` | its root: in a `$` start, the premise root; in a STAR start, one premise location | — |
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
(`revEdge`, `Reference.kt:553`; the backward interpreter reverses statement edges, `interp/StatementSummary.kt:59-66`),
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

Blurb: every CURRENT site that makes an `[any]` fact, as a code sample with the facts before and after it (OLD =
CURRENT, NEW = with the kind). NEW is the maximal sound kind (R3-4): `ro` or `wo` where the flows give it; `rw` only
where both fail. Each `rw` row cites a VECTOR for "not `ro`" and one for "not `wo`" (one theorem can show both). Each row
is CHANGED (the CURRENT fact, plus a kind) unless stated.

How to read the tables:

* F row: method `m(x)`, premise `x.*/∅` N, mark `*`, restricted run, unless the row says otherwise.
* B row: a backward start `y.*/∅` N placed after the code, unless the row says otherwise. The backward run reads the code
  from the end, so the "fact before" of a B row is the fact AFTER the code in program order, and "after" is the fact
  before the code.
* `// callee w(a): …` gives the callee body, `// rule: …` gives the rule. The truncation rows use field limit 1.
* "code: n/a (engine only)" marks a row with no code form found; the row names the engine origin.
* The code sites are in the last table of this section.

**Promotion (P1-P6).** A `*` fact lies above the premise of an edge: the statement reads a part of the fact. CURRENT gives
`[any]` D.

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| P1 | F | `y = x.f;` | `x.*/∅` N | `y.[any]` D | `y.[ro-any]` | every part of `y` is a part of `x.f` | `promotion_ro` |
| P1 | B | `y.f = x;` | `y.*/∅` N | `x.[any]` D, `y.*/{f}` N | `x.[ro-any]` | every part of `x` flows into `y.f` | `promotion_ro` |
| P2 | F | `clean(x);` `// rule: RemoveAllMarks(arg(0).f.g)`, lowered (S16) to `tmp = x.f.g; clean(tmp); x.f.g = tmp;`; the strong write keeps `x.* → x.*/{f}` and `x.f.* → x.f.*/{g}` | `x.*/∅` N | `x.*/{f}` N; the keep `x.f.* → x.f.*/{g}` read from above gives `x.f.[any]` D | `x.f.[rw-any]` | `x.f.g` holds the cleaned value: no source (not `ro`); the old `x.f.g` reaches no tainted location (not `wo`) | `promotion_edge_exclusion_not_ro`, `promotion_edge_exclusion_not_wo` |
| P2 | B | the same code, read backward (S16 reverses the three steps) | `x.*/∅` N | `x.*/{f}` N, `x.f.[any]` D | `x.f.[rw-any]` | as F | as F |
| P3 | F | `x.f = z; y = x.f;` (run 1) | `x.*/∅` N | `x.*/∅` D (the run-1 cover drops `{f}`, W1), then `y.[any]` D | `y.[rw-any]` | `y` holds `z`; the D fact hides the exclusion | `demand_star_read_not_ro`, `demand_star_read_not_wo` |
| P3 | F | code: n/a (engine only): a FLOW STAR fact after a D row, restricted run (§2.6); then `y = x.f;` | `x.*/excl` D, `f ∉ excl` | `y.[any]` D | `y.[ro-any]` | the D layer is demand only; the identity claim stays | `promotion_ro`, `demand_row_keeps` |
| P3 | F | `clean(y); z = y.f;` `// rule: RemoveAllMarks(arg(0).f[*])` (restricted run) | `y.*(markT)` D (a concrete-mark start) | `y.*(markT)` D (W4: no new exclusion), then `z.[any](markT)` D | `z.[rw-any]` | the elements of `z` lost `markT`; the D fact does not show it | `demand_star_read_not_ro`, `demand_star_read_not_wo` |
| P3 | B | `y.f = x; clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` (B start `y.*(markT)`) | `y.*(markT)` D | `y.*(markT)` D (W4), then `x.[any](markT)` D | `x.[rw-any]` | the elements of `x` do not reach the premise with `markT` | as F |
| P4 | F, B | code: n/a (engine only): JVM `$` edge targets need a concrete mark | `x.*/∅` N above an edge with a `$` target, mark `*` | `y.[any]` D (`$` D, then `normalize`) | `y.[rw-any]` | only the root of `y` is connected (not `ro`); only one premise location reaches it (not `wo`) | `exact_target_not_ro`, `exact_target_not_wo` |
| P5 | F | code: n/a (engine only): JVM `[any-taint]` targets are source edges from ZERO | `x.*/∅` N above an edge with an `[any-taint]` target | `y.[any]` D | `y.[rw-any]` | the target is a source value: no flow from the premise | `empty_conn_rw` |
| P6 | F | the P2 code | `x.$` N (mark `*`, a `$` start) | `x.$/{f}` N, `x.f.[any]` D | `x.f.[rw-any]` | the premise is the root of `x`; no location below `x.f` is connected to it | `empty_conn_rw` |
| P6 | B | the P2 code, read backward | `x.$` N | `x.f.[any]` D | `x.f.[rw-any]` | as F | `empty_conn_rw` |

P4: with a concrete mark, `normalize` keeps the result `$` D, so no JVM code reaches the `[any]` result (INFERENCE; the
Go forms are not checked). P5: conditional sources are conjunctive edges from ZERO; a `*` fact does not meet them.

**Carry of an `[any]` fact (PG1-PG3, PG6).** An `[any]` fact meets an edge. CURRENT keeps `[any]` D; NEW computes the kind
of the result from the kind of the input.

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| PG1 | F | `z = y;` | `y.[kind]` | `z.[any]` D | `z.[kind]` | a copy keeps the relation | `move_keeps` |
| PG1 | F | `y.g = c;` | `y.[ro-any]` or `y.[wo-any]` | `y.[any]` D (W5: kept whole) | `y.[rw-any]` | `y.g` now holds `c` (not `ro`); the old `y.g` reaches nothing (not `wo`) | `kill_not_ro`, `kill_not_wo` |
| PG1 | B | `y = z;` | `y.[kind]` | `z.[any]` D | `z.[kind]` | a copy keeps the relation | `move_keeps` |
| PG1 | B | `y.g = c;` | `y.[ro-any]` or `y.[wo-any]` | `y.[any]` D (W5) | `y.[rw-any]` | the old `y.g` does not reach the premise | `kill_not_ro`, `kill_not_wo` |
| PG2 | F | `z = y;` | `y.g.[kind]` | `z.g.[any]` D | `z.g.[kind]` | a copy keeps the relation | `move_keeps` |
| PG2 | B | `y = z;` | `y.g.[kind]` | `z.g.[any]` D | `z.g.[kind]` | a copy keeps the relation | `move_keeps` |
| PG3 | F | `z = y.f;` | `y.[ro-any]` | `z.[any]` D | `z.[ro-any]` | a part of an `ro` value is `ro` | `sub_read_ro` |
| PG3 | F | `z = y.f;` | `y.[wo-any]` or `y.[rw-any]` | `z.[any]` D | `z.[rw-any]` | a part of a cut value has parts with no source (not `ro`); the premise parts outside `y.f` reach nothing in `z` (not `wo`) | `sub_read_cut_not_ro`, `sub_read_not_wo` |
| PG3 | B | `y.f = z;` | `y.[ro-any]`; `y.[wo-any]` or `y.[rw-any]` | `z.[any]` D | `z.[ro-any]`; `z.[rw-any]` | as F, read backward | as F |
| PG6 | F, B | code: n/a (engine only): `normalize` after every step | any `[any]` fact | `[any]` D with `∅` | the kind stays | an `[any]` fact already has `∅` | — |

**Rule and may edges (PG4, RV4).** The edge target is `[any]`: the rule says "the target may hold anything of the
source".

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| PG4 | F | `y = r(x);` `// rule: CopyAllMarks(arg(0) → result.<any>)`, edge `a.* → ret.[any]` | `x.*/∅` N | `y.[any]` D | `y.[rw-any]` | a library that moves `x.f` to `y.g` matches the rule: `y` has a part with no source, `x` has a part that reaches nothing | `field_move_rw` |
| RV4 | B | `y = r(x);` (the same rule; reversed edge `ret.[any] → a.[any]`) | `y.*/∅` N | `x.[any]` D | `x.[rw-any]` | as PG4, reversed | `field_move_rw`, `Kind.reverse_sound` |
| RV4 | B | code: n/a (engine only): a reversed rule edge `y.$ → x.[any]` from `x.* → y.$` (as P4) | `y.$` N | `x.[any]` D | `$` start: `x.[wo-any]`; in a STAR start: `x.[rw-any]` | the premise root flows from one location of `x` | `exact_start_wo`, `exact_start_not_ro`; `exact_target_not_ro`, `exact_target_not_wo` |

**Calls (PG5).** A callee row read through the caller fact; §5 has the full rule (C1).

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| PG5 | F, B | `y = w(x);` `// callee w(a): b = a.f; return b;` (row `a.* → ret.[ro-any]`, P1 in `w`) | `x.*/∅` N | `y.[any]` D | `y.[ro-any]` (the caller fact covers the callee premise, §5 CA1); other shapes: §5 | the result is the callee row read through the caller fact | `call_ro`, `call_wo` |

**Layer demotion (LD1).** A must fact or a `$` fact with mark `*` meets a D edge and becomes `[any]` D.

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| LD1 | F | code: n/a (engine only): an N must fact meets a D edge (`layer = c.layer or edgeDemand`, `EdgeApplication.kt:81`); no JVM form gives a D STAR edge in a restricted F FLOW run (§2.6) | `x.[any-taint]/∅` N (a must start) | `y.[any]` D | `y.[ro-any]` | the must claim is `ro`; the D layer is demand only | `mustRec_iff_ro` |
| LD1 | F | as above | `x.[any-taint]/{g}` N | `y.[any]` D | `y.[rw-any]` | `y.g` is not claimed (not `ro`); a must fact claims no `wo` | `kill_not_ro`, `sub_read_not_wo` |
| LD1 | B | code: n/a (engine only): a `$` fact meets a D edge | `y.$` (mark `*`, a `$` start) | `x.[any]` D | `x.[wo-any]` | the premise root flows from one location of `x` (`wo`); the other locations of `x` have no target (not `ro`) | `exact_start_wo`, `exact_start_not_ro` |

**Truncation (X1-X4).** Field limit 1: a fact deeper than the limit is cut to `[any]` D.

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| X1 | F | `c.g = x; b.f = c;` | `x.*/∅` N | `c.g.*/∅` N; `b.f.g.*` is cut to `b.f.[any]` D | `b.f.[wo-any]` | every part of `x` lands in `b.f.g`; `b.f.h` holds something else (not `ro`) | `cut_star_wo`, `cut_not_ro` |
| X1 | B | `c = b.f; d = c.g;` (B start `d.*/∅`) | `d.*/∅` N | `c.g.*/∅` N; `b.f.g.*` is cut to `b.f.[any]` D | `b.f.[wo-any]` | every part of `d` comes from below `b.f` | `cut_star_wo`, `cut_not_ro` |
| X2 | F | `x.h = z; c.g = x; b.f = c;` | `x.*/∅` N | `x.*/{h}` N; … `b.f.[any]` D | `b.f.[rw-any]` | the old `x.h` reaches no part of `b.f` (not `wo`); `b.f.h` has no source (not `ro`) | `cut_star_exclusion_not_wo`, `cut_not_ro` |
| X2 | B | `c = b.f; d = c.g; d.h = z;` (B start `d.*/∅`) | `d.*/∅` N | `d.*/{h}` N; … `b.f.[any]` D | `b.f.[rw-any]` | `d.h` comes from `z`, not from `b` | `cut_star_exclusion_not_wo`, `cut_not_ro` |
| X3 | F | `c.g = y; b.f = c;` | `y.[ro-any]` | `c.g.[any]` D; `b.f.g.[any]` is cut to `b.f.[any]` D | `b.f.[rw-any]` | the cut adds parts with no source (not `ro`); an `ro` value claims no `wo` | `cut_not_ro`, `sub_read_not_wo` |
| X3 | F | `c.g = y; b.f = c;` | `y.[wo-any]` | `b.f.[any]` D | `b.f.[wo-any]` | the cut keeps every source | `cut_keeps_wo` |
| X3 | B | `c = b.f; d = c.g;` | `d.[ro-any]`; `d.[wo-any]` | `b.f.[any]` D | `b.f.[rw-any]`; `b.f.[wo-any]` | as F | as F |
| X4 | F | `c.g = x; b.f = c;` | `x.[any-taint]/∅` N (a must start) | `b.f.[any]` D | `b.f.[rw-any]` | the cut adds parts with no source (not `ro`); a must fact claims no `wo` | `cut_not_ro`, `sub_read_not_wo` |
| X4 | F | `c.g = x; b.f = c;` | `x.$` N (mark `*`, a `$` start) | `b.f.[any]` D | `b.f.[wo-any]` | the premise root lands in `b.f.g` (`wo`); `b.f.h` has no source (not `ro`) | `exact_start_wo`, `exact_start_not_ro` |
| X4 | F | `clean(y); c.g = y; b.f = c;` `// rule: RemoveMark(markT, arg(0).<any>)` (reach `BELOW`: `y.*(markT)` becomes `y.$(markT)`, CL5) | `y.$(markT)` D in the STAR start `y.*(markT)` | `b.f.[any]` D | `b.f.[rw-any]` | one premise location is connected | `exact_target_not_ro`, `exact_target_not_wo` |
| X4 | B | `c = b.f; d = c.g;` (B start `d.$`) | `d.$` N (mark `*`) | `b.f.[any]` D | `b.f.[wo-any]` | the premise root comes from `b.f.g` | `exact_start_wo`, `exact_start_not_ro` |

**Cleaners (CS1-CS4).** A cleaner removes the taint of some parts. A primitive cleaner is its own reversal (ap.md §9.2):
the B rows equal the F rows.

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| CS1 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` (the elements of `y.f`; the last accessor is not a field, so there is no S16 lowering) | `y.*/∅` N | `y.*/{f}` N, `y.f.[any]` D | `y.f.[rw-any]` | the elements of `y.f` lose the taint (not `ro`); the premise elements reach no tainted location (not `wo`) | `kill_not_ro`, `kill_not_wo` |
| CS2 | F, B | the same code | `y.[ro-any]` or `y.[wo-any]` | `y.[any]` D (W5: kept whole) | `y.[rw-any]` | as CS1 | `kill_not_ro`, `kill_not_wo` |
| CS3 | F, B | `clean(y);` `// rule: RemoveMark(markT, arg(0))` | `y.*(markT)` D (concrete mark) | `y.[any](markT)` D | `y.[rw-any]` | the root of `y` loses `markT`; the parts below keep it | `root_clean_rw` |
| CS4 | — | none: the site is unreachable (see the site table) | — | — | — | — | — |

**Reverse views of records (RV1-RV3).** A backward reader reads a saved forward record through a view (ap.md §8.7, R3).

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| RV1 | B | `y = w(x);` `// callee w(a): b = a.f; return b;` F record (saved by R1) `a.[any-taint]/∅ → ret.[any-taint]/∅` | `y.*/∅` N | `x.[any]` D (view `ret.*/∅ → a.[any]`) | `x.[wo-any]` | the record says every part of `y` comes from `x`, so every part of the B premise is reached | `must_view_wo`, `reverse_ro_iff` |
| RV2 | B | the same code; concrete record `a.[any-taint](markU) → ret.[any-taint](markT)` | `y.*(markT)` | `x.[any](markU)` D | `x.[wo-any]` | as RV1 | `must_view_wo` |
| RV3 | B, F | code: n/a (engine only): an N record `p.* → g.$` (mark `*`) read in the other direction | `g.$` (the view premise) | `p.[any]` D (view `g.$ → p.[any]`) | `p.[wo-any]` | the record gives the root of `g` one source in `p`; reversed, the root reaches one location of `p` | `Kind.reverse_sound`, `exact_start_wo`, `exact_start_not_ro` |

RV3 needs a `*`-mark record with a `$` conclusion; as for P4, no JVM form gives one (INFERENCE).

**Starts (S1-S3).** The initial fact of an `[any]` premise is the premise itself.

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| S1 | F | `C.f = src(); m();` `// m(): v = C.f;` (run 1) | the run-1 mark request of `m` meets `static.C.f.[any-taint](markT)` | start `static.C.f.[any](markT)` D (the request answer) | `static.C.f.[ro-any]` | the fact is its own premise | `start_identity` |
| S2 | F | `v = C.f;` (run 1; another method wrote `C.f` with `markT`) | — | `static.C.f.[any](markT)` D (the run-1 static reply) | `static.C.f.[rw-any]` | a mark put on a static field, with no flow from the premise | `empty_conn_rw` |
| S3 | B | code: n/a (engine only): the `[any]` D leaves of the R2 seed of a backward condition run | — | the seed leaves `[any]` D | `ro` | the seed is the start; its fact is its own premise (INFERENCE: the seed is used only as a start) | `start_identity` |

No B form of S1 was found: C2 turns every `[any]` demand entry into a STAR start (§6). The code form of S2 is not traced
(INFERENCE).

**Not a source.** S4: the default `[any]` tails of D FLOW leaves (`ApOut`, `Conclusions`, `ApManager`, `DiagonalDelta`)
carry the kind of the leaf. NK1: keys and patterns (demand entries, hand-off keys, guidance and cleaner patterns, request
answers, sink literals, `meet`) have no kind, because a kind is a claim of a conclusion about its premise.

**Code sites.**

| # | Code site |
| --- | --- |
| P1 | `above()` `Reference.kt:308-310`; engine `EdgeApplication.kt:93` (FLOW; default D tail `[any]`, `ApOut.kt:27`), `:144` (TAINT, `aboveTail` `:51`) |
| P2 | as P1; the keep edges of a strong write: `strongKeep` `MicroEdge.kt:51-52`, `fieldCleanStep` `MicroEdgeBuilder.kt:110`, `lowerCleaner` `JIRRuleForms.kt:615-623` |
| P3 | as P1 with a D fact; W1 `Reference.kt:362-364`; W4 `Clean.kt:202`, `concPart` `Reference.kt:506` |
| P4 | `above()` `Reference.kt:309` (`$` target), `normalize` `:375-377`; JVM `$` targets: `CopyMark` `JIRRuleForms.kt:567` |
| P5 | `above()` `Reference.kt:308-310`; JVM `[any-taint]` targets: `JIRRuleForms.kt:481,536` (source edges from ZERO) |
| P6 | `above()` `Reference.kt:302-304` (`isExcludedIdentityKeep` `:293`); engine `writeKeep` `EdgeApplication.kt:78-80`, `:88` |
| PG1 | `below()` `Reference.kt:283` |
| PG2 | `below()` `Reference.kt:280` |
| PG3 | `above()` `Reference.kt:308-310` with an `[any]` fact |
| PG4 | `below()` `Reference.kt:286`, `above()` `:308-310`, `:316`; engine `EdgeApplication.kt:114-128`, `:156`, `:161-163`; JVM `CopyAllMarks` `JIRRuleForms.kt:566`, `RulePos.star()` `:110` |
| PG5 | `concat` with a summary edge (`summaryEdge` `Reference.kt:82-89`); §5 |
| PG6 | `normalize` `Reference.kt:378` |
| LD1 | `normalize` `Reference.kt:375-377`; engine `EdgeApplication.kt:81`, `:90`, `:109-110`, `:118` |
| X1-X4 | `limit` `Reference.kt:396-403` |
| CS1 | `wholeFlowClean` `Reference.kt:479-480`; engine `Clean.kt:112`; JVM `lowerCleaner` `JIRRuleForms.kt:617-618` |
| CS2 | `wholeFlowClean` `Reference.kt:472` |
| CS3 | `concPart` `Reference.kt:504-505`; engine `TaintClean.cut` `Clean.kt:200-201` |
| CS4 | `cleanResRaw` `Reference.kt:459-462`: unreachable, because `:446-449` return first for every `*`-mark fact; the engine FLOW cleaner calls only `wholeFlowClean` (`Clean.kt:112`) |
| RV1 | `mustRecordReadView` `Reference.kt:92-97`, from `reverseRecordLeaf` `:117-127`, `RecordStore.kt:51` |
| RV2 | `mustRecordReadView` `Reference.kt:98-111` |
| RV3 | `reverseRecordLeaf` `Reference.kt:124-126` |
| RV4 | `revEdge` `Reference.kt:553-565`, `revTails` `:566-580` |
| S1 | `startFact` `Reference.kt:389`; `answer` `:535-537`, `ReferenceRequests.kt:28` |
| S2 | `Run1StaticService.kt:409-424` (`facts`) |
| S3 | `treeSeed` `CaptureTree.kt:62-69`, used at `RunMethodLocalServices.kt:504-515` |
| S4 | `ApOut.kt:27,34`, `Conclusions.kt:25,77,85`, `ApManager.kt:147,151`, `DiagonalDelta.kt:17` |
| NK1 | `HandoffServiceKeys.kt:72,77`, `StaticGuidance.kt:52`, `RunMethodCallServices.kt:282`, `meet` `Reference.kt:135-142`, `answer` `:535-540` |

### 2.6 Widenings and the D layer

Blurb: a widening makes a fact claim less than its flows; a STAR fact read after a widening is `rw` (R3-2). In a restricted
run no operation drops the exclusion of a FLOW STAR fact, so a FLOW D STAR fact keeps the identity claim.

| # | Run | Site | What the operation does | Effect on kinds |
| --- | --- | --- | --- | --- |
| W1 | run 1 | `concat` cover (`Reference.kt:362-364`; engine `EdgeApplication.kt:107-108`) | a fact through an edge with an exclusion becomes D with `∅` | a D STAR read in run 1 is `rw` (P3) |
| W2 | run 1 | cleaner cover (`cleanRes` `Reference.kt:436-439`; engine `Clean.kt:191`) | a cleaner result with an exclusion becomes D with `∅` | as W1 |
| W3 | run 1 | static and GROUP-mark starts admitted D (`canonicalAdmission` `AdmittedInitial.kt:35`) | no widening: a D identity start | a D STAR fact that run 1 cannot tell apart from W1 and W2: `rw` |
| W4 | restricted, TAINT | an all-marks cleaner strictly below a TAINT STAR fact (`concPart` `Reference.kt:506`; engine `Clean.kt:202`) | the fact goes to D with the same exclusion; the cleaned part loses its mark | a TAINT D STAR read is `rw` (P3); NEW finding of round 3 |
| W5 | all runs | `[any]` kept whole at a write keep (`below()` `Reference.kt:283`) or at a cleaner below it (`wholeFlowClean` `Reference.kt:472`) | the value keeps its region; a part now holds another value | the kind becomes `rw` (PG1, CS2) |
| W6 | restricted | `meetConclusion` (`Reference.kt:222-228`) keeps `[any]` whole at the exit | the demand narrows; the flows stay | the kind stays (§8) |
| W7 | restricted | `normalizeDemandFieldExclusion` (`Reference.kt:148-151`) | drops the exclusion of a FLOW STAR demand pattern | demand only: no fact, no kind |
| W8 | restricted | C2 gives a FLOW STAR start `∅` (`RestrictedInitialPolicy.kt:30-36`) | the start of an added fact `a.*/{g}` is `x.*/∅` | kinds are relative to `∅`; the call reads the caller exclusion (§5 CA2) |
| W9 | all runs | creation sites `above()`, `normalize`, `limit` | make `[any]` from a STAR, MUST or `$` fact | the kind is set at creation (§2.5) |

The D layer of a STAR fact:

| Run, mark | Where the D layer comes from | Kind of a D STAR read | Why |
| --- | --- | --- | --- |
| run 1, any mark | W1, W2, W3 | `rw` | a D STAR fact cannot show that a cover dropped its exclusion (no flag, R3-4) |
| restricted, TAINT | concrete STAR starts are D (`AdmittedInitial.kt:14`); W4; reversed conjunctions in B (`StatementSummary.kt:59-66`) | `rw` | as run 1: W4 is not visible |
| restricted, FLOW | a D row (a callee row whose fact met a D edge); no JVM form found in F | the kind of an N STAR read | no restricted-run operation drops a FLOW STAR exclusion (W1-W3 are run 1, W4 is TAINT); forward conjunctive edges are source edges from ZERO (`SourceRuleOccurrence.kt:35-38`), so no condition is on the path |

PROVED for the forward restricted FLOW STAR start: `stepKind` does not read the layer of a STAR fact (`demand_row_keeps`,
`step_forget`).

### 2.7 `wo`: computed, carried, read (U-K4 DECIDED: keep `wo`)

| Step | Where |
| --- | --- |
| computed | X1 (cut of a STAR fact), X3 (cut of `wo`), X4 and LD1 of a `$` start, RV1-RV3 (record views, reversed), CA7-CA9 `wo` call results (§5), S1 and S3 (identity; not stored, the fact is `ro`, U-K7) |
| carried | moves (PG1, PG2), the store join (`wo ⊔ wo = wo`), restriction at or below the exit (§8), records, prepared programs, hand-off (reversed: `ro` in the other direction, §12) |
| read | `reverse` only: a `wo` row read in the other direction is `ro`. No rule reads `wo` or a reversed `ro` yet (proposals P-K1, P-K2, §21) |

## 3. No requirement: what the premise instance loses

Blurb: kinds are relative to the premise instance (round 2 (1), no `req`); C2 gives every FLOW STAR start `∅` (W8); the
key rule reads the exclusion of the added fact (§9). The cases below compare with round 1.

| # | Case | CURRENT (this row) | round 1 (`req`) | NEW | Lean |
| --- | --- | --- | --- | --- | --- |
| Q1 | added fact `a.[any-taint]/{g}` at the STAR premise `x.*/∅`, the row reads `f` (E12 r1) | `r1.[any]` D | no D reply | `r1.[rw-any]` D (= CURRENT): `{g} ⊄ ∅` | `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_produce` |
| Q2 | as Q1, the row reads `g` (E12 r2) | `r2.[any]` D | D | D | — |
| Q3 | added fact `a.[any-taint]/actualExcl` above the STAR premise, `first ∉ actualExcl` | D | no D reply | produced N | `above_ignores_premise`, `key_sound_above` |
| Q5 | caller STAR fact `a.*/{g}` (after `a.g = z`) at a callee premise `x.*/∅`, the callee row reads `f` | `[any]` D | `ro(firstOf{f})` | `rw` | `c1_lost_precision` |
| Q6 | as Q5, the callee row reads `g` | `[any]` D | `rw` | `rw` | `c1_needs_cover` |
| Q7 | added fact `/∅` at the STAR premise | D | no D reply | produced N | `key_sound_at` |

| Check | Result |
| --- | --- |
| Does C2 give a STAR start with the exclusion of the added fact? | No (VERIFIED, §6): at the entry a STAR or `[any]` added fact gives `x.*/∅`; a FLOW STAR entry loses its exclusion (W7) |
| Can the initial exclusion handle Q1 and Q5? | Only with a STAR start `x.*/{g}` next to `x.*`: a new start, so R0.count fails (U-K8 (c)) |
| Key-rule firings lost by Q1 | not measured: the step-1 counters `KEY_MUST_X_RO_N` and `KEY_MUST_X_RO_ABOVE_N` do not split by the exclusion of the added fact (B7) |

# Part A. Operations

Every table has forward (F) and backward (B) rows where the operation exists in B. B runs have no `[any-taint]` facts, so
the key rule is F only. Every Code column is code (R3-3).

## 4. Statement transfer

Blurb: one statement edge inside one start; F reads statement edges, B reads the reversed edges with the same `concat`.
Premise `x.*/∅` (F) or `y.*/∅` (B), restricted run, unless stated.

| # | Dir | Input fact | Code (edge) | CURRENT | NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- |
| TR1 | F | `x.*/excl` N, `f ∉ excl` | `y = x.f;` (`x.f.* → y.*`) | `y.[any]` D | `y.[ro-any]` | CHANGED, P1 (`promotion_ro`) |
| TR2 | F | `x.*/excl` N, `f ∈ excl` | `y = x.f;` | none | none | CURRENT |
| TR3 | F | `x.*/excl` D, FLOW, restricted run, `f ∉ excl` | `y = x.f;` | `y.[any]` D | `y.[ro-any]` | CHANGED, P3 (`demand_row_keeps`): the D layer is demand only (§2.6) |
| TR3a | F | `x.*/∅` D, run 1, after `x.f = z;` (W1 dropped `{f}`) | `y = x.f;` | `y.[any]` D | `y.[rw-any]` | CHANGED, P3 (`demand_star_read_not_ro`, `demand_star_read_not_wo`) |
| TR3b | F | `x.*(markT)` D, TAINT, after `clean(x);` `// rule: RemoveAllMarks(arg(0).f[*])` (W4) | `y = x.f;` | `y.[any](markT)` D | `y.[rw-any]` | CHANGED, P3 (same vectors) |
| TR4 | F | `x.[ro-any]` | `y = x.f;` | `y.[any]` D | `y.[ro-any]` | CHANGED, PG3 (`sub_read_ro`) |
| TR5 | F | `x.[wo-any]` or `x.[rw-any]` | `y = x.f;` | `y.[any]` D | `y.[rw-any]` | CHANGED, PG3 (`sub_read_cut_not_ro`, `sub_read_not_wo`) |
| TR6 | F | `x.[kind]` | `y = x;` or `y.g = x;` | `y.[any]` D or `y.g.[any]` D | `y.[kind]` or `y.g.[kind]` | CHANGED, PG1, PG2 (`move_keeps`) |
| TR7 | F | `x.[ro-any]` or `x.[wo-any]` | `x.g = z;` (keep `x.* → x.*/{g}`) | `x.[any]` D | `x.[rw-any]` | CHANGED, PG1 (`kill_not_ro`, `kill_not_wo`) |
| TR8 | F | `x.*/excl` N | `y = x;` | `y.*/excl` N | same | CURRENT |
| TR9 | F | `x.*/excl` N | `x.g = z;` | `x.*/(excl ∪ {g})` N | same | CURRENT |
| TR10 | F | `x.*/excl` N or `x.[kind]` | `y = r(x);` `// rule: CopyAllMarks(arg(0) → result.<any>)` (edge `x.* → y.[any]`) | `y.[any]` D | `y.[rw-any]` | CHANGED, PG4 (`field_move_rw`) |
| TR11 | F | `x.*/excl` N | code: n/a (engine only): a rule edge `x.f.* → y.$` with mark `*` | `y.[any]` D (`normalize`) | `y.[rw-any]` | CHANGED, P4 (`exact_target_not_ro`, `exact_target_not_wo`) |
| TR12 | F | `x.*/∅` N | `clean(x);` `// rule: RemoveAllMarks(arg(0).f.g)`, lowered (S16) to `tmp = x.f.g; clean(tmp); x.f.g = tmp;` (the deep keep `x.f.* → x.f.*/{g}` is read from above) | `x.*/{f}` N + `x.f.[any]` D | `x.*/{f}` N + `x.f.[rw-any]` | CHANGED, P2 (`promotion_edge_exclusion_not_ro`, `promotion_edge_exclusion_not_wo`); the call form: §5 CA13 |
| TR13 | F | `x.$` N (mark `*`, a `$` start) | the TR12 code (excluded identity keep, `isExcludedIdentityKeep` `Reference.kt:293`) | `x.f.[any]` D | `x.f.[rw-any]` | CHANGED, P6 (`empty_conn_rw`) |
| TR14 | F | `x.[any-taint]/∅` N; `x.[any-taint]/{g}` N | code: n/a (engine only): the fact meets a D edge | `y.[any]` D | `y.[ro-any]`; `y.[rw-any]` | CHANGED, LD1 (`mustRec_iff_ro`; `kill_not_ro`, `sub_read_not_wo`) |
| BR1 | B | `y.*/excl` N, `f ∉ excl` | `y.f = x;` (reversed `y.f.* → x.*`) | `x.[any]` D | `x.[ro-any]` | CHANGED, P1 (`promotion_ro`): every location of `x` flows into `y.f·rest` |
| BR2 | B | `y.*/excl` N | `y.f = x;` (keep `y.* → y.*/{f}`) | `y.*/(excl ∪ {f})` N | same | CURRENT |
| BR3 | B | `y.*/excl` N | `y = x.f;` (reversed `y.* → x.f.*`) | `x.f.*/excl` N | same | CURRENT (identity) |
| BR4 | B | `y.[kind]` | `y = x.f;` (reversed, at the premise) | `x.f.[any]` D | `x.f.[kind]` | CHANGED, PG1 (`move_keeps`) |
| BR5 | B | `y.[kind]` | `y.f = x;` (reversed `y.f.* → x.*`, the fact above) | `x.[any]` D | `ro → ro`, else `rw` | CHANGED, PG3 (`sub_read_ro`; `sub_read_cut_not_ro`, `sub_read_not_wo`) |
| BR6 | B | `y.[ro-any]` or `y.[wo-any]` | `y.f = x;` (keep) | `y.[any]` D | `y.[rw-any]` | CHANGED, PG1 (`kill_not_ro`, `kill_not_wo`): the old `y.f` does not flow into the premise |
| BR7 | B | `y.*/excl` D, `f ∉ excl` | `y.f = x;` (reversed) | `x.[any]` D | FLOW: `x.[ro-any]`; TAINT: `x.[rw-any]` | CHANGED, P3 (B runs are restricted runs; TAINT: W4 and the reversed conjunctions, `demand_star_read_not_ro`, `demand_star_read_not_wo`) |
| BR8 | B | `y.$` | code: n/a (engine only): reversed rule edge `y.$ → x.[any]` (from `x.* → y.$`) | `x.[any]` D | `$` start: `x.[wo-any]`; in a STAR start: `x.[rw-any]` | CHANGED, RV4 (`exact_start_wo`; `exact_target_not_ro`, `exact_target_not_wo`) |
| BR9 | B | `y.[kind]` | `y = r(x);` `// rule: CopyAllMarks(arg(0) → result.<any>)` (reversed `y.[any] → x.[any]`) | `x.[any]` D | `x.[rw-any]` | CHANGED, RV4 (`field_move_rw`, `Kind.reverse_sound`) |

## 5. Calls (C1)

Blurb: a callee row `src.*/rowExcl → dst.[rowKind]` applied to a caller fact; the result has the maximal sound kind of
the composition. The kind reads only the caller fact and the row.

```
callKind(callerFact, row) :=                       -- NEW, the maximal sound kind of the composition
  ro  if rowKind = ro and the caller fact covers Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ rowExcl                                 (cover_at)
      | a.*/callerExcl N above src, first(src − a) ∉ callerExcl  (record views only)  (cover_above)
      | a.[ro-any] at or above src                                                   (cover_may)
  wo  if rowKind = wo and the caller fact maps Inst(premiseExcl) into Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ premiseExcl, rowExcl ⊆ premiseExcl       (into_at)
      | a.*/callerExcl N below src, callerExcl ⊆ premiseExcl  (read only if first ∉ rowExcl)  (into_below)
      | a.[wo-any] below src, or at src with rowExcl = ∅                              (call_wo, cut_keeps_wo)
  rw  otherwise                                                                      (counterexamples in the table)
-- an N must added fact: the key rule (§9), or the D reply callerDst.[rw-any] (CA12)
```

Callee `w(a)` and its rows in the table: `// w(a): b = a.f; return b;` gives `a.*/∅ → ret.[ro-any]` (P1). A STAR added
fact reads only callee premises at or above it; a deeper premise only in a saved record read in the other direction
(`SAVED_OPPOSITE`, `satisfies` `Reference.kt:189-191`).

| # | Dir | Code | Caller fact | Callee row | CURRENT | NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| CA1 | F, B | `y = w(x);` `// w(a): b = a.f; return b;` | `x.*/∅` N at `a` | `a.*/∅ → ret.[ro-any]` | `y.[any]` D | `y.[ro-any]` | CHANGED (`call_ro`, `cover_at`) |
| CA2 | F, B | `x.g = z; y = w(x);` (the same `w`) | `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` | `y.[any]` D | `y.[rw-any]` | CHANGED: `{g} ⊄ ∅`; a row that reads `g` gives `y` the value `z` (not `ro`, `c1_needs_cover`); an `ro` row claims no `wo` (`sub_read_not_wo`); with `f`: the loss Q5 (`c1_lost_precision`) |
| CA3 | F, B | code: n/a (engine only): a saved record of the other direction (`SAVED_OPPOSITE`) | `a.*/callerExcl` N above `src`, `first(src − a) ∉ callerExcl` | `ro` | `dst.[any]` D | `dst.[ro-any]` | CHANGED (`cover_above`) |
| CA4 | F, B | `t = x.f; y = w(t);` `// w(a): b = a.g; return b;` | `t.[ro-any]` at `a` | `a.*/∅ → ret.[ro-any]` | `y.[any]` D | `y.[ro-any]` | CHANGED (`cover_may`) |
| CA5 | F, B | `t = r(x); y = w(t);` `// rule: CopyAllMarks(arg(0) → result.<any>)`, `// w(a): b = a.g; return b;` | `t.[rw-any]` or `t.[wo-any]` at `a` | `a.*/∅ → ret.[ro-any]` | `y.[any]` D | `y.[rw-any]` | CHANGED: `t` has parts with no premise source (`field_move_rw`, `sub_read_cut_not_ro`); an `ro` row claims no `wo` (`sub_read_not_wo`) |
| CA6 | F, B | `p.f = x; y = w(p);` `// w(a): b = a.g; return b;` | `p.f.*/∅` N below `a` | `a.*/∅ → ret.[ro-any]` | `y.[any]` D | `y.[rw-any]` | CHANGED: the row reads `a.g`, which has no premise source (`c1_needs_cover`); an `ro` row claims no `wo` (`sub_read_not_wo`) |
| CA7 | F, B | `y = w(x);` `// w(a): c.g = a; b.f = c; return b;` (limit 1: row `a.* → ret.f.[wo-any]`, X1) | `x.*/∅` N at `a` | `a.*/∅ → ret.f.[wo-any]` | `y.f.[any]` D | `y.f.[wo-any]` | CHANGED (`call_wo`, `into_at`) |
| CA8 | F, B | `p.f = x; y = w(p);` (the CA7 `w`) | `p.f.*/∅` N below `a` | `wo` | `y.f.[any]` D | `y.f.[wo-any]` | CHANGED (`call_wo`, `into_below`) |
| CA9 | F, B | `c.g = x; b.f = c; y = w(b);` (the CA7 `w`) | `b.f.[wo-any]` below `a` | `wo` | `y.f.[any]` D | `y.f.[wo-any]` | CHANGED (`call_wo`, `cut_keeps_wo`) |
| CA10 | F, B | `y = w(x);` `// w(a): b = r(a); return b;` (row `a.* → ret.[rw-any]`, PG4) | any | `rw` | `y.[any]` D | `y.[rw-any]` | CHANGED: an `rw` row claims nothing; the composition can be empty (`empty_conn_rw`) |
| CA11 | F, B | `y = w(x);` `// w(a): return a;` | `x.*/excl` N | `a.* → ret.*` N | `y.*/excl` N | same | CURRENT |
| CA12 | F | `a.g = c; r = m(a);` `// m(x): y = x.f; return y;` | `a.[any-taint]/{g}` N (the key rule does not fire: §9 K2) | `x.*/∅ → ret.[ro-any]` | `r.[any]` D | `r.[rw-any]` | CHANGED: the premise instance is not inside the instance of the added fact (`e12_premise_not_inside`); a must fact claims no `wo` (`sub_read_not_wo`) |
| CA13 | F | `y = w(x);` `// w(a): b = a.r; b.g = z; return b;` (another call made the STAR start `a.r.*` of `w`, row `a.r.* → ret.*/{g}`) | `x.*/∅` N | the row of `a.r.*` | not read: a STAR added fact does not read a deeper premise; `x.*` reads the rows of `a.*`: `a.* → ret.[any]` (P1, then the keep of `b.g = z`) gives `y.[any]` D | `y.[rw-any]` (P1, then PG1) | CURRENT shape (R3-3: the round-2 P2 call form does not occur; the P2 form is TR12) |

A kind is set to `rw` at a call only by the rule above. The round-2 callee condition (a callee must start) is gone:
it is not part of the meaning (R3-4).

## 6. Initial emission (C2)

Blurb: NEW = CURRENT for every shape. C2 reads `forget`; no start has a kind (`check` in `emitAdmissions`,
`RestrictedInitialPolicy.kt:85`); F and B use the same `emit` (`RestrictedInitialPolicy.kt:15-63`).

Principal examples. Entry `x.[any]` (`∅`, mark `*`) of `m` for the group "entry `x`", and entry `x.f.[any]` for the group
"entry `x.f`". The caller code gives the added fact; the call maps `a` to `x`.

| # | Dir | Code (caller) | Added fact | Layer | Position | CURRENT starts | NEW starts |
| --- | --- | --- | --- | --- | --- | --- | --- |
| I1 | F | entry `x`: `a = src(); r = m(a);` | `a.[any-taint]/∅` | N | at | `x.[any-taint]/∅` N: the must start of the added fact (`RestrictedInitialPolicy.kt:35`) | same |
| I1' | F | entry `x`: `a = src(); a.g = c; r = m(a);` | `a.[any-taint]/{g}` | N | at | `x.[any-taint]/{g}` N: the must start of the added fact | same |
| I2 | F | as I1, TAINT | `a.[any-taint](markT)` | D | at | the same start, mark `*` (`boundMark` keeps the entry mark, `:129-131`), admitted N (a FLOW start takes the intrinsic layer, `AdmittedInitial.kt:25-27`); VERIFIED in `emit` and `admissionLayer`; that the caller offers a TAINT added fact to a FLOW entry is INFERENCE | same |
| I3 | F | entry `x.f`: `a = src(); a.g = c; r = m(a);` | `a.[any-taint]/{g}` | N or D | above, first accessor `f` not excluded | `x.f.[any-taint]/∅` N: the must start of the added fact (`:53-57`, the entry exclusion `∅`) | same |
| I4 | F | entry `x.f`: `a = src(); a.f = c; r = m(a);` | `a.[any-taint]/{f}` | N or D | above, first accessor `f` excluded | none (`actual.tailAdmits` fails, `:53-54`) | same |
| I5 | F | entry `x`: `a.f = src(); r = m(a);` | `a.f.[any-taint]/∅` | N or D | below | `x.f.*/∅` N (the first field below the entry, `firstFieldEnd`, `:40-48`) + `x.$` N (FLOW companion, `:80-83`); no must start | same |
| I6 | F | entry `x.f`: `a.g = src(); r = m(a);` | `a.g.[any-taint]/∅` | N or D | apart | none | same |
| I7 | F, B | entry `x`: `a.g = z; r = m(a);` in a STAR start of `a` | `a.*/{g}` | N or D | at | `x.*/∅` N (W8) | same |
| I8 | F, B | entry `x.f`: as I7 | `a.*/{g}` | N or D | above | none | same |
| I9 | F, B | entry `x`: `p.f = a; r = m(p);` in a STAR start of `a` | `p.f.*/∅` | N or D | below | `x.f.*/∅` N + `x.$` N | same |
| I10 | F, B | entry `x`: `t = a.f; r = m(t);` | `t.[ro-any]` (any kind) | D | at | `x.*/∅` N (C2 reads `forget`) | same |
| I11 | F, B | entry `x.f`: as I10 | `t.[ro-any]` (any kind) | D | above | `x.f.*/∅` N | same |
| I12 | F, B | entry `x`: `p.f = t; r = m(p);` with `t.[kind]` | `p.f.[kind]` | D | below | `x.f.*/∅` N + `x.$` N | same |
| I13 | F, B | entry `x`: a `$` added fact | `a.$` | N or D | at | `x.$` | same |

Rows I1-I3 give the must start of the added fact: C2 emits it as now; it exists only at or above the entry
(`must_start_at_or_above`): at the entry with the exclusion of the added fact (`must_start_at`), above it with `∅`
(`must_start_above_empty`); below the entry there is none (`must_start_below_none`). No rule of Part A reads it. §13.2
reads it to show when the produced fact of §9 is already in the store.

Other entries: `x.entryPath.*/exitExcl` (ap.md §6.3, a FLOW exclusion is dropped, W7), `x.entryPath.$`, a concrete-mark
`[any]` entry (`x.entryPath.*(markT)` + FLOW companion), run-1 policy facts: NEW = CURRENT. Demand entries carry no
kind (NK1). PROVED: `emission_forget`.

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
| ST6 | F, B | `dst.[kind]` | `dst.f.[any]` (below, same layer) | new row dropped | dropped with its kind | CURRENT: the stored row covers it |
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
  kind              at the exit (meetConclusion keeps [any] whole, W6) or below the exit (the row is kept)
  ro → ro, else rw  above the exit (the region shrinks to the exit path: ro_narrow; a part of a wo value is not wo)
  no kind           if the result has the tail $
```

Cells: CURRENT result → NEW kind.

| Conclusion `y.rowPath.[kind]` | Exit `y.exitPath.$` | Exit `y.exitPath.[any]` | Exit `y.exitPath.*/∅` | Exit `y.exitPath.*/exitExcl`, `exitExcl ≠ ∅` (concrete mark) |
| --- | --- | --- | --- | --- |
| at (`rowPath = exitPath`) | `y.exitPath.$`, no kind | `[any]`, kind kept | `[any]`, kind kept | `[any]`, kind kept |
| above (`exitPath = rowPath·rest`) | `y.exitPath.$`, no kind | `y.exitPath.[any]`: `ro → ro`; `wo`, `rw` → `rw` | same | same |
| below (`rowPath = exitPath·rest`), exit admits `rest` | none | kept, kind kept | same | same |
| below, exit does not admit `rest` | none | none | none | none |
| apart, or marks do not meet | none | none | none | none |

`wo → rw` above the exit: a part of a `wo` value is not `wo` (`sub_read_not_wo`) and not `ro` (`sub_read_cut_not_ro`).
At a `*/exitExcl` exit the kind is kept: the restriction narrows the demand, not the flows. The key rule does not read
the exit (§9 K9). PROVED: `restrict_forget`, `restrict_ro_kept`.

## 9. Summary application and the key rule

Blurb: the only NEW rule (F, restricted runs): an N must added fact that contains the premise instance of an `ro` row
gives the N fact `callerDst.[any-taint]/∅` instead of the D reply `callerDst.[any]`.

```
keyRule(addedFact, row) :=                                   -- summary application at a call, forward restricted run
  addedFact = a.actualPath.[any-taint]/actualExcl, layer N                -- actualPath: after the call maps a to x
  row       = x.starPath.*/premiseExcl → dst.[ro-any]                     -- a row of a STAR start, mark *
  the added fact reads the row                                            -- CURRENT: satisfies, overlap
  instanceCovers(actualPath, starPath, actualExcl, premiseExcl) :=        -- the added fact contains the premise instance
      starPath = actualPath  ∧  actualExcl ⊆ premiseExcl                       -- at (premiseExcl = ∅ by W8)
    ∨ actualPath ≺ starPath  ∧  first(starPath − actualPath) ∉ actualExcl      -- above
  ⇒ the produced fact callerDst.[any-taint]/∅ N   INSTEAD OF   the D reply callerDst.[any] D
otherwise the D reply callerDst.[rw-any] (§5 CA12)
```

| Item | Content |
| --- | --- |
| soundness | `instance_covers_sound`: every premise-instance location is a location of the added-fact instance; `key_produce_sound` (from `key_claim`): every target location is tainted, so `callerDst.[any-taint]/∅` N is sound |
| R0 | one fact replaces one fact at the same path (`key_rule_count`, `key_rule_paths`) |
| inputs | the kind of the row, the added fact, the row premise; no other start, no exit, no flag (R3-4, R3-5) |
| scope | forward restricted runs; run 1 has no must starts (C2 runs after run 1), so every run-1 firing would be a layer change (the V2 maker of the prototype, §14) |
| engine sites | the added fact above the row premise: `EdgeApplication.kt:89-92`; at the row premise: `EdgeApplication.kt:117-128`; reference `concat` `Reference.kt:333-365` |
| rejected | the round-2 drop form (no fact): without a covering result it loses the target (`drop_form_uncovered`); it needed a flag to know the cover (R3-4) |

Callees in the table: `// m(x): y = x.f; return y;` (STAR start `x.*/∅`, row `x.* → ret.[ro-any]`); `// m2(x): y = x.f.g;
return y;` (STAR start `x.f.*/∅`, made by an added fact below the entry `x.[any]`, row `x.f.* → ret.[ro-any]`).

| # | Dir | Code (caller) | Added fact | Row | Condition | CURRENT result | NEW result | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| K1 | F | `a = src(); r = m(a);` | `a.[any-taint]/∅` N at `x` | `x.*/∅ → ret.[ro-any]` | at, `∅ ⊆ ∅` | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`key_sound_at`, `key_produce_sound`) |
| K2 | F | `a = src(); a.g = c; r = m(a);` | `a.[any-taint]/{g}` N at `x` | the same | at, `{g} ⊄ ∅` | `r.[any]` D | `r.[rw-any]` D | CHANGED (CA12, `e12_no_produce`; the loss Q1) |
| K3 | F | `b.f = src(); s = m2(b); a = src(); a.g = c; r = m2(a);` | `a.[any-taint]/{g}` N above `x.f` | `x.f.*/∅ → ret.[ro-any]` | above, `f ∉ {g}` | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`key_sound_above`, `above_ignores_premise`) |
| K4 | F | `b.f = src(); s = m2(b); a = src(); a.f = c; r = m2(a);` | `a.[any-taint]/{f}` N above `x.f` | the same | `f ∈ {f}`: the added fact does not read the row | none from this row | none | CURRENT (`excluded_first_no_produce`) |
| K5 | F | `p.f = src(); r = m(p);` (another call made the STAR start `x.*/∅` of `m`) | `p.f.[any-taint]/∅` N below `x` (reads by overlap) | `x.*/∅ → ret.[ro-any]` | below: no | `r.[any]` D | `r.[rw-any]` D | CHANGED (CA12: the added fact covers a part of the premise instance) |
| K6 | F | any code, run 1 | any | any | not in scope | as now | kind by §5 | CHANGED, no key rule |
| K7 | F | `a = srcT(); r = m(a);` (TAINT, D) | `a.[any-taint](markT)` D | `ro` | D: no produce | `r.[any]` D | `r.[rw-any]` D | CHANGED, no key rule |
| K8 | F | `a = src(); r = m3(a);` `// m3(x): c.g = x; b.f = c; return b;` | `a.[any-taint]/∅` N | `x.* → ret.f.[wo-any]` | the row is not `ro` | `r.f.[any]` D | `r.f.[rw-any]` D | CHANGED (CA12) |
| K9 | F | code: n/a (an exit pattern, §8): K1 with the row at a concrete-mark exit `*/exitExcl` | `a.[any-taint]/∅` N | `ro` (kept, §8) | at, `∅ ⊆ ∅` | `r.[any]` D | `r.[any-taint]/∅` N | NEW (the exit is not read) |
| K10 | F | `y = m(x);` in a STAR start of `x` | `x.*/∅` N or `x.[kind]` | `ro` | not a must added fact | `y.[any]` D | `y.[kind']` (§5) | CHANGED, no key rule |
| K11 | F | `a = src(); r = n(a);` `// n(x): return x;` | `a.[any-taint]/∅` N | `x.* → ret.*/∅` N | — | `r.[any-taint]/∅` N | same | CURRENT |
| K12 | F | `a = src(); r = m(a);` | `a.[any-taint]/∅` N | the row of the must start `x.[any-taint]/∅ → ret.[any-taint]/∅` N | — | `r.[any-taint]/∅` N | same | CURRENT |
| K13 | B | any | — | any | no `[any-taint]` in B | as now | kind by §5 | CHANGED, no key rule (P-K1) |

The user wording of the rule (U-RO2 record): "produce `y.[any-taint]` NORMAL". The produced fact has `∅`: the row is
`ro` on its whole region, so the target needs no exclusion.

## 10. Field-limit cut

Blurb: `limit` turns a fact beyond the field limit into `[any]` D with `∅` (`Reference.kt:396-403`), in F and B.
Field limit 1.

| # | Dir | Code | Input fact | CURRENT | NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- |
| CT1 | F | `c.g = x; b.f = c;` | `x.*/∅` N (`factExcl ⊆ premiseExcl`) | `b.f.[any]` D | `b.f.[wo-any]` | CHANGED, X1 (`cut_star_wo`, `cut_not_ro`) |
| CT2 | F | `x.h = z; c.g = x; b.f = c;` | `x.*/{h}` N (`factExcl ⊄ premiseExcl`); or a TAINT or run-1 D STAR fact | `b.f.[any]` D | `b.f.[rw-any]` | CHANGED, X2 (`cut_star_exclusion_not_wo`, `cut_not_ro`) |
| CT3 | F | `c.g = y; b.f = c;` | `y.[ro-any]` | `b.f.[any]` D | `b.f.[rw-any]` | CHANGED, X3 (`cut_not_ro`, `sub_read_not_wo`) |
| CT4 | F | `c.g = y; b.f = c;` | `y.[wo-any]` | `b.f.[any]` D | `b.f.[wo-any]` | CHANGED, X3 (`cut_keeps_wo`) |
| CT5 | F | `c.g = y; b.f = c;` | `y.[rw-any]` | `b.f.[any]` D | `b.f.[rw-any]` | CHANGED (no claim) |
| CT6 | F | `c.g = x; b.f = c;` | `x.$` N of a `$` start; `y.$` in a STAR start | `b.f.[any]` D | `b.f.[wo-any]`; `b.f.[rw-any]` | CHANGED, X4 (`exact_start_wo`; `exact_target_not_ro`, `exact_target_not_wo`) |
| CT7 | F | `c.g = x; b.f = c;` | `x.[any-taint]/excl` N | `b.f.[any]` D | `b.f.[rw-any]` | CHANGED, X4 (`cut_not_ro`, `sub_read_not_wo`) |
| CT8 | B | `c = b.f; d = c.g;` (B start `d.*/∅`; `d.$`) | `d.*/∅` N; `d.$` N | `b.f.[any]` D | `b.f.[wo-any]` | CHANGED, X1, X4 |

PROVED: `cut_star_kinds` (the step machine gives `wo` for CT1 and `rw` for CT2).

## 11. Cleaners

Blurb: `cleanPos`, `wholeFlowClean`, `concPart`; a cleaner cuts the taint of the cleaned locations. B applies cleaners
too (ap.md §9.2: a primitive cleaner is its own reversal).

| # | Dir | Code | Input | CURRENT | NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- |
| CL1 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0))` | any fact at or below `y` | removed | removed | CURRENT |
| CL2 | F, B | `clean(z);` (another base) | `y.[kind]` | unchanged | unchanged, kind kept | CURRENT |
| CL3 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` | `y.[ro-any]` or `y.[wo-any]` | `y.[any]` D kept whole (W5) | `y.[rw-any]` | CHANGED, CS2 (`kill_not_ro`, `kill_not_wo`) |
| CL4 | F, B | the same code | `y.*/excl` N | `y.*/(excl ∪ {f})` N + `y.f.[any]` D residual | the residual `y.f.[rw-any]` | CHANGED, CS1 (`kill_not_ro`, `kill_not_wo`) |
| CL5 | F, B | `clean(y);` `// rule: RemoveMark(markT, arg(0).<any>)` (reach `BELOW`) | `y.[any](markT)` or `y.*(markT)` (TAINT) | `y.$(markT)` in the layer | same, no kind | CURRENT |
| CL6 | F, B | `clean(y);` `// rule: RemoveMark(markT, arg(0))` | `y.[any](markT)` | `y.[any](markT)` D | `y.[rw-any]` | CHANGED, CS3 (`root_clean_rw`) |
| CL7 | F, B | the same code | `y.*(markT)` D | `y.[any](markT)` D | `y.[rw-any]` | CHANGED, CS3 (`root_clean_rw`) |
| CL8 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` | `y.$` (mark `*`, a `$` start) | `y.$` + the residual `y.f.[any]` D (`wholeFlowClean` `Reference.kt:479-480`) | the residual `y.f.[rw-any]` | CHANGED (`empty_conn_rw`: no location below `y.f` is the premise root) |
| CL9 | F | the same code | `y.[any-taint]/excl` N | `y.[any-taint]/(excl ∪ {f})` N + the chain `y.f.[any-taint]/{[*]}` N | same | CURRENT (no `[any]`) |

A FLOW fact with a selected-mark cleaner gets a mark exclusion (`*∖markT`) and keeps its tail (`cleanResRaw`
`Reference.kt:446-449`): no `[any]` is made.

## 12. Transports: hand-off, records, programs, views

Blurb: every transport carries the kind as a payload; across directions the reader sees `reverse(kind)`; a key or a
premise has no kind.

| # | Transport | Dir | CURRENT | NEW | Reason | Lean |
| --- | --- | --- | --- | --- | --- | --- |
| H1 | restriction | F, B | §8 | `ro` kept; `wo → rw` above the exit | `ro_narrow`; `sub_read_not_wo` | `restrict_ro_kept` |
| H2 | store, prepared output programs (the caller-side compiled rows) | F, B | rows | the kind of each `[any]` leaf as a payload | the same relation | `transport_sound` (same direction: identity) |
| H3 | saved records (R1 N singleton records) | F, B | no `[any]` | nothing to carry | N rows have no `[any]` (W6 layer law) | — |
| H4 | hand-off F → B (F77: D rows and multi-premise rows) | F → B | handed off as `dst.[any]` | the row keeps its kind; the B reader sees `reverse(kind)` | reversal | `transport_sound`, `handoff_forget` |
| H5 | hand-off B → F | B → F | entry `src.[any]` | the row keeps its kind; the F reader sees `reverse(kind)` | reversal | `transport_sound`, `transport_round_trip` |
| H6 | demand entries, C5 keys, guidance patterns | F, B | patterns | no kind | a premise or a key is the reference of a kind (NK1) | definition |
| H7 | record views (an F record read in B) | F → B | `p.[any]` D | `wo` (RV1, RV2, RV3) | reversal of the record claim | `must_view_wo` |
| H8 | F77 selection, HZ1, H1S1 | F, B | read the row | read `forget` | — | `handoff_forget` |
| H9 | a firing key-rule row (§9) | F | the caller D reply, its D witness and the downstream D work | the produced N fact and its downstream N work instead | the key rule | `key_rule_count` (DV-N, §19) |

A kind is set to `rw` only where the meaning fails (§2.5, §5, §8, §11). If the hand-off merges rows of one key, the kinds
join (§2.4). The key rule does not remove callee rows: the callee D row (H4) stays and is handed off as now.

# Part B. Analysis

## 13. R0 and the produced fact

### 13.1 R0 per operation

| Operation | Dir | Results (`forget`) | Counts | Layer change | PROVED |
| --- | --- | --- | --- | --- | --- |
| transfer (§4) | F, B | equal | equal | none | `step_forget` |
| calls (§5) | F, B | equal | equal | none | `step_forget` |
| emission (§6) | F, B | equal | equal | none | `emission_forget` |
| storage, cover (§7) | F, B | equal | equal (DV1: one more delivery of a row) | none | `insert_forget`, `insert_count`, `changes_le_one` |
| demand intersection (§8) | F, B | equal | equal | none | `restrict_forget` |
| application, key rule (§9) | F | one D reply replaced by one N fact at the same path | equal | subsumed (§13.2) or DV-N | `key_rule_count`, `key_rule_paths`, `key_rule_subsumed`; vector `key_rule_layer_change` |
| cut (§10), cleaners (§11) | F, B | equal | equal | none | `step_forget` |
| transports (§12) | F, B | equal | equal | none, except H9 | `handoff_forget`, `transport_sound` |

The kind is a payload outside equality, hash, `FlowGroup` and hand-off keys; the key rule is its only reader.

### 13.2 When the produced fact is already there

Blurb: the produced fact is subsumed when the must start of the same added fact (§6, rows I1-I3) has a covering N result
at the caller; then the store is the CURRENT store without the D reply. Otherwise the layer changes (DV-N). This is an
analysis: no rule reads the must start.

```
mustStart   := C2(entry, addedFact)                 -- §6; only at or above the entry (must_start_at_or_above)
subsumed    :⇔ the caller has an N result cover.[any-taint]/e of mustStart with
               cover ≼ callerDst ∧ (cover = callerDst → e = ∅) ∧ first(callerDst − cover) ∉ e    -- Covers; subsumes, Reference.kt:587
order       := where mustStart contains the premise instance, the added fact does too, so the rule fires
               (produce_where_must_start_covers); every row that the must start covers is ro (covered_ro_kind_ro)
```

| # | Case | Must start of the added fact | Covering N result | Store | PROVED / ASSUMED |
| --- | --- | --- | --- | --- | --- |
| SB1 | added fact at or above the entry; STAR start at the entry; every step on the row path keeps `[any-taint]/∅` in the must start (no D row, no nested callee without its own must start, no write keep or cleaner: those give `rw`, `write_keep_vector`, `cleaner_vector`) | `x.entryPath.[any-taint]/∅` (at: the rule needs `actualExcl ⊆ ∅`; above: `must_start_above_empty`) | `callerDst.[any-taint]/∅` | subsumed: only the D reply goes | `view_run`, `ro_run_must_start_normal`, `covers_same`, `key_rule_subsumed` |
| SB2 | as SB1, the STAR start lies below the entry (the first field below it) | at the entry, `first(starPath − entryPath) ∉ mustExcl` | `cover.[any-taint]/e`, `cover ≼ callerDst` | subsumed | `ro_run_cover_must_start` with A1 ASSUMED |
| SB3 | SB1 or SB2, the row restricted at a `$`, `[any]` or `*/∅` exit, or below the exit | the restricted must-start result keeps `/∅` | as SB1 | subsumed | `restrict_must_start_empty` |
| DV-N1 | the added fact is below the entry: C2 gives the STAR start at the first field below the entry and no must start (§6 I5); the added fact is at that start | none (`must_start_below_none`) | none | DV-N | E16 |
| DV-N2 | the row at a concrete-mark exit `*/exitExcl` (§9 K9) | `/exitExcl` there | `callerDst.[any-taint]/exitExcl` does not cover `/∅` | DV-N | `restrict_star_exclusion` |
| DV-N3 | a D row on the row path (code: n/a found in F FLOW, §2.6) | D there | none | DV-N | `demand_row_not_covered` |
| DV-N4 | a nested call on the row path whose callee has no must start of the same added fact (the nested added fact lies below the nested entry) | D there | none | DV-N | `callee_without_must_start_not_covered` |
| DV-N5 | SB2 when A1 fails | — | none | DV-N | (B6) |

A1 (ASSUMED, analysis only): for a must start above the STAR premise, restricted to the locations below `starPath`, the
must start has a covering N result at every point where the must start `starPath.[any-taint]/∅` has `[any-taint]/∅`
(`SubInstance`).

| A1 item | Content |
| --- | --- |
| why it should hold | an exclusion constrains only the first accessor below a path (W8 of ap.md, `ExclusionSet.admits`); a must fact above an edge gives `to.[any-taint]/edgeExcl` (`above`, ap.md §4.1), which covers the result of a deeper must fact below the same edge; cleaners give a chain (`wholeFlowClean`); `restrictConclusionOnly` and `subsumes` (`Reference.kt:587-597`) are monotone in cover |
| not checked | strong writes and cleaners inside the sub-instance (the keep edges of a deep write); the field-limit cut |
| if it fails | the case moves from SB2 to DV-N5; no rule depends on A1 |

The analysis kinds (`stepCovered` in the Lean model) are the round-2 kinds: `rw` wherever the must start can lose the
covering result. They are below the NEW kinds (`covered_step_le`, `covered_run_le`). With them as the engine kinds and a
condition "the added fact is at or above the entry", every produced fact would be subsumed: this is option U-K9' (b).

## 14. V1 and V2

Blurb: the two prototype defects and their status in this design.

| Item | Code (`proto/ro-any-20261201`, VERIFIED) | Data (MEASURED) | Status in NEW | PROVED |
| --- | --- | --- | --- | --- |
| V1 store split | `Groups.kt:28,40`: the group key has `ro` (`it.ro == pending.ro`); `Groups.kt:186-189` `anyCovers`: `val need = t.ro ?: return true; val have = stored.ro ?: return false` (plain never covers ro) | Stirling-PDF b11: +117 rows, +85 kept rows | closed: one row per position, conservative join (§7) | `insert_forget`, `insert_count`; vectors `proto_store_grows`, `proto_store_order_dependent` |
| V2 extra MUST facts | `EdgeApplication.kt:64` (`roEdge`); `:101-102` (above: `if (keyRule && roEdge != null && layer == Layer.NORMAL) results.flow(…, Tail.ANY_TAINT)`); `:147` (at the premise: `if (keyRule) { results.flow(…, Tail.ANY_TAINT) … }`): the produce form with no instance condition | the rule fires in run 1 (582 times on OWASP); Conductor run 7 ×3.3, b7 rows +16 %, b6 +14 %, 47,143 key N results | partly closed: run 1 (out of scope, §9), an added fact below the STAR premise (K5) and an excluded first accessor (K4) do not fire; the rest is DV-N (§13.2, U-K9') | `instance_covers_sound`, `e12_no_produce`, `excluded_first_no_produce`; vector `key_rule_layer_change` |

Step 1 of the prototype = the produce form without the instance condition and with the V1 store split. The split of the
Conductor cost between V1, the V2 makers now closed, and DV-N is not measured (B4, B9). The Conductor attribution to V2 is
INFERENCE.

## 15. Must-record normalization (U-RO2)

Blurb: the user rule "normalize `x.[any-taint] → y.[any-taint]` FLOW to `x.* → y.[ro-any]`"; two proposals.

```
MustRec(fromExcl, toExcl, conn) ⇔ ro from Inst(fromExcl) to Inst(toExcl)          -- mustRec_iff_ro
MustRec(∅, ∅, conn) ⇔ the row src.*/∅ → dst.[ro-any]                               -- normalized_record_key
```

| Proposal | Record layer and hand-off | Effect | R0 | Decision |
| --- | --- | --- | --- | --- |
| N0 (recommended) | N record, persisted by R1, not handed off (as now) | none; the theorem is the meaning of the record; its B view is `wo` (RV1); a saved record result at the caller covers a produced fact by `subsumes` like any N result (§13.2) | exact | U-K3 |
| N2 (user text) | stored as `x.* → y.[ro-any]`; W6 makes it D, so F77 hands it off; R1 does not persist it; C2 emits a STAR start instead of a must start | no must starts for FLOW must added facts | fails, see below | U-K3 |

The round-2 proposal N1 (a saved record accepted as a cover by the key rule) is gone: the produce form reads no record.

| # | N2 failure | Vector |
| --- | --- | --- |
| N2a | `toExcl ≠ ∅`: a write after a read; the must start gives `[any-taint]/{f}` N, the STAR start `rw`: N → D | `n2_loses_normal_exclusion` |
| N2b | two derivations at one position, one `ro` and one `rw`: the join is `rw`; CURRENT has the N result of the `ro` derivation | `n2_join_loses_disjunction` |
| N2c | a STAR start has facts that the must start does not have (a read of an excluded accessor) | `n2_star_run_extra_fact` |
| N2d | the normalized row is D: new demand rows at the hand-off | (layer law W6) |
| N2e | R1 keeps N singleton records; the D row is not kept: SA1 loses its saved cover | (R1) |

## 16. Exclusions

| Item | Rule | Label |
| --- | --- | --- |
| premise exclusion | `ro` and `wo` are relative to `Inst(premiseExcl)`; `premiseExcl = ∅` for FLOW STAR starts (W8) | NEW |
| STAR fact exclusion | `factExcl ⊇ premiseExcl`; a read checks `first ∉ factExcl` (P1); a cut is `wo` only if `factExcl ⊆ premiseExcl` (X1) | NEW |
| added-fact exclusion | the key rule: at the premise `actualExcl ⊆ premiseExcl`; above it `first(starPath − actualPath) ∉ actualExcl` (§9) | NEW |
| added fact above the entry | C2: the must start `/∅` if `first(entryPath − actualPath) ∉ actualExcl`, else none | CURRENT (C2) |
| caller fact at a call | `ro` needs `callerExcl ⊆ rowExcl` (CA1); `wo` needs `callerExcl ⊆ premiseExcl` and `rowExcl ⊆ premiseExcl` (CA7) | NEW |
| record `fromExcl`, `toExcl` | a record is `ro` from `Inst(fromExcl)` to `Inst(toExcl)`; a record view is `wo` for every pair (RV1) | NEW |
| exit `*/exitExcl`, `exitExcl ≠ ∅` (concrete mark) | the kind is kept; the key rule does not read the exit (§8, §9 K9) | CHANGED |
| edge exclusion, write keep, cleaner below | the value becomes `rw` (P2, PG1, CS1, CS2) | CHANGED |

## 17. Principal examples

Blurb: one method each; caller `r = m(a)`; entry `x.[any]` (`∅`, `*`) unless stated. The CURRENT column lists every
result at the caller, the results of the must start of the added fact among them.

**E1. `y = x.f` under `x.*`.** `m(x) { y = x.f; return y; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.*/∅` row | `x.* → ret.[any]` D | `x.* → ret.[ro-any]` D (P1) |
| the must start `x.[any-taint]/∅` of the added fact `a.[any-taint]/∅`: its row | `→ ret.[any-taint]/∅` N | same |
| added fact `a.[any-taint]/∅` | `r.[any-taint]/∅` N (must start) + `r.[any]` D (STAR row) | `r.[any-taint]/∅` N (must start) and the produced `r.[any-taint]/∅` N (K1): one fact in the store (SB1) |
| added fact `a.[any-taint]/{g}` | `r.[any-taint]/∅` N + `r.[any]` D | `r.[any-taint]/∅` N + `r.[rw-any]` D (K2) |
| added fact `a.[any-taint]/{f}` | `r.[any]` D (the must start `x.[any-taint]/{f}` has no row) | `r.[rw-any]` D (K2: `{f} ⊄ ∅`) |
| added fact `a.f.[any-taint]/∅` (below the entry) | C2: STAR start `x.f.*` + `x.$`; row `x.f.* → ret.*/∅` N gives `r.[any-taint]/∅` N (K11); `x.* → ret.[any]` by overlap gives `r.[any]` D | same; the overlap reply is `r.[rw-any]` D (K5) |

**E2. `y.f.g.h = x` at field limit 1.** `m(x, y) { y.f.g.h = x; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.*/∅` | `y.f.g.h.*/∅` → cut → row `x.* → y.f.[any]` D | row `x.* → y.f.[wo-any]` D (X1: `∅ ⊆ ∅`) |
| the must start of the added fact | `y.f.g.h.[any-taint]` → cut → `y.f.[any]` D | `y.f.[rw-any]` D (X4) |
| added fact `a.[any-taint]/∅` | `b.f.[any]` D | `b.f.[rw-any]` D (K8: `wo` is not read) |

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
| the must start of the added fact | `y.[any-taint]/∅` → `y.[any-taint]/{g}` N | same |
| added fact `a.[any-taint]/∅` | `r.[any-taint]/{g}` N + `r.[any]` D | `r.[any-taint]/{g}` N + `r.[rw-any]` D (no produce) |
| if `ro` were kept (wrong) | — | the produced `r.[any-taint]/∅` N claims `r.g`, which holds `c` (`kill_not_ro`, `write_keep_vector`) |

**E11. A cleaner below an `ro` value.** `m(x) { y = x.f; clean(y.g); return y; }` (all marks)

| Step | CURRENT | NEW |
| --- | --- | --- |
| `y = x.f` | `y.[any]` D | `y.[ro-any]` |
| cleaner at `y.g` | `y.[any]` D kept whole (`wholeFlowClean`) | `y.[rw-any]` (CL3, `cleaner_vector`) |
| the must start of the added fact | `y.[any-taint]/{g}` N | same |
| added fact `a.[any-taint]/∅` | `r.[any-taint]/{g}` N + `r.[any]` D | `r.[any-taint]/{g}` N + `r.[rw-any]` D |

**E12. An added fact with an exclusion.** `m1(x) { return x.f; }`, `m2(x) { return x.g; }`; added fact
`a.[any-taint]/{g}` at both calls.

| Step | CURRENT | round 1 | NEW |
| --- | --- | --- | --- |
| `m1` row | `x.* → ret.[any]` D | `ret.[ro-any](firstOf{f})` | `ret.[ro-any]` |
| `m2` row | `x.* → ret.[any]` D | `ret.[ro-any](firstOf{g})` | `ret.[ro-any]` |
| the must start `x.[any-taint]/{g}` | `m1`: `ret.[any-taint]/∅` N; `m2`: no row | same | same |
| `r1 = m1(a)` | `r1.[any-taint]/∅` N + `r1.[any]` D | N only | N + `r1.[rw-any]` D (K2, Q1) |
| `r2 = m2(a)` | `r2.[any]` D | D | `r2.[rw-any]` D |

**E13. An added fact above the STAR premise.** `m2(x) { y = x.f.g; return y; }`; entry `x.[any]`; an added fact
`b.f.[any-taint]` at another call makes the STAR start `x.f.*/∅` (§6 I5); now the added fact `a.[any-taint]/excl` at the
entry.

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.f.*` row | `x.f.* → ret.[any]` D | `ret.[ro-any]` |
| the must start of the added fact (C2) | `x.[any-taint]/excl`, row `→ ret.[any-taint]/∅` N | same |
| added fact `a.[any-taint]/excl`, `f ∉ excl` | `r.[any-taint]/∅` N + `r.[any]` D (overlap) | `r.[any-taint]/∅` N; the produced fact (K3) is subsumed (SB2) |
| added fact `a.[any-taint]/{f}` | none from `x.f.*`: the added fact does not overlap it | same (K4) |

**E16. A layer change (DV-N1).** `m2(x) { y = x.f.g; return y; }`; entry `x.[any]`; only one call `s = m2(b)` with the
added fact `b.f.[any-taint]/∅` (below the entry); then `sink(s)`.

| Step | CURRENT | NEW |
| --- | --- | --- |
| C2 | STAR start `x.f.*/∅` + `x.$`; no must start | same |
| row | `x.f.* → ret.[any]` D | `x.f.* → ret.[ro-any]` D |
| `s = m2(b)` | `s.[any]` D | `s.[any-taint]/∅` N (K1 form at `x.f`): no covering N result, DV-N1 |
| a later call `k(s)`, entry `x.[any]` of `k` | C2: an `[any]` added fact at the entry gives the STAR start `x.*/∅` | a must added fact at the entry gives the must start `x.[any-taint]/∅` |
| `sink(s)` | reached in D (the backward run must confirm it) | reached in N: a report change (INFERENCE) |

**E14. Backward: the `*` promotion and the cut.** `m(x, y) { y.f = x; z = y.f.g.h; }`; B starts at the exit of `m`
(limit 1).

| Step | CURRENT | NEW |
| --- | --- | --- |
| B start `y.*/∅`, statement `y.f = x` (reversed `y.f.* → x.*`) | `x.[any]` D + `y.*/{f}` N | `x.[ro-any]` (P1, BR1): every location of `x` flows into `y.f·rest` |
| B start `z.*/∅`, statement `z = y.f.g.h` (reversed `z.* → y.f.g.h.*`), cut | `y.f.g.h.*` → `y.f.[any]` D | `y.f.[wo-any]` (X1): every location of `z` comes from below `y.f` |
| reader | none | none (no key rule in B; §2.7) |

**E15. A record view (RV1).** The forward must record `p.[any-taint]/∅ → g.[any-taint]/∅` (E6) is read in B.

| Step | CURRENT | NEW |
| --- | --- | --- |
| forward record | N, persisted (R1) | same; its claim is `ro` (`mustRec_iff_ro`) |
| B view | `g.* → p.[any]` D | `g.* → p.[wo-any]` (`must_view_wo`) |
| hand-off of the B row back to F | entry `p.[any]` | the row keeps `wo`; an F reader sees `ro` (`transport_round_trip`); the entry has no kind |

## 18. Project examples

**E5. OWASP `Test#doSomething`, `String(byte[])` read at the MUST offer** (o1 record §1 and §6.5, VERIFIED for
CURRENT). Caller start `var(7).[any-taint]` N (block 6 of `BenchmarkTest01446#doPost` and 4 more servlets); added fact
`arg(1).[any-taint]/∅` N at `doSomething(request, param)`; entry `arg(1).[any]`.

| Item | CURRENT | NEW |
| --- | --- | --- |
| the must start of the added fact (C2, at the entry) | `arg(1).[any-taint]/∅`; it gives the N reply `ret.[any-taint]` (VERIFIED) | same |
| finer STAR start `arg(1).String#bytes.*/∅` | made by a covered finer added fact (§6.5) | same; same demand: INFERENCE (C2 below case of the entry `arg(1).[any]`) |
| its row | `→ ret.[any]` D (G-a) | `→ ret.[ro-any]`: `new String(bytes)` reads only elements (prototype census ro{11}, MEASURED) |
| replies at the offer | N `ret.[any-taint]` + D `ret.[any]` by overlap | N only: the produced fact (K3: `String#bytes ∉ ∅`) is subsumed (SB2) |
| D witness, `TARGET => var(7).MAY`, G-c rows | made in each run pair; period 2 to the run limit 11 | not made (INFERENCE) |
| prototype step 1 (MEASURED) | — | ends at run 7 (2 of 2 launches); SARIF equal (2,633); 50 routes lost (U-RO1) |

**E6. Must-record normalization at O1 step 3.** The saved FLOW must records of `doSomething` have
`fromExcl = toExcl = ∅` (census, MEASURED: all on OWASP, 68 % on Stirling-PDF, 61 % on Conductor).

| Proposal | Record | Caller at the non-ZERO premise `var(7).[any-taint]` |
| --- | --- | --- |
| CURRENT | N, persisted (R1), not handed off | N reply + D reply; SA1 does not act (D2) |
| N0 | same; `mustRec_iff_ro`: record ⇔ `src.* → dst.[ro-any]` | the key rule replaces the D reply where the row is `ro` and the added fact covers its premise instance; the record result covers the produced fact |
| N2 | D row `src.* → dst.[ro-any]`, handed off, not persisted | §15 failures |

**E7. Stirling-PDF R_s / R_d at `EmlParser$EmailAttachment#getFilename()`** (offered `<this>.filename.MUST/xss`).

| Row | CURRENT | NEW (N0) | N2 |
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
| STAR start `arg0.f.*` (first field below the entry, made at call 1): read branch | `arg0.f.* → ret.[any]` D | `ret.[ro-any]` |
| call 1, added fact `arg0.f.[any-taint]` (below the entry) | D from `arg0.*` (overlap) and from `arg0.f.*` | `arg0.*`: `rw` D stays (K5); `arg0.f.*`: produced N (DV-N1) |
| call 2, added fact `local1.[any-taint]/∅` at `arg0` | the must start `arg0.[any-taint]/∅`: N + D from both rows | N only: both produced facts subsumed (SB1, SB2) |
| end run | 9 (MEASURED) | prototype 7 (MEASURED, no instance condition); NEW unknown (B3) |

**E9. O1 fixture `arrayLoopDoSome2`** (census, MEASURED on the prototype: 9 D replies per forward run).

| Row | CURRENT | NEW |
| --- | --- | --- |
| `arg(0).b.* → ret.[any]` (read), added fact `arg(0).[any-taint]` above `arg(0).b` | D | `ro`; produced if `b` is not excluded (K3); subsumed if the must start `arg(0).b.[any-taint]` or `arg(0).[any-taint]` of the same demand covers it (the census has the row of `arg(0).b.[any-taint]`, VERIFIED; same demand INFERENCE) |
| `ret.a.[any]`, `ret.a.b.[any]`, `ret.b.[any]` under `arg(0).b.b.*` | D (writes `r.a = p`, limit cuts) | `wo` (CT1) or `rw` (TR7, TR10) |
| `arg(0).b.[any-taint] → ret.a.[any]` | D | `rw` (CT7: a cut of `[any-taint]`, INFERENCE) |
| end | POLICY run 13 | POLICY run 13 (prototype MEASURED; NEW INFERENCE) |

**E10. Conductor `replace ↔ replaceList` (L1).**

| Item | CURRENT | NEW |
| --- | --- | --- |
| loop rows over `Object` values | `[any]` D, breadth in plain rows | `rw`: not `ro` (census) |
| key-rule sites, run 7 | — | 1,281 of 24,084 D applications (prototype, MEASURED) |
| new MUST facts | — | prototype (with V1, no instance condition): b7 +16 %, run 7 23 s → 1 m 16 s; NEW: DV-N facts and the must starts after them (unknown, B4) |
| run-8 timeout (breadth) | yes | yes |

## 19. Deviations from R0

| # | Deviation | Size | Decision |
| --- | --- | --- | --- |
| DV1 | Kind decay (conservative join): when a join lowers a stored `ro` row to `rw` (ST2), the row is delivered again to the callers that applied it; there the key rule no longer fires, so they get the D reply that CURRENT made at the first delivery. The produced fact of the first delivery stays (it is sound on its derivation; a fact is not removed), so such a caller has one fact more than CURRENT: the produced N fact and the D reply. No new edge, start or demand row. | at most one re-delivery per row (`changes_le_one`), so at most one extra fact per row and caller; `wo → rw` needs none | U-K1 DECIDED |
| DV-N | Layer change: a produced fact that no N result of the must start of the same added fact covers (§13.2 DV-N1 to DV-N5) | see below | U-K9' |
| DV3 | Memory: one kind field per `[any]` leaf, both directions | bytes, not counts | none |
| N2 | §15 N2a-N2e | — | U-K3 |

DV-N in detail:

| Item | Content |
| --- | --- |
| what | the caller gets the N fact `callerDst.[any-taint]/∅` where CURRENT has only the D fact `callerDst.[any]` |
| cases | DV-N1 (added fact below the entry, E16, E8 call 1), DV-N2 (concrete-mark exit), DV-N3 (D row, no code form found), DV-N4 (nested callee without its own must start), DV-N5 (A1 fails) |
| effects | N propagation instead of D after the caller; at the next calls C2 emits must starts (at or above) instead of STAR starts; sinks reached in N, not in D: confirmed instead of provisional findings (a report change); less demand: no D reply, D witness, `DemandTarget` row or hand-off row for it; routes reached only in D go (U-RO1) |
| soundness | `key_produce_sound`: the produced fact holds on the flows; the D layers on the row path in a restricted F FLOW run are demand only (§2.6); so a report change is a precision gain, not an unsound finding |
| gate | "no unverified precision gain" forbids report changes; DV-N needs the user decision U-K9' |
| measured | prototype step 1 = the produce form without the instance condition (it also fired in run 1 and for an added fact below the STAR premise) and with the V1 store split: Conductor run 7 ×3.3 (23 s → 1 m 16 s), b7 rows +16 %; OWASP ends at run 7, SARIF equal, 50 routes lost; the split between V1, the closed V2 makers and DV-N is not measured (B4, B9) |

## 20. Overlap with landed rules

No removal is proposed. Each line is a user decision (U-K6).

| Rule | What it does | Overlap with the key rule | Proposal |
| --- | --- | --- | --- |
| SA1 | drops D replies covered by saved-record results at a ZERO caller premise, per leaf | both act on a caller D reply; SA1 drops it, the key rule replaces it by an N fact for `ro` rows; prototype: disjoint replies (MEASURED) | keep both; SA1 first (landed) |
| SA2 / SA4 | block form of SA | none: the key rule acts at a call | keep |
| SA3 | cover set | the produced fact is an N result; a covering result in the set subsumes it | keep |
| SA7 | identity order | the key rule is order-free (`fold_perm`), except DV1 timing | keep |
| HZ1 | at the hand-off, leaves out non-ZERO D rows covered by same-premise N rows | sees fewer caller D rows; callee rows unchanged (H4) | keep |
| H1S1 | lane normalization of TAINT hand-off rows | reads `forget` | keep |
| D2 | SA on ZERO only | the key rule acts at non-ZERO premises too, only for `ro` rows: the kind proves the taint at the row, with no look-up of results | keep D2 |

## 21. User decisions

**DECIDED 2 Dec 2026.**

| # | Decision | Consequence in this spec |
| --- | --- | --- |
| U-K1 | (a) conservative join + re-delivery | lattice `ro, wo < rw`; at most one kind change per row; re-delivery only on `ro → rw` (§2.4, DV1) |
| U-K4 | keep `wo` in the implementation | computed, carried, reversed (§2.7); no reader yet |
| round 2 (1) | no requirement `req` | premise-instance meaning (§2.1); loss Q1, Q5 (§3) |
| round 2 (2) | kinds by the `*` promotion policy, no kind by place | kind sources (§2.5), F and B rows in every table |
| R3-1, R3-3 | code samples with facts before and after; TR12 as an example | §2.5, §4 TR12, §5 CA13 |
| R3-4 | avoid `rw` where a kind is sound; no new flags | the maximal sound kind (§2.5); the key rule in the produce form (§9); the round-2 U-K9 (a `twinCovered` bit) is withdrawn |
| R3-5 | no new entity for the MUST added fact in the initial emission | §6 shows C2 as now; §9 reads only the added fact and the row; §13.2 is the analysis |

**Open.**

| # | Question | Options (first = recommended) |
| --- | --- | --- |
| U-K9' | Accept DV-N? (§19) | (a) accept: the produce form as specified; report changes are allowed when sound (`key_produce_sound`); measure B9 first; (b) do not accept: every produced fact must be subsumed; without a flag this needs the conservative kinds (`stepCovered`: `rw` after a D row, at every nested `[any]` call row, at a concrete-mark exit) and a key-rule condition "the added fact is at or above the entry"; this contradicts R3-4 ("avoid rw") |
| U-K3 | Normalization (U-RO2) | (a) N0 (theorem only); (b) N2 (user text; fails R0: N2a-N2e) |
| U-K5 | `ro` with a target exclusion (keep `ro` through writes and cleaners below) | (a) not now; (b) new kind `ro/toExcl`, new proofs needed |
| U-K6 | Overlap with SA/HZ/H1S/D2 (§20) | (a) keep all, no change; (b) other |
| U-K7 | The identity of an `[any]` premise start (S1) is `ro` and `wo` | (a) store `ro` (no reader of `wo` there); (b) a fourth kind `id` below `ro` and `wo` |
| U-K8 | The loss Q1, Q5 (§3) | (a) accept: NEW = CURRENT there; (b) a second payload `firstOf` (the round-1 `req`) only for the key rule: a new payload, against R3-4; (c) C2 emits STAR starts with the exclusion of the added fact (new starts: fails R0.count) |
| U-RO1 | Route criterion for DV-N | (a) every reached sink stays reached (reports equal or a sound precision gain under U-K9' (a)); (b) all CURRENT routes stay |
| U-RO4 | O1 fixture is wo/rw-fed (E9) | (a) keep it as the O1 case and add a reduction of E5; (b) replace it |

**Proposals for new readers (not in the core rules).**

| # | Proposal | What it reads | R0 status |
| --- | --- | --- | --- |
| P-K1 | a backward key rule | a B `ro` row and a B must fact | not applicable: B runs have no `[any-taint]` facts (ap.md) |
| P-K2 | a reversed `ro` at the hand-off (an F `wo` row read in B, or a B `wo` view read in F) | `reverse(wo) = ro` | no must reader in either direction; a rule that emits must starts from `ro` entries makes new starts: fails R0.count |
| P-K3 | HZ1 with kinds: leave out `ro` D rows at the hand-off when the key rule fires for them at every caller | the row kind and the instance condition | R0.count holds (fewer rows); results can change as DV-N: needs U-RO1 |

## 22. Lean model

`spec/lean/ApSpec/AnyKinds.lean`, 127 theorems (round 2: 108), constructive (`#print axioms`: none, `propext`,
`Quot.sound`). The file sections follow the spec: §6 is the step machine (NEW kinds, then the must-start view as an
analysis), §7 the must start and the instance condition, §8 the restriction, §9 the key rule.

| Group | Theorems |
| --- | --- |
| meaning | `rw_holds`, `mustRec_iff_ro`, `key_claim` |
| reversal | `reverse_ro_iff`, `reverse_wo_iff`, `Kind.reverse_sound`, `Kind.reverse_complete`, `Kind.reverse_reverse`, `Kind.reverse_join`, `flip_flip`, `wo_widen`, `ro_narrow` |
| lattice, re-delivery | `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_rw`, `Kind.join_holds_left`, `Kind.join_holds_right`, `Kind.join_change_rw`, `changes_rw`, `changes_le_one`, `join_swap`, `fold_perm`, `fold_ro_iff` |
| kind sources | `promotion_ro`, `sub_read_ro`, `move_keeps`, `cut_star_wo`, `cut_keeps_wo`, `start_identity`, `exact_start_wo`, `call_ro`, `call_wo`, `cover_at`, `cover_above`, `cover_may`, `into_at`, `into_below`, `must_view_wo` |
| kind-source vectors | `promotion_edge_exclusion_not_ro`, `promotion_edge_exclusion_not_wo`, `demand_star_read_not_ro`, `demand_star_read_not_wo`, `exact_target_not_ro`, `exact_target_not_wo`, `exact_start_not_ro`, `sub_read_not_wo`, `sub_read_cut_not_ro`, `kill_not_ro`, `kill_not_wo`, `cut_not_ro`, `cut_star_exclusion_not_wo`, `empty_conn_rw`, `root_clean_rw`, `field_move_rw` |
| key claim, lost precision | `key_sound_at`, `key_sound_above`, `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_cover`, `c1_lost_precision`, `c1_needs_cover` |
| sets and paths | `sub_refl`, `sub_trans`, `sub_nil`, `sub_append`, `inst_mono`, `admits_cons`, `admits_nil_path`, `subsetB_sub`, `sub_subsetB`, `not_mem_nil_nat`, `drop_self`, `prefixB_refl`, `prefixB_append`, `append_cons_ne` |
| NEW transfer (step machine) | `step_forget`, `demand_row_keeps`, `cut_star_kinds` |
| must start, instance condition | `must_start_at`, `must_start_above_empty`, `must_start_at_or_above`, `must_start_below_none`, `instance_covers_sound`, `key_produce_sound`, `e12_no_produce`, `above_ignores_premise`, `excluded_first_no_produce` |
| key rule | `covers_same`, `key_rule_count`, `key_rule_paths`, `key_rule_subsumed`, `key_rule_layer_change`, `drop_form_uncovered` |
| demand intersection | `restrict_forget`, `restrict_ro_kept`, `restrict_must_start_empty`, `restrict_star_exclusion` |
| analysis lemmas (§13.2) | `view_start`, `view_step`, `view_run`, `ro_run_must_start_normal`, `coveredCallAt_d`, `stepCovered_may_rw`, `kindLe_ite`, `kindLe_ite2`, `covered_step_le`, `covered_run_le`, `covered_ro_kind_ro`, `produce_where_must_start_covers`, `ro_run_cover_must_start` |
| analysis vectors (DV-N) | `write_keep_vector`, `cleaner_vector`, `demand_row_not_covered`, `callee_without_must_start_not_covered` |
| store | `insert_forget`, `insert_count`, `proto_store_grows`, `proto_store_order_dependent` |
| transports, hand-off, emission | `transport_sound`, `transport_round_trip`, `handoff_forget`, `emission_forget` |
| normalization | `normalized_record_key`, `n2_loses_normal_exclusion`, `n2_join_loses_disjunction`, `n2_star_run_extra_fact` |

Delta from round 2: 23 removed, 42 added (net +19).

| Round-2 name | Round-3 name or reason |
| --- | --- |
| `key_sound_T1`, `key_sound_T1c` | `key_sound_at`, `key_sound_above` |
| `twin_at`, `twin_above_empty`, `twin_at_or_above`, `twin_below_none` | `must_start_at`, `must_start_above_empty`, `must_start_at_or_above`, `must_start_below_none` |
| `twin_covers_instance` | `instance_covers_sound` (the condition reads the added fact) |
| `ro_run_twin_normal`, `ro_run_cover_twin` | `ro_run_must_start_normal`, `ro_run_cover_must_start` (analysis) |
| `e12_no_fire`, `t1c_ignores_premise`, `cover_excluded_none` | `e12_no_produce`, `above_ignores_premise`, `excluded_first_no_produce` |
| `callee_without_twin_vector`, `demand_row_vector` | `callee_without_must_start_not_covered`, `demand_row_not_covered` (DV-N vectors) |
| `restrict_guard_twin`, `restrict_star_needs_guard` | `restrict_must_start_empty`, `restrict_star_exclusion` (no exit guard) |
| `key_rule_R0`, `key_rule_covered` | `key_rule_count` + `key_rule_paths`, `key_rule_subsumed` |
| `drop_without_twin_uncovered` | `drop_form_uncovered` (the rejected drop form) |
| `callAt_d` | `coveredCallAt_d` (analysis) |
| `key_rule_fewer_demand` | removed: the produce form keeps the count |
| `key_sound` | removed: `key_produce_sound` covers both positions |
| `unguarded_key_adds_fact` | removed: the V2 vector is `key_rule_layer_change` |

Added without a round-2 predecessor: the vectors `promotion_edge_exclusion_not_wo`, `demand_star_read_not_wo`,
`exact_target_not_wo`, `empty_conn_rw`, `root_clean_rw`, `field_move_rw`, `sub_read_cut_not_ro`, `exact_start_not_ro`;
the site `exact_start_wo`; `demand_row_keeps`, `key_produce_sound`, `produce_where_must_start_covers`,
`covered_step_le`, `covered_run_le`, `covered_ro_kind_ro`, `stepCovered_may_rw`, `kindLe_ite`, `kindLe_ite2`,
`prefixB_append`, `append_cons_ne`.

Model differences:

| # | Model | Engine |
| --- | --- | --- |
| M1 | one premise instance; one target position per row | access trees, many leaves |
| M2 | a callee row stands for a callee whose rows follow this model; `calleeMustStart` is read only by the analysis | induction on the call depth, not mechanized |
| M3 | marks and mark exclusions are not modeled; a cleaner is a cut of the connection below one accessor (`killConn`) | both runs carry the same marks; CL6, CL7 and W4 are `rw` for this reason |
| M4 | a cleaner and a cut keep only the `[any]` residual | the STAR and `[any-taint]` parts follow ap.md §4.4, §4.7 |
| M5 | exclusion lists stand for sets (`Sub`, `subsetB`) | `ExclusionSet` |
| M6 | the store cover relation is abstract (reflexive) | `FlowGroup` `subsumes` |
| M7 | A1 is a hypothesis of the analysis (`SubInstance`) | ASSUMED (§13.2) |
| M8 | the key rule model: rows and results at caller paths; `instanceCovers` is the condition; `Covers` follows `subsumes` | the composition at the caller maps rows by the call |
| M9 | regions are path sets without types: a `$` edge target is `rw` (`exact_target_not_ro`) | a primitive target has no fields |
| M10 | the step machine is the F restricted FLOW STAR start (`stepKind` does not read the layer, §2.6); run 1, TAINT, B and the other starts use the relation-level theorems (§2.5) | one `concat` for F and B |

## 23. Blind spots

| # | Question | How to check |
| --- | --- | --- |
| B1 | OWASP (E5): the must start of the added fact exists (VERIFIED) and the row kind is `ro` (MEASURED); left: the same-demand condition (SB2) | trace the demand of the finer start `arg(1).String#bytes.*` at the offer |
| B2 | DV1 volume | count re-deliveries per run (proto branch only) |
| B3 | `rootMayRenewal` end run (E8): call 1 is DV-N1 | run the suite with the instance condition |
| B4 | Conductor cost (E10): DV-N facts and the must starts after them | b7 rows and run-7 time, solo runs |
| B5 | Routes (DV-N) | route sets of 2 launches per project |
| B6 | A1 on real code (SB2) | on a proto branch: for each firing above the entry, check that a covering N result exists at the caller |
| B7 | The loss Q1 (added facts with `actualExcl ≠ ∅` at the STAR premise) | split `KEY_MUST_X_RO_N` by the exclusion of the added fact on the proto branch |
| B8 | Kind payload in access trees (`FlowTree` leaves, hand-off records, prepared programs); `Results.flow` merges nodes under `FlowKey(layer, excl, marks, tail)` (`ApOut.kt:29`), so the kind must stay out of `FlowKey` and join at the merge | an implementation proposal: a side map per row keyed by the leaf path, outside the tree equality |
| B9 | DV-N size and report effect (U-K9') | on a proto branch: count produced facts, the subsumed ones (SB1-SB3) and the rest by case DV-N1 to DV-N5; compare confirmed and provisional findings per project with CURRENT |
