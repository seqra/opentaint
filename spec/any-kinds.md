# `[any]` kinds: `[ro-any]`, `[wo-any]`, `[rw-any]`

Status: SPEC (review round 1), 2 Dec 2026, branch `saloed/bidirectional`. No engine change. Lean:
`spec/lean/ApSpec/AnyKinds.lean` (namespace `ApSpec.AnyKinds`, on top of `ApSpec.RoAny`); `lake build` passes; axioms:
`propext`, `Quot.sound` only. Earlier record: `spec/next-iteration-l1-f1-o1.md` §2.12 and
`docs/design/next-iteration-ro-any-20261202.md` (prototype `proto/ro-any-20261201`, step 1).

User requirement (2 Dec 2026): "The rule can't slow down anything -- it just replace [any] with something more special.
No new propagations or edges or demand."

## 0. Notation

Meta-variables in rules are words. Program variables (`x`, `y`, `z`, `a`, `b`, `c`, `v`, `w`, `r`, `tmp`) and program
fields (`f`, `g`, `h`) occur only in examples and in the example columns of shape tables.

| Name | Meaning |
| --- | --- |
| fact | `base.path.tail/excl (mark)` in a layer |
| tail | `$` (EXACT), `*` (STAR), `[any]` (MAY, CURRENT), `[any-taint]` (MUST) |
| kind | NEW: `[ro-any](req)`, `[wo-any]`, `[rw-any]`; short `ro(req)`, `wo`, `rw` |
| `req` | a requirement: `all`, or `firstOf(accessors)` (the first accessors of the source paths below the premise) |
| `forget` | `forget(ro(req)) = forget(wo) = forget(rw) = [any]`; every other tail stays |
| `excl` | an exclusion: the first accessors that a `*` or `[any-taint]` fact does not cover; `∅` is empty |
| `actualExcl`, `exitExcl`, `edgeExcl` | the exclusion of the actual, of the exit `D-p`, of an edge |
| `fromExcl`, `toExcl` | the premise and conclusion exclusions of a must record (`Ef`, `Et` in ap.md) |
| `startExclusion` | the exclusion of the twin start for the STAR instance (§3) |
| layer | `N` (NORMAL), `D` (DEMAND) |
| mark | concrete `markT`, abstract `*` (FLOW form), `*∖marks` |
| premise, `src` | the input pattern of a summary row, and its path: `src.*`, `src.[any-taint]/excl`, `src.$` |
| `dst`, `callerDst` | the target path of a row, and that target at the caller |
| `starPath`, `entryPath` | the premise path of a STAR start; the path of a demand entry |
| `rest`, `first` | a path suffix; the first accessor of a suffix |
| demand | `(entry, exit)`: a demand entry (`entryPath.[any]`, `.*/exitExcl`, `.$`) and its exit `D-p` |
| start | a premise with its run: STAR start, must start, exact start |
| actual | the caller fact at a call site |
| twin | a CURRENT must start of the same demand and actual (§3) |
| position | `at` (equal paths), `above` (the other path is longer), `below` (the other path is shorter), `apart` |

| Label | Meaning |
| --- | --- |
| CURRENT / CHANGED / NEW | the rule as now / the CURRENT rule with a kind or one changed result / a new rule |
| PROVED / ASSUMED | a Lean theorem (name given) / an engine property used without a proof (§3.3) |
| VERIFIED / MEASURED / INFERENCE | read in code or a trace / counted in a run / derived, not checked |

## 1. Summary and requirement R0

Blurb: the kinds annotate CURRENT `[any]` results; one NEW rule (the key rule) reads them and only removes D replies.

| Item | CURRENT | NEW | Label |
| --- | --- | --- | --- |
| MAY tail | `[any]` | `[ro-any](req)`, `[wo-any]`, `[rw-any]` | NEW |
| kind storage | none | a payload field of an `[any]` fact or row; not in equality, hash or cover keys | NEW |
| key rule | a must actual and an `[any]` STAR row give a D reply | no D reply if a twin result covers its target (§9) | NEW |
| all other operations | as now | read `forget`, or add a kind to the CURRENT result | CHANGED |

```
-- R0.result: the forget image of a NEW result is a CURRENT result
∀ operation input.  forget(resultsNEW(operation, input)) ⊆ resultsCURRENT(operation, forget(input))
-- R0.equal: equality for every operation except the key rule
operation ≠ keyRule  →  forget(resultsNEW(operation, input)) = resultsCURRENT(operation, forget(input))
-- R0.count: facts, edges, starts, summary rows and demand rows do not grow
count(NEW) ≤ count(CURRENT)
-- R0.layer: a removed D reply has a covering N twin result (§3, §9)
```

R0 holds for the core design (§2-§13), with A1 ASSUMED for the covering twin. Deviations (§20): DV1 (one more delivery
of a row), DV2 (removed D replies remove their downstream D work and routes), N2 if the user selects it (§16).

### 1.1 Semantic scope

Blurb: proof-guide "Semantic scope": the selected changes, what stays, and the hidden-change check.

| Selected change | CURRENT | NEW | Affected invariants and proofs |
| --- | --- | --- | --- |
| C-1 kind payload on `[any]` | `[any]` | `ro(req)`, `wo`, `rw` on `[any]` rows of STAR starts in forward restricted runs | W6 (`[any]` is D) kept; `step_forget`, `insert_forget`, `insert_count`, `restrict_forget`, `handoff_forget`, `emission_forget` |
| C-2 key rule | a D reply per `[any]` STAR row read by an N must actual | no D reply when the twin covers its target | the caller result set (R0.result), D witnesses and target rows (DV2); `key_rule_R0`, `key_rule_fewer_demand`, `key_rule_covered`, `ro_run_twin_normal`, `ro_run_cover_twin` (A1) |

| Unchanged behavior | Where |
| --- | --- |
| field transfer: paths, tails, exclusions, layers of every result | §4, §5, §10, §11 (`step_forget`) |
| premise matching (`satisfies`, clause 2, overlap) | §9 rows K8-K12 |
| layers: `[any]` stays D (W6); no new N fact | §1 R0.layer, §9 |
| sources, sinks, marks, mark checks | not touched |
| emission (C2, `canEmitInitial`, `canStoreInitial`) | §6 (`emission_forget`) |
| restriction (`restrict`, `restrictConclusionOnly`, `meetConclusion`, C5 cut) | §8 (`restrict_forget`) |
| hand-off form (F77, entries), saved records (R1) | §12, §13, §16 |
| equality, hash, deduplication, FL+1 caps, run order | §2.3 |

| Hidden-change check | Result |
| --- | --- |
| data-class equality and hash | the kind is outside `equals`, `hashCode` and `FlowGroup` keys; with it inside, V1 happens (§15, prototype E2) |
| restriction transport | `restrictConclusionOnly` keeps the kind only where the twin keeps `/∅` (§8); a rebuild that loses the kind gives `rw` = CURRENT (the prototype had such a transport bug) |
| saved records, prepared programs, hand-off | carry no kind; a lost kind is `rw` = CURRENT (conservative) |
| new events | DV1 re-delivery after a kind decay (U-K1) |
| result changes | DV2: removed D replies remove routes and provisional entries (U-RO1) |
| new assumption | A1 for the covering twin (§3.3); a violation lets K5a remove a D reply without a covering N result |

## 2. Kinds

### 2.1 Meaning

Blurb: the meaning of a row `premise → dst.[kind]` under one premise instance (`ApSpec.RoAny.Rel`).

```
Rel := targetPath → sourcePath → Prop                    -- flows(target, source): the value at target came from source
src(all, source)              := True
src(firstOf(accessors), source) := ∃ first rest. source = first :: rest ∧ first ∈ accessors
admits(all, excl)              := excl = ∅
admits(firstOf(accessors), excl) := accessors ∩ excl = ∅

meaning(ro(req), flows) := ∀ target. ∃ source. flows(target, source) ∧ src(req, source)   -- each target location has a source
meaning(wo, flows)      := ∀ source. ∃ target. flows(target, source)                     -- each source location reaches a target
meaning(rw, flows)      := ∃ target source. flows(target, source)                        -- CURRENT [any]

claims(ro(req), excl) := admits(req, excl) ;  claims(wo, excl) := False ;  claims(rw, excl) := False
```

| Theorem | Statement |
| --- | --- |
| `den_forget` | each kind refines the CURRENT `[any]` meaning |
| `claim_sound` (= `RoAny.key_rule_sound`) | a row that claims the exclusion of a must instance taints every target location |
| `RoAny.excluded_first_no_image` (vector) | without the admits check, `ro(firstOf{f})` and `[any-taint]/{f}` give no image |

### 2.2 Join

Blurb: two derivations at one position give one row; its kind is the join (alternatives in U-K1, §22).

| join | `ro(req2)` | `wo` | `rw` |
| --- | --- | --- | --- |
| `ro(req1)` | `ro(req1 ⊔ req2)` | `rw` | `rw` |
| `wo` | `rw` | `wo` | `rw` |
| `rw` | `rw` | `rw` | `rw` |

```
all ⊔ req := all ;  firstOf(accessors1) ⊔ firstOf(accessors2) := firstOf(accessors1 ∪ accessors2)
claims(kind1 ⊔ kind2, excl) → claims(kind1, excl) ∧ claims(kind2, excl)            -- conservative
```

| Theorem | Statement |
| --- | --- |
| `Kind.join_claims` | the join is conservative (above) |
| `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_congr` | a semilattice up to equal meaning (`Kind.Same`) |
| `Kind.join_den_left` | if one derivation is `ro(req1)`, the union of both flows is `ro(req1 ⊔ req2)` |
| `fold_perm`, `dreply_perm` | the joined kind and the caller D replies do not depend on the arrival order |
| `claim_increasing_join_order_dependent`, `precise_join_order_dependent` (vectors) | a claim-increasing join makes the D replies depend on the order |

### 2.3 Where kinds live

| Place | Kind | Label | Reason |
| --- | --- | --- | --- |
| `[any]` fact or row of a STAR start (mark `*`) in a forward restricted run (after run 1) | computed (§4, §5, §10, §11) | NEW | only these rows have a twin (§3) |
| run 1 | `rw` | CURRENT | no must premise in run 1 (W8(c)): no twin, no reader |
| rows of must starts, exact starts, concrete-mark starts | `rw` | CURRENT | the key rule reads only STAR-start rows |
| backward runs | `rw` | CURRENT | no `[any-taint]` in backward runs (§13) |
| demand entries, hand-off rows, saved records | no kind (`forget`) | CURRENT | §6, §12, §16 |
| equality, hash, cover keys, `FlowGroup` keys | without the kind | CURRENT | §1.1 hidden-change check |

## 3. The twin

Blurb: the twin is a CURRENT must start that C2 makes for the same demand and actual, at the STAR premise path (T1) or
above it (T1c, covering); the key rule uses only its results.

### 3.1 The must start of the actual

```
-- demand = (entry, exit), entry = base.entryPath.[any]/∅ (mark *)
-- actual = base.actualPath.[any-taint]/actualExcl, layer N, forward restricted run
mustStart(demand, actual) := emit(entry, actual)                    -- C2, RestrictedInitialPolicy.emit
  = base.entryPath.[any-taint]/actualExcl     if actualPath = entryPath
  = base.entryPath.[any-taint]/∅              if actualPath above entryPath, first(entryPath − actualPath) ∉ actualExcl
  = none                                      otherwise: below, apart, D actual, run 1, entry excl ≠ ∅ or concrete mark
mustExcl := the exclusion of mustStart(demand, actual)
```

| Theorem | Statement |
| --- | --- |
| `twin_at` | at the entry path, `mustExcl = actualExcl` |
| `twin_above_empty` | above the entry path, `mustExcl = ∅` |
| `twin_at_or_above` | a must start exists only for an actual at or above the entry path |
| `twin_below_none` (vector) | an actual below the entry gives no must start: C2 gives a STAR start at the first field below the entry |

### 3.2 The twin of a STAR-start row: at the premise (T1) or covering (T1c)

```
-- a STAR start base.starPath.* of the same demand: canStoreInitial(entry, base.starPath.*); its rows restricted by exit
-- (starPath = entryPath: from a STAR or [any] added fact; starPath below entryPath: firstFieldEnd of a deeper added fact)
twin(row of base.starPath.*, actual) := mustStart(demand, actual)   if startExclusion ≠ none
startExclusion := coverExclusion(entryPath, starPath, mustExcl)
coverExclusion(mustPath, starPath, mustExcl) :=                     -- the C2 rule again (exclusions constrain only `first`)
  mustExcl     if starPath = mustPath                                -- T1: the twin at the STAR premise
  ∅            if mustPath above starPath, first(starPath − mustPath) ∉ mustExcl   -- T1c: a covering twin
  none         otherwise
```

| Theorem | Statement |
| --- | --- |
| `cover_same` | T1 is the case `starPath = mustPath` |
| `cover_strict_empty`, `ro_claims_cover` | a T1c twin gives `startExclusion = ∅`, so every `ro(req)` claims it |
| `cover_prefix` | the covering must path is a prefix of the STAR premise path |
| `cover_excluded_none` (vector) | a must start whose exclusion has `first(starPath − mustPath)` covers nothing |

### 3.3 ASSUMED engine property A1 (sub-instance transfer)

```
-- A1: for a T1c twin, restricted to the locations below starPath, the must start mustPath.[any-taint]/mustExcl has a
--     covering N result at every point where the must start starPath.[any-taint]/∅ (the sub-instance) has [any-taint]/∅
∀ steps.  runTwin(steps, starPath.[any-taint]/∅) = [any-taint]/∅ at dst
          → the covering must start has callerCover.[any-taint]/excl with callerCover ≼ dst, first(dst − callerCover) ∉ excl
```

| Item | Content |
| --- | --- |
| Lean | `SubInstance` (definition), `sub_instance_same` (A1 holds for T1), `view_start_cover`, `ro_run_cover_twin` (the result under A1) |
| Why it should hold | an exclusion constrains only the first accessor below a path (W8, `ExclusionSet.admits`); a must fact above an edge gives `to.[any-taint]/edgeExcl` (`Reference.kt` `above`, ap.md §4.1), which covers the result of a deeper must fact below the same edge (`below`: `rest ≠ []` keeps the exclusion; a STAR target with an excluded first accessor gives none); cleaners give a chain (`wholeFlowClean`, ap.md §4.7); `restrictConclusionOnly` and `subsumes` (`Reference.kt:587-597`) are monotone in cover; the 3-address IR reads a deep path through temporaries, one accessor per edge |
| What is not checked | strong writes and cleaners inside the STAR instance subtree (the keep edges of a deep write); the field-limit cut (a shorter path is cut later, so only the sub-instance can become `[any]` D, and then A1 has no premise) |
| If A1 fails | K5a removes a D reply with no covering N result (`drop_without_twin_uncovered`); T1 does not need A1 |

### 3.4 The twin view

```
View(startExclusion, starFact, twinFact) :=                          -- same statements, same points
  starFact = dst.*/excl, layer N   → twinFact = dst.[any-taint]/(excl ∪ startExclusion), layer N
  starFact = dst.*/excl, layer D   → True
  starFact = dst.[kind]            → claims(kind, startExclusion) → twinFact = dst.[any-taint]/∅, layer N
```

| Theorem | Statement |
| --- | --- |
| `view_start` | the STAR start `starPath.*/∅` and `starPath.[any-taint]/startExclusion` are in View |
| `view_step` | every step of §4, §5, §10, §11 keeps View (move, read, may edge, cut, cleaner, D row, callee row) |
| `view_run` | View holds after any sequence of steps |
| `ro_run_twin_normal` | T1: a STAR-start row of a kind that claims `startExclusion` has the twin result `dst.[any-taint]/∅` N |
| `ro_run_cover_twin` | T1c: under A1, the covering twin has a result that covers `dst` |

# Part A. Forward

## 4. Creation and statement transfer

Blurb: statement edges inside one STAR start `src.*` of a forward restricted run; the kind follows the CURRENT result.

```
-- above case (a read): a STAR fact dst.*/excl, an edge from dst.first…
createKind(layer, first, edgeExcl) := ro(firstOf{first})   if layer = N ∧ edgeExcl = ∅
                                   := rw                    otherwise
readKind(ro(req)) := ro(req) ;  readKind(wo) := rw ;  readKind(rw) := rw     -- a read from a MAY value, edgeExcl = ∅
moveKind(kind, edgeExcl) := kind if edgeExcl = ∅ else rw                      -- below case, rest = [] (a strong write keeps /{field})
moveDeepKind(kind) := kind                                                     -- below case, rest ≠ []
mayEdgeKind := rw                                                              -- an edge to [any] (W6)
```

Columns: the input fact of the STAR start; the statement (example code); CURRENT; NEW; the twin fact at the same point.

| # | Input fact | Statement | CURRENT | NEW | Twin fact | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| T1 | `x.*/excl` N, `f ∉ excl` | `y = x.f` | `y.[any]` D | `y.[ro-any](firstOf{f})` D | `y.[any-taint]/∅` N if `f ∉ startExclusion` | CHANGED: every location below `y` has a source below `x.f` (`RoAny.read_makes_ro`, `view_step`) |
| T2 | `x.*/excl` N, `f ∈ excl` | `y = x.f` | none | none | none | CURRENT |
| T3 | `x.*/excl` D | `y = x.f` | `y.[any]` D | `y.[rw-any]` D | `[any]` D (`normalize`) | CHANGED: the twin is D (`demand_row_vector`) |
| T4 | `x.[ro-any](req)` | `y = x.f` | `y.[any]` D | `y.[ro-any](req)` | `y.[any-taint]/∅` N | CHANGED (`RoAny.compose_ro`) |
| T5 | `x.[wo-any]` | `y = x.f` | `y.[any]` D | `y.[rw-any]` | — | CHANGED: a part of a wo value is not wo |
| T6 | `x.[rw-any]` | any statement | `[any]` D | `[rw-any]` | — | CURRENT |
| T7 | `x.*/excl` N | `y = x` | `y.*/excl` N | same | `y.[any-taint]/(excl ∪ startExclusion)` | CURRENT: no kind on STAR (`RoAny.compose_star`) |
| T8 | `x.[ro-any](req)` | `y = x` or `y.g = x` | `y….[any]` D | `y….[ro-any](req)` | same point, `/∅` | CHANGED (`RoAny.move_keeps_ro`) |
| T9 | `x.[ro-any](req)` | `x.g = z` (keep `x.* → x.*/{g}`) | `x.[any]` D (exclusion lost) | `x.[rw-any]` | `x.[any-taint]/{g}` | CHANGED: `x.g` holds `z` (`RoAny.write_breaks_ro`, `write_keep_vector`) |
| T10 | `x.[wo-any]` | `x.g = z` | `x.[any]` D | `x.[rw-any]` | — | CHANGED: the old value below `x.g` is lost |
| T11 | `x.*/excl` N | `x.g = z` | `x.*/(excl ∪ {g})` N | same | `x.[any-taint]/(excl ∪ {g} ∪ startExclusion)` | CURRENT |
| T12 | `x.*/excl` N | `y.g = x` | `y.g.*/excl` N | same | same point | CURRENT |
| T13 | `x.*/excl` N or `x.[kind]` | `y = model(x)`, edge `x.* → y.[any]` | `y.[any]` D | `y.[rw-any]` | `y.[any]` D | CHANGED: a may edge has no per-location claim |
| T14 | `x.*/excl` N | `y = x.f`, edge to `$` | `y.$` D | same, no kind | `y.$` | CURRENT |

## 5. Calls inside a STAR start

Blurb: a callee row of kind `rowKind` applied to a fact of the caller STAR start; `calleeTwin`: the callee twin of the
row exists (§3, induction on the call depth).

```
callKind(dst.*/excl N at premise src, ro(req), calleeTwin, admits(req, excl))   := ro(req)
callKind(dst.*/excl N above premise src = dst.first…, ro(req), calleeTwin, first ∉ excl) := ro(firstOf{first})
callKind(dst.[ro-any](inReq), ro(req), calleeTwin)                              := ro(inReq)
callKind(otherwise)                                                             := rw
```

| # | Caller fact | Callee row | Callee twin | CURRENT | NEW | Twin fact | Label, reason |
| --- | --- | --- | --- | --- | --- | --- | --- |
| C1 | `a.*/excl` N at premise `src` | `src.* → dst.[ro-any](req)`, `admits(req, excl)` | yes | `dst.[any]` D | `dst.[ro-any](req)` | `dst.[any-taint]/∅` | CHANGED (`view_step`) |
| C2 | same | same, not `admits(req, excl)` | yes | `dst.[any]` D | `dst.[rw-any]` | `dst.[any]` D | CHANGED |
| C3 | same | `ro(req)` | no | `dst.[any]` D | `dst.[rw-any]` | `dst.[any]` D (clause 2 only) | CHANGED (`callee_without_twin_vector`) |
| C4 | `a.*/excl` N above premise `a.first…`, `first ∉ excl` | `ro(req)` | yes | `dst.[any]` D | `dst.[ro-any](firstOf{first})` | `dst.[any-taint]/∅` | CHANGED (`view_step`) |
| C5 | `a.*/excl` D | `ro(req)` | any | `dst.[any]` D | `dst.[rw-any]` | D | CHANGED |
| C6 | `a.[ro-any](inReq)` | `ro(req)` | yes | `dst.[any]` D | `dst.[ro-any](inReq)` | `/∅` | CHANGED (`RoAny.compose_ro`) |
| C7 | any | `wo` or `rw` | any | `dst.[any]` D | `dst.[rw-any]` | — | CHANGED |
| C8 | `a.*/excl` N | `src.* → dst.*` N | any | `dst.*/excl…` N | same | same | CURRENT |
| C9 | any | must-start or exact-start row with `[any]` | any | `dst.[any]` D | `dst.[rw-any]` | — | CURRENT (§2.3) |

## 6. Initial emission (C2)

Blurb: NEW = CURRENT for every shape; C2 reads `forget`, and an initial fact never has `[any]` (`check` in
`emitAdmissions`). NEW reading only: an emitted must premise is the twin of the STAR starts of the same demand.

Entry `x.entryPath.[any]` with `∅` and mark `*` (`RestrictedInitialPolicy.emit`, `emitAdmissions`):

| Added fact | Position | CURRENT start(s) | NEW start(s) | Twin role (§3.2) |
| --- | --- | --- | --- | --- |
| `x.entryPath.*/excl` (N or D) | at | `x.entryPath.*` | same | a STAR start (T1 premise) |
| `x.entryPath.[ro-any]`, `[wo-any]`, `[rw-any]` | at | `x.entryPath.*` | same (reads `forget`) | a STAR start |
| `x.entryPath.[any-taint]/actualExcl` N | at | `x.entryPath.[any-taint]/actualExcl` | same | the twin: T1 with `startExclusion = actualExcl`; T1c for STAR starts below with `first ∉ actualExcl` |
| `x.entryPath.[any-taint]/actualExcl` D | at | must start (admission layer) | same | none: the key rule needs an N actual |
| `x.entryPath.$` | at | `x.entryPath.$` | same | none |
| `x.[any]` of any kind | above, admitted | `x.entryPath.*` | same | a STAR start |
| `x.[any-taint]/actualExcl` N, `first(entryPath) ∉ actualExcl` | above | `x.entryPath.[any-taint]/∅` | same | the twin: T1 and T1c with `startExclusion = ∅` |
| `x.[any-taint]/actualExcl` N, `first(entryPath) ∈ actualExcl` | above | none | none | none |
| `x.*/excl` | above | none | none | none |
| `x.entryPath.f.….[any-taint]`, `x.entryPath.f.*`, `x.entryPath.f.[ro-any]` | below | `x.entryPath.f.*` (first field end) + `x.entryPath.$` (`*`) | same | a STAR start below the entry (T1c premise); the added fact is not a twin (`twin_below_none`) |
| other base, or paths apart | apart | none | none | none |

Other entries:

| Entry | CURRENT | NEW | Twin |
| --- | --- | --- | --- |
| `x.entryPath.*/exitExcl` | as ap.md §6.3 | same | none: no `[any]` |
| `x.entryPath.$` | `x.entryPath.$` | same | none |
| `x.entryPath.[any]` with concrete mark `markT` | `x.entryPath.*(markT)` + FLOW companion `x.entryPath.*` | same | none: the must premise has mark `markT` |
| run 1: policy facts `(x, ., *, ∅, *)` | STAR starts, no must premise (W8(c)) | same | none |

Demand entries never carry a kind: the hand-off (§12, §13) reads `forget`. `canEmitInitial` and `canStoreInitial`
read premises only. PROVED: `emission_forget`, `twin_at`, `twin_above_empty`, `twin_at_or_above`, `cover_same`.

## 7. Summary storage and cover

Blurb: the `FlowGroup` law of CURRENT decides on positions; at an equal position the kinds join.

```
insertNEW(store, row) :=
  if a stored row has position(row)      then that row gets kind(stored) ⊔ kind(row)          -- no new row
  else if a stored row covers row        then store                                         -- CURRENT
  else row :: (store without the rows that row covers)                                       -- CURRENT
positions(insertNEW(store, row)) = insertCURRENT(positions(store), position(row))            -- insert_forget
```

| # | Stored row | New row | CURRENT | NEW | Label, reason |
| --- | --- | --- | --- | --- | --- |
| S1 | `dst.[ro-any](req1)` | `dst.[ro-any](req2)` | one row | one row `ro(req1 ⊔ req2)` | CHANGED; if `req2 ⊄ req1`: DV1 |
| S2 | `dst.[ro-any](req)` | `dst.[rw-any]` or `dst.[wo-any]` | one row | one row `rw` | CHANGED; DV1 |
| S3 | `dst.[rw-any]` | `dst.[ro-any](req)` | one row | one row `rw` | CHANGED, no re-delivery |
| S4 | `dst.[wo-any]` | `dst.[wo-any]` | one row | one row `wo` | CHANGED |
| S5 | `dst.[any]` (any kind) | `dst.f.[any]` (below, same layer) | new row dropped | dropped; its kind is lost | CURRENT: the caller keeps its D reply at `dst.f` |
| S6 | `dst.f.[any]` | `dst.[any]` (above) | stored removed, new added | same; the new row keeps its own kind | CURRENT |
| S7 | `dst.*` N | `dst.[any]` D | two rows (layers differ) | same | CURRENT (`O1FlowStar.star_not_cover_may`) |
| S8 | `dst.[any]` D | `dst.*` D or `dst.f.*` D | `[any]` covers | same | CURRENT |
| S9 | `dst.*` | `dst.*` | duplicate | same | CURRENT: STAR covers only STAR at the same path |

PROVED: `insert_forget`, `insert_count`. Vectors: `proto_store_grows`, `proto_store_order_dependent` (§15).

## 8. Demand intersection

Blurb: `restrict` / `restrictConclusionOnly` / `meetConclusion` of a STAR-start row conclusion against the exit (after
`normalizeDemandFieldExclusion`); the premise side (`canStoreInitial`, `insideDemand`, the C5 cut) has no kind.

```
restrictNEW(y.rowPath.[kind], exit) := restrictCURRENT(forget(...), exit) with
  kind kept   if the result has tail [any] and (exit tail ≠ STAR or exitExcl = ∅)
  rw          if the exit is y.exitPath.*/exitExcl with exitExcl ≠ ∅                  -- the twin gets /exitExcl
  no kind     if the result has tail $
```

Cells: CURRENT → NEW; the twin result `[any-taint]/∅` restricted the same way in brackets.

| Conclusion `y.rowPath.[kind]` | Exit `y.exitPath.$` | Exit `y.exitPath.[any]` | Exit `y.exitPath.*/∅` | Exit `y.exitPath.*/exitExcl`, `exitExcl ≠ ∅` |
| --- | --- | --- | --- | --- |
| at (`rowPath = exitPath`) | `y.exitPath.$` → same [`$`] | `[any]` → kind kept [`/∅`] | `[any]` → kind kept [`/∅`] | `[any]` (exitExcl ignored) → **`rw`** [`/exitExcl`] |
| above (`exitPath = rowPath·rest`) | `y.exitPath.$` → same [`$`] | `y.exitPath.[any]` → kind kept [`/∅`] | same | `y.exitPath.[any]` → **`rw`** [`y.exitPath.[any-taint]/exitExcl`] |
| below (`rowPath = exitPath·rest`), exit admits `rest` | none (`$` admits no `rest ≠ []`) | kept → kind kept [`/∅`] | same | same |
| below, exit does not admit `rest` | none | none | none | none |
| apart, or marks do not meet | none | none | none | none |

Reason for **`rw`**: an ro row would let the key rule remove a D reply that the twin covers only with
`[any-taint]/exitExcl`. PROVED: `restrict_forget`, `restrict_twin`; vector `restrict_star_vector`.

## 9. Summary application and the key rule

Blurb: the only NEW rule; it removes the D reply of an ro row when a twin result covers its target. It makes no fact.

```
keyRule(actual, row) :=
  actual = a.actualPath.[any-taint]/actualExcl, layer N, forward restricted run   -- reads row by clause 2 or by overlap
  row = base.starPath.* → dst.[ro-any](req), a STAR start of demand (entry, exit)
  twin = mustStart(demand, actual) ≠ none,  startExclusion = coverExclusion(entryPath, starPath, mustExcl) ≠ none   -- §3
  admits(req, startExclusion)
  ⇒ no D reply callerDst.[any]
resultsNEW = resultsCURRENT − { D replies of firing rows }                          -- key_rule_R0, key_rule_fewer_demand
covering result:  T1  callerDst.[any-taint]/∅ N, a twin result         (ro_run_twin_normal, restrict_twin, covers_same)
                  T1c callerCover.[any-taint]/excl N, callerCover ≼ callerDst, first(callerDst − callerCover) ∉ excl
                      (ro_run_cover_twin under A1; key_rule_covered)
```

The user wording "produce `y.[any-taint]` NORMAL" gives the same store: the produced fact equals the T1 twin result, or
`subsumes` (`Reference.kt:587-597`, `[any-taint]` case) drops it under the T1c result. The drop form makes no fact,
so it adds no propagation.

| # | Actual (caller) | Row | Twin | CURRENT results | NEW results | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| K1 | `a.[any-taint]/actualExcl` N at `starPath = entryPath` | `starPath.* → dst.[ro-any](req)`, `admits(req, actualExcl)` | T1 | `callerDst.[any]` D + twin `callerDst.[any-taint]/∅` N | twin result only | NEW (`key_rule_R0`, `key_rule_covered`, `ro_run_twin_normal`) |
| K2 | same | same, not `admits(req, actualExcl)` | T1 | `callerDst.[any]` D + twin results | same | CURRENT (`key_needs_exclusion_check`) |
| K3 | `a.[any-taint]/actualExcl` N above `entryPath = starPath`, first accessor not in `actualExcl` | `ro(req)` | T1, `/∅` | D + twin N | twin result only | NEW (`twin_above_empty`) |
| K5a | N must actual at or above `entryPath`; STAR start at `starPath` below `entryPath` (firstFieldEnd, same demand), `first(starPath − entryPath) ∉ mustExcl` | `ro(req)` | T1c | `callerDst.[any]` D + a covering twin N result | covering twin result only | NEW (`ro_claims_cover`, `ro_run_cover_twin`, A1) |
| K5b | N must actual; STAR start of another demand (an entry with `excl ≠ ∅`, a concrete mark, or no `[any]` entry above), or `first(starPath − entryPath) ∈ mustExcl` | `ro(req)` | none | `callerDst.[any]` D | same | CURRENT (`cover_excluded_none`) |
| K4 | `a.[any-taint]` N below `starPath` (reads by overlap) | `ro(req)` | none | `callerDst.[any]` D | same | CURRENT (`twin_below_none`; V2 vector `unguarded_key_adds_fact`) |
| K6 | any, run 1 | any | none | as now | same | CURRENT (V2) |
| K7 | `a.[any-taint]/actualExcl` D | `ro(req)` | none | `callerDst.[any]` D | same | CURRENT |
| K8 | `a.*/excl` N (STAR actual) | `ro(req)` | — | `callerDst.[any]` D | `callerDst.[ro-any]` or `rw` (§5) | CHANGED, no key rule |
| K9 | `a.[ro-any](inReq)` | `ro(req)` | — | `callerDst.[any]` D | `callerDst.[ro-any](inReq)` (§5) | CHANGED |
| K10 | N must actual | `wo` or `rw` | any | `callerDst.[any]` D | same | CURRENT |
| K11 | N must actual | `starPath.* → dst.*/edgeExcl` N | — | `callerDst.[any-taint]/(actualExcl ∪ edgeExcl)` N | same | CURRENT |
| K12 | N must actual | a row of the twin must start | — | twin results | same | CURRENT |

## 10. Field-limit cut

Blurb: `limit` turns a fact beyond the field limit into `[any]` D with `∅` (`Reference.kt` `limit`).

| # | Input fact | CURRENT | NEW | Twin | Label, reason |
| --- | --- | --- | --- | --- | --- |
| L1 | `y.f.g.h.*/∅` N (limit 1) | `y.f.[any]` D | `y.f.[wo-any]` | `y.f.[any]` D | CHANGED: each source location stays below `y.f` |
| L2 | `y.f.g.h.*/excl`, `excl ≠ ∅`, or STAR D | `y.f.[any]` D | `y.f.[rw-any]` | `[any]` D | CHANGED |
| L3 | `y.f.g.h.[ro-any](req)` | `y.f.[any]` D | `y.f.[rw-any]` | `[any]` D | CHANGED: new target locations without a source |
| L4 | `y.f.g.h.[wo-any]` | `y.f.[any]` D | `y.f.[wo-any]` | — | CHANGED |
| L5 | `y.f.g.h.[rw-any]` or `y.f.g.h.$` | `y.f.[any]` D | `y.f.[rw-any]` | — | CURRENT |

`wo` has no consumer (`claims(wo, ·) = False`); U-K4 decides if the code keeps it.

## 11. Cleaners

Blurb: `cleanPos`, `wholeFlowClean`, `concPart`; a cleaner that touches an `[any]` value makes it `rw`.

| # | Cleaner against the fact | Input | CURRENT | NEW | Twin | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| CL1 | at or above the fact (inside) | any | removed | removed | removed | CURRENT |
| CL2 | apart | `y.[kind]` | unchanged | unchanged, kind kept | unchanged | CURRENT |
| CL3 | all marks, strictly below `y.[any]` (`y.g`) | `y.[ro-any](req)` | `y.[any]` D kept whole | `y.[rw-any]` | `y.[any-taint]/{g}` + chain | CHANGED (`cleaner_vector`) |
| CL4 | all marks, strictly below `y.*/excl` N | `y.*/excl` | `y.*/(excl ∪ {g})` N + `y.g.[any]` D residual | residual `rw` | chain of `[any-taint]` | CHANGED |
| CL5 | `BELOW` reach at the fact path | `y.[kind]` | `y.$` in the layer | same, no kind | — | CURRENT |
| CL6 | selected mark `markT`, overlapping | `y.[kind]` | `[any]` D | `y.[rw-any]` | — | CHANGED: conservative (marks are not modeled) |
| CL7 | selected mark `markT`, overlapping | `y.*/excl` | `y.[any]` D | `y.[rw-any]` | — | CHANGED |

## 12. Hand-off (forward → backward)

Blurb: F77 selection and the handed-off pattern read `forget`.

| # | Row | CURRENT | NEW | Label |
| --- | --- | --- | --- | --- |
| H1 | D row `src.* → dst.[ro-any](req)` | selected, handed off as `dst.[any]` | same (`forget`) | CURRENT (`handoff_forget`) |
| H2 | N singleton row | not selected | same | CURRENT |
| H3 | HZ1: D rows covered by same-premise N rows | cover on `forget` | same | CURRENT |
| H4 | H1S1 lane normalization of TAINT rows | on `forget` | same | CURRENT |
| H5 | D reply removed at a caller by K1/K3/K5a | the caller D row and its D witness are made | not made | CHANGED (DV2) |

The key rule does not remove callee rows: the callee D row (H1) stays and is handed off as now.

# Part B. Backward

## 13. Backward runs, reverse views, hand-off to forward

Blurb: no kind is computed in the backward direction; every backward shape keeps its CURRENT result.

| # | Backward fact or row | Position or operation | CURRENT | NEW | Label, reason |
| --- | --- | --- | --- | --- | --- |
| B1 | `y.[any]` D | at an edge (move, read, write) | ap.md §4.1 backward rows | same; the kind is `rw` | CURRENT: no `[any-taint]` in backward runs, no twin |
| B2 | `y.[any]` D | above an edge (a read) | `[any]` D | same, `rw` | CURRENT |
| B3 | `y.[any]` D | below an edge | `[any]` D | same, `rw` | CURRENT |
| B4 | `y.*/excl` (N or D) | any edge | ap.md §4.1 | same; no kind on STAR | CURRENT |
| B5 | `y.$` | any edge | ap.md §4.1 | same | CURRENT |
| B6 | `y.[any]` D | field-limit cut, cleaner | `[any]` D | same, `rw` | CURRENT |
| B7 | reverse view of a forward FLOW must record `recordSrc.[any-taint] → recordDst.[any-taint]` (`mustRecordReadView`, `Reference.kt:92`, F76) | read in the backward run | `recordDst.* → recordSrc.[any]` D | same, `rw` | CURRENT: `ro(all)` reversed is `wo` (`ro_all_reversed_wo`), and `wo` claims nothing |
| B8 | reverse view of a forward STAR-start row `src.* → dst.[ro-any]` | read in the backward run | reads `forget`: `[any]` | same | CURRENT |
| B9 | backward D row, handed off to the forward run | hand-off (F77) | entry `src.[any]` | same entry, no kind | CURRENT (`handoff_forget`) |

# Part C. Analysis

## 14. R0 per operation

| Operation | Results (`forget`) | Counts | Layer change | PROVED |
| --- | --- | --- | --- | --- |
| creation, transfer (§4) | equal | equal | none | `step_forget`, `view_step` |
| calls in a STAR start (§5) | equal | equal | none | `step_forget`, `view_step` |
| initial emission (§6) | equal | equal | none | `emission_forget` |
| storage, cover (§7) | equal | equal (DV1: one more delivery of a row) | none | `insert_forget`, `insert_count` |
| demand intersection (§8) | equal | equal | none | `restrict_forget`, `restrict_twin` |
| application, key rule (§9) | subset | fewer D replies | none: a removed D reply has a covering twin N result | `key_rule_R0`, `key_rule_fewer_demand`, `key_rule_covered` (+ A1 for T1c) |
| cut (§10), cleaners (§11) | equal | equal | none | `step_forget`, `view_step` |
| hand-off, backward (§12, §13) | equal | equal (fewer caller D rows after the key rule) | none | `handoff_forget`, `ro_all_reversed_wo` |

## 15. V1 and V2

Blurb: the two prototype defects; both are closed by the core design.

| Item | Code (`proto/ro-any-20261201`, VERIFIED) | Data (MEASURED) | Closed by | PROVED |
| --- | --- | --- | --- | --- |
| V1 store split | `Groups.kt:28,40`: the group key has `ro` (`it.ro == pending.ro`); `Groups.kt:186-189` `anyCovers`: `val need = t.ro ?: return true; val have = stored.ro ?: return false` (plain never covers ro) | Stirling-PDF b11: +117 rows, +85 kept rows | one row per position, conservative join (§7) | `insert_forget`, `insert_count`; vectors `proto_store_grows`, `proto_store_order_dependent` |
| V2 extra MUST starts | `EdgeApplication.kt:64` (`roEdge`); `:101-102` (above: `if (keyRule && roEdge != null && layer == Layer.NORMAL) results.flow(…, Tail.ANY_TAINT)`); `:147` (at the premise: `if (keyRule) { results.flow(…, Tail.ANY_TAINT) … }`); no twin check | the rule fires in run 1 (582 times on OWASP); Conductor run 7 ×3.3, b7 rows +16 %, b6 +14 %, 47,143 key N results | the twin guard and the drop form (§3, §9 K4-K6): the key rule makes no fact | `key_rule_R0`, `twin_at_or_above`; vectors `unguarded_key_adds_fact`, `twin_below_none`, `drop_without_twin_uncovered` |

V2 had three makers, all closed: an actual below the STAR premise (K4), a STAR start without a twin (K5b), run 1 (K6).
The Conductor attribution to V2 is INFERENCE.

## 16. Must-record normalization (U-RO2)

Blurb: the user rule "normalize `x.[any-taint] → y.[any-taint]` FLOW to `x.* → y.[ro-any]`"; three proposals.

```
mustRecord(fromExcl, toExcl, flows) := (∀ source admitted by fromExcl. taint(source))
                                       → ∀ target admitted by toExcl. image(flows, taint, target)
mustRecord(∅, ∅, flows) ↔ meaning(ro(all), flows)                                   -- RoAny.normalize_iff
```

| Proposal | Record layer and hand-off | Effect | R0 | Decision |
| --- | --- | --- | --- | --- |
| N0 (recommended) | N record, persisted by R1, not handed off (as now) | none; the theorem is the base of N1 | exact | U-K3 |
| N1 (record twin T2) | as N0 | the key rule also accepts a saved FLOW record `src.[any-taint]/fromExcl → dst.[any-taint]/∅` that the actual reads (`startExclusion ⊆ fromExcl`) as the twin (`normalized_record_key`) | exact: the covering result is the record result; overlaps SA1 (§21) | U-K2 |
| N2 (user text) | stored as `x.* → y.[ro-any](all)`; W6 makes it D, so F77 hands it off; R1 does not persist it; C2 emits a STAR start instead of a must start | no must starts for FLOW must actuals | fails, see below | U-K3 |

| # | N2 failure (PROVED vectors) | Vector |
| --- | --- | --- |
| N2a | `toExcl ≠ ∅`: a write after a read; the twin gives `[any-taint]/{f}` N, the STAR start `rw`: N → D (a confirmed result can become provisional) | `n2_loses_normal_exclusion` |
| N2b | two derivations at one position: the join does not claim, one derivation does; CURRENT has the N result | `n2_join_loses_disjunction` |
| N2c | `excl ≠ ∅`: a STAR start has facts that the must start does not have (a read of an excluded accessor) | `n2_star_run_extra_fact` |
| N2d | the normalized row is D: new demand rows at the hand-off | (layer law W6) |
| N2e | R1 keeps N singleton records; the D row is not kept: SA1 loses its saved cover | (R1) |

## 17. Exclusions

| Item | Rule | Label |
| --- | --- | --- |
| actual `[any-taint]/actualExcl`, `actualExcl ≠ ∅`, at the entry | T1: `admits(req, actualExcl)`; else the CURRENT D reply | NEW / CURRENT |
| actual above the entry | `mustExcl = ∅` if `first(entryPath − actualPath) ∉ actualExcl`, else no twin | CURRENT (C2) |
| STAR start below the entry (T1c) | `first(starPath − entryPath) ∉ mustExcl`, then `startExclusion = ∅` | NEW |
| requirement | `firstOf(accessors)` for a read; `all` only from a join with `all` or from N1 | NEW |
| record `fromExcl ≠ ∅` | N1 needs `startExclusion ⊆ fromExcl`; otherwise the actual does not read the record (CURRENT `covers`) | CURRENT |
| record `toExcl ≠ ∅` | not a twin (its result is `/toExcl`); ro with a target exclusion is U-K5 | CURRENT |
| exit `*/exitExcl`, `exitExcl ≠ ∅` | the conclusion becomes `rw` (§8) | CHANGED |
| write keep `/{g}`, cleaner below | the value becomes `rw` (§4 T9, §11 CL3) | CHANGED |

## 18. Principal examples

Blurb: one method each; caller `r = m(a)`; entry `x.[any]` (`∅`, `*`) unless stated.

**E1. `y = x.f` under `x.*`.** `m(x) { y = x.f; return y; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.*` row | `x.* → ret.[any]` D | `x.* → ret.[ro-any](firstOf{f})` D |
| twin `x.[any-taint]/∅` row | `→ ret.[any-taint]/∅` N | same |
| actual `a.[any-taint]/∅` | `r.[any-taint]/∅` N + `r.[any]` D | `r.[any-taint]/∅` N (K1) |
| actual `a.[any-taint]/{g}` | `r.[any-taint]/∅` N + `r.[any]` D | `r.[any-taint]/∅` N (K1) |
| actual `a.[any-taint]/{f}` | `r.[any]` D (the twin has no row) | same (K2) |
| actual `a.f.[any-taint]` (below) | C2: STAR start `x.f.*`, row `x.f.* → ret.*` N → `r.[any-taint]/∅` N; `x.* → ret.[any]` by overlap → `r.[any]` D | same (K4: no must start covers `x`) |

**E2. `y.f.g.h = x` at field limit 1.** `m(x, y) { y.f.g.h = x; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.*` | `y.f.g.h.*` → cut → row `x.* → y.f.[any]` D | row `x.* → y.f.[wo-any]` D |
| twin | `y.f.g.h.[any-taint]` → cut → `y.f.[any]` D | same |
| actual `a.[any-taint]/∅` | `b.f.[any]` D | same (`wo` claims nothing) |

**E3. Move and STAR identity.** `m(x) { y = x; z = y.f; w = z; v.g = x; return w; }`

| Statement | CURRENT | NEW |
| --- | --- | --- |
| `y = x` | `y.*` N | same (no kind on STAR) |
| `z = y.f` | `z.[any]` D | `z.[ro-any](firstOf{f})` |
| `w = z` | `w.[any]` D | `w.[ro-any](firstOf{f})` |
| `v.g = x` | `v.g.*` N | same |
| rows | `x.* → ret.[any]` D, `x.* → v.g.*` N | `x.* → ret.[ro-any](firstOf{f})` D, `x.* → v.g.*` N |

**E4. A write into a ro value.** `m(x, c) { y = x.f; y.g = c; return y; }`

| Step | CURRENT | NEW |
| --- | --- | --- |
| `y = x.f` | `y.[any]` D | `y.[ro-any](firstOf{f})` |
| `y.g = c` (keep `y.* → y.*/{g}`) | `y.[any]` D | `y.[rw-any]` |
| twin | `y.[any-taint]/∅` → `y.[any-taint]/{g}` N | same |
| actual `a.[any-taint]/∅` | `r.[any-taint]/{g}` N + `r.[any]` D | same |
| if ro were kept (wrong) | — | the D reply goes; `r.g` (it holds `c`) has no N cover (`write_keep_vector`) |

**E11. A cleaner below a ro value.** `m(x) { y = x.f; clean(y.g); return y; }` (all marks)

| Step | CURRENT | NEW |
| --- | --- | --- |
| `y = x.f` | `y.[any]` D | `y.[ro-any](firstOf{f})` |
| cleaner at `y.g` | `y.[any]` D kept whole (`wholeFlowClean`) | `y.[rw-any]` (`cleaner_vector`) |
| twin | `y.[any-taint]/{g}` N | same |
| actual `a.[any-taint]/∅` | `r.[any-taint]/{g}` N + `r.[any]` D | same |

**E12. An `[any-taint]/excl` actual with `excl ≠ ∅`.** `m1(x) { return x.f; }`, `m2(x) { return x.g; }`; actual
`a.[any-taint]/{g}` at both calls.

| Step | CURRENT | NEW |
| --- | --- | --- |
| `m1` row | `x.* → ret.[any]` D | `ret.[ro-any](firstOf{f})` |
| `m2` row | `x.* → ret.[any]` D | `ret.[ro-any](firstOf{g})` |
| twin `x.[any-taint]/{g}` | `m1`: `ret.[any-taint]/∅` N; `m2`: no row | same |
| `r1 = m1(a)` | `r1.[any-taint]/∅` N + `r1.[any]` D | `r1.[any-taint]/∅` N (`{f} ∩ {g} = ∅`) |
| `r2 = m2(a)` | `r2.[any]` D | same (fallback: `{g} ∩ {g} ≠ ∅`) |

**E13. A covering twin (T1c).** `m(x) { y = x.f.g; return y; }`; entry `x.[any]`; a deeper actual `a.f.[any-taint]` at
another call makes the STAR start `x.f.*` (firstFieldEnd); now actual `a.[any-taint]/excl` at the entry.

| Step | CURRENT | NEW |
| --- | --- | --- |
| STAR start `x.f.*` row | `x.f.* → ret.[any]` D | `ret.[ro-any](firstOf{g})` |
| must start (C2) | `x.[any-taint]/excl`, row `→ ret.[any-taint]/∅` N | same |
| actual `a.[any-taint]/excl`, `f ∉ excl` | `r.[any-taint]/∅` N + `r.[any]` D (overlap) | `r.[any-taint]/∅` N (K5a) |
| actual `a.[any-taint]/{f}` | none: the actual does not overlap `x.f.*`, the must start has no row | same (the K5b guard `cover_excluded_none` is not reached) |

## 19. Project examples

**E5. OWASP `Test#doSomething`, `String(byte[])` read at the MUST offer** (o1 record §1 and §6.5, VERIFIED for
CURRENT). Caller start `var(7).[any-taint]` N (block 6 of `BenchmarkTest01446#doPost` and 4 more servlets); actual
`arg(1).[any-taint]/∅` N at `doSomething(request, param)`; entry `arg(1).[any]`.

| Item | CURRENT | NEW |
| --- | --- | --- |
| coarse must start (C2, at the entry) | `arg(1).[any-taint]/∅`; it gives the N reply `ret.[any-taint]` (VERIFIED) | same; it is the T1c twin |
| finer STAR start `arg(1).String#bytes.*` | made by a covered finer actual (§6.5: "a covered finer result makes a finer start next to the coarse MUST start") | same; same demand: INFERENCE (C2 below case of the entry `arg(1).[any]`) |
| its row | `→ ret.[any]` D (G-a) | `→ ret.[ro-any](firstOf{11})`: `new String(bytes)` reads only elements (prototype census ro{11}, MEASURED) |
| replies at the offer | N `ret.[any-taint]` + D `ret.[any]` by overlap | N only (K5a: `String#bytes ∉ ∅`) |
| D witness, `TARGET => var(7).MAY`, G-c rows | made in each run pair; period 2 to the run limit 11 | not made (INFERENCE) |
| prototype step 1 (no guard, MEASURED) | — | ends at run 7 (2 of 2 launches); SARIF equal (2,633); 50 routes lost (U-RO1) |

**E6. Must-record normalization at O1 step 3.** The saved FLOW must records of `doSomething` have
`fromExcl = toExcl = ∅` (census, MEASURED: all on OWASP, 68 % on Stirling-PDF, 61 % on Conductor).

| Proposal | Record | Caller at the non-ZERO premise `var(7).[any-taint]` |
| --- | --- | --- |
| CURRENT | N, persisted (R1), not handed off | N reply + D reply; SA1 does not act (D2) |
| N0 | same; `normalize_iff`: record ⇔ `src.* → dst.[ro-any](all)` | same as CURRENT |
| N1 | same | the saved record is a twin also in runs where C2 makes no must start for this demand |
| N2 | D row `src.* → dst.[ro-any](all)`, handed off, not persisted | §16 failures |

**E7. Stirling-PDF R_s / R_d at `EmlParser$EmailAttachment#getFilename()`** (offered `<this>.filename.MUST/xss`).

| Row | CURRENT | NEW (N0, N1) | N2 |
| --- | --- | --- | --- |
| R_s `<this>.filename.*/FLOW → ret.*` | STAR N | same (no `[any]`) | same |
| R_d `<this>.filename.MUST/FLOW → ret.{[], Matcher#group, Matcher#input, String#bytes}.MUST` | must record N | same | 4 rows `<this>.filename.* → ret.X.[ro-any](all)`, D |
| cover R_s over R_d | per leaf at the result; replay order matters | same | none at the record level: different layers, `O1FlowStar.star_not_cover_may` |
| launch-dependent replay order | yes | yes | yes: the key rule gives the R_d results (`normalize_iff`) |

Corrected fact (§2.12 of `next-iteration-l1-f1-o1.md`): R_s and the normalized R_d are in different layers; a STAR row
does not cover a MAY row per premise instance. The kinds do not change F1-Stirling.

**E8. `rootMayRenewal`** (`AcyclicTerminationBaselineTest`): producer `local0.f.[any-taint]`; two calls of
`choose(x)`: read branch `tmp = x.f.g`, write branch `tmp = new; tmp.f = x`; `ret = tmp`; sink on `local2.[any]`; entry
`arg0.[any]`.

| Item | CURRENT | NEW |
| --- | --- | --- |
| STAR start `arg0.*`: read branch | `arg0.* → ret.[any]` D | `ret.[ro-any](firstOf{f})` |
| STAR start `arg0.*`: write branch | STAR N rows | same |
| STAR start `arg0.f.*` (firstFieldEnd, made at call 1): read branch | `arg0.f.* → ret.[any]` D | `ret.[ro-any](firstOf{g})` |
| call 1, actual `arg0.f.[any-taint]` (below the entry) | D from `arg0.*` (overlap) and from `arg0.f.*` | both stay: no must start covers `arg0` (K4); the `arg0.f.*` row goes only with an entry `arg0.f.[any]` (T1) |
| call 2, actual `local1.[any-taint]` at `arg0` | must start `arg0.[any-taint]/∅`: N + D from both rows | N only: T1 for `arg0.*`, T1c for `arg0.f.*` |
| end run | 9 (MEASURED) | prototype 7 (MEASURED, no guard); NEW unknown (B3) |

**E9. O1 fixture `arrayLoopDoSome2`** (census, MEASURED on the prototype: 9 D replies per forward run).

| Row | CURRENT | NEW |
| --- | --- | --- |
| `arg(0).b.* → ret.[any]` (read), actual `arg(0).[any-taint]` | D | `ro(firstOf{b})`; twin: T1 = the must start `arg(0).b.[any-taint]` (it exists: its row `arg(0).b.[any-taint] → ret.a.[any]` is in the census, VERIFIED; same demand INFERENCE), or T1c = `arg(0).[any-taint]` if `arg(0).b.*` is a firstFieldEnd start of the entry `arg(0).[any]` (INFERENCE) |
| `ret.a.[any]`, `ret.a.b.[any]`, `ret.b.[any]` under `arg(0).b.b.*` | D (writes `r.a = p`, limit cuts) | `wo` (L1) or `rw` (T9, T13) |
| `arg(0).b.[any-taint] → ret.a.[any]` | D | `rw` (must-start row, §2.3) |
| end | POLICY run 13 | POLICY run 13 (prototype MEASURED; NEW INFERENCE) |

**E10. Conductor `replace ↔ replaceList` (L1).**

| Item | CURRENT | NEW |
| --- | --- | --- |
| loop rows over `Object` values | `[any]` D, breadth in plain rows | `rw`: not ro (census) |
| key-rule sites, run 7 | — | 1,281 of 24,084 D applications (prototype, MEASURED) |
| new MUST starts | — | prototype: b7 +16 %, run 7 23 s → 1 m 16 s; NEW: none (the key rule makes no fact) |
| run-8 timeout (breadth) | yes | yes |

## 20. Deviations from R0

| # | Deviation | Size | Decision |
| --- | --- | --- | --- |
| DV1 | Kind decay (conservative join): when a join lowers the kind of a stored row (S1, S2), the row is delivered again to the callers that applied it, so they add the D reply that CURRENT made at the first delivery. No new fact, edge, start or demand row. | per row at most (number of distinct accessors in its requirements + 2) deliveries | U-K1 |
| DV2 | Removed D replies remove the D work after them: D witnesses, `DemandTarget` rows, sink seeds, routes reached only in D. Results can change (provisional entries, routes). | prototype: 50 OWASP routes (40 covered by a kept route; 10 deep EXACT N leaves at `BenchmarkTest01009#doPost:45`); reports equal | U-RO1 |
| DV3 | Memory: one kind field per `[any]` row of a STAR start | bytes, not counts | none |
| DV4 | Under a time limit, a D reply can go before the covering twin result arrives | completed runs: none | none |
| A1 | K5a relies on an assumed engine property (§3.3) | — | none (check B6) |
| N2 | §16 N2a-N2e | — | U-K3 |

## 21. Overlap with landed rules

No removal is proposed. Each line is a user decision (U-K6).

| Rule | What it does | Overlap with the key rule | Proposal |
| --- | --- | --- | --- |
| SA1 | drops D replies covered by saved-record results at a ZERO caller premise, per leaf | both remove a caller D reply; prototype: disjoint replies (MEASURED); N1 removes SA1-type replies at non-ZERO premises for ro rows only | keep both; SA1 first (landed) |
| SA2 / SA4 | block form of SA | none: the key rule acts at a call | keep |
| SA3 | cover set | the covering result is a twin result, already in the set | keep |
| SA7 | identity order | the key rule is order-free (`dreply_perm`), except DV1 timing | keep |
| HZ1 | at the hand-off, leaves out non-ZERO D rows covered by same-premise N rows | sees fewer caller D rows; callee rows unchanged (H1) | keep |
| H1S1 | lane normalization of TAINT hand-off rows | reads `forget` | keep |
| D2 | SA on ZERO only | the key rule is an SA1-type cover at a non-ZERO premise, only for ro rows with a twin: the kind proves the cover at the row, with no look-up of twin results. SA1 under every premise (o1 record §6) stays a separate decision | keep D2 |

## 22. User decisions

**U-K1, the join and kind decay** (the trade: DV1 work against order dependence):

| Option | Row kind at one position | Claim | Re-delivery | D replies vs arrival order | Representation | PROVED |
| --- | --- | --- | --- | --- | --- | --- |
| (a) conservative (recommended) | `ro(req1 ⊔ req2)`; `ro ⊔ rw = rw` | conjunction of the derivation claims | DV1: at most (accessors + 2) per row | order-free | one kind | `Kind.join_claims`, `dreply_perm` |
| (b) precise | the requirements of the ro derivations | disjunction (∀ target ∃ source survives a union) | none: claims only go up | order-dependent: a plain derivation first sends a D reply that a later ro derivation does not take back; D replies ⊆ CURRENT | a set of requirements per row | `precise_claim_sound`, `precise_join_mono`, `precise_join_order_dependent` |
| (c) first wins | the first ro kept | the first ro claim | none | order-dependent | one kind (approximates b) | `claim_increasing_join_order_dependent` |

| # | Question | Options (first = recommended) |
| --- | --- | --- |
| U-K2 | Twin sources | (a) T1 + T1c (C2 must start, A1 ASSUMED); (b) T1 only (no A1; E5 needs an entry `arg(1).String#bytes.[any]`); (c) (a) + N1 record twin (overlaps SA1) |
| U-K3 | Normalization (U-RO2) | (a) N0 (theorem only); (b) N1 (= U-K2 c); (c) N2 (user text; fails R0: N2a-N2e) |
| U-RO1 | Route criterion for DV2 | (a) every reached sink stays reached (reports equal); (b) all CURRENT routes stay |
| U-K4 | `wo` has no consumer | (a) keep `wo` in the spec only, code `wo = rw`; (b) implement `wo` |
| U-K5 | `ro` with a target exclusion (keep ro through `*/exitExcl` exits, writes, cleaners) | (a) not now; (b) new kind `ro(req)/toExcl`, new proofs needed |
| U-K6 | Overlap with SA/HZ/H1S/D2 (§21) | (a) keep all, no change; (b) other |
| U-RO4 | O1 fixture is wo/rw-fed (E9) | (a) keep it as the O1 case and add a reduction of E5; (b) replace it |

## 23. Lean model

`spec/lean/ApSpec/AnyKinds.lean`, 77 theorems, constructive (`#print axioms`: none, `propext`, `Quot.sound`).

| Group | Theorems |
| --- | --- |
| meaning | `den_forget`, `claim_sound`, `forget_any`, `Req.admits_nil` |
| join | `Kind.join_claims`, `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_congr`, `Kind.claims_same`, `Kind.join_den_left`, `fold_claims`, `fold_congr`, `join_swap`, `fold_perm`, `dreply_final`, `dreply_perm` |
| precise join (U-K1 b) | `precise_join_mono`, `precise_claim_sound` |
| store | `insert_forget`, `insert_count` |
| transfer, twin view | `view_start`, `view_step`, `view_run`, `ro_run_twin_normal`, `step_forget` |
| twin (T1) | `twin_at`, `twin_above_empty`, `twin_at_or_above`, `prefixB_refl` |
| covering twin (T1c) | `cover_same`, `cover_strict_empty`, `cover_prefix`, `ro_claims_cover`, `sub_instance_same`, `view_start_cover`, `ro_run_cover_twin` |
| demand intersection | `restrict_forget`, `restrict_twin` |
| key rule | `covers_same`, `key_rule_R0`, `key_rule_fewer_demand`, `key_rule_covered` |
| hand-off, emission | `handoff_forget`, `emission_forget` |
| normalization, reversal | `normalized_record_key`, `ro_all_reversed_wo` |
| vectors | `claim_increasing_join_order_dependent`, `precise_join_order_dependent`, `proto_store_grows`, `proto_store_order_dependent`, `write_keep_vector`, `cleaner_vector`, `demand_row_vector`, `callee_without_twin_vector`, `twin_below_none`, `cover_excluded_none`, `restrict_star_vector`, `unguarded_key_adds_fact`, `drop_without_twin_uncovered`, `key_needs_exclusion_check`, `n2_loses_normal_exclusion`, `n2_join_loses_disjunction`, `n2_star_run_extra_fact` |

Model differences:

| # | Model | Engine |
| --- | --- | --- |
| M1 | one premise instance; one target position per row | access trees, many leaves |
| M2 | callee rows carry `calleeTwin`; the callee twin result is an assumption | induction on the call depth, not mechanized |
| M3 | marks and mark exclusions are not modeled | both runs carry the same marks; CL6/CL7 are `rw` for this reason |
| M4 | a cleaner and a cut keep only the `[any]` residual | the STAR and `[any-taint]` parts follow ap.md §4.4, §4.7 |
| M5 | exclusion lists stand for sets (`SameSet`) | `ExclusionSet` |
| M6 | the store cover relation is abstract (reflexive) | `FlowGroup` `subsumes` |
| M7 | the covering twin: A1 is a hypothesis (`SubInstance`) | ASSUMED (§3.3): must transfer is monotone in cover |
| M8 | the key rule model: rows and twin results at caller paths; the cover test follows `subsumes` (`Covers`) | the composition at the caller maps both rows by the same actual |

## 24. Blind spots

| # | Question | How to check |
| --- | --- | --- |
| B1 | OWASP (E5): the twin exists (VERIFIED) and the row kind is ro{11} (MEASURED); left: the same-demand condition | trace the demand of the finer start `arg(1).String#bytes.*` at the offer |
| B2 | DV1 volume | count re-deliveries per run (proto branch only) |
| B3 | `rootMayRenewal` end run (E8): the call-1 D replies stay (K4) | run the suite with the guarded rule |
| B4 | Conductor cost with the guard (E10) | b7 rows and run-7 time, solo runs |
| B5 | Routes (DV2) | route sets of 2 launches per project |
| B6 | A1 on real code | on a proto branch: for each K5a firing, check that a covering twin result exists at the caller (count misses) |
