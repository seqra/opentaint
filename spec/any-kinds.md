# `[any]` kinds: `[ro-any]`, `[wo-any]`, `[rw-any]`

Status: SPEC (review round 20), 3 Dec 2026, branch `saloed/bidirectional`. No engine change. Lean:
`spec/lean/ApSpec/AnyKinds.lean` (namespace `ApSpec.AnyKinds`, on top of `ApSpec.RoAny`), 150 theorems; `lake build`
passes; axioms: `propext`, `Quot.sound` only. Earlier record: `spec/next-iteration-l1-f1-o1.md` §2.12 and
`docs/design/next-iteration-ro-any-20261202.md` (prototype `proto/ro-any-20261201`, step 1). The user requests of rounds
1-5 are in the git history of this file.

User requirement R0 (2 Dec 2026): "The rule can't slow down anything -- it just replace [any] with something more special.
No new propagations or edges or demand."

In short: every CURRENT `[any]` gets the maximal sound kind of its flows. NEW rules read the kinds: the key rule (§2.3)
reads `ro` and replaces one D reply by one N fact; ES2 and ES3 (§4, DECIDED) read the kind of a demand entry and give
fewer starts (ES1, PROPOSED, would be a third).

## Notation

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
| `premiseExcl` | the exclusion of the premise; `∅` for every FLOW STAR start of a restricted run (§4) |
| instance | the premise locations that `premiseExcl` admits: `Inst(premiseExcl)`; the instance of a `$` premise is its root: `Root` |
| region | the target locations of a fact: every location below its path |
| `conn` | the flow relation of the run (K.1); `flip(conn)` is the same flow read in the other direction |
| direction | `F` forward run, `B` backward run |
| run | run 1 (forward only, policy starts) or a restricted run (F or B, after run 1) |
| FLOW, TAINT | a fact with the abstract mark `*`; a fact with a concrete mark (`markT`) |
| `excl` | an exclusion: the first accessors that a `*` or `[any-taint]` fact does not cover; `∅` is empty |
| `factExcl`, `edgeExcl`, `exitExcl`, `actualExcl`, `callerExcl`, `rowExcl` | the exclusion of a fact, an edge, the exit, the added fact, a caller fact, a callee premise |
| `fromExcl`, `toExcl` | the premise and conclusion exclusions of a must record (`Ef`, `Et` in ap.md) |
| layer | `N` (NORMAL), `D` (DEMAND) |
| D STAR fact | a STAR fact in the D layer (K.2) |
| widening | an operation that makes a fact claim less than its flows (K.2) |
| `src`, `dst`, `callerDst` | the premise path of a row, its target path, that target at the caller |
| `starPath`, `entryPath`, `actualPath` | the premise path of a STAR start; the path of a demand entry; the path of the added fact after the call maps its base to the callee formal |
| `first`, `rest` | the first accessor of a suffix; a suffix |
| demand | `(entry, exit)`: a demand entry (`entryPath.[kind]`, `.*/demandExcl`, `.$`) and its exit `D-p`; the hand-off makes it from a row (§7.3) |
| producer, consumer | the run whose row gave a demand pair; the next run, which reads the pair (the other direction) |
| pair kind | the kind of a demand pair: the claim of the producer row, in the producer direction, from `Inst(exit)` to `region(entry)`; written on an `[any]` entry; the consumer reads `reverse(pair kind)` as its own claim (§7.3); C2 reads the pair kind as written, joined per entry pattern: `entryKind` |
| `lift` | the kind that a covered row gives on the region of the row that covers it (§6) |
| added fact | the caller fact at a call site that C2 reads against a demand entry of the callee (§4); it then reads the callee rows |
| `entryKind` | the join of the pair kinds of the pairs with one entry pattern (PD5); C2 reads it (§4); fixed during a run (K.4) |
| companion | the start `x.p.$` N (mark `*`) that C2 adds for an added fact strictly below an `[any]` entry `x.p.[kind]` (`RestrictedInitialPolicy.kt:80-84`); none below a `[wo-any]` entry (ES3) |
| FLOW form | the start `….*/∅` N (mark `*`) that C2 adds for each concrete-mark STAR start (`RestrictedInitialPolicy.kt:77-79`) |
| `covers`, EM1 | `covers(S₁, S₂)`: every location of a start in `S₂` is inside a start in `S₁`; EM1: the starts of an `rw` entry cover the starts of an `ro` and of a `wo` entry (§4) |
| produced fact | the N fact `callerDst.[any-taint]/∅` of the key rule (§2.3) |
| position | `at` (equal paths), `above` (the other path is longer), `below` (the other path is shorter), `apart` |

| Label | Meaning |
| --- | --- |
| CURRENT / CHANGED / NEW | the rule as now / the CURRENT rule with a kind or one changed result / a new rule |
| DECIDED | a user decision (§10) |
| PROVED / ASSUMED / VECTOR | a Lean theorem (name given) / an engine property used without a proof / a Lean counterexample |
| VERIFIED / MEASURED / INFERENCE | read in code or a trace / counted in a run / derived, not checked |

How to read the example tables (§1-§3):

* A forward row: method `m(x)`, premise `x.*/∅` N, mark `*`, restricted run, unless the row says otherwise.
* A backward row: a backward start `y.*/∅` N placed after the statement, unless the row says otherwise. The backward run
  reads the code from the end, so "fact before" is the fact after the statement in program order.
* A code cell has one statement: the statement that the analyzer processes. "Fact before" gives what the earlier
  statements produced; different behaviors are different facts before.
* A callee is given only by its rows (premise → target, kind, layer). `// rule: …` gives the rule of the statement;
  `// field limit 1` marks a cut row.
* A case that cannot occur in the JVM analyzer is a "Does not occur" note under its table, with the reason.
* Each row is CHANGED (the CURRENT fact plus a kind) unless its label says otherwise. NEW is the maximal sound kind: `ro`
  or `wo` where the flows give it; `rw` only where both fail, with a VECTOR for "not `ro`" and one for "not `wo`".

## Kinds

### K.1 Meaning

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

`conn` carries the taint marks: a cleaner on the way cuts it (§3.3). A kind holds on each derivation that it joins (K.4).

| Theorem | Statement |
| --- | --- |
| `rw_holds` | `rw` is always sound (the CURRENT meaning) |
| `mustRec_iff_ro` | the must record of ap.md, `MustRec(fromExcl, toExcl)`, is `ro` from `Inst(fromExcl)` to `Inst(toExcl)` |
| `key_claim` | an `ro` row whose premise instance is inside a must instance taints every target location |

### K.2 What an input fact claims; D STAR facts

Blurb: the claim of each non-`[any]` tail relative to the premise instance. A D STAR fact claims nothing where a widening
can make it; the table DS lists every site that sets the D layer.

| Input fact | Claim | Source of the claim |
| --- | --- | --- |
| `y.*/factExcl` N | identity: `y·rest` holds `premisePath·rest` for `first(rest) ∉ factExcl`; `factExcl ⊇ premiseExcl` | `startFact` gives `premisePath.*/premiseExcl`; moves keep `factExcl`, writes add (`below`, `Reference.kt:274-291`) |
| `y.*/factExcl` D, FLOW, restricted run | identity, as N (TR3c, decided); with the NZ fix no site makes this fact (NZ-R1, §5.1). CURRENT: NZ4 makes one by a widening, the gap the fix removes | `normalizeFlowSummaryConclusion` `FlowSummaryNormalization.kt:18-20` in `packRestrictedSelections` `Demand.kt:126` |
| `y.*/factExcl` D, run 1 | none | the run-1 covers drop an exclusion and give a D STAR fact (DS4, DS5); no flag tells it from a D STAR start (DS3) |
| `y.*/factExcl (markT)` D, TAINT, restricted run | identity, as N (U-K11 (b)) | every TAINT STAR start is D by construction (DS1), not by a widening; the only later-run widening, the array-element cleaner (DS6), now adds the exclusion and a residual `[rw-any]` (CL10) |
| `y.[any-taint]/factExcl` N | `MustRec(premiseExcl, factExcl)`: `ro` on `Inst(factExcl)` | ap.md §4.1 must rows (`mustRec_iff_ro`) |
| `y.[any-taint]` D | FLOW: does not occur (`normalize` makes it `[any]` D, `Reference.kt:376-377`); TAINT: the must shape is kept, but the fact is a may fact: conditional or widened (table MD), and nothing is confirmed from it | MD1-MD7 |
| `y.$` | its root: in a `$` start, the premise root; in a STAR start, one premise location | — |
| `y.[kind]` | the kind | §1-§3 |

**Where a TAINT `[any-taint]` D fact comes from (VERIFIED in code).** After it exists it moves like any fact; at a call it
keeps its layer through a must-start row (K7).

| # | Run | Statement | Fact before | Result | Claim | Code |
| --- | --- | --- | --- | --- | --- | --- |
| MD1 | every | `a = src(x);` `// rule: AssignMark(markT, result.<any>) if IsMarked(markS, arg(0))` | `x.[any](markS)` D | `a.[any-taint](markT)` D | conditional: holds if the condition fact is confirmed | the source edge takes the layer of the condition fact (`RunMethodLocalServices.kt:179-191`); several conditions: their joined layer (`:248`); target `<any>` gives `[any-taint]` (`JIRRuleForms.kt:109`) |
| MD2 | 1 | `C.f = a;` | `a.[any-taint](markT)` N | `static.C.f.[any-taint](markT)` D | conditional: a run-1 static fact is D (DS3) | `run1Layer` `BlockRunState.kt:311-313`; static result `:897-899` |
| MD3 | 1 | `a.f = z;` | `a.[any-taint](markT)/∅` N | `a.[any-taint](markT)/∅` D: the run-1 cover drops `{f}` | widened: claims `a.f`, which holds `z` | `put` `EdgeApplication.kt:175-177` (DS4) |
| MD4 | 1 | `clean(a);` `// rule: RemoveAllMarks(arg(0)[*])` | `a.[any-taint](markT)/∅` N | `a.[any-taint](markT)/∅` D (later runs: `/{[*]}` N) | widened: claims the cleaned elements | `Clean.kt:191` (DS5) |
| MD5 | every | `clean(a);` `// rule: RemoveAllMarks(arg(0).f[*])` | `a.[any-taint](markT)/E` N | `a.[any-taint](markT)/E` D | widened: claims the cleaned elements of `a.f` | `Clean.kt:202` (KI2) |
| MD6 | restricted F | `r = m(a);` | `a.[any-taint](markT)/{g}` N; saved must record `x.[any-taint]/∅ → ret.[any-taint]/∅` N of `m` | `r.[any-taint](markT)/∅` D | widened: the input is not inside the record premise (`a.g` excluded), so `r` can hold an untainted part | `nativeRecordLanes` `LocalRelationApplication.kt:21-29` (the residual lane), `toDemand` `RunMethodCallServices.kt:623-629` (DS12) |
| MD7 | 1, GROUP only | `a = src();` `// rule: AssignMark(markT, result.<any>)` | ZERO | `a.[any-taint](markT)` D | conditional: in the GROUP mark mode every run-1 TAINT fact is D; the default mode is FULL (`readRun1MarkMode` `RunConfig.kt:52-56`) | `run1Layer` `BlockRunState.kt:312`; `ApManager.kt:83`; `MarkCheck.kt:33` |

**Sites that set the D layer (VERIFIED, grep of `Layer.DEMAND`, `withLayer(Layer.DEMAND)`, `or edgeDemand`,
`demand = true` in `bidi/ap` and `bidi/engine`).**

| # | Site | Runs | Mark | D STAR result? | Code example |
| --- | --- | --- | --- | --- | --- |
| DS1 | start layer: `intrinsicInitialLayer` `AdmittedInitial.kt:11-16`; `initialFacts` `Demand.kt:20-22`; `startFact` `Reference.kt:388` | every run | TAINT | yes: every TAINT STAR start is D | `r = m(a);` with the caller fact `a.[any]` and the callee demand `x.[rw-any](markT)`: start `x.*(markT)` D (and its FLOW form `x.*` N, `RestrictedInitialPolicy.kt:77-79`); at `x.[ro-any](markT)` ES2 gives `x.$(markT)` D (§4.2) |
| DS2 | the same; admitted layer `admissionLayer` `AdmittedInitial.kt:25-27`, start `BlockRunState.kt:266` | restricted | FLOW | no: a FLOW STAR start is N; for mark `*` the admission keeps the intrinsic layer | `r = m(a);` with the added fact `a.*/∅` N at the demand entry `x.[rw-any]`: start `x.*/∅` N |
| DS3 | run-1 static and GROUP layers: `canonicalAdmission` `AdmittedInitial.kt:35`; `run1Layer` `BlockRunState.kt:311-313`, `:897-900`; `BlockRunState.kt:455`; `LocalRelationApplication.kt:161-165`; `RunMethodLocalServices.kt:429`; `BlockSummaryLinks.kt:287-288`; `LocalStaticInputRequests.kt:57`; `OwnedJoinedStaticWriterBinding.kt:78-106`; `Run1PointResume.kt:256`; `Run1StaticService.kt:420`; `RunMethodCallServices.kt:440`; GROUP projection `ApManager.kt:72,83`, `MarkCheck.kt:33`, `Summary.kt:60` | run 1 only (`config.run1`, `check(mode.run1)`, `isStaticControl` `SubscriptionManager.kt:237-238`, `JoinedStaticGuidance.kt:70`; GROUP is a run-1 mark mode, `RunConfig.kt:45-46`) | FLOW, TAINT | yes: static fields and GROUP-mark facts are D; no widening | `v = C.f;` (run 1) on the static STAR fact `static.C.f.*` D |
| DS4 | run-1 edge cover: `concat` `Reference.kt:362-364`; engine `EdgeApplication.kt:107-108`, `put` `:172-174`, `run1CoverFacts` `Conclusions.kt:102-118` | run 1 | FLOW, TAINT | yes: an exclusion is dropped (widening) | `x.f = z;` (TR3a) |
| DS5 | run-1 cleaner cover: `cleanRes` `Reference.kt:432-439`; engine `Clean.kt:191` (an `[any-taint]` D fact, not STAR) | run 1 | FLOW, TAINT | yes: an exclusion is dropped (widening) | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` (CL13) |
| DS6 | all-marks primitive cleaner strictly below a STAR fact: engine `Clean.kt:202`; `concPart` `Reference.kt:506`. Only a path that ends in an array element: a path that ends in a field is lowered to read, clean, write-back (S16, `lowerCleaner` `JIRRuleForms.kt:615-622`), and the keep edge of the write adds the field to the exclusion | every run | TAINT | CURRENT: yes, the same D fact; the cleaned part keeps its claim of `markT` (widening). NEW (U-K11 (b)): the FLOW rule CL4, `x.*(markT)/{f}` D + `x.f.[rw-any](markT)` D; the claim is kept | `clean(x);` `// rule: RemoveAllMarks(arg(0).f[*])` on `x.*(markT)` D (CL10) |
| DS7 | `layer = c.layer or edgeDemand` `EdgeApplication.kt:81`, `:136`; may edges `MicroEdge.kt:32` (target `[any]` or conjunctive) | every run | FLOW, TAINT | no new one: a may edge has an `[any]` target, or in B a `$` target (`revTails` `Reference.kt:566-580`), so the result is `[any]` or `$`; a conjunctive edge: DS9, DS10; a D input keeps its layer | `y = r(x);` `// rule: CopyAllMarks(arg(0) → result.<any>)` (TR10) |
| DS8 | D callee rows: `applySummaryPart` `Summary.kt:150` (`edgeDemand = g.layer == DEMAND`) | every run | FLOW: no (NZ-R1; CURRENT: the NZ4 rows, the gap); TAINT: yes | FLOW: a FLOW D fact at an exit is `[any]` (this table), so a FLOW D row has an `[any]` target; TAINT: the D STAR row of a TAINT STAR start | `r = w(x);` with the callee row `a.*(markT)/∅ → ret.*(markT)/∅` D of the TAINT start `a.*(markT)` (CA14) |
| DS9 | F conjunctive edges: source edges from ZERO (`SourceRuleOccurrence.kt:35-38`); `ConjunctiveEdge` targets `$` or `[any-taint]` (`Primitives.kt:87-93`) | F | TAINT | no | `a = src();` (SR1) |
| DS10 | B reversed conjunctions `StatementSummary.kt:59-66` | B | TAINT | no: a literal is `$` or `[any]` (`Primitives.kt:90`) | `r = q(x, z);` with the CO1 rule, read backward (CO2) |
| DS11 | B condition seeds: `seedFact` `RunMethodLocalServices.kt:487-493` (`targetTree` rejects STAR, `ApOps.kt:170`); tree seed `CaptureTree.kt:69` | B | TAINT | no: `$` or `[any]` | `sink(y);` with the SK1 rule: its B seed (S3) |
| DS12 | native must-record demotion: `nativeRecordLanes` `LocalRelationApplication.kt:21-29`, `:155`; `RunMethodCallServices.kt:99`, `toDemand` `:623-629` | F restricted | TAINT | no: a must record gives `[any-taint]` or `[any]` results | `r = w(x);` with the caller fact `x.[any-taint](markT)/{g}` N and the TAINT must record `a.[any-taint](markT)/∅ → ret.[any-taint](markT)/∅` N: the caller fact is not inside the record premise, so its lane is demoted: `r.[any-taint](markT)` D (INFERENCE) |
| DS13 | record views: `applyRecordLeafPart` `Summary.kt:171`; `mustRecordReadView`, `reverseRecordLeaf` `Reference.kt:92-127` | restricted | FLOW, TAINT | no: the D result of a view is `[any]` | `y = w(x);` read in B through a record view (RV1) |
| DS14 | `limit` `Limit.kt:14-17`, `Reference.kt:396-403`; `above`/`below` D shapes `Reference.kt:283-316`; `normalize` `:375-378`; selected-mark STAR cleaner `Clean.kt:200-201` | every run | FLOW, TAINT | no: `[any]` D, or `$` D (`normalize` makes a FLOW `$` D fact `[any]`) | `y = x.f;` (TR1) |
| DS15 | restriction: `restrictRaw` `Demand.kt:59`, `packRestrictedSelections` `Demand.kt:126-128` | restricted | FLOW, TAINT | FLOW: no (NZ-R1); CURRENT: one, NZ4 (§5.1): a FLOW `[any]` row restricted at a concrete-mark `$` exit gives `$` D (mark `*`), and `normalizeFlowSummaryConclusion` makes it `*/∅` D, the gap the NZ fix removes; TAINT: no; the layer of the row is kept | `r = m(a);` with the TAINT entry `a.[rw-any](markT)` and the exit `ret.$(markS)`: the FLOW-form row `a.*/∅ → ret.[rw-any]` D gives `a.*/∅ → ret.$` D (CURRENT: stored as `a.*/∅ → ret.*/∅` D) |
| DS16 | loop precision probe `MethodBlockRuntime.kt:890` | restricted | FLOW, TAINT | no: a query packet (engine only); no fact is emitted | — |

Verdict (user question "can we have `.*` at the demand layer on the later runs?"):

1. FLOW, restricted runs, F and B: no. FLOW STAR starts are N (DS2), and no operation gives a D STAR result from an N
   input (DS7-DS16), with the NZ fix (NZ-R1, §5.1). CURRENT has one site, NZ4, a widening found in round 8 (VERIFIED in
   code, not measured); the NZ fix removes it (U-K16).
2. TAINT, every run: yes. Every TAINT STAR start is D (DS1); D TAINT STAR rows carry it to callers (DS8). CURRENT: the
   array-element cleaner below (DS6) drops the claim on the cleaned part; NEW (U-K11 (b)): it keeps the claim (CL10).
3. Run 1: yes, FLOW and TAINT, by the covers (DS4, DS5) and the static and GROUP layers (DS3).

Kinds of a read below a D STAR fact (user, 2 Dec; U-K11 (b)): run 1: `rw` (DS3-DS5: a cover can hide a dropped
exclusion; TR3a', BR7a). Later runs: TAINT `ro` (TR3, BR7): its D layer comes from the start, and the only later-run
widening keeps the claim (CL10, `taint_clean_kept_ro`). FLOW (TR3c, BR7c): `ro` as decided; NZ-R1 keeps the input free
of widenings.
The key rule reads only FLOW rows (§2.3).

### K.3 Reversal

Blurb: a row read in the other direction swaps its premise instance and its target region; `ro` and `wo` swap.

```
reverse(premise → target, conn) := target → premise with flip(conn)(target', source') := conn(source', target')
reverse(ro) = wo ;  reverse(wo) = ro ;  reverse(rw) = rw
ro(region, Inst, conn)  ⇔  wo(Inst, region, flip(conn))         -- the same formula with the names swapped
wo(region, Inst, conn)  ⇔  ro(Inst, region, flip(conn))
```

Proof: `ro(region, Inst, conn) = ∀ t ∈ region. ∃ s ∈ Inst. conn(t, s)`. `wo(Inst, region, flip(conn)) = ∀ s' ∈ region.
∃ t' ∈ Inst. conn(s', t')`. Rename `s' := t`, `t' := s`. The `wo` case is the same.

| Theorem | Statement |
| --- | --- |
| `reverse_ro_iff`, `reverse_wo_iff` | the two equivalences above (`Iff.rfl`) |
| `Kind.reverse_sound`, `Kind.reverse_complete` | a row of kind `kind` is a reversed row of kind `reverse(kind)`, and back |
| `Kind.reverse_reverse`, `Kind.reverse_join`, `flip_flip` | reversal is an involution and commutes with the join |
| `wo_widen`, `ro_narrow` | a wider target region keeps `wo`; a smaller one keeps `ro` |

Where a row changes direction: record views (an F record read by the B run, §2.4) and reversed statement and rule edges
(`revEdge` `Reference.kt:553`; `StatementSummary.reversed` `interp/StatementSummary.kt:59-66`). A demand pair keeps the
kind of its producer row; the consumer reads it reversed as its own claim (§7.3, `transport_sound`). C2 reads the pair
kind as written, joined per entry pattern (`entryKind`, §4).

### K.4 Lattice and join

Blurb: two derivations at one position give one row; its kind is the conservative join (U-K1 (a), DECIDED). Round 8: a
row that covers another row joins the lifted kind of the covered row (§6), and every change is re-delivered.

| join | `ro` | `wo` | `rw` |
| --- | --- | --- | --- |
| `ro` | `ro` | `rw` | `rw` |
| `wo` | `rw` | `wo` | `rw` |
| `rw` | `rw` | `rw` | `rw` |

```
ro, wo < rw                                               -- rw is the top (no claim)
kind1.Holds → (kind1 ⊔ kind2).Holds                       -- conservative: the join holds on each derivation
changes(storedRow) ≤ 1                                    -- a stored kind changes once at most: ro → rw or wo → rw
re-delivery on every change (ro → rw, wo → rw)            -- round 8 (user): caller kinds made from the row decay too
cover: coveringKind := coveringKind ⊔ lift(coveredKind)   -- round 8 (user): a cover joins like an equal position (§6)
```

| Theorem | Statement |
| --- | --- |
| `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_rw` | a semilattice with top `rw` |
| `Kind.join_holds_left`, `Kind.join_holds_right` | the join is conservative |
| `Kind.join_change_rw`, `changes_rw`, `changes_le_one` | at most one kind change per stored row |
| `fold_perm`, `join_swap` | the joined kind does not depend on the arrival order |
| `fold_ro_iff` | the final kind is `ro` exactly when every derivation is `ro` |
| `liftBelow_sound`, `liftBelow_ro_vector`, `cover_join_sound` | the lift of a covered row below: `wo → wo`, `ro → rw`, `rw → rw`; the joined kind holds on the covering and the covered derivations |

**The entry kind in a run (PROPOSED text, round 17, VG14; the code facts are VERIFIED).** C2 reads `entryKind` (§4). The
pairs of a run are in a frozen store: the hand-off after run k fills a new `DemandStore.Builder` with the rows of run k
(`HandOff.kt:77`, `:120`, `:201`), and `build()` freezes it (`DemandStore.kt:502-559`, `FrozenDemandTrie`) before run
k+1 starts. So `entryKind` does not change during a run, and C2 needs no re-delivery; the re-delivery above acts on rows.
No pair of run k−1 is carried into the store of run k+1 (the static carry and the run-1 completion views,
`DemandStore.kt:420-424`, are not read here), so `entryKind` can change in either direction from run to run. Each run
reads only its own store; by EM1 a joined kind gives at least the starts of each of its pairs.

```
entryKind_k(pattern) := ⊔ pairKind of the pairs of pattern in the store built from the rows of run k−1   -- fixed in run k
```

Examples (F consumer runs; `r = m(a);` with the added fact `a.*(markT)/∅` D; the callee entry pattern `x.[any](markT)`):

| # | Pairs in the store of the run | `entryKind` | C2 starts | Why |
| --- | --- | --- | --- | --- |
| VK1 | run 3: (`x.[ro-any](markT)`, `ret.*(markT)/∅`), from a B row of run 2 | `ro` | `x.$(markT)` D (ES2b) | one pair |
| VK2 | run 3: VK1 and (`x.[wo-any](markT)`, `ret.g.*(markT)/∅`), both from B rows of run 2 | `ro ⊔ wo = rw` | `x.*(markT)/∅` D and its FLOW form `x.*/∅` N (CURRENT) | the builder joins them before `build()`; EM1: the starts cover `x.$(markT)` |
| VK3 | run 5: only the VK1 pair (run 4 made no `wo` row for this entry) | `ro` | `x.$(markT)` D | nothing is carried from run 3: the kind returns to `ro` |
| VK4 | run 3 as VK1; during run 3 a row of `m` changes `ro → rw` (K.4) | `ro` | `x.$(markT)` D for the whole run | the change re-delivers the row in run 3; its pair goes to the store of run 4 |

# Part A. Operations

## 1. Non-call statements

Blurb: one statement edge (a move, a read, a write) on one fact. F applies the statement edges, B the reversed edges, both
with `concat` (`Reference.kt:274-316`). No rule edges here (§3). A read of a `*` fact from above is the promotion: CURRENT
gives `[any]` D.

### 1.1 Forward

| # | Code | Fact before | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- |
| TR1 | `y = x.f;` | `x.*/excl` N, `f ∉ excl` | `y.[any]` D | `y.[ro-any]` | every part of `y` is a part of `x.f` | CHANGED (`promotion_ro`) |
| TR2 | `y = x.f;` | `x.*/excl` N, `f ∈ excl` | none | none | the read meets an excluded accessor | CURRENT |
| TR4 | `y = x.f;` | `x.[ro-any]` | `y.[any]` D | `y.[ro-any]` | a part of an `ro` value is `ro` | CHANGED (`sub_read_ro`) |
| TR5 | `y = x.f;` | `x.[wo-any]` or `x.[rw-any]` | `y.[any]` D | `y.[rw-any]` | parts with no source (not `ro`); premise parts outside `x.f` reach nothing in `y` (not `wo`) | CHANGED (`sub_read_cut_not_ro`, `sub_read_not_wo`) |
| TR3 | restricted: `y = x.f;` | `x.*(markT)/excl` D: a TAINT STAR start (DS1), `f ∉ excl` | `y.[any](markT)` D | `y.[ro-any](markT)` | the D layer comes from the start, not a widening; the array-element cleaner keeps the claim (CL10) | CHANGED, U-K11 (b) (`promotion_ro`, `demand_row_keeps`, `taint_clean_kept_ro`) |
| TR3a | run 1: `x.f = z;` (keep `x.* → x.*/{f}`) | `x.*/∅` N | `x.*/∅` D: the run-1 cover drops `{f}` (DS4) | same | the widening; no `[any]` is made | CURRENT |
| TR3a' | run 1: `y = x.f;` | `x.*/∅` D: the TR3a result (DS4) or the CL13 result (DS5); a static or GROUP-mark start (DS3) is the same D STAR fact | `y.[any]` D | `y.[rw-any]` | `x.f` holds `z` (not `ro`); the old `x.f` is gone (not `wo`) | CHANGED (`demand_star_read_not_ro`, `demand_star_read_not_wo`) |
| TR3c | restricted: `y = x.f;` | `x.*/excl` D, FLOW | `y.[any]` D | `y.[ro-any]` | no later-run FLOW widening (user, 2 Dec); the NZ fix keeps it so (NZ-R1) | CHANGED (`promotion_ro`, `demand_row_keeps`) |
| TR8 | `y = x;` | `x.*/excl` N | `y.*/excl` N | same | a copy | CURRENT |
| TR6 | `y = x;` | `x.[ro-any]`; `x.[wo-any]`; `x.g.[rw-any]` | `y.[any]` D; `y.[any]` D; `y.g.[any]` D | `y.[ro-any]`; `y.[wo-any]`; `y.g.[rw-any]` | a copy keeps the relation | CHANGED (`move_keeps`) |
| TR6' | `y.g = x;` | `x.[ro-any]`; `x.[wo-any]` | `y.g.[any]` D | `y.g.[ro-any]`; `y.g.[wo-any]` | as TR6: the whole value moves | CHANGED (`move_keeps`) |
| TR9 | `x.g = z;` | `x.*/excl` N | `x.*/(excl ∪ {g})` N | same | the keep `x.* → x.*/{g}` | CURRENT |
| TR7 | `x.g = z;`, every run | `x.[ro-any]` or `x.[wo-any]` | `x.[any]` D: an `[any]` fact has no exclusion slot, so the keep loses `{g}` (`ApOut.kt:29`; ap.md §7.4) | `x.[rw-any]` | `x.g` holds `z` (not `ro`); the old `x.g` reaches nothing (not `wo`) | CHANGED (`kill_not_ro`, `kill_not_wo`); no slot `x.[ro-any]/{g}` (U-K5 (b), DECIDED round 18) |
| TR14 | `y = x;` | `x.[ro-any]` | `y.[any]` D with `∅`: `normalize` runs after every step (`Reference.kt:378`) | `y.[ro-any]` D with `∅`: `normalize` keeps the kind | an `[any]` fact already has `∅` | CHANGED (`Reference.kt:378`) |
| CT1 | `b.f = c;` `// field limit 1` | `c.g.*/∅` N (`factExcl ⊆ premiseExcl`); or `c.g.*(markT)/∅` D, TAINT, restricted run (U-K11 (b)) | `b.f.g.*` cut to `b.f.[any]` D | `b.f.[wo-any]` | every premise location lands in `b.f.g`; `b.f.h` holds something else (not `ro`) | CHANGED (`cut_star_wo`, `cut_not_ro`) |
| CT2 | `b.f = c;` `// field limit 1` | `c.g.*/{h}` N (`factExcl ⊄ premiseExcl`); or a run-1 D STAR fact `c.g.*/∅` D | `b.f.[any]` D | `b.f.[rw-any]` | the premise location `x.h` reaches no part of `b.f` (not `wo`); `b.f.h` has no source (not `ro`) | CHANGED (`cut_star_exclusion_not_wo`, `cut_not_ro`) |
| CT3 | `b.f = c;` `// field limit 1` | `c.g.[ro-any]` | `b.f.[any]` D | `b.f.[rw-any]` | the cut adds parts with no source (not `ro`); an `ro` value claims no `wo` | CHANGED (`cut_not_ro`, `sub_read_not_wo`) |
| CT4 | `b.f = c;` `// field limit 1` | `c.g.[wo-any]` | `b.f.[any]` D | `b.f.[wo-any]` | the cut keeps every source | CHANGED (`cut_keeps_wo`) |
| CT5 | `b.f = c;` `// field limit 1` | `c.g.[rw-any]` | `b.f.[any]` D | `b.f.[rw-any]` | no claim | CHANGED |
| CT6 | `b.f = c;` `// field limit 1` | `c.g.$` N in a `$` start `x.$` (mark `*`) | `b.f.[any]` D | `b.f.[wo-any]` | the premise root lands in `b.f.g` (`wo`); `b.f.h` has no source (not `ro`) | CHANGED (`exact_start_wo`, `exact_start_not_ro`) |
| CT6x | `b.f = c;` `// field limit 1` | `c.g.$/{h}` N in the FLOW `$` start `x.$` (`x.h = w;` before) | `b.f.[any]` D | `b.f.[rw-any]` | the cut loses `{h}`: the start value of `x.h` reaches nothing, so after the NZ1 re-key `wo` would be false (NZE5); `b.f.h` has no source (not `ro`) | PROPOSED (round 20, LX, U-K23: needs the user's OK, §1 is VERIFIED; `cut_star_exclusion_not_wo`, `cut_not_ro`) |
| CT6' | `b.f = c;` `// field limit 1` | `c.g.$(markT)` D in the STAR start `y.*(markT)` (a `$` fact of CL5) | `b.f.[any]` D | `b.f.[rw-any]` | one premise location is connected | CHANGED (`exact_target_not_ro`, `exact_target_not_wo`) |
| CT7 | `b.f = c;` `// field limit 1` | `c.g.[any-taint]/excl` N | `b.f.[any]` D | `b.f.[rw-any]` | the cut adds parts with no source (not `ro`); a must fact claims no `wo` | CHANGED (`cut_not_ro`, `sub_read_not_wo`) |

The cut is `limit` (`Reference.kt:396-403`, `Limit.kt:14-17`): it counts fields and array elements and, at field limit 1,
cuts `b.f.g…` at the second one to `b.f.[any]` D with `∅` (VERIFIED for every CT row, E2 and E14). PROVED:
`cut_star_kinds` (the step machine gives `wo` for CT1 and `rw` for CT2).

### 1.2 Backward

| # | Code | Fact before | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- |
| BR1 | `y.f = x;` (reversed `y.f.* → x.*`) | `y.*/excl` N, `f ∉ excl` | `x.[any]` D | `x.[ro-any]` | every location of `x` flows into `y.f·rest` | CHANGED (`promotion_ro`) |
| BR2 | `y.f = x;` (keep `y.* → y.*/{f}`) | `y.*/excl` N | `y.*/(excl ∪ {f})` N | same | the keep | CURRENT |
| BR3 | `y = x.f;` (reversed `y.* → x.f.*`) | `y.*/excl` N | `x.f.*/excl` N | same | identity | CURRENT |
| BR4 | `y = z;` | `y.[ro-any]`; `y.g.[wo-any]` | `z.[any]` D; `z.g.[any]` D | `z.[ro-any]`; `z.g.[wo-any]` | a copy keeps the relation | CHANGED (`move_keeps`) |
| BR4' | `y = x.f;` (reversed `y.* → x.f.*`) | `y.[ro-any]`; `y.[rw-any]` | `x.f.[any]` D | `x.f.[ro-any]`; `x.f.[rw-any]` | as BR4 | CHANGED (`move_keeps`) |
| BR5 | `y.f = x;` (the fact above the reversed `y.f.* → x.*`) | `y.[ro-any]`; `y.[wo-any]` or `y.[rw-any]` | `x.[any]` D | `x.[ro-any]`; `x.[rw-any]` | as TR4, TR5 | CHANGED (`sub_read_ro`; `sub_read_cut_not_ro`, `sub_read_not_wo`) |
| BR6 | `y.f = x;` (keep) | `y.[ro-any]` or `y.[wo-any]` | `y.[any]` D | `y.[rw-any]` | the old `y.f` does not flow into the premise | CHANGED (`kill_not_ro`, `kill_not_wo`) |
| BR7 | restricted: `y.f = x;` | `y.*(markT)/excl` D (TAINT), `f ∉ excl` | `x.[any](markT)` D | `x.[ro-any](markT)` | as TR3 | CHANGED, U-K11 (b) (`promotion_ro`) |
| BR7a | run 1: `y.f = x;` | `y.*/∅` D: a run-1 D STAR fact (DS3-DS5, as TR3a') | `x.[any]` D | `x.[rw-any]` | as TR3a' | CHANGED (`demand_star_read_not_ro`, `demand_star_read_not_wo`) |
| BR7c | `y.f = x;` | `y.*/excl` D, FLOW, restricted | `x.[any]` D | `x.[ro-any]` | as TR3c | CHANGED (`promotion_ro`) |
| CT8 | `c = b.f;` `// field limit 1` (reversed `c.* → b.f.*`) | `c.g.*/∅` N in the B start `d.*/∅`; or `c.g.$` N in the B start `d.$` (mark `*`) | `b.f.g.*` cut to `b.f.[any]` D | `b.f.[wo-any]` | every premise location comes from below `b.f` | CHANGED (`cut_star_wo`, `cut_not_ro`; `exact_start_wo`) |
| CT8x | `c = b.f;` `// field limit 1` (reversed `c.* → b.f.*`) | `c.g.$/{h}` N in the FLOW B start `d.$` | `b.f.[any]` D | `b.f.[rw-any]` | as CT6x, reversed | PROPOSED (round 20, LX, U-K23) |
| CT9 | `c = b.f;` `// field limit 1` | `c.g.*/{h}` N in the B start `d.*/∅` | `b.f.[any]` D | `b.f.[rw-any]` | the premise location `d.h` does not come from `b` | CHANGED (`cut_star_exclusion_not_wo`, `cut_not_ro`) |
| CT10 | `c = b.f;` `// field limit 1` | `c.g.[ro-any]`; `c.g.[wo-any]` | `b.f.[any]` D | `b.f.[rw-any]`; `b.f.[wo-any]` | as CT3, CT4 | CHANGED (as CT3, CT4) |

## 2. Calls: summary application

Blurb: a callee row applied to a caller fact at a call; the kind of the result is the maximal sound kind of the
composition. The key rule (§2.3) is the only NEW rule of summary application; the NEW C2 rules are in §4.

### 2.1 Call kind

```
callKind(callerFact, row) :=                       -- row src.*/rowExcl → dst.[rowKind]
  ro  if rowKind = ro and the caller fact covers Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ rowExcl                                 (cover_at)
      | a.*/callerExcl N above src, first(src − a) ∉ callerExcl  (record views only)  (cover_above)
      | a.[ro-any] at or above src                                                   (cover_may)
  wo  if rowKind = wo and the caller fact maps Inst(premiseExcl) into Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ premiseExcl, rowExcl ⊆ premiseExcl       (into_at)
      | a.*/callerExcl N below src, callerExcl ⊆ premiseExcl  (read only if first ∉ rowExcl)  (into_below)
      | a.[wo-any] below src, or at src with rowExcl = ∅                              (call_wo, cut_keeps_wo)
      | a.$/E of a FLOW $ start, read as a.*/E of the re-keyed start x.*/∅ (premiseExcl = ∅; LX, U-K15):
        E = ∅ and rowExcl = ∅ at src (into_at), or E = ∅ and first ∉ rowExcl below src (into_below)
      | a.$ of a TAINT $ start (instance Root) at src, or below src with first ∉ rowExcl  (exact_into; PROPOSED, U-K22)
  rw  otherwise
-- an N must added fact: the key rule (§2.3), or the D reply callerDst.[rw-any] (CA12)
```

`a.*/callerExcl N` stands for every STAR caller fact that keeps its identity claim (K.2): N, or D in a restricted run
(U-K11 (b)). A run-1 D STAR caller fact gives `rw`.

`a.$/E of a FLOW $ start` (DECIDED, user, round 20: "turn wo into rw at the caller side, if we lose the exclusion"):
NZ1 re-keys the start `x.$` to `x.*/∅` and keeps the kind, so the fact reads as `a.*/E`; `E ≠ ∅` is a lost exclusion:
`rw` (CA19). `a.$ of a TAINT $ start` (PROPOSED, round 17, VG13, U-K22): a TAINT `$` start is not re-keyed; the fact holds
the premise root, so its instance is `Root` (as CT6). In a restricted run it reads a STAR row by `overlap` (`satisfies`
`Reference.kt:197-198`). A `$` fact of a STAR start holds one premise location: `rw` (CA17). Without U-K22 (a) every `$`
caller fact of a TAINT `$` start gives `rw` ("otherwise").

A STAR added fact reads only callee premises at or above it; a deeper premise only in a saved record read in the other
direction (`SAVED_OPPOSITE`, `satisfies` `Reference.kt:189-191`).

| # | Dir | Code | Caller fact | Callee row | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CA1 | F, B | `y = w(x);` | `x.*/∅` N at `a` | `a.*/∅ → ret.[ro-any]` D | `y.[any]` D | `y.[ro-any]` | the caller fact covers the row instance | CHANGED (`call_ro`, `cover_at`) |
| CA2 | F, B | `y = w(x);` | `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` D | `y.[any]` D | `y.[rw-any]` | `{g} ⊄ ∅`: a row that reads `g` gives `y` the value at `x.g`, which is not a premise location (not `ro`); an `ro` row claims no `wo`; with `f`: the loss Q5 | CHANGED (`c1_needs_cover`, `sub_read_not_wo`, `c1_lost_precision`) |
| CA3 | B | `y = w(x);` | `y.*/∅` N above the view premise `ret.f.*/∅` (`SAVED_OPPOSITE` reads it, `satisfies` `Reference.kt:189-191`) | F record `a.[any-taint]/∅ → ret.f.[any-taint]/∅` N (saved by R1), read through its view `ret.f.*/∅ → a.[wo-any]` D (RV1) | `x.[any]` D | `x.[rw-any]` | the premise locations of `y` outside `y.f` reach no location of `x` (not `wo`); a `wo` view claims no `ro` | CHANGED (`callKind`: no `wo` case above `src`) |
| CA4 | F, B | `y = w(t);` | `t.[ro-any]` at `a` | `a.*/∅ → ret.[ro-any]` D | `y.[any]` D | `y.[ro-any]` | `ro` of `ro` | CHANGED (`cover_may`) |
| CA5 | F, B | `y = w(t);` | `t.[rw-any]` or `t.[wo-any]` at `a` | `a.*/∅ → ret.[ro-any]` D | `y.[any]` D | `y.[rw-any]` | `t` has parts with no premise source; an `ro` row claims no `wo` | CHANGED (`field_move_rw`, `sub_read_cut_not_ro`, `sub_read_not_wo`) |
| CA6 | F, B | `y = w(p);` | `p.f.*/∅` N below `a` | `a.*/∅ → ret.[ro-any]` D, `ret` from `a.g` | `y.[any]` D | `y.[rw-any]` | the row reads `a.g`, which has no premise source | CHANGED (`c1_needs_cover`, `sub_read_not_wo`) |
| CA7 | F, B | `y = w(x);` | `x.*/∅` N at `a` | `a.*/∅ → ret.f.[wo-any]` D (a cut, CT1) | `y.f.[any]` D | `y.f.[wo-any]` | every caller instance location lands in `y.f` | CHANGED (`call_wo`, `into_at`) |
| CA8 | F, B | `y = w(p);` | `p.f.*/∅` N below `a` | `a.*/∅ → ret.f.[wo-any]` D (as CA7) | `y.f.[any]` D | `y.f.[wo-any]` | as CA7 | CHANGED (`call_wo`, `into_below`) |
| CA9 | F, B | `y = w(b);` | `b.f.[wo-any]` below `a` | `a.*/∅ → ret.f.[wo-any]` D (as CA7) | `y.f.[any]` D | `y.f.[wo-any]` | `wo` of `wo` | CHANGED (`call_wo`, `cut_keeps_wo`) |
| CA10 | F, B | `y = w(x);` | `x.*/∅` N; `x.[ro-any]` | `a.*/∅ → ret.[rw-any]` D (a pass rule, TR10) | `y.[any]` D | `y.[rw-any]`; `y.[rw-any]` | an `rw` row claims nothing | CHANGED (`empty_conn_rw`) |
| CA11 | F, B | `y = w(x);` | `x.*/excl` N | `a.*/∅ → ret.*/∅` N | `y.*/excl` N | same | a STAR row | CURRENT |
| CA12 | F | `r = m(a);` | `a.[any-taint]/{g}` N (the key rule does not fire: K2) | `x.*/∅ → ret.[ro-any]` D | `r.[any]` D | `r.[rw-any]` | the premise instance is not inside the instance of the added fact; a must fact claims no `wo` | CHANGED (`e12_premise_not_inside`, `sub_read_not_wo`) |
| CA13 | F | `y = w(x);` | `x.*/∅` N | `a.*/∅ → ret.[rw-any]` D (TR1, then TR7); start `a.r.*/∅` exists (row `a.r.*/∅ → ret.*/{g}` N), not read | `y.[any]` D | `y.[rw-any]` | the row of `a.*` is `rw`; a STAR added fact does not read the deeper start `a.r.*` | CHANGED |
| CA15 | F, B | `y = w(x);` | `x.$/∅` N at `a`, a fact of the FLOW `$` start `p.$` (`x = p;` before) | `a.*/∅ → ret.f.[wo-any]` D (a cut, CT1) | `y.f.[any]` D | `y.f.[wo-any]` | read as `x.*/∅` of `p.*/∅` (NZ1): every `p.q` is at `a.q` and lands in the region of `y.f`; `y.f.h` holds something else (not `ro`) | DECIDED (user, round 20, LX; `into_at`, `cut_not_ro`) |
| CA16 | F, B | `y = w(q);` | `q.f.$/∅` N below `a`, a fact of the FLOW `$` start `p.$` (`q.f = p;` before) | `a.*/∅ → ret.f.[wo-any]` D (as CA15); `f` is not in the row exclusion `∅` | `y.f.[any]` D | `y.f.[wo-any]` | read as `q.f.*/∅` (NZ1): every `p.q` is at `a.f.q`, an admitted location of the row instance, so it lands in the region of `y.f` | DECIDED (user, round 20, LX; `into_below`) |
| CA19 | F, B | `y = w(x);` | `x.$/{h}` N at `a`, a fact of the FLOW `$` start `p.$` (`x = p; x.h = z;` before) | `a.*/∅ → ret.f.[wo-any]` D (as CA15) | `y.f.[any]` D | `y.f.[rw-any]` | the exclusion `{h}` is lost: the start value of `p.h` reaches nothing (LX) | DECIDED (user, round 20, LX; `into_at` needs `{h} ⊆ ∅`) |
| CA17 | F, B | `y = w(x);` | `x.$(markT)` D at `a`, a fact of the STAR start `p.*(markT)` (a `$` fact of CL5) | `a.*(markT)/∅ → ret.f.[wo-any](markT)` D (CT1, TAINT) | `y.f.[any](markT)` D | `y.f.[rw-any](markT)` | the fact holds one premise location; the other premise locations reach nothing (not `wo`) | CHANGED (`exact_star_call_not_wo`, `cut_not_ro`) |
| CA18 | F, B | `y = w(x);` | `x.$/∅` N at `a`, a fact of the FLOW `$` start `p.$` | `a.*/∅ → ret.[ro-any]` D (TR1 at `ret = a.f;`) | `y.[any]` D | `y.[rw-any]` | `y` holds `p.f·rest`, not the root (not `ro`); an `ro` row claims no `wo` | CHANGED (`exact_call_not_ro`, `sub_read_not_wo`) |

A kind is `rw` at a call only by `callKind`; a callee must start is not part of the meaning (R3-4).

Does not occur: an `ro` record view, so the `cover_above` case of `callKind` has no JVM instance (CA3 in round 6).
Every view with an `[any]` result has the kind `wo`: it reads an N must record (`mustRecordReadView`
`Reference.kt:91-110`; RV1, RV2), and RV3 does not occur (§2.4). A STAR caller fact above a view premise gives `rw` (CA3).

### 2.2 D rows at a call

Blurb: a callee row in the D layer is applied with `edgeDemand` (`Summary.kt:150`). A must or `*`-mark `$` fact through
a D edge becomes `[any]` D (LD1: `normalize` `Reference.kt:376-377`; engine `EdgeApplication.kt:90`, `:109-110`, `:118`).

| Case | Where | Result kind |
| --- | --- | --- |
| FLOW D row, restricted run | target `[any]` (DS8; NZ-R1) | `callKind` (§2.1); no LD1 case |
| TAINT D row with a STAR target (a TAINT STAR start, DS1) | CA14 | restricted: `callKind`, as a FLOW row (U-K11 (b)); run 1: `rw` |
| B `$` start `y.$` through the reversed may edge `y.[any] → x.[any]` | BR9 (§3.2); BR8 does not occur | `rw` |

| # | Dir | Code | Caller fact | Callee row | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CA14 | F | `r = w(x);` | `x.[any-taint](markT)/∅` N; or `/{g}` | `a.*(markT)/∅ → ret.*(markT)/∅` D, the row of the TAINT start `a.*(markT)` D | `r.[any](markT)` D (LD1) | restricted: `r.[ro-any]`; with `/{g}`: `r.[rw-any]`; run 1: `r.[rw-any]` | the D row keeps the identity; after a CL10 cleaner of `a.f[*]` the rows are `a.*(markT)/∅ → ret.*(markT)/{f}` D and the residual `a.*(markT)/∅ → ret.f.[rw-any](markT)` D | CHANGED, U-K11 (b) (`mustRec_iff_ro`, `call_ro`; `kill_not_ro`, `sub_read_not_wo`) |

### 2.3 The key rule

Blurb: the only NEW rule of summary application (F, restricted runs): an N must added fact that contains the premise instance of an `ro` row
gives the N fact `callerDst.[any-taint]/∅` instead of the D reply `callerDst.[any]`.

```
keyRule(addedFact, row) :=                                   -- summary application at a call, forward restricted run
  addedFact = a.actualPath.[any-taint]/actualExcl, layer N                -- actualPath: after the call maps a to x
  row       = x.starPath.*/premiseExcl → dst.[ro-any]                     -- a row of a STAR start, mark *
  the added fact reads the row                                            -- CURRENT: satisfies, overlap
  instanceCovers(actualPath, starPath, actualExcl, premiseExcl) :=        -- the added fact contains the premise instance
      starPath = actualPath  ∧  actualExcl ⊆ premiseExcl                       -- at (premiseExcl = ∅, §4)
    ∨ actualPath ≺ starPath  ∧  first(starPath − actualPath) ∉ actualExcl      -- above
  ⇒ the produced fact callerDst.[any-taint]/∅ N   INSTEAD OF   the D reply callerDst.[any] D
otherwise the D reply callerDst.[rw-any] (CA12)
```

| Item | Content |
| --- | --- |
| soundness | `instance_covers_sound`: every premise-instance location is a location of the added-fact instance; `key_produce_sound` (from `key_claim`): every target location is tainted |
| R0 | one fact replaces one fact at the same path (`key_rule_count`, `key_rule_paths`) |
| inputs | the kind of the row, the added fact, the row premise; no other start, no exit, no flag (R3-4, R3-5) |
| scope | forward restricted runs, FLOW rows; run 1 has no must starts (C2 runs after run 1), so a run-1 firing would always change the layer (V2, §8.6) |
| engine sites | the added fact above the row premise: `EdgeApplication.kt:89-92`; at the row premise: `EdgeApplication.kt:117-128`; reference `concat` `Reference.kt:333-365` |
| rejected | the drop form (no fact): without a covering result it loses the target (`drop_form_uncovered`); it needed a flag (R3-4) |

The Row cell gives the callee row; a start that another call site made is named there.

| # | Code (caller) | Added fact | Row | Condition | After: OLD | After: NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| K1 | `r = m(a);` | `a.[any-taint]/∅` N at `x` | `x.*/∅ → ret.[ro-any]` D | at, `∅ ⊆ ∅` | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`key_sound_at`, `key_produce_sound`) |
| K2 | `r = m(a);` | `a.[any-taint]/{g}` N at `x` | `x.*/∅ → ret.[ro-any]` D | at, `{g} ⊄ ∅` | `r.[any]` D | `r.[rw-any]` D | CHANGED (CA12, `e12_no_produce`; loss Q1) |
| K3 | `r = m2(a);` | `a.[any-taint]/{g}` N above `x.f` | `x.f.*/∅ → ret.[ro-any]` D; start `x.f.*/∅` exists (an added fact below the entry `x.[any]` at another call) | above, `f ∉ {g}` | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`key_sound_above`, `above_ignores_premise`) |
| K4 | `r = m2(a);` | `a.[any-taint]/{f}` N above `x.f` | `x.f.*/∅ → ret.[ro-any]` D (start `x.f.*/∅` exists, as K3) | `f ∈ {f}`: no read | none | none | CURRENT (`excluded_first_no_produce`) |
| K5 | `r = m(p);` | `p.f.[any-taint]/∅` N below `x` (reads by overlap) | `x.*/∅ → ret.[ro-any]` D; start `x.*/∅` exists (another call) | below: no | `r.[any]` D | `r.[rw-any]` D | CHANGED (CA12) |
| K6 | `r = m(a);` `// run 1` | `a.[any-taint]/∅` N; `a.*/∅` N | `x.*/∅ → ret.[ro-any]` D (run-1 policy start `x.*/∅` N) | run 1: not in scope (no must starts before C2) | `r.[any]` D | `r.[rw-any]` D (a must fact claims no `wo`); `r.[ro-any]` (`cover_at`, CA1) | CHANGED, no key rule |
| K7 | `r = m(a);` | `a.[any-taint](markT)/∅` D, TAINT (`normalize` keeps a concrete-mark must fact in D, `Reference.kt:375-380`; origins MD1-MD7, e.g. the KI2 result) | `x.*/∅ → ret.[ro-any]` D (the K1 row: FLOW, mark `*`) | D: no produce (the key rule needs N, U-K13 (a)) | `r.[any](markT)` D | `r.[rw-any](markT)` D: the D reply of a must caller fact, as CA12 | CHANGED, no key rule (U-K13 (a)) |
| K8 | `r = m3(a);` | `a.[any-taint]/∅` N | `x.*/∅ → ret.f.[wo-any]` D (a cut, CT1) | not `ro` | `r.f.[any]` D | `r.f.[rw-any]` D | CHANGED (CA12) |
| K9 | `r = m(a);` | `a.[any-taint]/∅` N | `x.*/∅ → ret.[ro-any]` D restricted by the concrete-mark exit demand `ret.*(markT)/exitExcl` (§5): the kind is kept | at | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`restrict_ro_kept`; the exit is not read) |
| K10 | `y = m(x);` | `x.*/∅` N; or `x.[wo-any]` (not a must added fact) | `x.*/∅ → ret.[ro-any]` D | not a must added fact | `y.[any]` D | `y.[ro-any]` (`cover_at`); `y.[rw-any]` (a `wo` caller under an `ro` row) | CHANGED, no key rule (§2.1) |
| K11 | `r = n(a);` | `a.[any-taint]/∅` N | `x.*/∅ → ret.*/∅` N | — | `r.[any-taint]/∅` N | same | CURRENT |
| K12 | `r = m(a);` | `a.[any-taint]/∅` N | the row of the must start `x.[any-taint]/∅ → ret.[any-taint]/∅` N | — | `r.[any-taint]/∅` N | same | CURRENT |
| K13 | `y = w(x);` `// B run` | `y.*/∅` N at `ret` (B has no `[any-taint]` added fact, `legalInitial`) | B row `ret.*/∅ → a.[ro-any]` D (BR1 in `w`) | no must added fact | `x.[any]` D | `x.[ro-any]` (`cover_at`) | CHANGED, no key rule (P-K1) |

The user wording (U-RO2 record): "produce `y.[any-taint]` NORMAL". The produced fact has `∅`: the row is `ro` on its whole
region.

### 2.4 Record reads and views

Blurb: a reader of the other direction reads a saved record through a view (ap.md §8.7, R3); the view reverses the
record claim (K.3).

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| RV1 | B | `y = w(x);` | `y.*/∅` N; the callee F record `a.[any-taint]/∅ → ret.[any-taint]/∅` N (saved by R1) | `x.[any]` D (view `ret.*/∅ → a.[any]` D) | `x.[wo-any]` | the record says every part of `y` comes from `x`, so every part of the B premise is reached | CHANGED (`must_view_wo`, `reverse_ro_iff`) |
| RV2 | B | `y = w(x);` | `y.*(markT)` D; the callee F record `a.[any-taint](markU)/∅ → ret.[any-taint](markT)/∅` N | `x.[any](markU)` D (view `ret.*(markT)/∅ → a.[any](markU)` D) | `x.[wo-any]` | as RV1 | CHANGED (`must_view_wo`) |

Sites: `mustRecordReadView` `Reference.kt:92-111`, `reverseRecordLeaf` `:117-127`, `RecordStore.kt:51`,
`applyRecordLeafPart` `Summary.kt:164-171`. A saved record of the same direction is a row: §2.1 (CA3: a view read from
above).

Does not occur: RV3, an N record `p.*/∅ → g.$` (mark `*`) read in the other direction (VERIFIED). No JVM edge has a `$`
target with mark `*`: `CopyAllMarks` gives `*` or `[any]`, `CopyMark` and sources give concrete marks
(`JIRRuleForms.kt:108-110`, `:566-567`); a restriction keeps a `*` conclusion whole (`meetConclusion`
`Reference.kt:222-223`), and an `[any]` row restricted at a `$` exit stays D, so R1 does not save it.

### 2.5 Static replies (run 1)

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| S2 | F, run 1 | `v = C.f;` | the run-1 static state of `C.f`: region `static.C.f.[any]` with the marks `{markT}` (another method wrote `markT` to `C.f`) | `static.C.f.[any](markT)` D (`Run1StaticService.kt:409-424`) | `static.C.f.[rw-any]` | a mark put on a static field, with no flow from the premise | CHANGED (`empty_conn_rw`); the code form is not traced (INFERENCE) |

## 3. Rules

Blurb: rule edges at a call or a statement: conditions (sources, sinks, conditional rules), pass rules and cleaners.

### 3.1 Conditions

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| SR1 | F | `a = src();` `// rule: source(result, markT)` | ZERO | `a.[any-taint](markT)` N or `a.$(markT)` (`JIRRuleForms.kt:481,536`) | same | no `[any]` | CURRENT |
| SK1 | F, B | `sink(y);` `// rule: sink(arg(0).<any>) if IsMarked(markT, arg(0).<any>)` | `y.[ro-any](markT)` D; `y.*(markT)` D | the sink literal `y.[any](markT)` (a pattern) meets the fact: the sink is reached in D | same | a pattern has no kind (§7.3 PD7) | CURRENT |
| CO1 | F | `r = q(x, z);` `// rule: CopyMark(markT → result) if IsMarked(markU, arg(0).<any>) && IsMarked(markV, arg(1))` (a conjunctive edge, `Primitives.kt:87-93`) | `x.[any](markU)`, `z.$(markV)` | `r.$(markT)` (or `r.[any-taint](markT)` by the rule) | same | no `[any]` | CURRENT |
| CO2 | B | `r = q(x, z);` `// rule: as CO1`, read backward (`StatementSummary.kt:59-66`; `may`, conjunctive) | `r.$(markT)` | `x.[any](markU)` D, `z.$(markV)` D | `x.[rw-any]` | the literal is a condition of the rule, not a source of the value of `r` | CHANGED (`empty_conn_rw`) |
| S3 | B | `sink(y);` `// rule: sink(arg(0).<any>) if IsMarked(markT, arg(0).<any>)`: the seed of the backward condition run (`seedFact` `RunMethodLocalServices.kt:487-493`, `treeSeed` `CaptureTree.kt:62-69`, `:504-515`) | ZERO (B10); the R2 capture tree of the F input at `y` has an `[any]` leaf at `f` | seed `y.[any](markT)` D (an `[any]` literal is not N) + tree leaf `y.f.[any](markT)` D | `y.[ro-any](markT)` + `y.f.[ro-any](markT)` | the seed is the start of the requirement; its fact is its own premise (INFERENCE) | CHANGED (`start_identity`); the seed premise is ZERO (B10) |

Does not occur (VERIFIED): SR2, a `*` fact above an edge with an `[any-taint]` target. Such edges start at ZERO or at
concrete-mark literals (`SourceRuleOccurrence.transfer` `:35-38`, `ConjunctiveEdge` `Primitives.kt:87-92`), and a
concrete-mark premise does not admit a `*` fact (`markSub` `Reference.kt:41`).

### 3.2 Pass rules

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| TR10 | F | `y = r(x);` `// rule: CopyAllMarks(arg(0) → result.<any>)` (edge `x.* → y.[any]`) | `x.*/∅` N; `x.[ro-any]` | `y.[any]` D | `y.[rw-any]` | a library that moves `x.f` to `y.g` matches the rule: `y` has a part with no source, `x` a part that reaches nothing | CHANGED (`field_move_rw`) |
| TR15 | F | `y = r(x);` `// rule: CopyMark(markT, arg(0) → result)` (`$` target, concrete mark) | `x.*(markT)` D | `y.$(markT)` D (`normalize` keeps a concrete `$`) | same | no `[any]` | CURRENT |
| BR9 | B | `y = r(x);` `// rule: CopyAllMarks(arg(0) → result.<any>)` (reversed edge `y.[any] → x.[any]`) | `y.[ro-any]`; `y.*/∅` N; `y.$` N (mark `*`, a `$` start) | `x.[any]` D | `x.[rw-any]` | as TR10, reversed | CHANGED (`field_move_rw`, `Kind.reverse_sound`) |

Sites: `below()` `Reference.kt:286`, `above()` `:308-310`, `:316`; engine `EdgeApplication.kt:114-128`, `:156`, `:161-163`;
JVM `CopyAllMarks` `JIRRuleForms.kt:566`, `RulePos.star()` `:110`, `CopyMark` `:567`; `revEdge` `Reference.kt:553-565`,
`revTails` `:566-580`.

Does not occur (VERIFIED): TR11, a rule edge `x.f.* → y.$` with mark `*`, and BR8, its reversal `y.$ → x.[any]`. The
JVM rule forms give `CopyAllMarks` → `from.* → to.*` or `to.[any]` and `CopyMark` → a concrete-mark `$` or `[any]`
edge (`JIRRuleForms.kt:566-567`, `RulePos` `:108-110`); with a concrete mark `normalize` keeps `$` D (TR15). The Go
front end does not use the bidirectional engine. A B `$` start through a reversed may edge is BR9.

### 3.3 Cleaners

Blurb: a cleaner cuts the taint of the cleaned locations (`cleanPos`, `wholeFlowClean`, `concPart`). A primitive cleaner
is its own reversal (ap.md §9.2), so each row holds in F and B.

| # | Dir | Code | Fact before | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| CL1 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0))` | `y.*/excl` N; `y.f.[ro-any]`; `y.[any-taint]/E` N | removed | removed | — | CURRENT |
| CL2 | F, B | `clean(z);` (another base) | `y.[ro-any]` | `y.[any]` D, unchanged | `y.[ro-any]`, unchanged | — | CURRENT |
| CL3 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` (the elements of `y.f`; no S16 lowering) | `y.[ro-any]` or `y.[wo-any]` | `y.[any]` D kept whole (`wholeFlowClean` `Reference.kt:472`) | `y.[rw-any]` | the elements of `y.f` lose the taint (not `ro`); premise elements reach no tainted location (not `wo`) | CHANGED (`kill_not_ro`, `kill_not_wo`) |
| CL4 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` | `y.*/excl` N | `y.*/(excl ∪ {f})` N + residual `y.f.[any]` D | residual `y.f.[rw-any]` | as CL3 | CHANGED (`kill_not_ro`, `kill_not_wo`) |
| CL5 | F, B | `clean(y);` `// rule: RemoveMark(markT, arg(0).<any>)` (reach `BELOW`) | `y.[any](markT)` or `y.*(markT)` | `y.$(markT)` in the layer | same | no `[any]` | CURRENT |
| CL6 | F, B | `clean(y);` `// rule: RemoveMark(markT, arg(0))` | `y.[any](markT)` | `y.[any](markT)` D | `y.[rw-any]` | the root of `y` loses `markT`; the parts below keep it | CHANGED (`root_clean_rw`) |
| CL7 | F, B | `clean(y);` `// rule: RemoveMark(markT, arg(0))` | `y.*(markT)` D | `y.[any](markT)` D (`concPart` `Reference.kt:504-505`, `Clean.kt:200-201`) | `y.[rw-any]` | the cleaned part loses `markT` (not `ro`); the premise there reaches no tainted location (not `wo`) | CHANGED (`root_clean_rw`) |
| CL7' | F, B | `clean(y);` `// rule: RemoveMark(markT, arg(0).f[*])` (strictly below; KI1) | `y.*(markT)` D | as CL7 | `y.[rw-any]` | as CL7 | CHANGED (`kill_not_ro`, `kill_not_wo`) |
| CL8 | F, B | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` | `y.$` (mark `*`, a `$` start) | `y.$` + residual `y.f.[any]` D (`Reference.kt:479-480`) | residual `y.f.[rw-any]` | no location below `y.f` is the premise root | CHANGED (`empty_conn_rw`) |
| CL9 | F | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` | `y.[any-taint]/excl` N | `y.[any-taint]/(excl ∪ {f})` N + chain `y.f.[any-taint]/{[*]}` N | same | no `[any]` | CURRENT |
| CL10 | F, B | `clean(x);` `// rule: RemoveAllMarks(arg(0).f[*])` (TAINT; a path that ends in a field is S16, CL11) | `x.*(markT)/excl` D | `x.*(markT)/excl` D: the elements of `x.f` lose `markT`, no exclusion is added (`concPart` `Reference.kt:506`, `Clean.kt:202`) | `x.*(markT)/(excl ∪ {f})` D + residual `x.f.[rw-any](markT)` D: the FLOW rule `wholeFlowClean` (CL4); no residual when the cleaner is one accessor below; run 1: the cover then drops `{f}` (DS5) | the kept fact keeps the identity; the residual: elements cleaned (not `ro`), premise elements reach nothing (not `wo`) | FIX of a CURRENT gap (user, 2 Dec): the catch-all `else c.copy(demand = true)` (f2c7392f6, 16 Oct) predates concrete-mark STAR facts (W2 banned them; f5093d6a0, 31 Oct, added them and kept "the current partial-cleaning approximation", run1-correlated-concrete-initials.md §4.1); DV5 (`taint_clean_kept_ro`; `kill_not_ro`, `kill_not_wo`) |
| CL11 | F, B | `clean(x);` `// rule: RemoveAllMarks(arg(0).f.g)` | `x.*/∅` N | the transfer lowers the rule (S16) to a read of `x.f.g`, a clean and a write-back; the keep `x.f.* → x.f.*/{g}` of the write-back, read from above, gives `x.*/{f}` N + `x.f.[any]` D | `x.f.[rw-any]` | `x.f.g` holds the cleaned value (not `ro`); the old `x.f.g` reaches no tainted location (not `wo`) | CHANGED (`promotion_edge_exclusion_not_ro`, `promotion_edge_exclusion_not_wo`) |
| CL12 | F, B | `clean(x);` `// rule: RemoveAllMarks(arg(0).f.g)` (S16, as CL11) | `x.$` N (mark `*`, a `$` start) | `x.$/{f}` N, `x.f.[any]` D (excluded identity keep, `isExcludedIdentityKeep` `Reference.kt:293`) | `x.f.[rw-any]` | the premise is the root of `x`; no location below `x.f` is connected to it | CHANGED (`empty_conn_rw`) |
| CL13 | F, run 1 | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` | `y.*/∅` N | `y.*/∅` D (the run-1 cover drops `{f}`, DS5) + residual `y.f.[any]` D | `y.*/∅` D + residual `y.f.[rw-any]` | the widening; a later read is TR3a' | CHANGED (residual as CL4) |

Does not occur: CL14, `cleanResRaw` `Reference.kt:459-462`: `:446-449` return first for every `*`-mark fact, and the
engine FLOW cleaner calls only `wholeFlowClean` (`Clean.kt:112`).

A FLOW fact with a selected-mark cleaner gets a mark exclusion (`*∖markT`) and keeps its tail (`cleanResRaw`
`Reference.kt:446-449`): no `[any]` is made. Sites: `strongKeep` `MicroEdge.kt:51-52`, `fieldCleanStep`
`MicroEdgeBuilder.kt:110`, `lowerCleaner` `JIRRuleForms.kt:615-623`, engine `writeKeep` `EdgeApplication.kt:78-80`, `:88`.

## 4. Initial emission (C2)

Blurb: C2 meets an added fact with a demand entry of the callee and gives the start (ap.md §6.3,
`RestrictedInitialPolicy.emit` `:15-64`, `emitAdmissions` `:73-87`). Only the added fact, the demand entry and its `entryKind` (§7.3, PD5) matter. An
`[any]` demand entry has a kind, the pair kind (§7.3). C2 reads `forget` of the added fact. It reads `forget` of the
entry too, except at an `[ro-any]` entry: there it reads `entryKind` and gives the start of a STAR entry (ES2, TAINT
entry, DECIDED U-K18 (a), §4.2; ES1, FLOW entry, PROPOSED U-K17, §4.1). At a `[wo-any]` entry it drops the `$`
companion below the entry (ES3, DECIDED U-K20 (a), §4.3). The tables below show all three; **bold** marks a changed
start. The starts grow with the entry kind (EM1, below).

Status (user, round 11): Notation, Kinds and §1-§3 are VERIFIED; this spec does not change them. A rule from §4 on that
needs a change there names it as a conflict for the user. Round 17 (user): the fixes of §12.2 are applied there, and
K.5 is dropped: its rules are in §7.3 (PD7) and §8.2.

No F/B split: `emit` is one function for both directions. It reads the direction only in `legalInitial` (`:147`): a B run
has no `[any-taint]` start. A B run has no must added fact either, so the MUST rows are F only by their input; every other
cell is the same in F and B. An entry with a kind exists in F runs (from a B row) and in B runs (from an F row).

```
entryKind(x.p.[any](mark)) := ⊔ pairKind of the pairs with this entry pattern          -- PD5; the C2 index: U-K19

emitNEW(entry, added) :=
  -- ES2, DECIDED (U-K18 (a)), §4.2: a TAINT [ro-any] entry
  emitCURRENT(x.p.*(markT)/∅, forget(added)) = x.p.$(boundMark)   if entry = x.p.[ro-any](markT), entryKind = ro,
                                                                     added at or above x.p
  none                                                             if entry = x.p.[ro-any](markT), entryKind = ro,
                                                                     added below x.p
  -- ES1, PROPOSED (U-K17), §4.1: a FLOW [ro-any] entry
  emitCURRENT(x.p.*/∅, forget(added)) = x.p.$                      if entry = x.p.[ro-any], entryKind = ro,
                                                                     added at or above x.p
  x.p.$ N (the CURRENT companion only)                             if entry = x.p.[ro-any], entryKind = ro,
                                                                     added below x.p
  -- ES3, DECIDED (U-K20 (a)), §4.3: a [wo-any] entry, either mark; [rw-any] keeps the companion (EM1)
  emitAdmissionsCURRENT(forget(entry), added) − { x.p.$ N }        if entry = x.p.[wo-any](mark), entryKind = wo,
                                                                     added below x.p
  -- every other case: [wo-any] at or above, [rw-any], a mixed entryKind (rw), x.p.*, x.p.$
  emitCURRENT(forget(entry), forget(added))                        otherwise          -- emission_forget; DK1-DK4
```

Matrix at equal paths, FLOW demand entries (mark `*`; VERIFIED for CURRENT, `:30-39`). The added fact has any mark
(`markSub(*, m)`); the start has mark `*` (`boundMark`). Cells: CURRENT start → NEW start. The three kind columns replace
the CURRENT column `x.[any]`. The `x.[ro-any]` column is ES1 (PROPOSED, U-K17); the other columns are CURRENT.

| Added fact ↓ \ demand entry → | `x.$` | `x.[ro-any]` (ES1, PROPOSED) | `x.[wo-any]` | `x.[rw-any]` | `x.*/demandExcl` |
| --- | --- | --- | --- | --- | --- |
| `a.$` (N or D) | `x.$` | `x.$` (ES1a) | `x.$` | `x.$` | `x.$` |
| `a.*/excl` (N or D) | `x.$` | `x.*/∅` N → **`x.$` N** (ES1b) | `x.*/∅` | `x.*/∅` | `x.$` |
| `a.[ro-any]`, `a.[wo-any]`, `a.[rw-any]` (D) | none (`:22`) | `x.*/∅` N → **`x.$` N** (ES1c) | `x.*/∅` | `x.*/∅` | `x.$` |
| `a.[any-taint]/excl` (F) | `x.$` | must start `x.[any-taint]/excl` → **`x.$` N** (ES1d) | must start `x.[any-taint]/excl` (Q-E1 (b), DECIDED) | must start `x.[any-taint]/excl` (Q-E1 (b), DECIDED) | `x.$` |

Matrix at equal paths, TAINT demand entries (mark `markT`; an added fact whose mark `markSub` admits; VERIFIED for
CURRENT, `:30-39`, `emitAdmissions` `:73-87`, layers `admissionLayer` `AdmittedInitial.kt:25-30`). The
`x.[ro-any](markT)` column is ES2 (DECIDED, U-K18 (a)); the other columns are CURRENT. "Layer of the added fact": N for
an N added fact, D for a D one.

| Added fact ↓ \ demand entry → | `x.$(markT)` | `x.[ro-any](markT)` (ES2, DECIDED) | `x.[wo-any](markT)` | `x.[rw-any](markT)` | `x.*(markT)/demandExcl` |
| --- | --- | --- | --- | --- | --- |
| `a.$(markT)` (N or D) | `x.$(markT)`, layer of the added fact | `x.$(markT)`, layer of the added fact (ES2a) | `x.$(markT)` | `x.$(markT)` | `x.$(markT)` |
| `a.*(markT)/excl` | `x.$(markT)`, layer of the added fact | `x.*(markT)/∅` D and its FLOW form `x.*/∅` N → **`x.$(markT)`, layer of the added fact** (ES2b) | `x.*(markT)/∅` D and `x.*/∅` N | `x.*(markT)/∅` D and `x.*/∅` N | `x.$(markT)`, layer of the added fact |
| `a.[ro-any](markT)`, `a.[wo-any](markT)`, `a.[rw-any](markT)` (D) | `x.$(markT)` D (`:22` is for mark `*` only; D: an `[any]` added fact gives a D `$` start) | `x.*(markT)/∅` D and `x.*/∅` N → **`x.$(markT)` D** (ES2c) | `x.*(markT)/∅` D and `x.*/∅` N | `x.*(markT)/∅` D and `x.*/∅` N | `x.$(markT)` D |
| `a.[any-taint](markT)/excl` (F) | `x.$(markT)`, layer of the added fact | must start `x.[any-taint](markT)/excl` → **`x.$(markT)`, layer of the added fact** (ES2d; the must result: §4.2.1) | must start `x.[any-taint](markT)/excl` | must start `x.[any-taint](markT)/excl` | `x.$(markT)`, layer of the added fact |

Other positions, FLOW demand entries (mark `*`):

| Position | Demand `x.p.[ro-any]` (ES1, PROPOSED) | Demand `x.p.[wo-any]` (ES3, DECIDED) | Demand `x.p.[rw-any]` | Demand `x.p.*/demandExcl` | Demand `x.p.$` |
| --- | --- | --- | --- | --- | --- |
| above: added fact at `x`, tail `[any]` or `[any-taint]` that admits `first(p)` (`:53-61`) | `[any]`: `x.p.*/∅` → **`x.p.$` N**; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` → **`x.p.$` N** (ES1e) | `[any]`: `x.p.*/∅`; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` (Q-E1 (b)) | `[any]`: `x.p.*/∅`; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` (Q-E1 (b)) | `x.p.$` | `x.p.$` |
| above: added tail `*` or `$` | none | none | none | none | none |
| below: added fact at `x.p.q` (`:40-51`) | `x.p.f.*/∅` at the first field end (`firstFieldEnd`; a FLOW entry binds mark `*`, so the start is never `$` here) and the companion `x.p.$` N (`:80-84`) → **the companion `x.p.$` N only** (ES1f) | `x.p.f.*/∅` at the first field end and the companion `x.p.$` N → **`x.p.f.*/∅` only** (ES3a) | `x.p.f.*/∅` at the first field end and the companion `x.p.$` N | run 2 only: `x.p.*/demandExcl`; later runs: none | none |
| another base, apart | none | none | none | none | none |

Other positions, TAINT demand entries (mark `markT`):

| Position | Demand `x.p.[ro-any](markT)` (ES2, DECIDED) | Demand `x.p.[wo-any](markT)` (ES3, DECIDED) | Demand `x.p.[rw-any](markT)` | Demand `x.p.*(markT)/demandExcl` | Demand `x.p.$(markT)` |
| --- | --- | --- | --- | --- | --- |
| above: added fact at `x`, tail `[any]` or `[any-taint]` that admits `first(p)` (`:53-61`) | `[any](markT)` D: `x.p.*(markT)/∅` D and its FLOW form `x.p.*/∅` N → **`x.p.$(markT)` D** (ES2e); `[any-taint](markT)/excl`: must start `x.p.[any-taint](markT)/∅` → **`x.p.$(markT)`, layer of the added fact** (ES2d) | `[any](markT)` D: `x.p.*(markT)/∅` D and `x.p.*/∅` N; `[any-taint](markT)/excl`: must start `x.p.[any-taint](markT)/∅` | as `[wo-any](markT)` | `x.p.$(markT)` | `x.p.$(markT)` |
| above: added tail `*` or `$` | none | none | none | none | none |
| below: added fact at `x.p.q` (`:40-51`) | `x.p.f.*(markT)/∅` D at the first field end and its FLOW form `x.p.f.*/∅` N, or `x.p.f.$(markT)` (a `$` added fact whose path ends there); the companion `x.p.$` N → **none** (ES2f) | `x.p.f.*(markT)/∅` D and its FLOW form `x.p.f.*/∅` N, or `x.p.f.$(markT)`; the companion `x.p.$` N → **without the companion** (ES3b) | `x.p.f.*(markT)/∅` D and its FLOW form `x.p.f.*/∅` N, or `x.p.f.$(markT)`; the companion `x.p.$` N | run 2 only: `x.p.*(markT)/demandExcl` D and its FLOW form `x.p.*/demandExcl` N; later runs: none | none |
| another base, apart | none | none | none | none | none |

A demand entry with a concrete mark emits the bound mark (`boundMark`); a concrete-mark STAR start also emits its FLOW
form `x.*` N (`:77-79`). A start is a premise: it has no kind.

Where the kind of a demand entry changes the start (rounds 14-15: the cells of ES1, ES2 and ES3 above):

| # | Could the entry kind … | `x.[ro-any]` (FLOW) | `x.[ro-any](markT)` (TAINT) | `x.[wo-any]` (either mark) | `x.[rw-any]` (either mark) | Why | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| DK1 | remove a start | below the entry: the STAR start at the first field end goes; the companion `x.$` N stays (ES1f, PROPOSED) | below the entry: every start goes (ES2f, DECIDED) | below the entry: the companion `x.$` N goes; the start at the first field end stays (ES3, DECIDED) | no: the companion stays (U-K20 (a), EM1) | a start can go when the starts that stay still serve every flow of the added fact inside the entry (the C2 contract, ap.md §6.3 C2), so no route of the added fact is lost (serve every route). The kind alone never says that a location is not connected (every kind holds when every location is connected). `ro`: the root start at the entry serves the moved region (INV-M, ES-S3); for TAINT the FLOW pair serves the value flow (E2-S2, PO-E2-4, PO-E2-8) and the events that only a TAINT fact meets have their own demand edges (E2-S3, PO-E2-6). `wo`: the start at the first field end covers the added fact (E3-S1) and the companion never stands alone (E3-S2). `rw`: CURRENT; E3-S1 and E3-S2 alone would allow dropping the companion, but the starts must grow with the kind (EM1, U-K20 (a)) | `every_kind_allows_full_conn`; `dollar_serves_moved` |
| DK2 | give a narrower start (`x.$` for `x.*/∅` or for a must start; `x.*/{g}`; `x.f.*/∅`) | `x.$` N: yes (ES1b-ES1e, PROPOSED); the others: no | `x.$(markT)`: yes (ES2b-ES2e, DECIDED); the others: no | no | no | as DK1 for the locations that the narrower start leaves out; a `$` start leaves out no location of a moved region (ES-S3, PO-E2-3) | `every_kind_allows_full_conn`; `dollar_serves_moved` |
| DK3 | give a wider or another start | no | no | no | no | a new start (R0); ES1 and ES2 give the start of a STAR entry, which CURRENT already gives; ES3 gives a subset of the CURRENT starts | — |
| DK4 | give the start facts a kind | no | no | no | no | a start fact is its own premise (identity, S1, U-K7); the pair kind is a claim about the producer flows, not about the start | `start_identity` |

Monotone in the entry kind (EM1, round 16; user: "we still need `$` companion for the rw"). The kind lattice is
`ro, wo < rw` (K.4). For every added fact and position, the starts of an `[rw-any]` entry cover the starts of the
`[ro-any]` and the `[wo-any]` entry at the same pattern: every location of each `ro` or `wo` start lies inside an `rw`
start. So a pattern whose pairs join to `rw` (PD5) serves each pair, and a kind change `ro → rw` or `wo → rw` only adds
starts (no start is taken back; U-K19).

```
covers(S₁, S₂) :⇔ ∀ s ∈ S₂, ∀ location l of s, ∃ s' ∈ S₁ with l inside s'              -- locations only; the layer may be D
EM1: covers(starts(rw), starts(ro) ∪ starts(wo))       for every added fact and position, either mark
```

| Position | Mark | `ro` starts | `wo` starts | `rw` starts | EM1 |
| --- | --- | --- | --- | --- | --- |
| at or above | `*` | `x.p.$` N (ES1, PROPOSED) | `x.p.*/∅` or the must start (Q-E1 (b)) | same as `wo` | holds: `x.p.*/∅` and a must start contain the location `x.p` |
| at or above | `markT` | `x.p.$(markT)` (ES2) | `x.p.*(markT)/∅` D and `x.p.*/∅` N, or the must start | same as `wo` | holds, as above |
| below | `*` | the companion `x.p.$` N (ES1f) | `x.p.f.*/∅` (ES3a) | `x.p.f.*/∅` and the companion `x.p.$` N | holds with U-K20 (a); with (b) it fails: `x.p.f.*/∅` does not contain the location `x.p` |
| below | `markT` | none (ES2f) | `x.p.f.*(markT)/∅` D and `x.p.f.*/∅` N (ES3b) | the same and the companion `x.p.$` N | holds |
| `$` added fact, or a `*`/`$` entry | either | CURRENT | CURRENT | CURRENT | holds: the kind is not read |

Without ES1 (U-K17 not adopted) the FLOW `ro` starts are the CURRENT ones, and EM1 still holds. EM1 is VERIFIED on the
cells of this section (a finite check); it is not a Lean theorem.

The C2 contract (ap.md §6.3 C2) asks for a premise that COVERS each common location. The `$` start does not cover the
locations below `x.p`; it serves them through object identity (NZ1 re-keys its rows to `x.p.*/∅`). CURRENT already relies
on this at a STAR entry (`:37`, ap.md "an EXACT/FLOW/NORMAL identity at the demand prefix"). ES1 and ES2 rely on it at an
`ro` entry (ES-S3), and ES2f relies on the FLOW pair (E2-S2). ES3 keeps the literal cover (E3-S1). ap.md §6.3 C2 states
only the literal cover (B25).

Cases the tables do not show (CURRENT; ES1-ES3 do not change them):

| # | Case | Start | Code |
| --- | --- | --- | --- |
| EX1 | the demand entry or the added fact is over the field limit | none | `fitsBudget` `:20` |
| EX2 | STATIC base, added fact below the entry, and the first counted field is not a class accessor followed by a field | none: no primary, so no companion | `firstFieldEnd` `:163` |
| EX3 | ZERO base | only the canonical zero start; an `[any]` entry has no ZERO base | `:19`, `validDemand` `:139-141`, `legalInitial` `:151-152` |
| EX4 | a group-mark entry | the start takes the mark of the added fact (`boundMark`); a group mark is never a start mark | `:129-131`, `legalInitial` `:148` |
| EX5 | a B run and a must added fact | no must start (`legalInitial` `:147`); B has no must added fact either, so the must rows are F only | `:147` |

Start layer (`admissionLayer` `AdmittedInitial.kt:25-30`, `BlockRunState.kt:266`): mark `*`: the intrinsic layer (STAR N,
`$` N, must N); concrete mark: the intrinsic layer (STAR D, DS1) or D if the added fact is D or an `[any]` added fact gives
a `$` start.

Kinds made at a start:

| # | Run | Code | Start | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| S1 | F, run 1 | `v = C.f;` | the run-1 mark request for `C.f` meets `static.C.f.[any-taint](markT)` (another method wrote a source value to `C.f`) | start `static.C.f.[any](markT)` D (`startFact` `Reference.kt:389`; `answer` `:535-537`, `ReferenceRequests.kt:28`) | `static.C.f.[ro-any]` | the fact is its own premise | CHANGED (`start_identity`; U-K7) |
| W3 | run 1 | `v = C.f;` | the static start `static.C.f.*/∅` (`canonicalAdmission` `AdmittedInitial.kt:33-37`: a static base is D in run 1) | `static.C.f.*/∅` D | same | no widening; a read below is still `rw` in run 1 (DS4 cannot be told apart) | CURRENT |
| W3' | run 1, mark mode GROUP | `r = m(a);` | the start `x.*(markT)/∅` (the same site: a concrete mark in GROUP mode is D in run 1) | `x.*(markT)/∅` D | same | as W3 | CURRENT |
| W8 | restricted | `r = m(a);` | added fact `a.*/{g}` at the entry `x.[any]` | start `x.*/∅` | same | kinds are relative to `∅`; the call reads the caller exclusion (CA2) | CURRENT |

No B form of S1 was found: C2 turns every `[any]` demand entry into a STAR start (CURRENT; at an `[ro-any]` entry ES2 and ES1 give a `$` start, which is no `[any]` fact either).

Q-E1 (DECIDED (b), user, round 18: C2 as now). The rows after "decision" are the record of the rejected proposal (a)
(user, earlier: "it is not true that nothing changes in initial emission"):

| Item | Content |
| --- | --- |
| decision | (b): a MUST added fact keeps the must start at `[wo-any]` and `[rw-any]` entries, FLOW and TAINT; at an `[ro-any]` entry ES2d (TAINT, DECIDED) and ES1d (FLOW, PROPOSED) give the `$` start. The losses Q1 and Q5 stay (§8.4, U-K8); no slot `[ro-any]/excl` (U-K5 (b)). Examples: K12, the §9.1 rows with the must start of the added fact, §9.2 E5 |
| rule (rejected) | a MUST added fact `a.[any-taint]/excl` emits the STAR start `x.*/excl` (the start keeps the exclusion of the added fact), not the must start |
| scope (round 14) | FLOW `[wo-any]` and `[rw-any]` entries; at an `[ro-any]` entry ES1d (FLOW, PROPOSED) and ES2d (TAINT, DECIDED) give the `$` start instead. TAINT `[wo-any](markT)` and `[rw-any](markT)` entries: not stated, the must start stays (round 16) |
| starts | one start for one start; with `excl = ∅` it is the FLOW STAR start that other added facts already use, so the must start goes away |
| results | the added fact reads the rows of `x.*/excl`: a STAR row gives `[any-taint]/…` N (CURRENT, K12); an `[ro-any]` row gives `[any-taint]/∅` N (key rule); an `[rw-any]` or `[wo-any]` row gives the D reply |
| key rule | `actualExcl ⊆ premiseExcl` holds by construction, so the losses Q1 and Q5 (§8.4) go away (U-K8) |
| gap | equal to the must start only if `[ro-any]` keeps an exclusion: at `y.g = c;` the must-start fact `y.[any-taint]/∅` N gives `y.[any-taint]/{g}` N, the STAR-start fact `y.[ro-any]` gives `y.[rw-any]` (TR7). Needs the slot `[ro-any]/excl` (U-K5) |

### 4.1 A `$` start at an `[ro-any]` entry (ES1, PROPOSED, round 11)

Blurb: user, round 11: "it is always sound to start with `x.$` whenever we have a `x.[ro-any]`". CURRENT already gives a
STAR entry a `$` start (`emit` `RestrictedInitialPolicy.kt:39` at, `:56` above: `Tail.STAR, Tail.EXACT ->
result(p, Tail.EXACT)`). ES1 gives a FLOW `[ro-any]` entry the start of a STAR entry. A `$` start tracks the root of the
entry; NZ1 (§5.1) extends its rows by object identity, so it serves every location of a MOVED region. Answer: not from
the K.1 meaning of `ro` alone (ES-S1), but for every `ro` that the rules of §1-§3 make (ES-S2), with one gap that a STAR
entry has too (ES-S5).

```
moved(leaf) := every flow of every derivation of the leaf is the flow of its root, extended by the location below the
               root; no flow enters a written first accessor                        -- Moved; dollar_serves_moved
entryKind(entryPattern) := ⊔ pairKind of the pairs with this entry pattern (PD5)    -- one C2 start serves them all

emitES1(entry, added) :=
  emitCURRENT(x.p.*/∅, added)                     if entryKind = ro, mark *, added at or above x.p   -- x.p.$
  x.p.$ N (the CURRENT companion, no primary)     if entryKind = ro, mark *, added below x.p
  emitCURRENT(forget(entry), added)               otherwise: wo, rw, a concrete mark (U-K17)
```

Why it can be sound (ES-S2, ES-S4 and ES-S5 are not proved):

| # | Step | Content | Label |
| --- | --- | --- | --- |
| ES-S1 | the K.1 meaning is not enough | `ro` says that every location is connected, not how. After `ret.q = c;` with `ret` = `j.s` and `c` = `j.r`, every location of `ret` is connected to `j`, but the `$` start serves `ret·rest ← j.s·rest` only and misses `ret.q ← j.r` | VECTOR `ro_not_moved_vector` |
| ES-S2 | INV-M: every `ro` leaf that §1-§3 make has moved derivations only | table INV-M; a write below an `ro` fact gives `rw` (TR7, BR6), so the rules never give ES-S1 an `ro` leaf | PROVED for the read below a STAR fact (`read_star_moved`) and the join (`moved_join`); INFERENCE for the other rows |
| ES-S3 | a `$` start serves every flow of a moved leaf | object identity: NZ1 makes the row `x.$ → y.$/E` the row `x.*/∅ → y.*/E` | PROVED `dollar_serves_moved` |
| ES-S4 | a flow below `x` that is not moved belongs to another leaf | a write below makes a separate leaf (`ret.q.[…]` or `ret.q.*`) and makes the covering leaf `rw` (TR7, the cover lift §6); the separate leaf has its own pair (D) or is an N row (HS1 hands off no N row) | INFERENCE |
| ES-S5 | A2 for the leaf: a consumer flow below `x` that no producer leaf has | the CURRENT STAR start re-derives it, the `$` start does not. Example shape: RF1 (a must record keeps one path, N2b). CURRENT has the same gap at a STAR entry | GAP (U-K17; B23) |

INV-M, every site of §1-§3 that gives `[ro-any]` (read only; §1-§3 do not change):

| Rows | Derivation of the `ro` leaf | Moved | Label |
| --- | --- | --- | --- |
| TR1, TR3, TR3c | `y = x.f;` below a STAR fact: `y` is the object at `premisePath·f` | yes | PROVED `read_star_moved` |
| TR4 | `y = x.f;` below an `ro` fact: a part of a moved object | yes | INFERENCE |
| TR6, TR6', TR14, BR4, BR4' | moves: the same flows | yes | `move_keeps` |
| BR1, BR7, BR7c | B `y.f = x;`: the object `x` moves into `y.f` | yes | INFERENCE |
| BR5 | B `y.f = x;` below an `ro` fact | yes | INFERENCE |
| CA1, CA4, CA14 (restricted), K6, K10, K13 | a moved callee leaf on a STAR or moved caller fact | yes, by induction over the call depth | INFERENCE |
| S1 | the start fact: its own premise | yes | `start_identity` |
| the store join (K.4), PD1 | two moved derivations | yes | PROVED `moved_join` |
| restriction above the exit (§5, `ro → ro`) | a part of a moved region | yes | INFERENCE |
| HN2, HN5 (`ro` kept, a wider exit) | the same flows | yes | INFERENCE |
| a same-direction must record read as a row (§2.4) | the one path that the record keeps (N2b) | that path: yes; other paths: ES-S5 | INFERENCE, not traced (B23) |
| TR7, BR6 (writes); CT3, CT10 (cuts); CA2, CA5, CA6, CA10, CA12; DC7; the cover lift (§6); HN1, HN3 | — | not `ro`: `rw` | — |

Cells, mark `*` (CURRENT start → ES1 start):

| # | Added fact | Entry | CURRENT start | ES1 start | Label |
| --- | --- | --- | --- | --- | --- |
| ES1a | `a.$` | `x.[ro-any]` | `x.$` | `x.$` | CURRENT |
| ES1b | `a.*/excl`, N or D | `x.[ro-any]` | `x.*/∅` N | `x.$` N | CHANGED start |
| ES1c | `a.[ro-any]`, `a.[wo-any]`, `a.[rw-any]` D | `x.[ro-any]` | `x.*/∅` N | `x.$` N | CHANGED start |
| ES1d | `a.[any-taint]/excl` N (F) | `x.[ro-any]` | the must start `x.[any-taint]/excl` | `x.$` N, as at a STAR entry | CHANGED start; the must added fact reads the STAR rows that NZ1 makes (K12, CURRENT) |
| ES1e | above: `a.[any]` or `a.[any-taint]/excl` at `x` that admits `p` | `x.p.[ro-any]` | `x.p.*/∅`; for a must fact the must start `x.p.[any-taint]/∅` | `x.p.$` N | CHANGED start |
| ES1f | below: an added fact at `x.p.f.q` | `x.p.[ro-any]` | `x.p.f.*/∅` (or `x.p.f.$`) and the companion `x.p.$` N | the companion `x.p.$` N only | CHANGED start; a STAR entry gives a run-2 STAR start below and none later (`:43`); ES1 keeps the `$` start (U-K17) |
| ES1g | every added fact | `x.[wo-any]`, `x.[rw-any]`, or a pattern whose `entryKind` is not `ro` | CURRENT (below a `[wo-any]` entry: ES3) | CURRENT (below a `[wo-any]` entry: ES3) | `wo` and `rw` claim no moved region |

Examples (the consumer statement is one call; values for one path):

| # | Producer row of `m` (dir); pair | Consumer: statement, added fact | CURRENT start → consumer row | ES1 start → consumer row | Values |
| --- | --- | --- | --- | --- | --- |
| ESE1 | `x.*/∅ → ret.[ro-any]` D (F; TR1 at `ret = x.f;`); (`ret.[ro-any]`, `x.*/∅`) | B: `r = m(a);`, `r.*/∅` N | `ret.*/∅` N → `ret.*/∅ → x.f.*/∅` N (BR3) | `ret.$` N → `ret.$ → x.f.$` → NZ1: `ret.*/∅ → x.f.*/∅` N, the same row | `a = o1`, `o1.f = o2` → `r = o2`: `r·rest` is `a.f·rest` |
| ESE2 | `ret.*/∅ → x.[ro-any]` D (B; BR1 at `ret.f = x;`); (`x.[ro-any]`, `ret.*/∅`) | F: `r = m(a);`, `a.*/∅` N | `x.*/∅` N → `x.*/∅ → ret.f.*/∅` N | `x.$` N → `x.$ → ret.f.$` → NZ1: `x.*/∅ → ret.f.*/∅` N, the same row | `a = o1` → `r.f = o1` |
| ESE3 | `x.*/∅ → ret.[rw-any]` D (F; TR7 at `ret.q = c;` with `ret.[ro-any]`, `c.*/∅` from `x.r`); (`ret.[rw-any]`, `x.*/∅`) | B: `r = m(a);`, `r.*/∅` N | `ret.*/∅` N | `ret.*/∅` N (ES1g) | `ret = o2` (`a.s`), `o2.q = v` (`a.r`): a `$` start would miss `r.q ← a.r` (ES-S1) |
| ESE4 | two pairs of one entry: (`ret.[ro-any]`, `x.*/∅`) and (`ret.[rw-any]`, `z.*/∅`) | B: `r = m(a, b);`, `r.*/∅` N | `ret.*/∅` N | `ret.*/∅` N: `entryKind = ro ⊔ rw = rw` | — |
| ESE5 | `ret.*/∅ → x.[ro-any]` D (B), made through a must record of `w` that keeps the path `ret = x;` only; `w` has also the path `ret = x; ret.g = x.h;` (N2b) | F: `r = m(a);`, `a.*/∅` N | `x.*/∅` N: serves `a.h → r.g` | `x.$` N: serves `a·rest → r·rest` only | ES-S5; INFERENCE: whether a same-direction record gives an `ro` leaf is not traced (B23) |

Does not occur in ES1: a concrete-mark entry. A TAINT `$` start is not re-keyed by NZ1 (FLOW only, NZE8), so ES-S3 does
not hold for it as written. A TAINT `[ro-any]` entry has its own rule, ES2 (§4.2): the FLOW side carries its value flow.

Dependencies and conflicts:

| # | Item | Content |
| --- | --- | --- |
| ESD1 | NZ1 (U-K15, DECIDED round 20: the kind is kept) | ES-S3 reads the NZ1 re-key of the `$` premise; a cut under a `$` premise gives `wo` (NZE4) or, with a lost exclusion, `rw` (NZE5, CT6x, U-K23) |
| ESD2 | the C2 entry index (PD5) | the index keeps no kind today; ES1 needs `entryKind` there, and ES2 and ES3 need it too: U-K19 (round 17: K.5 NK1, the conflict with the VERIFIED part, is dropped) |
| ESD3 | R0 | ES1 changes starts, not kinds: a consumer run has fewer facts (no reads below the start). Results can change only through ES-S5. Needs a gate before it lands (reports equal; the analysis tests) |
| ESD4 | the key rule (§2.3) | not changed: at an `ro` entry the must added fact reads STAR rows (ES1d), so the key rule fires there only on `[ro-any]` rows that the consumer run makes below its `$` start |

### 4.2 A TAINT `[ro-any]` entry (ES2, round 12; DECIDED round 13, U-K18 (a))

Blurb: user, round 12: "`[ro-any]` after forward means we only read from location, but have no missed writes.
Therefore, if we have a T demand for the next iteration, the only suitable fact is `$` (otherwise write required). Also,
if we have some flow, the Flow demand would exist (or a corresponding Flow summary record)." ES2 gives a TAINT
`[ro-any]` entry one start, the `$` start at the entry, and only for an added fact that covers the entry root. The
FLOW side serves the value flow below the entry. The rule holds in both directions (a B producer and an F consumer are
the same with the names swapped, K.3).

```
emitES2(entry = x.p.[ro-any](markT), added) :=                    -- entryKind = ro (the join of the pairs, PD5)
  emitCURRENT(x.p.*(markT)/∅, added)    if added is at or above x.p   -- the start of a TAINT STAR entry: x.p.$(boundMark) (step 1)
  none                                  if added is below x.p        -- no root to cover (step 2)
emitES2(entry, added) := emitCURRENT(forget(entry), added)   otherwise (wo, rw, mark *: ES1)
```

Correction (round 13): the round-12 block gave `x.p.$(boundMark)` to every added fact at `x.p` or above it. CURRENT `emit`
gives a start above an entry only to an `[any]` or must added fact whose tail admits the rest of `p`
(`RestrictedInitialPolicy.kt:53`), and ES2 adds no start. The block now names the start of a TAINT STAR entry
(`:37` at, `:60` above): the same start in every cell ES2a-ES2e, so no cell changes.

Argument (the proof obligations below make each step exact):

| # | Step | Content |
| --- | --- | --- |
| E2-S1 | only reads, no missed writes | the producer `ro` leaf is moved (INV-M): the run only read the region below the entry. A write into it gives `rw` (TR7, BR6; a write through an alias has its own edge), and a separate leaf below makes the covering leaf `rw` (the cover lift, §6). So every flow below the entry is the flow of the root extended by the location (`dollar_serves_moved`), and a start below the entry is needed only for a written value, which `ro` excludes |
| E2-S2 | the value flow is on the FLOW side | the TAINT added fact reads FLOW rows (a concrete mark satisfies a `*` premise: C4, `markSub(*, markT)` `Reference.kt:39`). The producer flow below the entry exists for the FLOW form of its premise: as a FLOW D leaf it gives a FLOW pair at the entry path or above, which the same added fact meets (ES1 for `ro`, ES3 for `wo`, CURRENT for `rw`; EM1); as a FLOW N leaf it crosses as a FLOW summary record |
| E2-S3 | events that only a TAINT fact meets | a sink, an `IsMarked` condition or a mark conversion that reads below the entry is a read: it emits its own demand edges (target pairs DC14, reversed conjunctions DS10, seed pairs DC12), which keep their own starts |

Proof obligations:

| # | Obligation | Status | Discharge |
| --- | --- | --- | --- |
| PO-E2-1 | every TAINT `[ro-any]` leaf that §1-§3 make is moved (INV-M) | PROVED for the read below a STAR fact (`read_star_moved`) and the join (`moved_join`); INFERENCE for the other rows | B22: a moved-leaf invariant for the step machine (Lean §6) |
| PO-E2-2 | a write through an alias has its own edge, so the rules see it (TR7, BR6: `rw`) | ASSUMED (user, round 12) | name the edge and its rows in §1 (a read of the engine alias code) |
| PO-E2-3 | on a moved region the root start serves every flow below the entry | PROVED `dollar_serves_moved` (relation level) | — |
| PO-E2-4 | FLOW side: for every TAINT `[ro-any]` pair there is a FLOW pair at the entry path or above, or a FLOW summary record, for the same flow. By the premise of the producer row: a TAINT STAR start has its FLOW form (`emitAdmissions` `RestrictedInitialPolicy.kt:77-79`, VERIFIED), and a step that does not read the mark gives the TAINT fact and its FLOW form the same path and tail (INFERENCE per §1-§3 row; induction over calls); a must start gives no TAINT `ro` pair (the FLOW STAR N row of the callee gives an N must leaf at the same path through K12, and HZ1 drops the D leaf: `crossLayerRemaining` `CrossLayerCover.kt`, VERIFIED; the K12 step INFERENCE); the run-1 static start S1 has the FLOW STAR entry of W3 in run 2 (ASSUMED: W3 comes with S1); a TAINT `$` start gives no `ro` leaf (INFERENCE) | INFERENCE | a Lean simulation of a TAINT fact and its FLOW form (step machine); a proto-branch check at the hand-off: count the TAINT `[ro-any]` pairs that have no FLOW pair at or above the entry and no FLOW record (expect 0) |
| PO-E2-5 | the FLOW summary records: an N FLOW row of the producer crosses to the consumer as a record that the TAINT added fact reads | INFERENCE (termination design F70: "complete edges cross as records") | read the record save (R1) and the record read for FLOW rows (§2.4) |
| PO-E2-6 | events that only a TAINT fact meets emit their own demand edges (E2-S3) | ASSUMED (user, round 12) | trace one sink and one conversion below an `ro` entry on a proto branch |
| PO-E2-7 | one C2 start serves every pair of an entry pattern: ES2 applies only where `entryKind = ro` (ES3 only where it is `wo`) | needs the kind in the C2 entry index (ESD2, PD5); `entryKind` is fixed during a run (K.4, VK1-VK4, VERIFIED) | U-K19 |
| PO-E2-8 | a must added fact keeps its must result (ES2d, ES2f): the TAINT `$` row gives only its own target (§4.2.1 C4); the must result below the target comes from the FLOW pair of PO-E2-4, which the same must fact meets: K12 on the NZ1 STAR row of ES1d, ES1e, ES1f, or the CURRENT FLOW must start without ES1 | VERIFIED code path for a given FLOW pair (§4.2.1 MA1-MA6); the FLOW pair: PO-E2-4 | the PO-E2-4 check, extended: count the must added facts at a TAINT `ro` entry that meet no FLOW entry at or above it (expect 0) |

Cells, entry `x.p.[ro-any](markT)` (CURRENT start → ES2 start):

| # | Added fact | Position | CURRENT start | ES2 start | Label |
| --- | --- | --- | --- | --- | --- |
| ES2a | `a.$(markT)` (the user's 2.2) | at | `x.p.$(markT)`, the layer of the added fact | same | CURRENT |
| ES2b | `a.*(markT)/excl` | at | `x.p.*(markT)/∅` D and its FLOW form `x.p.*/∅` N | `x.p.$(markT)`, the layer of the added fact (`admissionLayer`; round 14: round 12 said D) | CHANGED start |
| ES2c | `a.[ro-any](markT)`, `a.[wo-any](markT)`, `a.[rw-any](markT)` D | at | `x.p.*(markT)/∅` D and `x.p.*/∅` N | `x.p.$(markT)` D (`admissionLayer`: an `[any]` added fact that gives a `$` start is D) | CHANGED start |
| ES2d | `a.[any-taint](markT)/excl` (F; the user's 2.3) | at, or above and admits `p` | the must start `x.p.[any-taint](markT)/excl` (above: `/∅`) | `x.p.$(markT)`, the layer of the added fact; the must result below the target comes from the FLOW pair (§4.2.1, PO-E2-8) | CHANGED start; U-K18 (a) DECIDED |
| ES2e | `a.[any](markT)` D | above, admits `p` | `x.p.*(markT)/∅` D and `x.p.*/∅` N | `x.p.$(markT)` D | CHANGED start |
| ES2f | any TAINT added fact (the user's 2.1: `a.*(markT)/excl` at `x.p.g`) | below | `x.p.g.*(markT)/∅` D (or `x.p.g.$(markT)`), its FLOW form `x.p.g.*/∅` N and the companion `x.p.$` N | none | CHANGED start; the FLOW pair gives the same added fact its FLOW start (E2-S2) |
| ES2g | any | any | the entry `x.p.[wo-any](markT)` or `x.p.[rw-any](markT)`, or `entryKind ≠ ro` | CURRENT; below a `[wo-any](markT)` entry ES3 drops the companion | — |

Examples (the consumer statement is one call; values for one path):

| # | Producer row of `m`; pairs | Consumer: statement, added fact | CURRENT starts | ES2 starts; what serves the flow | Values |
| --- | --- | --- | --- | --- | --- |
| ES2E1 | F: `x.*(markT)/∅ → ret.[ro-any](markT)` D and its FLOW form `x.*/∅ → ret.[ro-any]` D (TR3 and TR1 at `ret = x.f;`); the TAINT pair and the FLOW pair at `ret` | B: `r = m(a);`, `r.g.*(markT)/∅` D (ES2f) | `ret.g.*(markT)/∅` D, `ret.g.*/∅` N, `ret.$` N | none from the TAINT entry; the FLOW entry `ret.[ro-any]` gives the same added fact `ret.$` N (ES1f), and its row `ret.*/∅ → x.f.*/∅` N (NZ1) carries `markT` from `r.g` to `a.f.g` | `a.f = o2` → `r = o2`, `r.g` is `a.f.g` |
| ES2E2 | as ES2E1 | B: `r = m(a);`, `r.*(markT)/∅` D (ES2b) | `ret.*(markT)/∅` D, `ret.*/∅` N | `ret.$(markT)` D; the FLOW entry gives `ret.$` N (ES1b) | as ES2E1 |
| ES2E3 | as ES2E1 | B: `r = m(a);`, `r.$(markT)` N (ES2a) | `ret.$(markT)` N | same | `r = o2` |
| ES2E4 | B: `ret.*(markT)/∅ → x.f.[ro-any](markT)` D (BR7 at `ret.g = t;`, then BR4' at `t = x.f;`) and its FLOW form | F: `r = m(a);`, `a.[any-taint](markT)/∅` N above `x.f` (ES2d) | the must start `x.f.[any-taint](markT)/∅` N | `x.f.$(markT)` N (U-K18 (a)); the FLOW entry gives `x.f.$` N (ES1e) | `a.f = o2` → `r.g = o2` |
| ES2E5 | two pairs of one entry pattern: (`ret.[ro-any](markT)`, …) and (`ret.[rw-any](markT)`, …) | B: `r = m(a);`, `r.g.*(markT)/∅` D | CURRENT | CURRENT: `entryKind = rw` (ES2g) | — |

Note: from a TAINT STAR start the store removes a TAINT `[any]` leaf that an `[any]` leaf of the FLOW form covers at its
path or above (`removeFlowCovered` `FlowBackedCoverage.kt:39-55`, `FlowBackedSummaries.normalize`). So ES2E1-ES2E3 need
a TAINT leaf that the store keeps, e.g. a protected leaf after a selected-mark cleaner (`nonSubsumable`); otherwise there
is no TAINT pair and ES2 does not act. The cells do not depend on the origin of the pair.

#### 4.2.1 A `$` premise row read by a must fact (check, round 13)

Blurb: user, round 13: "check that `$` premise summary can be applied to the MUST fact". ES2d gives a must added fact
the start `x.p.$(markT)`, so the callee rows of this start have a `$` premise. This section follows one such row from
the start to the result at the caller. Result: the row applies, and gives the must fact the target of the row
(`r.$(markT)` for a `$` target) in the layer of the must fact. CURRENT already does this at a TAINT STAR entry (C1), so
the code path is not new. The TAINT `$` row does not give the must result below the target (`r.[any-taint](markT)`);
the FLOW pair gives it (PO-E2-8, MA1-MA6).

Steps (production code, VERIFIED by reading; the vectors are the reference semantics of ap.md 4.1):

| # | Step | Code | Must fact `a.[any-taint](markT)/E`, F | Label |
| --- | --- | --- | --- | --- |
| C1 | C2 start | `RestrictedInitialPolicy.emit`: at a STAR or EXACT entry every added tail gives `$` (`:37`); above it an `[any]` or must added fact whose tail admits the rest of `p` gives `$` (`:53`, `:60`) | at `x.p`: `x.p.$(markT)`; above: the same when `E` admits the first accessor of the rest of `p`; layer: the layer of the added fact (`admissionLayer` `AdmittedInitial.kt:25-30`) | VERIFIED; CURRENT at a TAINT STAR entry |
| C2 | candidate scan | `PublicationIndex.candidateMembers` `:102-107`: in a restricted run, premises at the leaf path or below it (`lookupExtensions`) | the premise `x.p.$(markT)` is a candidate for a must leaf at `x.p` or at a prefix of it | VERIFIED |
| C3 | match | `satisfyingPart` `Summary.kt:40-41`: a concrete `$` premise in a restricted run reads only `insidePart` (`:120-140`) | at `x.p`: the leaf matches for every `E` (`:137`); above: it matches when `E` admits the next accessor of `p` (`:128`); below `x.p`: no match (no `applicablePart`). Reference: `satisfies` → `inside` (`Reference.kt:188-201`) | VERIFIED |
| C4 | apply | `EdgeApplication.taint` `EdgeApplication.kt:135-166`, `put` `:168-181` | above: the must leaf on the walk gives `put(layer, mustAboveTail, …)`; at: only the own leaf (`admitsRest` is false for a `$` premise). A `$` target gives `r….$(markT)`, an `[any]` target gives `r….[any](markT)` D, a must target gives a must fact; the layer is the must fact layer, D when the row is D. A `$` premise has no STAR target (`CompiledEdge` init) | VERIFIED; vectors `ApplyEdgeVectorsTest`: "at table" and "above table" (row "must normal", premise tail EXACT), "an exact premise admits only the empty suffix" (below: none) |
| C5 | targets | `applyTarget` `RunMethodCallServices.kt:513` uses the match of C3 | a target row (sink) with the premise `x.p.$(markT)` fires for the must fact (E2-S3) | VERIFIED |

Examples (F; the callee `m` is `ret = x.f;` with the pairs at `x.f`; the consumer statement is `r = m(a);`; the CURRENT
start is the must start of a TAINT `[any]` entry, `RestrictedInitialPolicy.kt:35`, `:57`):

| # | Must added fact | CURRENT: start, row, result | ES2: TAINT start, row, result | FLOW pair: start, row, result | Result, ES2 | Label |
| --- | --- | --- | --- | --- | --- | --- |
| MA1 | `a.[any-taint](markT)/{g}` N, above `x.f` | `x.f.[any-taint](markT)/∅` N; `→ ret.[any-taint](markT)/∅` N; `r.[any-taint](markT)/∅` N | `x.f.$(markT)` N; `x.f.$(markT) → ret.$(markT)` N; `r.$(markT)` N (C4 above) | ES1e `x.f.$` N; NZ1 row `x.f.*/∅ → ret.*/∅` N; K12 above: `r.[any-taint](markT)/∅` N | `r.[any-taint](markT)/∅` N and `r.$(markT)` N inside it: the CURRENT result | equal |
| MA2 | `a.f.[any-taint](markT)/{g}` N, at `x.f` | `x.f.[any-taint](markT)/{g}` N; `→ ret.[any-taint](markT)/{g}` N; `r.[any-taint](markT)/{g}` N | `x.f.$(markT)` N; as MA1; `r.$(markT)` N (C4 at) | ES1d `x.f.$` N; NZ1 row as MA1; K12 at keeps `E`: `r.[any-taint](markT)/{g}` N | `r.[any-taint](markT)/{g}` N | equal |
| MA3 | `a.[any-taint](markT)/{f}` N, above `x.f` | no start (`E` excludes `f`) | no start (C1), no match (C3) | no start | — | equal |
| MA4 | `a.f.[any-taint](markT)/∅` D, at `x.f` (K7; origins MD1-MD7) | `x.f.[any-taint](markT)/∅` D; `r.[any-taint](markT)/∅` D | `x.f.$(markT)` D (C1: the added fact is D); `r.$(markT)` D | ES1d `x.f.$`; K12 keeps the D layer of the must fact: `r.[any-taint](markT)/∅` D | `r.[any-taint](markT)/∅` D | equal |
| MA5 | `a.f.g.[any-taint](markT)/∅` N, below `x.f` (ES2f) | `x.f.g.*(markT)/∅` D, its FLOW form `x.f.g.*/∅` N and the companion `x.f.$` N; K12 on the FLOW form row: `r.g.[any-taint](markT)/∅` N | none | ES1f companion `x.f.$` N; NZ1 row `x.f.*/∅ → ret.*/∅` N; the must leaf below a STAR premise (`applicablePart`; vector "below table", row "must Ec applies after the input path"): `r.g.[any-taint](markT)/∅` N | `r.g.[any-taint](markT)/∅` N | equal |
| MA6 | `a.[any-taint](markT)/∅` N, above `x.f`; the callee is `sink(x.f);` with a target row of the premise `x.f.$(markT)` | the target row of the must start fires | the target row of `x.f.$(markT)` fires (C5) | — | the sink is reached | equal |

Not checked: a callee row whose `$` premise is read by a must fact through a saved record (`PersistedSummaryReplay.kt:28`,
`record = true`: `satisfyingPart` reads `applicablePart` as well, `Summary.kt:40`). The match is the same: `applicablePart`
of a `$` premise selects only the exact marks of the leaf at `x.p` (`:105`), and a must leaf has none, while `insidePart`
is read as before (`:41`); VERIFIED for the match. The replay around it is INFERENCE.

### 4.3 No `$` companion at a `[wo-any]` entry (ES3, round 15; DECIDED round 16, U-K20 (a))

Blurb: user, round 15: "It seems that we don't need a `$` companion for the any-wo demand". CURRENT gives an added fact
below an `[any]` entry two kinds of start: the primary at the first field end (STAR, or `$` for a concrete `$` added
fact that ends there; for a concrete mark also its FLOW form) and the FLOW companion `x.p.$` N at the entry path
(`emitAdmissions` `RestrictedInitialPolicy.kt:80-84`). The companion is the "conditional EXACT/FLOW prefix probe" of
`spec/non-empty-may.md` §3.3, there named "an explicit structural exception, selected by the user". ES3 drops it at a
`[wo-any]` entry. Answer: sound (E3-S1, E3-S2). These two steps do not read the kind, but an `[rw-any]` entry keeps the
companion (user, round 16: U-K20 (a)), so that the starts grow with the kind (EM1, §4).

```
emitES3(entry = x.p.[wo-any](mark), added at x.p.q, q ≠ []) :=          -- entryKind = wo (PD5)
  emitAdmissionsCURRENT(entry, added) − { x.p.$ N }
  = the primary x.p.q₁.*(boundMark)/∅ (q₁ = q up to the first counted field), or x.p.q.$(markT) when the added fact is
    a concrete $ that ends there; and, for a concrete-mark STAR primary, its FLOW form x.p.q₁.*/∅ N
```

| # | Step | Content | Label |
| --- | --- | --- | --- |
| E3-S1 | the primary covers the added fact | `firstFieldEnd` (`:160-165`) gives a prefix `q₁` of the added path, and the primary is `x.p.q₁.*/∅` (no exclusion, every suffix) or the `$` point that equals the added point (`:44-48`). So every location of the added fact is inside the primary: the C2 contract (ap.md §6.3 C2) holds without the companion | VERIFIED (code read) |
| E3-S2 | the companion never stands alone | `emitAdmissions` returns no start without a primary (`:74`) and adds the companion only after it (`:80-84`); a field limit that stops the primary (`firstFieldEnd` null, `fitsBudget`) stops the companion too | VERIFIED (code read) |
| E3-S3 | what the companion gives the added fact | its rows follow the object at `x.p` (a `$` fact is not read below, `Reference.kt:299`; moves keep `$`); NZ1 makes them `x.p.*/∅ → y.*/E`, and the added fact reads its own part of them (`applicablePart` below a STAR premise). The primary at `x.p.q₁` follows the same moves, since the subtree moves with the object. So the companion adds no flow of the added fact | INFERENCE; the result paths are equal, so the global field limit cuts both alike |
| E3-S4 | routes and demand | a companion row can make D leaves (a cut under `$`, CT6) and so demand pairs whose exit is the whole region `x.p.*`; the added fact needs only `x.p.q₁.*`, which the primary rows carry. A route through another field of `x.p` has no added fact at this call. Fewer demand pairs, no lost route of the added fact | INFERENCE |

Cells (CURRENT start → ES3 start):

| # | Entry | Added fact | CURRENT starts | ES3 starts | Label |
| --- | --- | --- | --- | --- | --- |
| ES3a | `x.p.[wo-any]` | any added fact at `x.p.f.q` (FLOW or TAINT; a FLOW entry binds mark `*`) | `x.p.f.*/∅` N and the companion `x.p.$` N | `x.p.f.*/∅` N | CHANGED: one start less |
| ES3b | `x.p.[wo-any](markT)` | a TAINT added fact at `x.p.f.q` (mapped to the callee): `*(markT)/excl`, `[any](markT)` D or `[any-taint](markT)/excl` | `x.p.f.*(markT)/∅` D, its FLOW form `x.p.f.*/∅` N and the companion `x.p.$` N | `x.p.f.*(markT)/∅` D and `x.p.f.*/∅` N | CHANGED: one start less |
| ES3c | `x.p.[wo-any](markT)` | `$(markT)` at `x.p.f` (the first field below the entry) | `x.p.f.$(markT)` and the companion `x.p.$` N | `x.p.f.$(markT)` | CHANGED: one start less |
| ES3d | `x.p.[wo-any]`, either mark | an added fact at or above `x.p` | CURRENT (no companion: `:80` needs a strictly deeper added fact) | same | CURRENT |
| ES3e | `x.p.[rw-any]`, or a pattern whose `entryKind` is `rw` (e.g. `wo ⊔ ro`) | below | CURRENT, with the companion | same: U-K20 (a), EM1 | CURRENT |

Examples (F consumer; the consumer statement is one call; values for one path):

| # | Producer row of `m` (B); pair | Consumer: statement, added fact | CURRENT starts → caller result | ES3 starts → caller result | Values |
| --- | --- | --- | --- | --- | --- |
| ES3E1 | `ret.*/∅ → x.[wo-any]` D (RV1 at `ret = w(x);`, `w` is `ret = x;`; DC2); pair (`x.[wo-any]`, `ret.*/∅`) | `r = m(a);`, `a.f.*/∅` N | `x.f.*/∅` N: row `x.f.*/∅ → ret.f.*/∅` N; `x.$` N: row `x.$ → ret.$` N, NZ1 `x.*/∅ → ret.*/∅` N; caller: `r.f.*/∅` N from both | `x.f.*/∅` N: the same row; caller: `r.f.*/∅` N | `a = o1` → `r = o1`, `r.f` is `a.f` |
| ES3E2 | as ES3E1, TAINT: `ret.*(markT)/∅ → x.[wo-any](markT)` D; pair (`x.[wo-any](markT)`, `ret.*(markT)/∅`) | `r = m(a);`, `a.f.*(markT)/∅` D | `x.f.*(markT)/∅` D, `x.f.*/∅` N, `x.$` N; caller: `r.f.*(markT)/∅` D (the TAINT row and the FLOW rows; the added fact is D) | `x.f.*(markT)/∅` D and `x.f.*/∅` N; caller: `r.f.*(markT)/∅` D | as ES3E1 |
| ES3E3 | two pairs of one entry pattern: (`x.[wo-any]`, `ret.*/∅`) and (`x.[ro-any]`, `z.*/∅`) | `r = m(a);`, `a.f.*/∅` N | `x.f.*/∅` N and `x.$` N | same: `entryKind = wo ⊔ ro = rw` (ES3e) | — |

Dependencies:

| # | Item | Content |
| --- | --- | --- |
| E3D1 | ES2f, PO-E2-8 | a TAINT `[ro-any]` entry relies on the FLOW pair for the flow below it. If that FLOW pair is `wo`, ES3 leaves it the primary at the first field end, which covers the added fact (E3-S1); MA5 then reads that STAR row instead of the companion row. INFERENCE |
| E3D2 | NZ (§5.1) | fewer FLOW `$` premises reach NZ1 (NZE1-NZE5 keep their shape: they do not depend on the entry kind) |
| E3D3 | R0, gate | fewer starts and demand rows (§8.1, DV-E); results equal by E3-S1-E3-S4; a gate before it lands (reports equal; the analysis tests) |

## 5. Summary with demand intersection

Blurb: `restrict` / `restrictConclusionOnly` / `meetConclusion` of a row against the exit (`Reference.kt:222-260`), after
`normalizeDemandFieldExclusion` (`Reference.kt:148-151`: a FLOW STAR exit has `exitExcl = ∅`). The same code in F and B;
a restricted row keeps its layer (DS15). The premise side (`canStoreInitial`, `insideDemand`, the C5 cut) reads `forget`
of the entry. The exit comes from the premise of the producer row (§7.3); the restriction does not read the pair kind.

Where an exit has the tail `[any]` (the consumer run of the pair):

| # | Consumer run | Producer premise (the exit source) | Exit | Occurs | Code |
| --- | --- | --- | --- | --- | --- |
| XR1 | B, restricted | the must premise `x.[any-taint]/{g}` of a selected F row (FLOW or TAINT) | `x.[any]`: the exclusion is dropped | yes | `guidancePattern` `StaticGuidance.kt:50-57` |
| XR2 | B, run 2 | the run-1 `[any]` premise `static.C.f.[any](markT)` (S1) of a D row with a non-static target | `static.C.f.[any](markT)` | INFERENCE, not traced (B18) | `answer` `Reference.kt:535-537`; `erasesRun1StaticSummary` `BlockRunState.kt:973-975` erases only static targets |
| XR3 | F, restricted | B premises: `ret.*/∅`, `ret.*(markT)/excl`, `ret.$(markT)`, ZERO | none with `[any]` | does not occur: a restricted start has no `[any]` tail (`legalInitial` `RestrictedInitialPolicy.kt:147`), and B has no run 1 | — |

```
restrictNEW(y.rowPath.[rowKind], pair) := restrictCURRENT(forget(...), forget(pair.exit)) with
  rowKind           at the exit (meetConclusion keeps [any] whole) or below the exit (the row is kept)
  ro → ro, else rw  above the exit (the region shrinks to the exit path: ro_narrow; a part of a wo value is not wo)
  no kind           if the result has the tail $
-- the pair kind is not read (U-K14 (a)); PROPOSED P-K5: refine(rowKind, pairKind) under R1-R4 and A2 (below)
```

Cells: CURRENT result → NEW kind. The three exit-kind columns replace the CURRENT column `y.exitPath.[any]`: the exit
kind changes no cell.

| Conclusion `y.rowPath.[kind]` | Exit `y.exitPath.$` | Exit `y.exitPath.[ro-any]` | Exit `y.exitPath.[wo-any]` | Exit `y.exitPath.[rw-any]` | Exit `y.exitPath.*/∅` | Exit `y.exitPath.*/exitExcl`, `exitExcl ≠ ∅` (concrete mark) |
| --- | --- | --- | --- | --- | --- | --- |
| at (`rowPath = exitPath`) | `y.exitPath.$`, no kind | `[any]`, kind kept | `[any]`, kind kept | `[any]`, kind kept | `[any]`, kind kept | `[any]`, kind kept |
| above (`exitPath = rowPath·rest`) | `y.exitPath.$`, no kind | `y.exitPath.[any]`: `ro → ro`; `wo`, `rw` → `rw` | `y.exitPath.[any]`: `ro → ro`; `wo`, `rw` → `rw` | `y.exitPath.[any]`: `ro → ro`; `wo`, `rw` → `rw` | `y.exitPath.[any]`: `ro → ro`; `wo`, `rw` → `rw` | `y.exitPath.[any]`: `ro → ro`; `wo`, `rw` → `rw` |
| below (`rowPath = exitPath·rest`), exit admits `rest` | none | kept, kind kept | kept, kind kept | kept, kind kept | kept, kind kept | kept, kind kept |
| below, exit does not admit `rest` | none | none | none | none | none | none |
| apart, or marks do not meet | none | none | none | none | none | none |

Does not occur: an `[any]` exit that does not admit `rest` (only STAR demand patterns exclude fields,
`DemandStore.kt:460`).

`wo → rw` above the exit: a part of a `wo` value is not `wo` (`sub_read_not_wo`) and not `ro` (`sub_read_cut_not_ro`).
At a `*/exitExcl` exit the kind is kept: the restriction narrows the demand, not the flows; the key rule does not read the
exit (K9). PROVED: `restrict_forget`, `restrict_ro_kept`. A `$` result of a FLOW row becomes `*/∅` (NZ4, §5.1).

The exit kind is `reverse(pair kind)` (§7.3): a claim of the consumer flows from the entry region to the exit. It could
refine the kind of the restricted row only where the row and the pair are about the same flows (P-K5, PROPOSED, U-K14):

```
refine(rowKind, pairKind) := reverse(pairKind)  if rowKind = rw and R1-R4 and A2 hold
                             rowKind            otherwise                                     -- refine_sound
```

| # | Condition of P-K5 | Content | Vector if it fails |
| --- | --- | --- | --- |
| R1 | premise | the row premise is the start that C2 gave at the entry path from an added fact at the entry (§4, "at"): `entryPath.*/∅`; its instance is `region(entry)` | `refine_start_below_not_ro` (a start below the entry) |
| R2 | region | the restricted conclusion is at the exit path (at the exit, or moved there from above) and the exit instance is whole (`exitPath.[any]` or `exitPath.*/∅`); below the exit only `ro` survives (`ro_narrow`) | `ro_region_widen_vector` (an exit `*/exitExcl`), `refine_below_exit_not_wo` |
| R3 | pair | the pair of this restriction: one method, block scope and exit port (`ScopedSummaryKey.reversed()`, `BlockHandOff.kt:33`) | — |
| R4 | marks | the row and the entry have the same mark slot (FLOW `*`, or one concrete mark) | `empty_conn_rw` (a mark with no flow) |
| A2 | derivations | every derivation of the consumer row is a derivation of the producer row. NOT GUARANTEED: F and B make N or D facts at different places, and an N store keeps only the covering fact (N2b), so a producer row can miss a derivation of the consumer row (RF1) | `refine_other_derivation_vector` |

| # | Dir | Code (consumer `m`) | Pair, pair kind | Restricted row | After: OLD | After: NEW | P-K5 | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| RF1 | F | `r = w(a);` (`return r;`) | (`a.[wo-any]`, `ret.*/∅`), `wo`: from the B row `ret.*/∅ → a.[wo-any]` D of `m`, which reads the view `ret.*/∅ → x.[wo-any]` D of the record `x.[any-taint]/∅ → ret.[any-taint]/∅` N of `w` (RV1); `w` has two paths, `ret = x;` and `ret = x; ret.g = c;`, and the must store keeps only the record with `/∅` (N2b) | `a.*/∅ → ret.[rw-any]` D: the row `x.*/∅ → ret.[rw-any]` D of `w` joins `ro` (path 1) and `rw` (path 2, TR7) (CA10) | `a.*/∅ → ret.[any]` D | `a.*/∅ → ret.[rw-any]` D | would give `a.*/∅ → ret.[ro-any]` D: wrong on path 2 (`ret.g` holds `c`); A2 fails | CURRENT kind kept (`refine_other_derivation_vector`) |
| RF2 | B | `r = w(a);` (`return r;`) | (`ret.[ro-any]`, `a.[wo-any]`), `ro`: from the F row `a.[any-taint]/{g} → ret.[ro-any]` D of `m` (a must premise, DC4; XR1) | `ret.*/∅ → a.[rw-any]` D | `ret.*/∅ → a.[any]` D | `ret.*/∅ → a.[rw-any]` D | would give `ret.*/∅ → a.[wo-any]` D; A2 not checked | CURRENT kind kept |

NEW keeps the row kind (U-K14 (a)). P-K5 is sound only with A2 (`refine_sound`), and RF1 shows a case where A2 fails.

### 5.1 Summary edge normalization

Blurb: in a restricted run each summary edge passes these steps, in this order, before the store
(`retainBlockSummary` → `boundedSummaryResult` → `retainSummary`, `BlockRunState.kt:887-970`). The same code in F and
B. The hand-off normalizations are in §7.3. A restricted run has no cut at this boundary: `boundedSummaryResult` passes
the facts as they are (`BlockRunState.kt:904-909`); the cuts are the CT rows (§1).

| # | Step | Code | Edge in | Edge out: OLD | Edge out: NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- |
| NZ1 | the complete FLOW pair gets the STAR key: premise `$` → `*`, a `$` conclusion tree → `*` | `normalizeFlowSummary` `FlowSummaryNormalization.kt:6-16`, at `BlockRunState.kt:921` and `LoopConsumerObservation.kt:77` | `x.$ → ret.f.[wo-any]` D (CT6: `ret.f = c;` `// field limit 1`, `c.g.$/∅` N) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | DECIDED (user, round 20; U-K15): the kind is kept; the code put the object `x` with its subtree below `ret.f` |
| NZ1b | as NZ1 | as NZ1 | `x.$ → ret.f.[rw-any]` D (CT6x: `c.g.$/{h}` N, the cut loses `{h}`) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[rw-any]` D | kind kept; the loss of `{h}` was turned into `rw` at the cut (LX) |
| NZ1' | as NZ1 | as NZ1 | `x.$ → ret.$` N (`ret = x;` in the `$` start `x.$`, mark `*`) | `x.*/∅ → ret.*/∅` N | same | CURRENT: no `[any]` |
| NZ2 | the exit pattern: a FLOW STAR exit loses its exclusion (W7) | `normalizeDemandFieldExclusion` `Reference.kt:148-151` in `restrictConclusionOnly` `:237` | the exit `ret.*/∅` of a stored pair; the row `x.*/∅ → ret.g.[ro-any]` D | the exit `ret.*/∅`; the row is kept: `x.*/∅ → ret.g.[any]` D | `x.*/∅ → ret.g.[ro-any]` D | CURRENT: no change, `DemandStore.add` already normalized the exit (`DemandStore.kt:443-444`; §7.3) |
| NZ3a | the restriction of a leaf, at the exit | `restrict`, `restrictConclusionOnly` `Reference.kt:222-260` | `x.*/∅ → ret.[ro-any]` D; exit `ret.*/∅` | `x.*/∅ → ret.[any]` D | `x.*/∅ → ret.[ro-any]` D | CHANGED (`restrict_forget`) |
| NZ3b | above the exit, `ro` | as NZ3a | `x.*/∅ → ret.[ro-any]` D; exit `ret.g.*/∅` | `x.*/∅ → ret.g.[any]` D | `x.*/∅ → ret.g.[ro-any]` D | CHANGED (`ro_narrow`) |
| NZ3c | above the exit, `wo` | as NZ3a | `x.*/∅ → ret.[wo-any]` D; exit `ret.g.*/∅` | `x.*/∅ → ret.g.[any]` D | `x.*/∅ → ret.g.[rw-any]` D | CHANGED (`sub_read_not_wo`, `sub_read_cut_not_ro`) |
| NZ3d | below the exit | as NZ3a | `x.*/∅ → ret.f.[wo-any]` D; exit `ret.*/∅` | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | CHANGED (kind kept) |
| NZ3e | below the exit, excluded | as NZ3a | `x.*(markT)/∅ → ret.f.[ro-any](markT)` D; exit `ret.*(markT)/{f}` | none | none | CURRENT |
| NZ3f | a `$` exit | as NZ3a; `marksMeet` `Reference.kt:215-220` | `x.*/∅ → ret.[rw-any]` D; exit `ret.$(markT)` | `x.*/∅ → ret.$` D | `x.*/∅ → ret.$` D, no kind | CURRENT; then NZ4 |
| NZ4 | a FLOW `$` conclusion becomes `*` | `normalizeFlowSummaryConclusion` `FlowSummaryNormalization.kt:18-20` in `packRestrictedSelections` `Demand.kt:126` | `x.*/∅ → ret.$` D (NZ3f) | `x.*/∅ → ret.*/∅` D | `x.*/∅ → ret.*/∅` D, no kind | gap: a FLOW D STAR row made by a widening (U-K16, NZ-R1); NZE6-NZE8 |
| NZ5 | one tree per group key | `mergeAddDelta` `Demand.kt:128-130` | `x.*/∅ → ret.g.[ro-any]` D and `x.*/∅ → ret.h.[ro-any]` D (NZ3b at the exits `ret.g.*/∅` and `ret.h.*/∅`) | one tree: `x.*/∅ → ret.g.[any]`, `ret.h.[any]` D | one tree: `x.*/∅ → ret.g.[ro-any]`, `ret.h.[ro-any]` D | CHANGED (kinds kept) |
| NZ6a | the store, equal position | `addAdmittedAll` `BlockRunState.kt:963` | `x.*/∅ → ret.[wo-any]` D; stored `x.*/∅ → ret.[ro-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D (`ro ⊔ wo`); one re-delivery | CHANGED (ST2) |
| NZ6b | the store, a covered row | as NZ6a | `x.*/∅ → ret.f.[ro-any]` D; stored `x.*/∅ → ret.[ro-any]` D | the new row is dropped | the new row is dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(ro)`); one re-delivery | CHANGED (ST6a) |

Does not occur:

* NZ1 with an `[ro-any]` leaf: no site makes an `ro` leaf under a `$` premise (a `$` start gives `wo` or `rw`: CT6, CL8,
  CL12; INFERENCE). It would keep `ro` (`ro_inst_widen`).
* NZ5 with two kinds at one position: a compact tree has no leaf below an `[any]` leaf (`compactPacket`
  `Groups.kt:163`), so the move above the exit meets no other leaf at the exit path (INFERENCE).
* NZ4 for a TAINT row: a concrete-mark `$` stays `$` (`normalizeFlowSummaryConclusion` reads only the mark `*`).
* NZ4 at a TAINT `[ro-any](markT)` entry (round 16): ES2 (§4.2) gives no STAR start there, so no FLOW form. NZ4 stays
  at `[wo-any](markT)` and `[rw-any](markT)` entries and below a TAINT STAR entry (the run-2 STAR start,
  `RestrictedInitialPolicy.kt:43`, and its FLOW form, `:77-79`). ES2 does not fix NZ4 (NZ-R1 stays).

#### Requirements for the NZ fix (user, round 10: fix NZ, never the statement rules)

| # | Requirement | Why |
| --- | --- | --- |
| NZ-R1 | no FLOW D STAR fact in a restricted run: NZ4 does not turn a `$` cut from a may region into `*` | TR3c, BR7c, DS8, DS15 and K.2 verdict 1 stay as decided (NZE6a) |
| NZ-R2 | the NZ1 re-key keeps a decided kind only where it holds on `Inst(∅)`: it neither makes a `wo` false (NZE5) nor needs a statement rule to change | met by LX (round 20): NZ1 keeps every kind, and a `wo` that would be false on `Inst(∅)` is already `rw` where the exclusion was lost. CT6, CT8 keep `wo` for `$/∅`; CT6x, CT8x (`$/E`, `E ≠ ∅`) are PROPOSED (U-K23, LX-C2) |
| NZ-R3 | R0: one row in, one row out at the same position, unless the user accepts a shape change | the C2 effect at the next call (NZE6c, B21) |

#### NZ1 keeps the kind; `wo` turns into `rw` where an exclusion is lost (LX; user, round 20)

User, round 20: "If we have x.$ -- ret.f.[wo-any], this means that the analyzed code simply prepend a bunch of fields
before the x object. Thus, when we turn into x.* we are remain correct with wo-any. The key is the summary application
point: we should work similar to C2 -- turn wo into rw at the caller side, if we lose the exclusion".

```
NZ1(x.$ → leaf.[kind]) := x.*/∅ → leaf.[kind]                         -- DECIDED (user, round 20): the kind is kept
LX: in a FLOW $ start, where a $/E fact gives an [any] result, the result is wo only if no exclusion is lost,
    as for the STAR fact */E of the re-keyed start x.*/∅:       -- DECIDED at a call (user); PROPOSED at a cut (U-K23)
      the cut (CT6, CT8)          E = ∅                                (CT1; else CT2: rw)
      a call at src (CA15)        E = ∅ and rowExcl = ∅                (into_at)
      a call below src (CA16)     E = ∅ and first ∉ rowExcl            (into_below)
    otherwise rw (CT6x, CT8x, CA19)        -- as C2: a start drops the caller exclusion and callKind gives rw (W8, CA2)
-- a TAINT $ start (ES2: x.p.$(markT)) is not re-keyed (premise.isFlow = mark *, Premise.kt:19): CT6, exact_into on Root
```

| # | Code | Fact before | `$` start | Result: round-8 (a) | Result: NEW (LX) | Stored row after NZ1: (a) / NEW |
| --- | --- | --- | --- | --- | --- | --- |
| LX1 | `ret.f = c;` `// field limit 1` | `c.g.$/∅` N | `x.$`, FLOW | `ret.f.[wo-any]` D (CT6) | same | `x.*/∅ → ret.f.[rw-any]` D / `x.*/∅ → ret.f.[wo-any]` D |
| LX2 | `ret.f = c;` `// field limit 1` | `c.g.$/{h}` N | `x.$`, FLOW | `ret.f.[wo-any]` D (CT6) | `ret.f.[rw-any]` D (CT6x) | `x.*/∅ → ret.f.[rw-any]` D / same |
| LX3 | `ret = w(c);` | `c.$/∅` N at `a`; row `a.*/∅ → ret.f.[wo-any]` D | `x.$`, FLOW | `ret.f.[wo-any]` D (CA15) | same | `x.*/∅ → ret.f.[rw-any]` D / `x.*/∅ → ret.f.[wo-any]` D |
| LX4 | `ret = w(c);` | `c.$/{h}` N at `a`; row as LX3 | `x.$`, FLOW | `ret.f.[wo-any]` D (CA15) | `ret.f.[rw-any]` D (CA19) | `x.*/∅ → ret.f.[rw-any]` D / same |
| LX5 | `ret = w(c);` | `c.$/∅` N at `a`; row `a.*/{g} → ret.f.[wo-any]` D | `x.$`, FLOW | `ret.f.[wo-any]` D (`exact_into`) | `ret.f.[rw-any]` D (`rowExcl ≠ ∅`) | `x.*/∅ → ret.f.[rw-any]` D / same |
| LX6 | `ret.f = c;` `// field limit 1` | `c.g.$(markT)/{h}` | `x.$(markT)`, TAINT | `ret.f.[wo-any](markT)` D (as CT6, `Root`) | same | no re-key: `x.$(markT) → ret.f.[wo-any](markT)` D |

| # | Item | Content |
| --- | --- | --- |
| LX-S1 | soundness | the user's reading: the rows of `x.$` follow the object `x`, so its subtree moves with it; a write below adds the field to E (alias writes as in a STAR start, NZE3). A `wo` with `E = ∅` holds on `Inst(∅)` (LX1, LX3: `cut_star_wo`, `call_wo`); a lost exclusion gives `rw` (`cut_star_exclusion_not_wo`), as for a STAR start |
| LX-S2 | effect | NZE4 `wo` (true), NZE5 `rw`; no result change: only ES3 reads `wo` (pair kinds), so NEW drops more companions than (a) |
| LX-C1 | Notation, K.2 | no change: a `$` fact still claims the premise root; LX only makes `wo` stricter |
| LX-C2 | where the exclusion is lost (U-K23) | in NZE5 the write `x.h = w;` and the cut are inside `m`; the caller of `m` sees only the stored row `x.*/∅ → ret.f.[wo-any]` D, so it cannot turn `wo` into `rw`. LX therefore acts where the exclusion is lost: at the cut (CT6x, CT8x: new PROPOSED rows in §1; CT6, CT8 unchanged) and at a summary application (CA19) |
| LX-C3 | U-K22 | for a FLOW `$` start LX replaces `exact_into` (CA15, CA16 keep `wo`, by `into_at`, `into_below`); `exact_into` stays for a TAINT `$` start |

#### Examples (NZE, round 9)

Blurb: principal cases of NZ1 and NZ4, one edge per row (user, round 9: "we should fix NZ. Provide an examples for the
NZ section, which will highlight the discovered gaps"). No fix here. A `$` that the step turns into `*` is one of two
things; this decides the gap:

| `$` is | Made by | `$` → `*` |
| --- | --- | --- |
| the identity of a moved object | a `$` start (the C2 companion `x.$`) and its moves: FLOW statement edges are `*` → `*` (`MicroEdge.kt:43-55`), `below` keeps `$` and adds each written field to E (`Reference.kt:281-282`) | right by object identity: the subtree moves with the object; E holds the written fields |
| one location of a may region | the restriction of an `[any]` leaf at or above a `$` exit (`meetConclusion` `Reference.kt:222-225`; above: `:248-249`) | a claim that the row never had: the D STAR fact says identity |

Edges (`m` is the method of the step; `o1`-`o5` are objects, `v1`-`v5` are values):

| # | Step | Origin: statement and input fact, or the restriction | Edge before | Edge after: CURRENT shape; NEW kind | Execution, one path: before → after `m` | Claim after, on this path |
| --- | --- | --- | --- | --- | --- | --- |
| NZE1 | NZ1, premise and conclusion | `ret = x;` with the input `x.$` N (mark `*`, the C2 companion, `RestrictedInitialPolicy.kt:80-84`) | `x.$ → ret.$/∅` N, no kind | `x.*/∅ → ret.*/∅` N, no kind | `x = o1`, `o1.f = v1` → `ret = o1`, `o1.f = v1` | identity `ret.q = x.q`: holds |
| NZE2 | NZ1, conclusion with E | `ret = x;` with the input `x.$/{f}` N (made by `x.f = w;`) | `x.$ → ret.$/{f}` N | `x.*/∅ → ret.*/{f}` N | `x = o1`, `o1.f = v1`, `o1.g = v2` → `ret = o1`, `o1.f = w`, `o1.g = v2` | identity except `f`: holds |
| NZE3 | NZ1, an alias write | `ret = x;` with `x.$` N; an earlier write of `o2.h` through an alias of `x.g` is not in the fact (a `$` fact is not read below, `above` `Reference.kt:299`) | `x.$ → ret.$/∅` N | `x.*/∅ → ret.*/∅` N | `x = o1`, `o1.g = o2`, `o2.h = v1` → `ret = o1`, `o2.h = w` | `ret.g.h = x.g.h`: false. The STAR start `x.*/∅` gives the same row: the access-path model, not NZ1 |
| NZE4 | NZ1, premise re-key, a cut | `ret.f = c;` `// field limit 1` with `c.g.$/∅` N in the `$` start `x.$` (after `c.g = x;`; CT6) | `x.$ → ret.f.[wo-any]` D: the cut drops E (`limit` `Reference.kt:396-403`) | `x.*/∅ → ret.f.[any]` D; NEW (U-K15, round 20): `[wo-any]`, the kind is kept; round-8 (a): `[rw-any]` | `x = o1`, `o1.h = v1`, `c = o3` → `ret.f = o3`, `o3.g = o1`, `o1.h = v1` | `wo` on `Inst(∅)`: every `x.q` is at `ret.f.g.q`: holds (`cut_star_wo`) |
| NZE5 | NZ1, premise re-key, a cut | as NZE4, the input `c.g.$/{h}` N (the `$` fact of `x` after a write of `x.h` (TR7), stored at `c.g` (TR6')) | `x.$ → ret.f.[wo-any]` D: `wo` on `Root` holds (`o1` is at `ret.f.g`); NEW: the cut loses `{h}`, so `x.$ → ret.f.[rw-any]` D (CT6x, LX) | `x.*/∅ → ret.f.[any]` D; NEW: `[rw-any]`; without LX the kept `wo` would be false | `x = o1`, `o1.h = v1` → `ret.f = o3`, `o3.g = o1`, `o1.h = w` | `wo` on `Inst(∅)`: `x.h` (`v1`) is at no location: false (`cut_star_exclusion_not_wo`) |
| NZE6 | NZ4, at the exit | the FLOW-form row `x.*/∅ → ret.[rw-any]` D (the read TR1 at `ret = x.f;`, then the write TR7 at `ret.g = w;`; the start `x.*/∅` N is the FLOW form of the TAINT start `x.*(markT)/∅` at an `x.[rw-any](markT)` or `x.[wo-any](markT)` entry, not at `x.[ro-any](markT)`: ES2) restricted at the exit `ret.$(markT)` (`marksMeet` `Reference.kt:215-220`) | `x.*/∅ → ret.$/∅` D: `ret` may hold a value from `x` | `x.*/∅ → ret.*/∅` D, no kind; reads below it: `ro` (TR3c, decided) | `x = o1`, `o1.f = o2`, `o1.g = v4`, `o2.g = v5`, `w = v3` → `ret = o2`, `o2.g = v3` | identity `ret.q = x.q` (a D STAR fact keeps it, K.2): false (`ret = o2`, not `o1`; `ret.g = v3`, `x.g = v4`). The `$` before it holds (`o2` is `x.f`) |
| NZE7 | NZ4, above the exit | the row of NZE6 restricted at the exit `ret.g.$(markT)` | `x.*/∅ → ret.g.$/∅` D | `x.*/∅ → ret.g.*/∅` D, no kind | as NZE6 | identity `ret.g.q = x.q`: false (`ret.g = v3`) |
| NZE8 | NZ4 not applied (contrast) | the TAINT row `x.*(markT)/∅ → ret.[rw-any](markT)` D of the same code, at the exit `ret.$(markT)` | `x.*(markT)/∅ → ret.$(markT)` D | same: a concrete mark stays `$` (`FlowSummaryNormalization.kt:18-20`) | as NZE6 | `ret` may hold `markT` from `x`: holds as a may |

Readers of the edges after the step (one statement at a caller `k` of `m`):

| # | Reader | Input fact | Result: CURRENT | Result: NEW (spec now) | Class |
| --- | --- | --- | --- | --- | --- |
| NZE1 | `r = m(p);` | `p.f.*/∅` N, below the premise | `r.f.*/∅` N (the `x.$` premise would not read it: `premiseAdmits` `Reference.kt:266-267`) | same | correct |
| NZE2 | `y = r.g;` | `r.*/{f}` N (from `r = m(p);` with `p.*/∅` N) | `y.[any]` D | `y.[ro-any]` (TR1): holds (`y = v2`) | correct |
| NZE4 | `y = m(p);` | `p.*/∅` N (CA7) | `y.f.[any]` D | NEW `y.f.[wo-any]`: holds; round-8 (a): `y.f.[rw-any]` | NEW exact; (a) loses a true `wo`, so ES3 keeps a companion it could drop |
| NZE5 | `y = m(p);` | `p.*/∅` N (CA7) | `y.f.[any]` D | NEW `y.f.[rw-any]` (LX at the cut); without LX `y.f.[wo-any]`: false, and the B run would read the pair kind `ro`: false | NEW sound; without LX a false claim that ES3 reads (its starts stay sound: E3-S1, E3-S2) |
| NZE6a | `y = r.g;` | `r.*/∅` D, FLOW (from `r = m(p);` with `p.*/∅` N; INFERENCE: the caller FLOW fact needs a subscription to the FLOW-form rows and no covering FLOW `ret.[any]` row, B14) | `y.[any]` D | `y.[ro-any]` (TR3c): false, `y = v3` (from `w`) has no source in `p` (`nz4_read_not_ro`). If `k` returns `y`, K1 at `res = k(q);` with `q.[any-taint]/∅` N produces `res.[any-taint]/∅` N: false | CURRENT NZ4 with the decided TR3c `ro`: unsound (a false N must fact). The NZ fix removes the input fact (NZ-R1); TR3c stays |
| NZE6b | `y = r.g;` | `r.*(markT)/∅` D (the FLOW row composed with `p.*(markT)/∅`, `compose` `Reference.kt:367-372`) | `y.[any](markT)` D | `y.[ro-any](markT)` (TR3): false | a false TAINT claim; no reader (the key rule reads FLOW rows only) |
| NZE6c | `n(r);` with the callee entry `z.g.[any]` (below the added fact) | `r.*/∅` D (CURRENT); the `$` D edge would give `r.[any]` D (`normalize` `Reference.kt:375-377`, LD1) | no start: a STAR added fact above the entry gives none (`RestrictedInitialPolicy.kt:53-61`); from `r.[any]` D: `z.g.*/∅` | same | CURRENT shape difference: the flow of `r.g` into `n` may be lost; not traced whether another start serves it (B21) |
| NZE7 | `y = r.g;` | `r.g.*/∅` D (from `r = m(p);` with `p.*/∅` N) | `y.*/∅` D (a move) | `y.*/∅` D, identity; a read `z = y.k;` gives `z.[ro-any]` (TR3c): false | as NZE6a |
| NZE8 | `y = r.g;` | `r.$(markT)` D | none (a `$` fact is not read below) | none | correct |

Where the step is right and where not:

| Step | CURRENT shape (no kinds) | NEW kind | Examples |
| --- | --- | --- | --- |
| NZ1 conclusion `$/E` → `*/E` | sound: the `$` is the identity of a moved object; the same row as a STAR start, with its alias limit | none: a `$` leaf has no kind | NZE1-NZE3 |
| NZ1 premise `x.$` → `x.*/∅` | sound: the rows follow the root object, so they hold for its subtree; the re-key lets the row read caller facts below `x` | an `[any]` leaf kind is on `Root`; on `Inst(∅)`, `wo` holds only if the cut `$` fact had E = ∅, and the cut drops E. `ro` does not occur; `rw` stays | NZE4, NZE5 |
| NZ4 `$` → `*` | gap: the `$` is one location of a may region, the D STAR fact claims identity; D only, so no CURRENT result is unsound; one C2 difference at the next call is not traced (NZE6c) | gap: a read below the fact by the decided TR3c, BR7c `ro` would be false, and the key rule could produce a false N must fact; the NZ fix removes the fact (NZ-R1) | NZE6, NZE7; contrast NZE8 |

No gap (checked again, round 9):

* NZ2: the exit loses its exclusion, so the restriction keeps more rows (a wider demand); the kind is kept.
* NZ3: the `$` result of an `[any]` leaf is a may location; it is right as a `$`. The gap is NZ4 after it.
* NZ5, NZ6: equal keys only; kinds join, or lift (§6).
* HN1-HN6 (§7.3): the pair kind is already `rw`, or `wo` → `rw`, where an instance widens. A pair of a re-keyed premise
  carries the NZ1 kind (NZE5).

Does not occur (round 9):

* NZ4 on an identity `$`: NZ1 runs first (`BlockRunState.kt:921`, `LoopConsumerObservation.kt:77`), and a `*` leaf stays
  whole at a `$` exit (`meetConclusion` `Reference.kt:223`).
* NZ4 on a FLOW `[any-taint]/E` leaf at a `$` exit: a FLOW must start is not admitted under a concrete entry
  (`canStoreInitial` `RestrictedInitialPolicy.kt:113-126`), and no FLOW `$` exit exists: NZ1 re-keys a B FLOW `$`
  premise before the hand-off (INFERENCE).

## 6. Summary storage: subsumption

Blurb: the `FlowGroup` law of CURRENT decides on positions; at an equal position the kinds join (K.4); a cover joins the
lifted kind of the covered row into the covering row (round 8, user: "`ret.[rw-any]` definitely covers the
`ret.f.[ro/wo/rw-any]`. But it is not obvious that `[ro-any]` covers the `ret.f`"). The same law in F and B.

```
insertNEW(store, row) :=
  if a stored row has position(row)   then that row gets kind(stored) ⊔ kind(row)                  -- no new row
  else if stored rows cover row       then row is dropped (CURRENT);
                                           each covering row gets kind(stored) ⊔ lift(row)           -- NEW
  else row :: (store without the rows that row covers) (CURRENT);
       row gets kind(row) ⊔ ⨆ lift(covered)                                                         -- NEW
a partly covered row: the covered part lifts into the covering row; the stored rest keeps kind(row)
positions(insertNEW(store, row)) = insertCURRENT(positions(store), position(row))   -- insert_forget, insertLift_forget
a change of a stored kind (ro → rw, wo → rw): one re-delivery to the callers of the row (K.4, DV1)
```

`lift(covered)` is the kind that the flows of the covered row give on the region of the covering row (same premise and
layer; the covering row excludes no mark that the covered row keeps). A kind is a claim on each derivation of a row
(K.4), and the covered derivation is then a derivation of the covering row.

| # | Covered row | Position | `lift` | Why | Lean |
| --- | --- | --- | --- | --- | --- |
| LF1 | `x.*/∅ → ret.f.[wo-any]` D | below | `wo` | a wider region keeps `wo` | `liftBelow_sound` (`cut_keeps_wo`) |
| LF2 | `x.*/∅ → ret.f.[ro-any]` D | below | `rw` | in this derivation `ret.g` has no source (not `ro`); an `ro` row claims no `wo` | `liftBelow_ro_vector`, `sub_read_not_wo` |
| LF3 | `x.*/∅ → ret.f.[rw-any]` D | below | `rw` | no claim | `rw_holds` |
| LF4 | `x.*(markT)/∅ → ret.f.*(markT)/factExcl` D (identity, DS1) | below | `wo` if `factExcl ⊆ premiseExcl` (every premise location lands below `ret.f`), else `rw` | as the cuts CT1, CT2 | `cut_star_wo`, `cut_not_ro`, `cut_star_exclusion_not_wo` |
| LF5 | `x.*(markT)/∅ → ret.*(markT)/factExcl` D (identity) | at, tail `*` | `factExcl = ∅`: `ro` and `wo` both hold, so the covering kind stays; `factExcl ≠ ∅`: `rw` | identity on `Inst(factExcl)`: an excluded location has no source, and its premise location has no target | `start_identity`, `ro_region_widen_vector`, `cut_star_exclusion_not_wo` |
| LF6 | `a.*/∅ → ret.*/∅` D, FLOW (CURRENT NZ4 output) | at or below | — | does not occur with the NZ fix (NZ-R1) | — |
| LF7 | `x.*(markT)/∅ → ret.$(markT)` D | at | `rw` | one premise location (CT6') | `exact_target_not_ro`, `exact_target_not_wo` |
| LF8 | `x.*(markT)/∅ → ret.[any-taint](markS)/∅` D (MD1-MD7) | at or below | `rw` | a D must fact is a may fact (K.2) | `rw_holds` |
| LF9 | `x.*/∅ → ret.[ro-any]∖{markA}` D, under `x.*/∅ → ret.[ro-any]` D | at | `rw` | for `markA` the covered derivation has no flow | `empty_conn_rw` |

| # | Dir | Stored row | New row | After: OLD | After: NEW | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| ST1 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]` D (a second derivation) | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[ro-any]` D | CHANGED |
| ST2 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[rw-any]` D; `x.*/∅ → ret.[wo-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED; DV1: one re-delivery (`changes_le_one`) |
| ST3 | F, B | `x.*/∅ → ret.[rw-any]` D | `x.*/∅ → ret.[ro-any]` D; `x.*/∅ → ret.[wo-any]` D; `x.*/∅ → ret.[rw-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED, no re-delivery |
| ST4 | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.[wo-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[wo-any]` D | CHANGED |
| ST5 | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.[ro-any]` D; `x.*/∅ → ret.[rw-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED; DV1: one re-delivery (round 8, user: as ST2) |
| ST6 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[rw-any]` D (below, same layer) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(rw)`) | CHANGED (round 8, LF3); DV1: one re-delivery (`cover_join_sound`) |
| ST6a | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[ro-any]` D (below) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(ro)`, `lift(ro) = rw`) | CHANGED (LF2); DV1 |
| ST6b | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.f.[wo-any]` D (below) | new row dropped | new row dropped; the stored row stays `x.*/∅ → ret.[wo-any]` D | CHANGED (LF1) |
| ST6c | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[wo-any]` D (below) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ wo`) | CHANGED (LF1); DV1 |
| ST6d | F, B | `x.*/∅ → ret.[rw-any]` D | `x.*/∅ → ret.f.[ro-any]` D; `x.*/∅ → ret.f.[wo-any]` D; `x.*/∅ → ret.f.[rw-any]` D | new row dropped | new row dropped; the stored row stays `x.*/∅ → ret.[rw-any]` D | CURRENT kind (`Kind.join_rw`) |
| ST7 | F, B | `x.*/∅ → ret.f.[rw-any]` D | `x.*/∅ → ret.[ro-any]` D (above) | stored removed, new added | stored removed; the new row is stored as `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(rw)`) | CHANGED (round 8, LF3); no re-delivery: a new row |
| ST7a | F, B | `x.*/∅ → ret.f.[wo-any]` D | `x.*/∅ → ret.[wo-any]` D (above) | stored removed, new added | stored removed; the new row is stored as `x.*/∅ → ret.[wo-any]` D | CHANGED (LF1) |
| ST7b | F, B | `x.*/∅ → ret.f.[wo-any]` D | `x.*/∅ → ret.[ro-any]` D (above) | stored removed, new added | stored removed; the new row is stored as `x.*/∅ → ret.[rw-any]` D (`ro ⊔ wo`) | CHANGED (LF1) |
| ST8 | F, B | `x.*/∅ → ret.*/∅` N | `x.*/∅ → ret.[ro-any]` D | two rows (layers differ) | same | CURRENT (`O1FlowStar.star_not_cover_may`) |
| ST9 | F, B | `x.*(markT)/∅ → ret.[rw-any](markT)` D | `x.*(markT)/∅ → ret.*(markT)/∅` D; `x.*(markT)/∅ → ret.f.*(markT)/∅` D (TAINT; in run 1 also FLOW, DS4, DS5) | the `[any]` row covers it | the `[any]` row covers it; it stays `[rw-any]` | CURRENT kind |
| ST9a | F, B | `x.*(markT)/∅ → ret.[ro-any](markT)` D | `x.*(markT)/∅ → ret.f.*(markT)/∅` D (TAINT identity, below) | the `[any]` row covers it | the stored row becomes `x.*(markT)/∅ → ret.[rw-any](markT)` D (`ro ⊔ wo`) | CHANGED (LF4); DV1 |
| ST10 | F, B | `x.*/∅ → ret.[ro-any]∖{markA}` D | `x.*/∅ → ret.[ro-any]∖{markB}` D (one root and tail, other mark exclusions) | one row `x.*/∅ → ret.[any]` D: the mark exclusions intersect (`FlowGroup.insert` `Groups.kt:37-49`) | one row `x.*/∅ → ret.[rw-any]` D | CHANGED (LF9: each derivation loses a mark); DV1 |
| ST11 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]∖{markA}` D (at, more excluded marks) | new row dropped | new row dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D | CHANGED (LF9); DV1 |

PROVED: `insert_forget`, `insert_count`, `insertLift_forget`, `insertLift_count` (positions and counts are CURRENT),
`cover_join_sound` (the joined kind holds on the covering and on the covered derivations), `changes_le_one` (a lift is a
join, so a row still changes once at most). Vectors: `proto_store_grows`, `proto_store_order_dependent` (§8.6).
Re-delivery: DV1 (§8.5).

Where else a cover meets kinds (VERIFIED in code):

| # | Site | What covers what | NEW |
| --- | --- | --- | --- |
| LJ1 | `FlowGroup.subtractSubsumed` `Groups.kt:183`, `compactPacket` `:163`, `canonicalize` `:86` | a FLOW `[any]` leaf covers leaves at or below it (same layer, mark exclusion ⊆) | lift-join: ST6-ST7b, ST11 |
| LJ2 | `FlowGroup.insert` `Groups.kt:37-49` | two FLOW trees with one root and tail and other mark exclusions: one tree with the intersection | lift-join: ST10 (`rw`) |
| LJ3 | `TaintGroup.canonicalize` `Groups.kt:285`, `subtractSubsumed` `:372` | a TAINT `[any]` leaf covers `$`, `*`, `[any-taint]` and `[any]` leaves at or below | lift-join: ST9, ST9a (LF4-LF8) |
| LJ4 | `removeFlowCovered` `FlowBackedCoverage.kt:39-56` via `FlowBackedSummaries.normalize` `:136-149` | the FLOW `[any]` row of the FLOW form of a premise covers TAINT `[any](markT)` leaves of the TAINT premise at or below (`flowInitialForCoverage` `:7-13`: the same locations) | lift-join into the FLOW row; which stores use it (`replaceCovered`) is not traced (B17) |
| LJ5 | `removeAlignedFlowCovered` `AlignedFlowRelations.kt:26-40` | N STAR rows only | no `[any]`: no kind |
| LJ6 | `mergeMustOverlap` `Groups.kt:142`, `promotion` `:105`, `mergeSpanExclusions` `:323` | `[any-taint]` and STAR leaves only | no `[any]`: no kind |
| LJ7 | `mergeAddDelta` in `packRestrictedSelections` `Demand.kt:128-130`, `finalMembershipPart` `AlignedFlowRelations.kt:44-65` | a union at equal positions, no cover | join (K.4; NZ5) |
| LJ8 | H1S, `subsumeTaintLane` `Groups.kt:398` via `HandoffLaneNormalization` `:11-46` | TAINT rows of one lane lose covered coordinates at the hand-off; no merge | lift-join into the pair kind of the covering row (§7.3, PD3) |
| LJ9 | HZ, `crossLayerRemaining` `CrossLayerCover.kt:21-62` | N rows cover D leaves of the same premise | none: the covered D part leaves the hand-off; the N row is not handed off (HS1) |
| LJ10 | records (`RecordStore`) | N must records | no `[any]`: no kind |

## 7. Hand-off

Blurb: at the end of a run the selected rows become the demand pairs of the next run. The hand-off reads positions and
layers. NEW (round 8): the kind of the producer row crosses as the pair kind, a payload outside the pattern key (§7.3).
No rule reads it yet (U-K14 (a)).

### 7.1 Subsumption rules

| # | Rule | Site | CURRENT | NEW | Lean |
| --- | --- | --- | --- | --- | --- |
| HS1 | F77 selection: D rows, multi-premise rows, B ZERO rows | `selectedForHandoff` `Demand.kt:134-138` | reads the layer and the premise | same: reads no kind | `handoff_forget` |
| HS2 | HZ1: a non-ZERO single-premise D row keeps only the `[any]` part that the N rows of the same premise do not cover; ZERO, multi-premise, N and REACH rows do not change | `RunSummaries.demandEdges` `RunSummaries.kt:33-43`, `crossLayerRemainingAny` `CrossLayerCover.kt:64-67` | positions | same: reads `forget`; the kept part keeps its kind | `handoff_forget` |
| HS3 | H1S1: TAINT rows of one lane lose the coordinates that the other rows of the lane cover (in-layer law); no merge | `HandoffLaneNormalization` `HandoffLaneNormalization.kt:16-46`, `HandOff.kt:49-53` | positions | same: reads `forget`; the covering row gets `kind ⊔ lift(covered)` before its pairs are made (LJ8, PD3) | `handoff_forget`, `cover_join_sound` |
| HS4 | rows of one key in one store | §6 | one row | one row; kinds join (K.4); a cover lift-joins (§6) | `insert_forget`, `insertLift_forget` |

The key rule does not remove callee rows: the callee D row stays and is handed off as now (H9). P-K3 (HZ1 with kinds) is a
proposal (§10).

### 7.2 Other mechanics

| # | Mechanism | Dir | CURRENT | NEW | Label, reason |
| --- | --- | --- | --- | --- | --- |
| H4 | hand-off F → B: a selected row becomes a demand pair (entry, exit) of the next run: the D row `x.*/∅ → ret.[ro-any]` of `m` gives the B pair (entry `ret.[any]`, exit `x.*/∅`) (`projectSummaryGuidance` `HandoffCompactor.kt:111-125`, called at `BlockHandOff.kt:39-50`; `guidancePattern` `StaticGuidance.kt:50-57`) | F → B | the pair (`ret.[any]`, `x.*/∅`) | the pair (`ret.[ro-any]`, `x.*/∅`): pair kind `ro` (DC1); B reads `wo` on `ret` (§7.3) | CHANGED: a payload (round 8, `transport_sound`); no reader (U-K14 (a)) |
| H5 | hand-off B → F, as H4: the B row `ret.*/∅ → a.[ro-any]` D (K13) gives the F pair (entry `a.[any]`, exit `ret.*/∅`) | B → F | the pair (`a.[any]`, `ret.*/∅`) | the pair (`a.[ro-any]`, `ret.*/∅`): pair kind `ro`; F reads `wo` on `a` | as H4 |
| H3 | saved records (R1: N singleton records), e.g. `a.[any-taint]/∅ → ret.[any-taint]/∅` N | F, B | N rows: no `[any]` | nothing to carry | CURRENT |
| H7 | record views: in B, `y = w(x);` reads the F record `a.[any-taint]/∅ → ret.[any-taint]/∅` N through the view `ret.*/∅ → a.[any]` D (RV1, RV2); a B → F view does not occur (RV3, §2.4) | F → B | `x.[any]` D | `x.[wo-any]` | CHANGED (`must_view_wo`, `transport_sound`) |
| H2 | store and prepared output programs (the caller-side compiled rows), e.g. the row `x.*/∅ → ret.[ro-any]` D of `m` in the program applied at `r = m(a);` | F, B | the row `x.*/∅ → ret.[any]` D | the row keeps `ro` as the payload of its `[any]` leaf | CHANGED (`transport_sound`: same direction, identity) |
| H6 | the C2 entry index, C5 keys, guidance patterns, e.g. the entry `x.[any]` of `m` in `entries` (`DemandStore.kt:550`) | F, B | patterns | no kind: the pair keeps the kind, the index reads `forget` (PD5) | CURRENT (NK1) |
| H9 | a firing key-rule row: K1 at `r = m(a);` | F | the D reply `r.[any]`, its D witness and the downstream D work | the produced `r.[any-taint]/∅` N and its downstream N work instead | NEW via §2.3 (`key_rule_count`; DV-N) |

### 7.3 Demand construction with kinds

Blurb: how a demand pair gets its kind, in one place. A pair is made from one leaf and one premise member of a selected
row (`projectSummaryGuidance` `HandoffCompactor.kt:111-125`): entry = `guidancePattern(leaf)`, exit =
`guidancePattern(member)`. The pair kind is a payload: it is not in the pattern key. The same code in F → B and B → F.

Hand-off normalizations of the patterns (`guidancePattern` `StaticGuidance.kt:50-57`, then `DemandStore.Builder.add`
`DemandStore.kt:443-444`):

| # | Normalization | Side | Pattern in | Pattern out | Effect on the pair kind | Lean |
| --- | --- | --- | --- | --- | --- | --- |
| HN1 | `[any-taint]` → `[any]`, exclusion dropped | entry | `ret.[any-taint](markT)/∅` (a D must fact, MD1-MD7) | `ret.[any](markT)` | `rw`: a D must fact claims nothing (K.2) | `rw_holds` |
| HN2 | `[any-taint]` → `[any]`, exclusion dropped | exit | `x.[any-taint]/{g}` (an F must premise) | `x.[any]` | the premise instance widens from `Inst({g})` to `Inst(∅)`: `ro` kept, `wo` → `rw` | `ro_inst_widen`, `wo_inst_widen_vector` |
| HN3 | a star mark with exclusions → `*` | entry | `ret.[ro-any]∖{markA}` | `ret.[any]` | `rw`: for `markA` the producer row has no flow | `empty_conn_rw` |
| HN4 | a star mark with exclusions → `*` | exit | does not occur: a restricted start has no mark exclusion (`legalInitial` `RestrictedInitialPolicy.kt:147`) | — | — | — |
| HN5 | W7: a mark-`*` STAR pattern loses its exclusion | exit | `x.p.*/demandExcl` (a run-2 start, §4) | `x.p.*/∅` | as HN2: `ro` kept, `wo` → `rw` | `ro_inst_widen`, `wo_inst_widen_vector` |
| HN6 | `DemandStore.Builder.add` normalizes again | entry, exit | a normal pattern | the same pattern | none | — |

```
pairKind(row, leaf, member) :=
  none                            if leaf has tail * or $                                 -- DC10; no [any] entry
  rw                              if member is ZERO (control pair), or no row (seed, target) -- DC11, DC12, DC14
  rw                              if HN1 or HN3 applies to the entry                     -- DC3, DC8, DC9
  k0 := kind(leaf)                                                                         -- the producer claim
  k1 := (k0 = ro ? rw : k0)       if row has two or more premise members (TAINT only)      -- DC7
  k2 := (k1 = wo ? rw : k1)       if HN2 or HN5 widens the exit                            -- DC5
  pairKind := k2                                                                           -- DC1, DC2, DC4, DC6
equal pairs (entry, exit) of one key: pairKind := pairKind1 ⊔ pairKind2                    -- PD1, PD2
```

Reversal: the pair kind is stored as the producer made it, not reversed (as a record, H3, H7). It is a claim of the
producer flows with the instance `Inst(exit)` (the exit after HN2-HN6, not the original premise) and the region
`region(entry)` (after HN1, HN3). The consumer reads `reverse(pairKind)` with the instance `region(entry)` and the
region `Inst(exit)`: its premise is at the entry, its conclusion at the exit (`transport_sound`,
`Transport.handoffForwardToBackward`, `Transport.handoffBackwardToForward`). An `[any]` exit therefore shows
`reverse(pairKind)` (§5); a pair with no pair kind has the exit `[rw-any]`.

| # | Producer row (dir) | Pair (entry, exit) | Pair kind | Rule |
| --- | --- | --- | --- | --- |
| DC1 | `x.*/∅ → ret.[ro-any]` D (F) | (`ret.[ro-any]`, `x.*/∅`) | `ro` | `k0` |
| DC2 | `ret.*/∅ → a.[wo-any]` D (B; RV1 at `ret = w(a);`) | (`a.[wo-any]`, `ret.*/∅`) | `wo`; F reads `ro` on `a` | `k0` |
| DC3 | `x.*/∅ → ret.[ro-any]∖{markA}` D (F) | (`ret.[rw-any]`, `x.*/∅`) | `rw` | HN3 |
| DC4 | `x.[any-taint]/{g} → ret.[ro-any]` D (F) | (`ret.[ro-any]`, `x.[wo-any]`) | `ro` | HN2 keeps `ro` |
| DC5 | `x.[any-taint]/{g} → ret.[wo-any]` D (F) | (`ret.[rw-any]`, `x.[rw-any]`) | `rw` | HN2: `wo` → `rw` |
| DC6 | `x.[any-taint]/∅ → ret.[wo-any]` D (F) | (`ret.[wo-any]`, `x.[ro-any]`) | `wo` | HN2 with `∅`: no widening |
| DC7 | `{x.*(markT)/∅, z.*(markU)/∅} → ret.[ro-any](markS)` D (F, TAINT) | (`ret.[rw-any](markS)`, `x.*(markT)/∅`) and (`ret.[rw-any](markS)`, `z.*(markU)/∅`) | `rw` | `k1`: a target can have its source only in `z` (INFERENCE, B20) |
| DC8 | `{x.*(markT)/∅, z.*(markU)/∅} → ret.[any-taint](markS)/{g}` N (F, TAINT; HS1 selects multi-premise rows) | (`ret.[rw-any](markS)`, `x.*(markT)/∅`) and (`ret.[rw-any](markS)`, `z.*(markU)/∅`) | `rw` | HN1 |
| DC9 | `x.*(markS)/∅ → ret.[any-taint](markT)/∅` D (F, MD1) | (`ret.[rw-any](markT)`, `x.*(markS)/∅`) | `rw` | HN1 |
| DC10 | `x.*(markT)/∅ → ret.*(markT)/∅` D (F, TAINT STAR) | (`ret.*(markT)/∅`, `x.*(markT)/∅`) | none | not `[any]` |
| DC11 | `ZERO → a.[ro-any](markT)` D (B ZERO row, HS1) | control pair (`a.[rw-any](markT)`, ZERO) | `rw` | ZERO member (B10) |
| DC12 | primitive seed pair `DemandPattern(edge.to, edge.from)` (`intersect` route 1, `DemandStore.kt:259-260`) | (`edge.to`, `edge.from`) | `rw` | no row |
| DC13 | `static.C.f.[any](markT) → ret.[ro-any](markT)` D (F run 1, S1) | (`ret.[ro-any](markT)`, `static.C.f.[wo-any](markT)`) | `ro` | `k0`; INFERENCE (XR2, B18) |
| DC14 | a DEMAND target row (`projectTargetGuidance` `HandoffCompactor.kt:127-131`) | (Target, `x.*/∅`) | none | the entry is `Target`, not a pattern |

Payload and dedup (VERIFIED in code: a pattern key never holds a kind):

| # | Site | What meets | NEW | Example |
| --- | --- | --- | --- | --- |
| PD1 | `DemandStore.Builder.add`: `seen.add(method to owned)`, `scopedRows.add(key to owned)` `DemandStore.kt:464` | two equal pairs after normalization, one key | one pair; pair kinds join | two F rows of `m`: `x.[any-taint]/{g} → ret.[ro-any]` D (DC4) and `x.[any-taint]/∅ → ret.[wo-any]` D (DC6) both give (`ret.[any]`, `x.[any]`): `ro ⊔ wo = rw` |
| PD2 | `controlRows`, `scopedControls` `DemandStore.kt:498` | equal control pairs | join (`rw ⊔ rw = rw`) | DC11 from two B ZERO rows |
| PD3 | H1S `HandoffLaneNormalization` (before projection) | a TAINT row covers another row of its lane | the covering row gets `kind ⊔ lift(covered)` (LJ8) | `x.*(markT)/∅ → ret.[ro-any](markT)` D covers `x.*(markT)/∅ → ret.f.*(markT)/∅` D: pair kind `rw` (LF4) |
| PD4 | HZ `crossLayerRemainingAny` (`RunSummaries.kt:33-43`) | N rows cover a part of a D row | the kept part keeps its kind; the covered part leaves (LJ9) | — |
| PD5 | the C2 entry index `entries.add(demand.entry, demand.entry)` `DemandStore.kt:550` | many pairs, one entry pattern | CURRENT: no kind, C2 reads `forget` (§4). ES2, ES3 (DECIDED, §4.2, §4.3) and ES1 (PROPOSED, §4.1) need `entryKind`, the join of the pair kinds, in the index (ESD2, U-K19) | `ret.[ro-any]` and `ret.[wo-any]` of two pairs: one entry `ret.[any]` |
| PD6 | `byEntry`, `byExit` `DemandStore.kt:551-552` | a pair id per pair | the pair keeps its kind | — |
| PD7 | C5 keys, guidance and cleaner patterns, request answers, sink literals, `meet` (`HandoffServiceKeys.kt:72,77`, `StaticGuidance.kt:52`, `RunMethodCallServices.kt:282`, `meet` `Reference.kt:135-142`, `answer` `:535-540`; K.5 NK1 up to round 16) | patterns | no kind (NK1) | — |

# Part B. Analysis, examples, decisions

## 8. Analysis

### 8.1 R0 per operation

```
-- R0.equal: every operation except the key rule gives the CURRENT results, with a kind
operation ≠ keyRule  →  forget(resultsNEW(operation, input)) = resultsCURRENT(operation, forget(input))
-- R0.count: per operation, facts, edges, starts, summary rows and demand rows do not grow
count(resultsNEW(operation, input)) ≤ count(resultsCURRENT(operation, forget(input)))
-- R0.key: the key rule replaces one D fact by one N fact at the same path
keyRule:  resultsNEW = resultsCURRENT − { callerDst.[any] D } + { callerDst.[any-taint]/∅ N }   per firing row
```

| Operation | Dir | Results (`forget`) | Counts | Layer change | PROVED |
| --- | --- | --- | --- | --- | --- |
| non-call statements (§1) | F, B | equal | equal | none | `step_forget` |
| calls (§2.1, §2.2, §2.4, §2.5) | F, B | equal | equal | none | `step_forget` |
| key rule (§2.3) | F | one D reply replaced by one N fact at the same path | equal | subsumed (§8.3) or DV-N | `key_rule_count`, `key_rule_paths`, `key_rule_subsumed`; vector `key_rule_layer_change` |
| rules (§3) | F, B | equal | equal | none | `step_forget` |
| emission (§4) | F, B | equal, except at an `[ro-any]` entry: ES2 (TAINT, DECIDED) and ES1 (FLOW, PROPOSED) give the `$` start of a STAR entry at or above it, and below it no start (ES2) or the companion only (ES1); at a `[wo-any]` entry no companion below it (ES3); DV-E | fewer: a `$` start for a STAR start and its FLOW form or for a must start; below: none or one | ES2b: an N STAR added fact gives an N `$` start for a D STAR start | `emission_forget` (other entries), `every_kind_allows_full_conn`, `dollar_serves_moved` |
| demand intersection (§5) | F, B | equal: the exit kind and the pair kind are not read | equal | none | `restrict_forget` |
| summary edge normalization (§5.1) | F, B | equal (NZ1 changes a kind, NZ4 a claim) | equal | none | `restrict_forget`, `wo_inst_widen_vector` |
| storage (§6) | F, B | equal | equal (DV1: one more delivery per change of a stored kind, also by a cover lift) | none | `insert_forget`, `insert_count`, `insertLift_forget`, `insertLift_count`, `changes_le_one` |
| hand-off (§7) | F, B | equal: the pair kind is a payload; equal pairs join (PD1, PD2) | equal | none, except H9 | `handoff_forget`, `transport_sound` |

Semantic scope: the selected changes are C-1 (the kind payload, both directions) and C-2 (the key rule). Unchanged:
paths, tails, exclusions and layers of every result except the produced fact; premise matching; sources, sinks, marks,
mark checks; emission; restriction; hand-off form (a pair carries a payload, §7.3) and saved records; equality, hash,
deduplication, FL+1 caps, run order.

| Hidden-change check | Result |
| --- | --- |
| data-class equality and hash | the kind is outside `equals`, `hashCode`, `FlowGroup` and hand-off keys; with it inside, V1 happens (§8.6) |
| demand pair equality | the pair kind is outside `DemandPattern` equality, `seen`, `scopedRows`, `controlRows` and the entry index (PD1-PD7); with it inside, one pair per kind: more demand rows (as V1) |
| transports | every transport of a row carries the kind (H2, H7); a transport that loses it gives `rw` = CURRENT |
| reversal | a row read in the other direction has `reverse(kind)` (K.3) |
| new events | DV1: at most one re-delivery per row (`changes_le_one`), on every change of a stored kind (`ro → rw`, `wo → rw`), also by a cover lift (§6) |
| result changes | DV-N (§8.3, §8.5); reports can change (U-K9' (a), DECIDED round 18) |
| new assumption | none in the rules; A1 is an assumption of the analysis only (§8.3) |
| new flag | none (R3-4) |

### 8.2 Carriers and readers of the kind

Blurb: what holds a kind, what reads it, and where `wo` comes from. Round 17: the content of K.5 is here.

Carriers: the kind is a payload of an `[any]` fact, a row leaf, a record, a view and a demand pair (§7.3). It is not in
equality, hash, `FlowGroup`, `DemandPattern` or hand-off keys (B8, B15); patterns have no kind (PD7). The default `[any]`
tails of D FLOW leaves (`ApOut.kt:27,34`, `Conclusions.kt:25,77,85`, `ApManager.kt:147,151`, `DiagonalDelta.kt:17`) carry
the kind of the leaf; they are not a kind source (S4).

Readers (CHANGED round 16; before ES2, DECIDED in round 13, the key rule was the only one):

* the key rule (§2.3) reads the kind of a FLOW row;
* C2 (§4) reads `entryKind`, the joined pair kind of an `[any]` entry (PD5): ES2 at a TAINT `[ro-any](markT)` entry and
  ES3 at a `[wo-any]` entry (DECIDED), ES1 at a FLOW `[ro-any]` entry (PROPOSED, U-K17). C2 reads the pair kind as
  written, the producer claim, not `reverse(pairKind)` (K.3); the C2 index needs it (U-K19); it is fixed during a run
  (K.4).

Re-delivery (K.4) reads a change of a kind, not a kind. The restriction does not read the pair kind (U-K14 (a)); P-K5
(§5) would make it a third reader. So the TAINT row kinds and the run-1 `rw` change no result. The pair kinds change the
starts: fewer starts by ES2 and ES3, with the results equal by E2-S1-E2-S3 and E3-S1-E3-S4 (gate E3D3). CL10 (U-K11 (b))
changes the shape of a TAINT D fact (DV5).

`wo` (U-K4 DECIDED: keep it): computed at CT1, CT4, CT6, CT8 (cuts), RV1, RV2 (views), CA7-CA9 (calls; CA15, CA16 by
LX), S1 and S3 (identity; stored as `ro`, U-K7); RV3 and BR8 do not occur (§2.4, §3.2). Carried by moves, the
store join (`wo ⊔ wo = wo`), the cover lift (LF1), the restriction at or below the exit (§5), records, prepared programs
and demand pairs (§7.3). Read by `reverse`, and as a pair kind by ES3 (§4.3); a change `wo → rw` is re-delivered (K.4).
No rule reads a row `wo` or a reversed `ro` (P-K1, P-K2, P-K5).

### 8.3 The produced fact: subsumed or a layer change

Blurb: the produced fact is subsumed when the must start of the same added fact (§4) has a covering N result at the
caller; then the store is the CURRENT store without the D reply. Otherwise the layer changes (DV-N). No rule reads the
must start.

```
mustStart   := C2(entry, addedFact)                 -- §4; only at or above the entry (must_start_at_or_above)
subsumed    :⇔ the caller has an N result cover.[any-taint]/e of mustStart with
               cover ≼ callerDst ∧ (cover = callerDst → e = ∅) ∧ first(callerDst − cover) ∉ e    -- Covers; subsumes, Reference.kt:587
order       := where mustStart contains the premise instance, the added fact does too, so the rule fires
               (produce_where_must_start_covers); every row that the must start covers is ro (covered_ro_kind_ro)
```

| # | Case | Must start of the added fact | Covering N result | Store | PROVED / ASSUMED |
| --- | --- | --- | --- | --- | --- |
| SB1 | added fact at or above the entry; STAR start at the entry; every step on the row path keeps `[any-taint]/∅` in the must start (no nested callee without its own must start, no write keep or cleaner: those give `rw`, `write_keep_vector`, `cleaner_vector`) | `x.entryPath.[any-taint]/∅` | `callerDst.[any-taint]/∅` | subsumed: only the D reply goes | `view_run`, `ro_run_must_start_normal`, `covers_same`, `key_rule_subsumed` |
| SB2 | as SB1, the STAR start lies below the entry (the first field below it) | at the entry, `first(starPath − entryPath) ∉ mustExcl` | `cover.[any-taint]/e`, `cover ≼ callerDst` | subsumed | `ro_run_cover_must_start` with A1 ASSUMED |
| SB3 | SB1 or SB2, the row restricted at a `$`, `[any]` or `*/∅` exit, or below the exit | the restricted must-start result keeps `/∅` | as SB1 | subsumed | `restrict_must_start_empty` |
| DV-N1 | the added fact is below the entry: C2 gives the STAR start at the first field below the entry and no must start (§4, below) | none (`must_start_below_none`) | none | DV-N | E16 |
| DV-N2 | the row at a concrete-mark exit `*/exitExcl` (K9) | `/exitExcl` there | `callerDst.[any-taint]/exitExcl` does not cover `/∅` | DV-N | `restrict_star_exclusion` |
| DV-N3 | a D STAR row on the row path | — | — | does not occur in a restricted FLOW run (NZ-R1; K.2 verdict 1) | — |
| DV-N4 | a nested call on the row path whose callee has no must start of the same added fact (the nested added fact lies below the nested entry) | D there | none | DV-N | `callee_without_must_start_not_covered` |
| DV-N5 | SB2 when A1 fails | — | none | DV-N | (B6) |

A1 (ASSUMED, analysis only): for a must start above the STAR premise, restricted to the locations below `starPath`, the
must start has a covering N result at every point where the must start `starPath.[any-taint]/∅` has `[any-taint]/∅`
(`SubInstance`).

| A1 item | Content |
| --- | --- |
| why it should hold | an exclusion constrains only the first accessor below a path (`ExclusionSet.admits`); a must fact above an edge gives `to.[any-taint]/edgeExcl` (`above`, ap.md §4.1), which covers the result of a deeper must fact below the same edge; cleaners give a chain (`wholeFlowClean`); `restrictConclusionOnly` and `subsumes` (`Reference.kt:587-597`) are monotone in cover |
| not checked | strong writes and cleaners inside the sub-instance (the keep edges of a deep write); the field-limit cut |
| if it fails | the case moves from SB2 to DV-N5; no rule depends on A1 |

The analysis kinds (`stepCovered` in the Lean model) are the round-2 kinds: `rw` wherever the must start can lose the
covering result. They are below the NEW kinds (`covered_step_le`, `covered_run_le`). With them as the engine kinds and a
condition "the added fact is at or above the entry", every produced fact would be subsumed: option U-K9' (b), rejected in round 18.

### 8.4 What the premise-instance meaning loses

Blurb: kinds are relative to the premise instance (no requirement `req`, round 2); C2 gives every FLOW STAR start `∅`
(§4); the key rule reads the exclusion of the added fact. Round 1 = the `req` design.

| # | Code | Caller fact | Callee row | CURRENT | round 1 (`req`) | NEW | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Q1 | `r1 = m1(a);` | added fact `a.[any-taint]/{g}` N at `x` | `x.*/∅ → ret.[ro-any]` D, `ret` from `x.f` (E12) | `r1.[any]` D | no D reply | `r1.[rw-any]` D (= CURRENT): `{g} ⊄ ∅` | `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_produce` |
| Q2 | `r2 = m2(a);` | added fact `a.[any-taint]/{g}` N at `x` | `x.*/∅ → ret.[ro-any]` D, `ret` from `x.g` (E12) | `r2.[any]` D | `r2.[any]` D | `r2.[rw-any]` D | — |
| Q3 | `r = m2(a);` | added fact `a.[any-taint]/{g}` N above `x.f`, `f ∉ {g}` | `x.f.*/∅ → ret.[ro-any]` D (E13) | `r.[any]` D | no D reply | produced `r.[any-taint]/∅` N | `above_ignores_premise`, `key_sound_above` |
| Q5 | `y = w(x);` | caller STAR fact `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` D, `ret` from `a.f` | `y.[any]` D | `y.[ro-any](firstOf{f})` | `y.[rw-any]` (CA2) | `c1_lost_precision` |
| Q6 | `y = w(x);` | caller STAR fact `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` D, `ret` from `a.g` | `y.[any]` D | `y.[rw-any]` | `y.[rw-any]` | `c1_needs_cover` |
| Q7 | `r = m(a);` | added fact `a.[any-taint]/∅` N at `x` | `x.*/∅ → ret.[ro-any]` D | `r.[any]` D | no D reply | produced `r.[any-taint]/∅` N (K1) | `key_sound_at` |

Q1 and Q5 need a STAR start with the exclusion of the added fact; C2 gives `x.*/∅` (VERIFIED, §4), and a second start
`x.*/{g}` fails R0.count. Q1 and Q5 stay: Q-E1 (b) and U-K5 (b) (round 18), U-K8. Key-rule firings lost by Q1 are not measured (B7).

### 8.5 Deviations from R0

| # | Deviation | Size | Decision |
| --- | --- | --- | --- |
| DV1 | Kind decay (conservative join): when a join or a cover lift changes a stored kind, the row is delivered again to the callers that applied it. `ro → rw` (ST2, ST6, ST6a, ST6c, ST9a, ST10, ST11): there the key rule no longer fires, so they get the D reply; the produced fact of the first delivery stays (sound on its derivation), so such a caller has one fact more than CURRENT. `wo → rw` (ST5; round 8, user: as ST2): the caller kinds made from the row (`wo` of CA7-CA9, `ro` after a reversal, RV1) become `rw`. No new edge, start or demand row. | at most one re-delivery per row (`changes_le_one`) | U-K1 DECIDED; re-delivery on `wo → rw` and the cover lift: round 8 (user) |
| DV-N | Layer change: a produced fact that no N result of the must start of the same added fact covers (§8.3) | see below | U-K9' (a) DECIDED (round 18): accepted; B9 first |
| DV-E | Starts at an `[ro-any]` entry (§4): ES2 (TAINT) and ES1 (FLOW) give the `$` start of a STAR entry at or above the entry, and below it no start (ES2) or the companion `x.p.$` N only (ES1). At a `[wo-any]` entry ES3 drops the companion below the entry. The consumer run has fewer facts: no reads below the start. Results stay equal only with PO-E2-1..8 (ES2), ES-S2..S5 (ES1) and E3-S3, E3-S4 (ES3); none is discharged yet | fewer starts and consumer facts; not measured | ES2: U-K18 (a) DECIDED; ES1: U-K17; ES3: U-K20 (a) DECIDED; both need a gate before they land (ESD3) |
| DV3 | Memory: one kind field per `[any]` leaf, both directions | bytes, not counts | none |
| DV5 | CL10: the TAINT array-element cleaner gives two D facts (`x.*(markT)/(excl ∪ {f})`, `x.f.[rw-any](markT)`) where CURRENT has one; in run 1 the kept fact equals CURRENT and the residual is extra. Reads give the same facts as CURRENT (the residual gives what the STAR fact gave at `f`). INFERENCE, not traced: at a call the residual is one more added fact (a start below the entry, §4) and at the exit one more D row | one more D fact per such cleaner on a TAINT STAR fact; not measured (B13) | U-K11 (b) DECIDED; the user classifies the CURRENT rule as a bug |
| N2 | §8.7 N2a-N2e | — | U-K3 |

| DV-N item | Content |
| --- | --- |
| what | the caller gets the N fact `callerDst.[any-taint]/∅` where CURRENT has only the D fact `callerDst.[any]` |
| cases | DV-N1 (E16, E8 call 1), DV-N2 (concrete-mark exit), DV-N4 (nested callee without its own must start), DV-N5 (A1 fails); DV-N3 does not occur (NZ-R1) |
| effects | N propagation instead of D after the caller; at the next calls C2 emits must starts instead of STAR starts; sinks reached in N: confirmed instead of provisional findings (a report change); less demand: no D reply, D witness, `DemandTarget` row or hand-off row for it; routes reached only in D go (U-RO1) |
| soundness | `key_produce_sound`: the produced fact holds on the flows; a restricted FLOW run has no D STAR fact (K.2, NZ-R1); a report change is a precision gain, not an unsound finding |
| gate | U-K9' (a) DECIDED (round 18): DV-N report changes are allowed where the produced fact is sound (`key_produce_sound`); the other changes keep the "no unverified precision gain" gate; B9 is measured before it lands; routes: U-RO1 |
| measured | prototype step 1 = the produce form without the instance condition (it also fired in run 1 and below the STAR premise) and with the V1 store split: Conductor run 7 ×3.3 (23 s → 1 m 16 s), b7 rows +16 %; OWASP ends at run 7, SARIF equal, 50 routes lost; the split between V1, the closed V2 makers and DV-N is not measured (B4, B9) |

### 8.6 Prototype defects V1 and V2

| Item | Code (`proto/ro-any-20261201`, VERIFIED) | Data (MEASURED) | Status in NEW | PROVED |
| --- | --- | --- | --- | --- |
| V1 store split | `Groups.kt:28,40`: the group key has `ro`; `Groups.kt:186-189` `anyCovers`: plain never covers ro | Stirling-PDF b11: +117 rows, +85 kept rows | closed: one row per position, conservative join (§6) | `insert_forget`, `insert_count`; vectors `proto_store_grows`, `proto_store_order_dependent` |
| V2 extra MUST facts | `EdgeApplication.kt:64` (`roEdge`); `:101-102`, `:147`: the produce form with no instance condition | fires in run 1 (582 times on OWASP); Conductor run 7 ×3.3, b7 rows +16 %, b6 +14 %, 47,143 key N results | partly closed: run 1 (out of scope), an added fact below the STAR premise (K5) and an excluded first accessor (K4) do not fire; the rest is DV-N (U-K9') | `instance_covers_sound`, `e12_no_produce`, `excluded_first_no_produce`; vector `key_rule_layer_change` |

The split of the Conductor cost between V1, the V2 makers now closed, and DV-N is not measured (B4, B9); the attribution
to V2 is INFERENCE.

### 8.7 Must-record normalization (U-RO2)

Blurb: the user rule "normalize `x.[any-taint] → y.[any-taint]` FLOW to `x.* → y.[ro-any]`".

```
MustRec(fromExcl, toExcl, conn) ⇔ ro from Inst(fromExcl) to Inst(toExcl)          -- mustRec_iff_ro
MustRec(∅, ∅, conn) ⇔ the row src.*/∅ → dst.[ro-any]                               -- normalized_record_key
```

| Proposal | Record layer and hand-off | Effect | R0 |
| --- | --- | --- | --- |
| N0 (recommended) | N record, persisted by R1, not handed off (as now) | none; the theorem is the meaning of the record; its B view is `wo` (RV1); a saved record result at the caller covers a produced fact by `subsumes` like any N result | exact |
| N2 (user text) | stored as `x.* → y.[ro-any]`; it is D, so F77 hands it off; R1 does not persist it; C2 emits a STAR start instead of a must start | no must starts for FLOW must added facts | fails: N2a-N2e |

| # | N2 failure | Vector |
| --- | --- | --- |
| N2a | `toExcl ≠ ∅`: at `y.g = c;` the must-start fact `y.[any-taint]/∅` N gives `y.[any-taint]/{g}` N (record `x.[any-taint]/∅ → ret.[any-taint]/{g}` N); the STAR-start fact `y.[ro-any]` gives `y.[rw-any]` (TR7); N2 stores `x.*/∅ → ret.[rw-any]` D: N → D | `n2_loses_normal_exclusion` |
| N2b | two derivations at `ret`: `x.*/∅ → ret.[ro-any]` D and `x.*/∅ → ret.[rw-any]` D; the join is `x.*/∅ → ret.[rw-any]` D; CURRENT has the N record of the `ro` derivation | `n2_join_loses_disjunction` |
| N2c | `y = x.g;` (E12 `m2`) with the added fact `a.[any-taint]/{g}`: the STAR-start fact `x.*/∅` N gives `y.[ro-any]` and a D reply; the must-start fact `x.[any-taint]/{g}` N gives none | `n2_star_run_extra_fact` |
| N2d | the normalized row is D: new demand rows at the hand-off | (layer law) |
| N2e | R1 keeps N singleton records; the D row is not kept: SA1 loses its saved cover | (R1) |

### 8.8 Overlap with landed rules

No removal is proposed. Each line is a user decision (U-K6).

| Rule | What it does | Overlap with the key rule | Proposal |
| --- | --- | --- | --- |
| SA1 | drops D replies covered by saved-record results at a ZERO caller premise, per leaf | both act on a caller D reply; SA1 drops it, the key rule replaces it by an N fact for `ro` rows; prototype: disjoint replies (MEASURED) | keep both; SA1 first (landed) |
| SA2 / SA4 | block form of SA | none: the key rule acts at a call | keep |
| SA3 | cover set | the produced fact is an N result; a covering result in the set subsumes it | keep |
| SA7 | identity order | the key rule is order-free (`fold_perm`), except DV1 timing | keep |
| HZ1 (HS2) | at the hand-off, leaves out the parts of non-ZERO D rows covered by same-premise N rows | sees fewer caller D rows; callee rows unchanged (H9) | keep |
| H1S1 (HS3) | lane normalization of TAINT hand-off rows | reads `forget` | keep |
| D2 | SA on ZERO only | the key rule acts at non-ZERO premises too, only for `ro` rows: the kind proves the taint at the row, with no look-up of results | keep D2 |

## 9. Examples

### 9.1 Principal examples

Blurb: one callee each, entry `x.[any]` (`∅`, `*`) unless stated; one row per statement. The CURRENT cell of a call row
lists every result at the caller, the results of the must start of the added fact among them.

**E1. `y = x.f` under `x.*`.** Callee `m`, caller `r = m(a);`.

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = x.f;` | `x.*/∅` N, the STAR start | `y.[any]` D; row `x.* → ret.[any]` D | `y.[ro-any]`; row `x.* → ret.[ro-any]` D | TR1 |
| `y = x.f;` | `x.[any-taint]/excl` N, `f ∉ excl`: the must start of the added fact `a.[any-taint]/excl` | `y.[any-taint]/∅` N; row `x.[any-taint]/excl → ret.[any-taint]/∅` N | same | — |
| `r = m(a);` | added fact `a.[any-taint]/∅` N; the two rows above | `r.[any-taint]/∅` N (must start) + `r.[any]` D (STAR row) | `r.[any-taint]/∅` N (must start) and the produced `r.[any-taint]/∅` N (K1): one fact in the store (SB1) | K1, K12 |
| `r = m(a);` | added fact `a.[any-taint]/{g}` N; the two rows above | `r.[any-taint]/∅` N + `r.[any]` D | `r.[any-taint]/∅` N + `r.[rw-any]` D | K2 |
| `r = m(a);` | added fact `a.[any-taint]/{f}` N; row `x.* → ret.[ro-any]` D (the must start `x.[any-taint]/{f}` has no row) | `r.[any]` D | `r.[rw-any]` D (`{f} ⊄ ∅`) | K2 |
| `r = m(a);` | added fact `a.f.[any-taint]/∅` N, below the entry: C2 gives the STAR start `x.f.*/∅` + `x.$`; rows `x.f.*/∅ → ret.*/∅` N and `x.* → ret.[ro-any]` D | `r.[any-taint]/∅` N (K11) + `r.[any]` D (overlap) | same; the overlap reply is `r.[rw-any]` D | K5, K11 |

**E2. A write cut at field limit 1.** Callee `m(x, y)`, caller `m(a, b);`.

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y.f = c;` `// field limit 1` | `c.g.*/∅` N in the STAR start `x.*/∅` | `y.f.g.*` cut to `y.f.[any]` D; row `x.* → y.f.[any]` D | `y.f.[wo-any]`; row `x.* → y.f.[wo-any]` D | CT1 |
| `y.f = c;` `// field limit 1` | `c.g.[any-taint]/∅` N in the must start `x.[any-taint]/∅` of the added fact | `y.f.g.[any-taint]/∅` cut to `y.f.[any]` D | `y.f.[rw-any]` D | CT7 |
| `m(a, b);` | added fact `a.[any-taint]/∅` N; the two rows above | `b.f.[any]` D | `b.f.[rw-any]` D (`wo` is not read) | K8 |

**E3. Move and STAR identity.**

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = x;` | `x.*/∅` N | `y.*/∅` N | same (no kind on STAR) | TR8 |
| `z = y.f;` | `y.*/∅` N | `z.[any]` D | `z.[ro-any]` | TR1 |
| `w = z;` | CURRENT `z.[any]` D; NEW `z.[ro-any]` | `w.[any]` D | `w.[ro-any]` | TR6 |
| `v.g = x;` | `x.*/∅` N | `v.g.*/∅` N | same | — |
| `return w;` | CURRENT `w.[any]` D, NEW `w.[ro-any]`; `v.g.*/∅` N | rows `x.* → ret.[any]` D, `x.* → v.g.*` N | rows `x.* → ret.[ro-any]` D, `x.* → v.g.*` N | — |

**E4. A write into an `ro` value.** Callee `m(x, c)`, caller `r = m(a, c);`.

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = x.f;` | `x.*/∅` N | `y.[any]` D | `y.[ro-any]` | TR1 |
| `y.g = c;` (keep `y.* → y.*/{g}`) | CURRENT `y.[any]` D; NEW `y.[ro-any]` | `y.[any]` D | `y.[rw-any]` | TR7 |
| `y = x.f;` | `x.[any-taint]/∅` N, the must start of the added fact | `y.[any-taint]/∅` N | same | — |
| `y.g = c;` | `y.[any-taint]/∅` N | `y.[any-taint]/{g}` N | same | — |
| `r = m(a, c);` | added fact `a.[any-taint]/∅` N; rows `x.* → ret.[rw-any]` D, `x.[any-taint]/∅ → ret.[any-taint]/{g}` N | `r.[any-taint]/{g}` N + `r.[any]` D | `r.[any-taint]/{g}` N + `r.[rw-any]` D (no produce) | §2.3: not `ro` |
| `r = m(a, c);` | as above, with a wrong row `x.* → ret.[ro-any]` D (TR7 gives `rw`) | — | the produced `r.[any-taint]/∅` N would claim `r.g`, which holds `c` (`kill_not_ro`, `write_keep_vector`) | — |

**E11. A cleaner below an `ro` value.**

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = x.f;` | `x.*/∅` N | `y.[any]` D | `y.[ro-any]` | TR1 |
| `clean(y);` `// rule: RemoveAllMarks(arg(0).g[*])` | CURRENT `y.[any]` D; NEW `y.[ro-any]` | `y.[any]` D kept whole (`wholeFlowClean`) | `y.[rw-any]` (`cleaner_vector`) | CL3 |
| `y = x.f;` | `x.[any-taint]/∅` N, the must start of the added fact | `y.[any-taint]/∅` N | same | — |
| `clean(y);` `// rule: RemoveAllMarks(arg(0).g[*])` | `y.[any-taint]/∅` N | `y.[any-taint]/{g}` N + chain `y.g.[any-taint]/{[*]}` N | same | CL9 |
| `r = m(a);` | added fact `a.[any-taint]/∅` N; rows `x.* → ret.[rw-any]` D; `x.[any-taint]/∅ → ret.[any-taint]/{g}` N and `x.[any-taint]/∅ → ret.g.[any-taint]/{[*]}` N | `r.[any-taint]/{g}` N + `r.g.[any-taint]/{[*]}` N + `r.[any]` D | `r.[any-taint]/{g}` N + `r.g.[any-taint]/{[*]}` N + `r.[rw-any]` D | — |

**E12. An added fact with an exclusion.** Callees `m1`, `m2`; the added fact `a.[any-taint]/{g}` at both calls.

| Statement | Fact before | CURRENT | round 1 | NEW | Ref |
| --- | --- | --- | --- | --- | --- |
| `y = x.f;` `// in m1` | `x.*/∅` N | row `x.* → ret.[any]` D | `ret.[ro-any](firstOf{f})` | row `x.* → ret.[ro-any]` D | TR1 |
| `y = x.g;` `// in m2` | `x.*/∅` N | row `x.* → ret.[any]` D | `ret.[ro-any](firstOf{g})` | row `x.* → ret.[ro-any]` D | TR1 |
| `y = x.f;` `// in m1` | `x.[any-taint]/{g}` N, the must start | row `x.[any-taint]/{g} → ret.[any-taint]/∅` N | same | same | — |
| `y = x.g;` `// in m2` | `x.[any-taint]/{g}` N, the must start | none: `g` is excluded | same | same | — |
| `r1 = m1(a);` | added fact `a.[any-taint]/{g}` N; the `m1` rows | `r1.[any-taint]/∅` N + `r1.[any]` D | N only | N + `r1.[rw-any]` D | K2, Q1 |
| `r2 = m2(a);` | added fact `a.[any-taint]/{g}` N; the `m2` rows | `r2.[any]` D | D | `r2.[rw-any]` D | K2, Q2 |

**E13. An added fact above the STAR premise.** Callee `m2`, entry `x.[any]`; an added fact `b.f.[any-taint]` at another
call made the STAR start `x.f.*/∅` (§4, below).

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = t.g;` | `t.*/∅` N in the STAR start `x.f.*/∅` | row `x.f.* → ret.[any]` D | row `x.f.* → ret.[ro-any]` D | TR1 |
| `y = t.g;` | `t.[any-taint]/∅` N in the must start `x.[any-taint]/excl` of the added fact, `f ∉ excl` | row `x.[any-taint]/excl → ret.[any-taint]/∅` N | same | — |
| `r = m2(a);` | added fact `a.[any-taint]/excl` N, `f ∉ excl`; the two rows above | `r.[any-taint]/∅` N + `r.[any]` D (overlap) | `r.[any-taint]/∅` N; the produced fact is subsumed (SB2) | K3 |
| `r = m2(a);` | added fact `a.[any-taint]/{f}` N; row `x.f.* → ret.[ro-any]` D | none from `x.f.*`: the added fact does not overlap it | same | K4 |

**E14. Backward: the `*` promotion and the cut.** Callee `m(x, y)`; B starts at the exit of `m`.

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y.f = x;` (reversed `y.f.* → x.*`) | B start `y.*/∅` N | `x.[any]` D + `y.*/{f}` N | `x.[ro-any]` + `y.*/{f}` N | BR1, BR2 |
| `c = y.f;` `// field limit 1` (reversed `c.* → y.f.*`) | `c.g.*/∅` N in the B start `z.*/∅` | `y.f.g.*` cut to `y.f.[any]` D | `y.f.[wo-any]` | CT8 |

No reader of these kinds: B has no key rule (§8.2).

**E15. A record view (RV1).** The callee `w` has the F must record `a.[any-taint]/∅ → ret.[any-taint]/∅` N (as in E6):
persisted by R1, not handed off; its claim is `ro` (`mustRec_iff_ro`).

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = w(x);` (B) | `y.*/∅` N; the B view of the record `ret.*/∅ → a.[any]` D | `x.[any]` D | `x.[wo-any]`: the view is `wo` (`must_view_wo`) | RV1 |

The hand-off of the B row back to F gives the entry `a.[any]`: a pattern, no kind (H5).

**E16. A layer change (DV-N1).** Callee `m2`, entry `x.[any]`; only one call, `s = m2(b);`.

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `s = m2(b);` | added fact `b.f.[any-taint]/∅` N, below the entry | C2: STAR start `x.f.*/∅` + `x.$`; no must start | same | §4 |
| `y = t.g;` | `t.*/∅` N in the STAR start `x.f.*/∅` | row `x.f.* → ret.[any]` D | row `x.f.* → ret.[ro-any]` D | TR1 |
| `s = m2(b);` | added fact `b.f.[any-taint]/∅` N; the row above | `s.[any]` D | `s.[any-taint]/∅` N (K1 form at `x.f`): no covering N result, DV-N1 | K1 |
| `k(s);` | CURRENT `s.[any]` D, NEW `s.[any-taint]/∅` N; entry `x.[any]` of `k` | C2: an `[any]` added fact at the entry gives the STAR start `x.*/∅` | a must added fact at the entry gives the must start `x.[any-taint]/∅` | §4 |
| `sink(s);` | CURRENT `s.[any]` D, NEW `s.[any-taint]/∅` N | reached in D (the backward run must confirm it) | reached in N: a report change (INFERENCE) | — |

### 9.2 Project examples

**E5. OWASP `Test#doSomething`, `String(byte[])` read at the MUST offer** (o1 record §1 and §6.5, VERIFIED for
CURRENT). Caller start `var(7).[any-taint]` N (block 6 of `BenchmarkTest01446#doPost` and 4 more servlets); added fact
`arg(1).[any-taint]/∅` N at `doSomething(request, param)`; entry `arg(1).[any]`.

| Item | CURRENT | NEW |
| --- | --- | --- |
| the must start of the added fact (C2, at the entry) | `arg(1).[any-taint]/∅`; it gives the N reply `ret.[any-taint]` (VERIFIED) | same |
| finer STAR start `arg(1).String#bytes.*/∅` | made by a covered finer added fact (o1 record §6.5) | same; same demand: INFERENCE |
| its row | `arg(1).String#bytes.*/∅ → ret.[any]` D (G-a) | `arg(1).String#bytes.*/∅ → ret.[ro-any]` D: `new String(bytes)` reads only elements (prototype census ro{11}, MEASURED) |
| replies at the offer | N `ret.[any-taint]` + D `ret.[any]` by overlap | N only: the produced fact (K3: `String#bytes ∉ ∅`) is subsumed (SB2) |
| D witness, `TARGET => var(7).MAY`, G-c rows | made in each run pair; period 2 to the run limit 11 | not made (INFERENCE) |
| prototype step 1 (MEASURED) | — | ends at run 7 (2 of 2 launches); SARIF equal (2,633); 50 routes lost (U-RO1) |

**E6. Must-record normalization at O1 step 3.** The saved FLOW must records of `doSomething` have
`fromExcl = toExcl = ∅` (census, MEASURED: all on OWASP, 68 % on Stirling-PDF, 61 % on Conductor).

| Proposal | Record | Caller at the non-ZERO premise `var(7).[any-taint]` |
| --- | --- | --- |
| CURRENT | N, persisted (R1), not handed off | N reply + D reply; SA1 does not act (D2) |
| N0 | same; `mustRec_iff_ro`: record ⇔ `src.* → dst.[ro-any]` | the key rule replaces the D reply where the row is `ro` and the added fact covers its premise instance; the record result covers the produced fact |
| N2 | D row `src.* → dst.[ro-any]`, handed off, not persisted | §8.7 failures |

**E7. Stirling-PDF R_s / R_d at `EmlParser$EmailAttachment#getFilename()`** (offered `<this>.filename.MUST/xss`).

| Row | CURRENT | NEW (N0) | N2 |
| --- | --- | --- | --- |
| R_s `<this>.filename.*/FLOW → ret.*` | STAR N | same (no `[any]`) | same |
| R_d `<this>.filename.MUST/FLOW → ret.{[], Matcher#group, Matcher#input, String#bytes}.MUST` | must record N | same; its B view is `wo` (RV1) | 4 rows `<this>.filename.* → ret.X.[ro-any]`, D |
| cover R_s over R_d | per leaf at the result; replay order matters | same | none at the record level: different layers (`O1FlowStar.star_not_cover_may`) |
| launch-dependent replay order | yes | yes | yes |

The kinds do not change F1-Stirling (§2.12 of `next-iteration-l1-f1-o1.md`).

**E8. `rootMayRenewal`** (`AcyclicTerminationBaselineTest`): producer `local0.f.[any-taint]`; calls
`local1 = choose(local0);` and `local2 = choose(local1);`, entry `arg0.[any]`; sink on `local2.[any]`. In the test IR
`tmp = x.f.g;` is one statement; `choose` returns `tmp` from the read branch or from the write branch.

| Statement | Fact before | CURRENT | NEW |
| --- | --- | --- | --- |
| `tmp = x.f.g;` (read branch) | `x.*/∅` N, the STAR start `arg0.*/∅` | `tmp.[any]` D; row `arg0.*/∅ → ret.[any]` D | `tmp.[ro-any]`; row `arg0.*/∅ → ret.[ro-any]` D |
| `tmp.f = x;` (write branch) | `x.*/∅` N, the STAR start `arg0.*/∅` | `tmp.f.*/∅` N; row `arg0.*/∅ → ret.f.*/∅` N | same |
| `tmp = x.f.g;` (read branch) | `x.f.*/∅` N, the STAR start `arg0.f.*/∅` (first field below the entry, made at call 1) | `tmp.[any]` D; row `arg0.f.*/∅ → ret.[any]` D | `tmp.[ro-any]`; row `arg0.f.*/∅ → ret.[ro-any]` D |
| `local1 = choose(local0);` | added fact `local0.f.[any-taint]/∅` N, at `arg0.f` (below the entry); the rows above | `local1.[any]` D from `arg0.*` (overlap) and from `arg0.f.*` | from `arg0.*`: `local1.[rw-any]` D stays (K5); from `arg0.f.*`: produced `local1.[any-taint]/∅` N (DV-N1) |
| `local2 = choose(local1);` | added fact `local1.[any-taint]/∅` N at `arg0`; the rows above | `local2.[any-taint]/∅` N (the must start `arg0.[any-taint]/∅`) + `local2.[any]` D from both `[any]` rows | `local2.[any-taint]/∅` N only: both produced facts subsumed (SB1, SB2) |
| end run | — | 9 (MEASURED) | prototype 7 (MEASURED, no instance condition); NEW unknown (B3) |

**E9. O1 fixture `arrayLoopDoSome2`** (census, MEASURED on the prototype: 9 D replies per forward run). Callee
`doSome2(p, k)` (`InsideCaseCycleSample.java`, branch `proto/o1-bbfixture-20261201`); the census gives the rows, the
statement of each row is read from the fixture source (INFERENCE); field limits 1, 1, 2, … per run (`FixedLimits`).

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `ret = inner(t2);` | `t2.*/∅` N in the STAR start `arg(0).b.*/∅` (`t2` holds `p.b`); `inner` row `x.*/∅ → ret.[ro-any]` D | row `arg(0).b.*/∅ → ret.[any]` D | row `arg(0).b.*/∅ → ret.[ro-any]` D | CA1 |
| `bar = doSome2(param, k);` | added fact `arg(0).[any-taint]` N, above `arg(0).b`; the row above | D reply `bar.[any]` | the produced `bar.[any-taint]/∅` N if `b` is not excluded (K3); subsumed if the must start `arg(0).b.[any-taint]` or `arg(0).[any-taint]` of the same demand covers it (the census has the row of `arg(0).b.[any-taint]`, VERIFIED; same demand INFERENCE) | K3 |
| `r.a = p;` `// field limit 1` | `p.b.b.*/∅` N in the STAR start `arg(0).b.b.*/∅` | `r.a.b.b.*` cut to `r.a.[any]` D; row `arg(0).b.b.*/∅ → ret.a.[any]` D | `r.a.[wo-any]`; row `arg(0).b.b.*/∅ → ret.a.[wo-any]` D | CT1 |
| `r.a = p;` `// field limit 2` | `p.b.b.*/∅` N in the STAR start `arg(0).b.b.*/∅` | `r.a.b.b.*` cut to `r.a.b.[any]` D; row `arg(0).b.b.*/∅ → ret.a.b.[any]` D | `r.a.b.[wo-any]`; row `arg(0).b.b.*/∅ → ret.a.b.[wo-any]` D | CT1 |
| `r.b = t;` `// field limit 1` | `t.b.*/∅` N in the STAR start `arg(0).b.b.*/∅` (`t` holds `p.b`) | `r.b.b.*` cut to `r.b.[any]` D; row `arg(0).b.b.*/∅ → ret.b.[any]` D | `r.b.[wo-any]`; row `arg(0).b.b.*/∅ → ret.b.[wo-any]` D | CT1 |
| `r.a = p;` `// field limit 1` | `p.b.[any-taint]/∅` N in the must start `arg(0).b.[any-taint]/∅` | `r.a.b.[any-taint]/∅` cut to `r.a.[any]` D; row `arg(0).b.[any-taint]/∅ → ret.a.[any]` D | `r.a.[rw-any]` D | CT7 |
| end | — | POLICY run 13 | POLICY run 13 (prototype MEASURED; NEW INFERENCE) | — |

**E10. Conductor `replace ↔ replaceList` (L1).**

| Item | CURRENT | NEW |
| --- | --- | --- |
| loop rows over `Object` values | `[any]` D, breadth in plain rows | `rw`: not `ro` (census) |
| key-rule sites, run 7 | — | 1,281 of 24,084 D applications (prototype, MEASURED) |
| new MUST facts | — | prototype (with V1, no instance condition): b7 +16 %, run 7 23 s → 1 m 16 s; NEW: DV-N facts and the must starts after them (unknown, B4) |
| run-8 timeout (breadth) | yes | yes |

## 10. Decisions

**DECIDED.**

| # | Decision | Consequence in this spec |
| --- | --- | --- |
| U-K1 | (a) conservative join + re-delivery; round 8 (user): re-delivery on every change, and a cover joins the lifted kind | lattice `ro, wo < rw`; at most one kind change per row; re-delivery on `ro → rw` and `wo → rw` (K.4, DV1); the cover lift (§6 LF1-LF9, ST6-ST11, LJ1-LJ10) |
| U-K4 | keep `wo` in the implementation | computed, carried, reversed (§8.2); read as a pair kind by ES3 (§4.3, round 16) |
| U-K10 | (b) keep CURRENT: a widening keeps the D STAR fact (user, round 5) | a read below a D STAR fact is `rw` in run 1 (TR3a', BR7a); later runs: U-K11 |
| U-K11 | (b) (user, 2 Dec): a read below a D STAR fact is `ro` in later runs; the TAINT array-element cleaner takes the FLOW rule | TR3, BR7, CA14, CL10; DV5; `taint_clean_kept_ro` |
| U-K12 | (a) fix only CL10 (user, 2 Dec); the other TAINT cleaner rows that differ from FLOW are known issues KI1, KI2 (§12.1) | no decision depends on them: they give `[any]` or `[any-taint]` D facts, not D STAR facts (U-K11 holds), and the key rule reads only FLOW rows |
| U-K13 | (a) (user, 2 Dec): the key rule fires only for an N must added fact | K7: a D must added fact keeps the D reply `r.[rw-any](markT)` D; its must-start result `r.[any-taint](markT)/∅` D is CURRENT (MD1-MD7 give the D must facts) |
| U-K18 | (a) (user, 3 Dec, round 13): a TAINT `[ro-any]` entry gives only the `$` start at or above the entry, and none below; a must added fact gets `x.p.$(markT)` | §4.2 ES2a-ES2g; ES2d DECIDED; the must result comes from the FLOW pair (§4.2.1, PO-E2-8); PO-E2-1..8 before it lands; the C2 index conflict: U-K19 |
| U-K20 | (a) (user, 3 Dec, round 16): no `$` companion below a `[wo-any]` entry; "we still need `$` companion for the rw" | §4.3 ES3a-ES3c DECIDED; ES3e keeps the companion at `[rw-any]`; EM1 (§4): the starts grow with the entry kind; gate before it lands (E3D3) |
| U-K21 | (user, 3 Dec, round 17): apply VG1-VG3, VG7-VG11, VG15; drop the Notation row of VG4 and drop K.5 (VG5, VG6); VG12 withdrawn; VG13, VG14: proposals with examples | §12.2 column "Round 17"; K.4 entry kind (VK1-VK4); §2.1 `exact_into` (CA15-CA18, U-K22); §8.2 holds the K.5 content; PD7 the NK1 list |
| Q-E1 | (b) (user, 3 Dec, round 18): C2 as now; the MUST added fact keeps the must start at `[wo-any]` and `[rw-any]` entries | §4 FLOW matrix and position table: no Q-E1 cell; the Q-E1 table is a record; ES1d, ES1e without Q-E1 notes; the losses Q1, Q5 stay (§8.4) |
| U-K5 | (b) (user, 3 Dec, round 18): no slot `[ro-any]/excl` now | TR7, BR6, CL3 stay `rw` after a write or a cleaner below; TR7 label |
| U-K9' | (a) (user, 3 Dec, round 18): accept DV-N, the produce form as specified | §8.5 DV-N; report changes are allowed where the produced fact is sound (`key_produce_sound`); B9 is measured before it lands; U-K9' (b) (`stepCovered` kinds) is rejected; routes: U-RO1 (open) |
| U-K8 | consequence of Q-E1 (b) (round 18, not a separate user answer): option (a) "Q-E1 removes Q1" is void, so only (b) remains: Q1 and Q5 stay as CURRENT | K2 (Q1), CA2 (Q5), §8.4 |
| U-K15 | (user, 3 Dec, round 20): NZ1 keeps the kind ("the analyzed code simply prepend a bunch of fields before the x object"); "turn wo into rw at the caller side, if we lose the exclusion" | §5.1 NZ1 `wo` kept (NZE4); LX; §2.1 `callKind` case for `a.$/E` of a FLOW `$` start, CA15, CA16 (`wo`), CA19 (`rw`); the cut rule is open (U-K23) |
| round 2 (1) | no requirement `req` | premise-instance meaning (K.1); loss Q1, Q5 (§8.4) |
| round 2 (2) | kinds by the `*` promotion policy, no kind by place | the maximal sound kind at every creation site; F and B rows in every table |
| R3-1, R3-3 | code samples with facts before and after | every table of §1-§3 |
| round 6 | one statement per example row (user, 2 Dec): earlier statements become facts before; callees are rows | §K, §1-§4, §9, §12.1 |
| R3-4 | avoid `rw` where a kind is sound; no new flags | the maximal sound kind; the key rule in the produce form (§2.3); the round-2 `twinCovered` bit is withdrawn |
| R3-5 | no new entity for the MUST added fact in the initial emission | §4 shows C2 as now, except at an `[ro-any]` entry, where the must added fact gets the `$` start of a STAR entry (ES2d DECIDED, ES1d PROPOSED): not a new entity; §2.3 reads only the added fact and the row; §8.3 is the analysis |
| round 5 | structure: statements, calls, rules, emission, intersection, storage, hand-off | §1-§7; id map §13 |
| round 8 (1) | a demand entry has a kind (user, 2 Dec: "it is not [any] but [any-ro]") | §4 and §5 kind columns (no cell changes); §7.3: the pair kind, its construction (HN1-HN6, DC1-DC14) and dedup (PD1-PD7); K.5 NK1 CHANGED (round 17: K.5 dropped; PD7, §8.2) |
| round 8 (2) | the summary edge normalization is a part of the spec (user) | §5.1 NZ1-NZ6; NZ1 changes a kind (U-K15); NZ4 makes a FLOW D STAR row (U-K16) |
| round 11 | the spec is VERIFIED up to §4 (user, 3 Dec): Notation, Kinds and §1-§3 do not change | a later rule names its conflicts with them (ESD2) |
| round 8 (3) | ST5 re-delivers as ST2; `[ro-any]` does not cover `ret.f` with its own kind (user) | ST5, ST6-ST11 (§6); the lift `wo → wo`, `ro → rw`, `rw → rw` (`liftBelow_sound`, `liftBelow_ro_vector`, `cover_join_sound`) |

**Open.**

| # | Question | Options (first = recommended) | Preferred by the examples (round 17) |
| --- | --- | --- | --- |
| U-K3 | Normalization (U-RO2) | (a) N0 (theorem only); (b) N2 (user text; fails R0: N2a-N2e) | (a): RV1, RV2 (an N must record saved by R1, read through its `wo` view), K12 |
| U-K6 | Overlap with SA/HZ/H1S/D2 (§8.8) | (a) keep all, no change; (b) other | — (no example in §1-§4: hand-off and SA rules, §8.8) |
| U-K7 | The identity of an `[any]` premise start (S1) is `ro` and `wo` | (a) store `ro` (no reader of `wo` there); (b) a fourth kind `id` below `ro` and `wo` | (a): S1 (§4), S3 (§3.1): the identity is stored as `[ro-any]` |
| U-RO1 | Route criterion for DV-N | (a) every reached sink stays reached (reports equal or a sound precision gain under U-K9' (a)); (b) all CURRENT routes stay | — (no example in §1-§4) |
| U-RO4 | O1 fixture is wo/rw-fed (E9) | (a) keep it as the O1 case and add a reduction of E5; (b) replace it | — (no example in §1-§4) |
| U-K14 | Does the pair kind refine the kind of a restricted row (P-K5, §5)? | (a) no: keep the row kind; the pair kind is a payload with no reader (as `wo`, U-K4); (b) adopt P-K5 under R1-R4 after a proto-branch check of A2 (B19); RF1 is a vector where A2 fails | (a): K9 (the restriction keeps the row kind, `restrict_ro_kept`); NZE5 (P-K5 would read a false `wo`) |
| U-K16 | NZ4 (§5.1): CURRENT makes a FLOW `$` D result of the restriction `*/∅` D, a widening, in a restricted run | DECIDED direction (user, round 10): fix NZ, keep the statement rules (TR3c, BR7c `ro`); the fix must meet NZ-R1. Open: the NZ4 shape (§5.1); round-8 options (a) `rw` reads and (c) keep the widening are withdrawn | keep the FLOW `$` D conclusion after a restriction (no `$` → `*`), as NZE8 does for TAINT: TR3c, BR7c, NZE6a; NZ4 meets no identity `$` (NZ1 runs first, §5.1); INFERENCE |
| U-K17 | ES1 (§4.1): a `$` start at a FLOW `[ro-any]` entry, as at a STAR entry | (a) adopt ES1a-ES1g: the C2 index keeps `entryKind` (PD5, ESD2); accept ES-S5 as at a STAR entry; a gate before it lands (ESD3); (b) as (a), but below the entry keep the CURRENT starts (ES1f CURRENT); (c) as (a), and concrete marks after B23; (d) do not adopt | (d): ESE5 (ES1 loses `a.h → r.g`; INFERENCE, B23); ESE1, ESE2 give the same rows. (a) if B23 shows that ESE5 does not occur |
| U-K19 | The C2 entry index has no kind today (PD5); ES2 (U-K18 (a)), ES3 (U-K20 (a)) and ES1 need `entryKind` = ⊔ of the pair kinds of an entry pattern (ESD2, PO-E2-7). Round 17: K.5 NK1 is dropped, so no VERIFIED text conflicts | (a) the C2 entry index keeps `entryKind` as a payload outside the key (as PD1); the other patterns keep no kind (PD7). VERIFIED (round 17, K.4): the store of a run is frozen before the run starts, so `entryKind` does not change during it and C2 needs no re-emission; (b) other | (a): ES2a-ES2f, ES3a-ES3c, ES3E3, ESE4 and VK1-VK4 read `entryKind` per entry pattern |
| U-K22 | VG13: `callKind` for a `$` caller fact of a TAINT `$` start (§2.1; round 20: a FLOW `$` start takes LX, U-K15) | (a) adopt `exact_into`: `wo` at `src`, or below it with an admitted first accessor (PROVED `exact_call_wo`); (b) keep `rw` for every such fact (a known loss of `wo`) | (a): CT6 (the same `$`-start claim gives `wo` at a cut); LX6 |
| U-K23 | LX at a cut (§1 CT6x, CT8x; §5.1 LX-C2): a `$/E` fact of a FLOW `$` start, `E ≠ ∅`, gives `rw` at a field-limit cut | (a) adopt CT6x, CT8x: the cut is where NZE5 loses `{h}`, and the caller sees only the stored row; (b) keep CT6 `wo` for every `$/E` (NZE5: NZ1 then stores a false `wo`, which ES3 reads) | (a): NZE5, LX2 (`wo` on `Inst(∅)` is false); NZE4, LX1 stay `wo` |

**Proposals for new readers (not in the core rules).**

| # | Proposal | What it reads | R0 status |
| --- | --- | --- | --- |
| P-K1 | a backward key rule | a B `ro` row and a B must fact | not applicable: B runs have no `[any-taint]` facts (ap.md) |
| P-K2 | a reversed `ro` across directions (an F `wo` row read in B, or a B `wo` view read in F) | `reverse(wo) = ro` | record views and, from round 8, pair kinds give it (§7.3, DC2); no must reader in either direction; a rule that emits must starts from `ro` entries makes new starts: fails R0.count |
| P-K3 | HZ1 with kinds: leave out `ro` D rows at the hand-off when the key rule fires for them at every caller | the row kind and the instance condition | R0.count holds (fewer rows); results can change as DV-N: needs U-RO1 |
| P-K5 | refine the kind of a restricted row by the pair kind (§5) | the pair kind (§7.3) | R0 holds (kinds only); soundness needs A2, which is not guaranteed (RF1): U-K14 |

## 11. Lean model

`spec/lean/ApSpec/AnyKinds.lean`, 146 theorems, constructive (`#print axioms`: none, `propext`, `Quot.sound`). The file
has its own section numbers (§1 Meaning to §14 `$` start); its comments before §12 cite the round-4 spec numbers (B11).

| Group | Theorems |
| --- | --- |
| meaning | `rw_holds`, `mustRec_iff_ro`, `key_claim` |
| reversal | `reverse_ro_iff`, `reverse_wo_iff`, `Kind.reverse_sound`, `Kind.reverse_complete`, `Kind.reverse_reverse`, `Kind.reverse_join`, `flip_flip`, `wo_widen`, `ro_narrow` |
| lattice, re-delivery | `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_rw`, `Kind.join_holds_left`, `Kind.join_holds_right`, `Kind.join_change_rw`, `changes_rw`, `changes_le_one`, `join_swap`, `fold_perm`, `fold_ro_iff` |
| kind sources | `promotion_ro`, `taint_clean_kept_ro`, `sub_read_ro`, `move_keeps`, `cut_star_wo`, `cut_keeps_wo`, `start_identity`, `exact_start_wo`, `call_ro`, `call_wo`, `cover_at`, `cover_above`, `cover_may`, `into_at`, `into_below`, `must_view_wo` |
| kind-source vectors | `promotion_edge_exclusion_not_ro`, `promotion_edge_exclusion_not_wo`, `demand_star_read_not_ro`, `demand_star_read_not_wo`, `exact_target_not_ro`, `exact_target_not_wo`, `exact_start_not_ro`, `sub_read_not_wo`, `sub_read_cut_not_ro`, `kill_not_ro`, `kill_not_wo`, `cut_not_ro`, `cut_star_exclusion_not_wo`, `empty_conn_rw`, `root_clean_rw`, `field_move_rw` |
| key claim, lost precision | `key_sound_at`, `key_sound_above`, `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_cover`, `c1_lost_precision`, `c1_needs_cover` |
| sets and paths | `sub_refl`, `sub_trans`, `sub_nil`, `sub_append`, `inst_mono`, `admits_cons`, `admits_nil_path`, `subsetB_sub`, `sub_subsetB`, `not_mem_nil_nat`, `drop_self`, `prefixB_refl`, `prefixB_append`, `append_cons_ne` |
| NEW transfer (step machine) | `step_forget`, `demand_row_keeps`, `cut_star_kinds` |
| must start, instance condition | `must_start_at`, `must_start_above_empty`, `must_start_at_or_above`, `must_start_below_none`, `instance_covers_sound`, `key_produce_sound`, `e12_no_produce`, `above_ignores_premise`, `excluded_first_no_produce` |
| key rule | `covers_same`, `key_rule_count`, `key_rule_paths`, `key_rule_subsumed`, `key_rule_layer_change`, `drop_form_uncovered` |
| `$` start at an `ro` entry (ES1) | `dollar_serves_moved`, `read_star_moved`, `moved_join`, `ro_not_moved_vector` |
| demand intersection | `restrict_forget`, `restrict_ro_kept`, `restrict_must_start_empty`, `restrict_star_exclusion` |
| analysis lemmas (§8.3) | `view_start`, `view_step`, `view_run`, `ro_run_must_start_normal`, `coveredCallAt_d`, `stepCovered_may_rw`, `kindLe_ite`, `kindLe_ite2`, `covered_step_le`, `covered_run_le`, `covered_ro_kind_ro`, `produce_where_must_start_covers`, `ro_run_cover_must_start` |
| analysis vectors (DV-N) | `write_keep_vector`, `cleaner_vector`, `demand_row_not_covered`, `callee_without_must_start_not_covered` |
| store | `insert_forget`, `insert_count`, `proto_store_grows`, `proto_store_order_dependent` |
| transports, hand-off, emission | `transport_sound`, `transport_round_trip`, `handoff_forget`, `emission_forget` |
| normalization | `normalized_record_key`, `n2_loses_normal_exclusion`, `n2_join_loses_disjunction`, `n2_star_run_extra_fact` |
| demand kinds (round 8: §4, §5, §5.1, §7.3) | `every_kind_allows_full_conn`, `ro_inst_widen`, `wo_inst_widen_vector`, `ro_region_widen_vector`, `refine_sound`, `refine_start_below_not_ro`, `refine_below_exit_not_wo`, `refine_other_derivation_vector`, `nz4_read_not_ro` (round 9) |
| cover lift (round 8: §6) | `liftBelow_sound`, `liftBelow_ro_vector`, `cover_join_sound`, `insertLift_forget`, `insertLift_count` |

`transport_round_trip` models a row that goes F → B → F; in the engine only record views change direction (§7.2).

| # | Model | Engine |
| --- | --- | --- |
| M1 | one premise instance; one target position per row | access trees, many leaves |
| M2 | a callee row stands for a callee whose rows follow this model; `calleeMustStart` is read only by the analysis | induction on the call depth, not mechanized |
| M3 | marks and mark exclusions are not modeled; a cleaner is a cut of the connection below one accessor (`killConn`) | both runs carry the same marks; CL6, CL7 are `rw` for this reason; CL10 is a cut below one accessor (`cleanBelowConn`) |
| M4 | a cleaner and a cut keep only the `[any]` residual | the STAR and `[any-taint]` parts follow ap.md §4.4, §4.7 |
| M5 | exclusion lists stand for sets (`Sub`, `subsetB`) | `ExclusionSet` |
| M6 | the store cover relation is abstract (reflexive) | `FlowGroup` `subsumes` |
| M7 | A1 is a hypothesis of the analysis (`SubInstance`) | ASSUMED (§8.3) |
| M8 | the key rule model: rows and results at caller paths; `instanceCovers` is the condition; `Covers` follows `subsumes` | the composition at the caller maps rows by the call |
| M9 | regions are path sets without types: a `$` edge target is `rw` (`exact_target_not_ro`) | a primitive target has no fields |
| M10 | the step machine is the F restricted STAR start; `stepKind` does not read the layer, which is exact because a restricted D STAR fact keeps its claim (K.2, U-K11 (b)); run 1, B and the other starts use the relation-level theorems | one `concat` for F and B; CURRENT NZ4 makes a FLOW D STAR fact by a widening, which the step machine does not model; the NZ fix removes it (NZ-R1) |
| M11 | the pair kind, the lift and P-K5 are claims at the relation level (`Kind.Holds` on one instance and one region); `insertLift` has an abstract cover relation | DC7 (a multi-premise row, M1) and LJ4 (a cover across premises) are not modeled (B17, B20) |

## 12. Blind spots

| # | Question | How to check |
| --- | --- | --- |
| B1 | OWASP (E5): the must start of the added fact exists (VERIFIED) and the row kind is `ro` (MEASURED); left: the same-demand condition (SB2) | trace the demand of the finer start `arg(1).String#bytes.*` at the offer |
| B2 | DV1 volume (round 8: also `wo → rw` and the cover lift) | count re-deliveries per run, split by cause (proto branch only) |
| B3 | `rootMayRenewal` end run (E8): call 1 is DV-N1 | run the suite with the instance condition |
| B4 | Conductor cost (E10): DV-N facts and the must starts after them | b7 rows and run-7 time, solo runs |
| B5 | Routes (DV-N) | route sets of 2 launches per project |
| B6 | A1 on real code (SB2) | on a proto branch: for each firing above the entry, check that a covering N result exists at the caller |
| B7 | The loss Q1 (added facts with `actualExcl ≠ ∅` at the STAR premise) | split `KEY_MUST_X_RO_N` by the exclusion of the added fact on the proto branch |
| B8 | Kind payload in access trees (`FlowTree` leaves, records, prepared programs); `Results.flow` merges nodes under `FlowKey(layer, excl, marks, tail)` (`ApOut.kt:29`), so the kind must stay out of `FlowKey` and join at the merge | an implementation proposal: a side map per row keyed by the leaf path, outside the tree equality |
| B9 | DV-N size and report effect (U-K9') | on a proto branch: count produced facts, the subsumed ones (SB1-SB3) and the rest by case; compare confirmed and provisional findings per project with CURRENT |
| B10 | S3: the B seed is emitted under the ZERO premise (`RunMethodLocalServices.kt:493`), not under its own literal; `ro` relative to a ZERO premise is not modeled | define `conn` for a ZERO premise in B; no B reader of kinds exists, so `rw` is the safe fallback |
| B11 | The comments of `AnyKinds.lean` cite round-4 section numbers (`spec §2.6`, `§9`, `§12`, `§13.2`, `§21`, `§22`) | update the comments at the next Lean change; no theorem name changed |
| B12 | The DS table is a grep of `bidi/ap` and `bidi/engine`; `bidi/interp`, `bidi/store` and `bidi/driver` were read only at the named sites | a full grep of the three packages for the same four patterns |
| B13 | DV5: extra starts and D rows from the CL10 residual | count CL10 applications on TAINT STAR facts and the starts the residual makes (proto branch only) |
| B14 | NZ4 today: how often a restricted run makes a FLOW D STAR row, and whether a caller FLOW fact reads the FLOW-form rows (NZE6a); sizes the NZ fix | proto branch: count the leaves that `normalizeFlowSummaryConclusion` changes in `packRestrictedSelections` per run; trace one NZE6a chain |
| B15 | The pair kind as a payload: `DemandPattern` is a data class, and `seen`, `scopedRows` and `controlRows` are sets; a join needs a map keyed by the pair (PD1, PD2) | an implementation proposal; check that no other site (`HandoffCompactor`, `SeedIndex`) copies a pair without its kind |
| B16 | The cover-lift decay: how many `ro` rows become `rw` by LF2, LF4 and LF9, and how many key-rule firings this removes | proto branch: count lift changes by LF row |
| B17 | LJ4: `removeFlowCovered` lifts a TAINT derivation into the FLOW row of the same locations; this assumes the TAINT flow is also a FLOW flow (a mark rule can make a TAINT flow alone); which stores call `replaceCovered` | read the `FlowBackedSummaries` callers; if a TAINT-only flow exists, LJ4 gives `rw` |
| B18 | XR2, DC13: a run-1 S1 static `[any]` premise with a non-static target reaches a run-2 hand-off (INFERENCE) | trace one such row on the proto branch |
| B19 | A2 (P-K5): consumer derivations are producer derivations | only if U-K14 (b): compare the refined kind with the kind of the consumer row on a proto branch |
| B20 | DC7: the kind of a multi-premise row relative to one member (the model has one premise instance, M1) | extend the model with premise sets, or keep `ro → rw` per member |
| B21 | NZE6c: a NZ4 STAR D added fact gives no C2 start above a deeper entry, where an `[any]` D fact gives one; is the flow served by another start (CURRENT shape) | trace one such call on a proto branch; compare the starts of `n` with NZ4 and with `$` → `[any]` |
| B22 | INV-M (§4.1): the rows marked INFERENCE (TR4, BR1, BR5, BR7, the calls, the restriction, HN2, HN5) | a moved-leaf invariant for the step machine (Lean §6) and the call induction |
| B23 | ES1: (1) does a same-direction must record give an `ro` leaf (ESE5, ES-S5)? (2) does a TAINT `$` start at a STAR entry serve a moved TAINT region (not needed by ES2: the FLOW side serves it, PO-E2-4)? | (1) trace the kind of a record read as a row (§2.4) on a proto branch; (2) read `applySummaryPart` for a TAINT `$` premise and a STAR caller fact |
| B24 | ES2 (§4.2): the proof obligations PO-E2-1, PO-E2-2, PO-E2-4, PO-E2-5, PO-E2-6, PO-E2-8 | the discharge column of the PO-E2 table |
| B25 | ap.md §6.3 C2 states a literal location cover; CURRENT at a STAR entry and ES1/ES2 at an `ro` entry serve the locations below a `$` start through object identity (NZ1, ES-S3), ES2f through the FLOW pair (§4, the C2 contract paragraph) | restate C2 in ap.md as "covered or served", with the identity argument |

### 12.1 Known issues (not in scope; U-K12 (a))

TAINT cleaner rows that differ from the FLOW rule for the same locations. Sound (the result is D), but less precise
than FLOW. Kinds: the CURRENT shapes have the kinds of CL7' (KI1) and K.2 (KI2).

| # | Code | Fact before | TAINT, CURRENT | FLOW rule for the same locations | Effect of an alignment |
| --- | --- | --- | --- | --- | --- |
| KI1 | `clean(x);` `// rule: RemoveMark(markT, arg(0).f[*])` | `x.*(markT)/excl` D | `x.[any](markT)` D, `rw` (`Clean.kt:200-201`, 44065531e: "loses suffix correlation") | `x.*(markT)/(excl ∪ {f})` D + `x.f.[rw-any](markT)` D, as CL10 | kinds only (`ro` reads outside `x.f`); no report change expected |
| KI2 | `clean(a);` `// rule: RemoveAllMarks(arg(0).f[*])` | `a.[any-taint](markT)/E` N (the cleaner is two accessors below `a`) | `a.[any-taint](markT)/E` D (ap.md §4.7 W8; `Clean.kt:202`) | `a.[any-taint]/(E ∪ {f})` N + chain `a.f.[any-taint]/{[*]}` N (CL9, `wholeFlowClean` `Reference.kt:467-470`) | N instead of D after such cleaners |
| KI2' | `sink(a);` `// rule: sink(arg(0).g) if IsMarked(markT, arg(0).g)` | the KI2 result, `g ∉ E`: `a.[any-taint](markT)/E` D (CURRENT); or `a.[any-taint](markT)/(E ∪ {f})` N (aligned) | from the D fact: `a.g` is reached in D, a provisional finding | from the N fact: `a.g` is reached in N | a report change (precision gain): needs a gate decision |

### 12.2 Gaps in the VERIFIED part (round 16 review)

Blurb: user, round 16: "revisit all section before the 4 for the remaining gaps". Notation, Kinds and §1-§3 are VERIFIED
(round 11), so this spec did not edit them; each row gives a proposed fix for the user (U-K21). Round 17 (user, U-K21 DECIDED): the
column "Round 17" gives what was done. Most rows are stale
because of ES2 and ES3 (DECIDED after round 11). VG13 and VG14 are new questions. The parts that are not verified are
already consistent: §5.1 NZ4, NZE6 and §8.2 were changed in round 16.

| # | Place (VERIFIED) | Text now | Gap | Proposed fix | Class | Round 17 |
| --- | --- | --- | --- | --- | --- | --- |
| VG1 | status line | "review round 9", "142 theorems" | the spec is at round 16; `AnyKinds.lean` has 146 theorems (last Lean change: round 11, a5085ab1e) | "review round 16, 3 Dec 2026", "146 theorems", after a new `lake build` | stale | APPLIED |
| VG2 | "In short" (intro); §2 blurb; §2.3 blurb | "one NEW rule (the key rule, §2.3)"; "the only NEW rule" | ES2 and ES3 (DECIDED) are NEW C2 rules: they read the entry kind and give fewer starts; ES1 (PROPOSED) would be a third | intro: "NEW rules: the key rule (§2.3) replaces one D reply by one N fact; ES2 and ES3 (§4) give fewer starts at `[ro-any](markT)` and `[wo-any]` entries"; §2, §2.3: "the only NEW rule of summary application" | stale (ES2, ES3) | APPLIED |
| VG3 | Notation `pair kind`; K.3, last paragraph | "the consumer reads `reverse(pair kind)`" | C2 in the consumer reads the joined pair kind as written (`entryKind`, the producer claim). The claim is the same; only the reader differs | add: "C2 reads it as written: `entryKind` (§4, PD5)" | wording (ES2, ES3) | APPLIED (Notation `pair kind`, K.3) |
| VG4 | Notation `must start of the added fact` | "the CURRENT must start `entryPath.[any-taint]/excl` that C2 emits for a must added fact at or above the entry (§4); no rule reads it" | (1) at an `[ro-any](markT)` entry ES2 gives `x.p.$(markT)` and no must start; ES1 and Q-E1 (PROPOSED) would replace it too. (2) `excl` is the exclusion of the added fact at the entry path (`RestrictedInitialPolicy.kt:35`) and the exclusion of the entry above it (`:57`). (3) Only an `[any]` entry gives it; a STAR or `$` entry gives `x.p.$` (`:37`, `:60`) | state (1)-(3) | stale (ES2); incomplete | DROPPED: the Notation row is removed (user: "do we really need this notation?"); "the must start of the added fact" in §9 and B1 reads as plain words; the `start` row defines a must start |
| VG5 | K.5 NK1 | "No kind: the C2 entry index, …"; "C2 and the restriction read `forget` of a pattern" | conflicts with ES2 and ES3 (DECIDED): C2 reads `entryKind` | after U-K19: "C2 reads `forget` of the added fact and `entryKind` of an `[any]` entry (§4); the restriction reads `forget`" | conflict (ESD2, U-K19) | K.5 DROPPED (user: "All the rules are defined and explained in the later sections"): the NK1 list is PD7; the C2 index is U-K19 |
| VG6 | K.5, row "`wo` read" | "No rule reads `wo` or a reversed `ro` yet" | ES3 reads the pair kind `wo`; ES2 reads the pair kind `ro` as written | "C2 reads the pair kinds `ro` (ES2) and `wo` (ES3); no rule reads a row `wo` or a reversed `ro`" | stale (ES2, ES3) | K.5 DROPPED: carriers, readers and `wo` are in §8.2 |
| VG7 | K.2, DS1, column "Code example" | "the callee demand `x.[any](markT)`: start `x.*(markT)` D (and its FLOW form `x.*` N …)" | holds only at `x.[wo-any](markT)` and `x.[rw-any](markT)`; at `x.[ro-any](markT)` ES2 gives `x.$(markT)` D (an `[any]` added fact at a `$` start: the loss case, `AdmittedInitial.kt:28-29`) | write `x.[rw-any](markT)` | stale (ES2) | APPLIED |
| VG8 | K.2, DS15, column "Code example" | "the TAINT entry `a.[ro-any](markT)` … the FLOW companion row `a.*/∅ → ret.[rw-any]` D" | does not occur after ES2: an `[ro-any](markT)` entry gives no STAR start, so no FLOW form `a.*/∅` N. NZ4 stays at `[wo-any](markT)` and `[rw-any](markT)` entries (§5.1, changed). "Companion" here is the FLOW form, not the `$` companion of §4 | `a.[rw-any](markT)`; "the FLOW-form row" | stale (ES2); term | APPLIED |
| VG9 | K.2, DS2, column "Code example" | "the added fact `a.*/∅` N at the demand entry `x.[any]`: start `x.*/∅` N" | if ES1 lands, the start at `x.[ro-any]` is `x.$` N | only if U-K17 (a): write `x.[rw-any]` | stale if ES1 lands | APPLIED: `x.[rw-any]` holds with or without ES1 |
| VG10 | K.2, row `y.[any-taint]` D | "MD1-MD6" | the MD table has MD7 (GROUP mode); K7 says MD1-MD7 | "MD1-MD7" | typo | APPLIED |
| VG11 | §1.1 TR3; §1.2 BR7 | TR3 NEW `y.[ro-any]`; BR7 OLD `x.[any]` D, NEW `x.[ro-any]` | the input is TAINT, so the result has the mark | `y.[ro-any](markT)`; `x.[any](markT)` D, `x.[ro-any](markT)` | typo | APPLIED |
| VG12 | §2.3 K1, K2, K7, K8, K9, K11 | the row of the STAR start `x.*/∅` at the entry path; the cells do not give the origin of that start | a must added fact at an `[any]` entry gets the must start (`:35`), not `x.*/∅`. The STAR start comes from a STAR or `[any]` added fact at another call (`:32`, `:34`), as K3 and K5 say. With only the must added fact, the callee has only the must start (K12) | name the start as K3 does: "start `x.*/∅` exists (a STAR or `[any]` added fact at another call)" | incomplete | WITHDRAWN (user: "I see valid row (summary edge) and valid caller fact"): a callee is given by its rows ("How to read"), so the row is a given; K3 and K5 name the other start only as a note |
| VG13 | §2.1 `callKind` | no case for a `$` added fact: `rw` by "otherwise" | in a restricted run a `$` added fact reads a STAR row by `overlap` (`satisfies` `Reference.kt:197-198`). For a `$` added fact of a `$` start (instance `Root`) at or below `src` and a `wo` row, `wo` holds on `Root`: the root object lands in the region (as CT6, `exact_start_wo`). So `rw` is not the maximal sound kind ("How to read the example tables"). ES1 and ES2 make more `$` starts. No result changes: only ES3 reads `wo`, on pair kinds, and a lost `wo` keeps the companion (sound) | (a) a `callKind` case `exact_into`: `a.$` in a `$` start, at or below `src`, `rowKind = wo` → `wo`, with a Lean theorem; (b) record it as a known loss | precision; INFERENCE | PROPOSED: §2.1 `exact_into`, CA15-CA18; PROVED `exact_into`, `exact_call_wo`; VECTOR `exact_star_call_not_wo`, `exact_call_not_ro`; U-K22 |
| VG14 | K.4 | re-delivery covers row kinds; the entry kind is not named | C2 reads `entryKind`. If a pair can join during a consumer run, a change `ro → rw` or `wo → rw` must re-run C2 for the added facts already admitted; by EM1 this only adds starts. INFERENCE, not traced: the hand-off makes the pairs before the consumer run (§7.3), so `entryKind` is fixed in the run | check the code; then state it in K.4 or §7.3 | incomplete; INFERENCE | PROPOSED text in K.4 with VERIFIED code facts (`HandOff.kt:77,120,201`, `DemandStore.kt:502-559`); VK1-VK4; U-K19 (a) now VERIFIED |
| VG15 | Notation | no rows for the §4 terms | `entryKind`, `covers`, EM1, "companion" (the `x.p.$` N start below an `[any]` entry, `:80-84`) and "FLOW form" (the `*` N start for each concrete-mark STAR start, `:77-79`) are not defined there; DS15 uses "companion" for a FLOW form (VG8) | add the rows | readability | APPLIED: `entryKind`, companion, FLOW form, `covers`/EM1 |

Checked, no gap: `premiseExcl = ∅` for every FLOW STAR start of a restricted run (Notation): `emit` normalizes the entry
first (`RestrictedInitialPolicy.kt:17`, `normalizeDemandFieldExclusion` `Reference.kt:148-151`), the run-2 STAR start
below a STAR entry included (`:43`). §2.1 "a STAR added fact reads only callee premises at or above it": `satisfies`
`Reference.kt:190-191`. Position terms, K.1, K.3 formulas, the K.4 lattice and the §3 rule rows: no change needed.

## 13. Id map (round 4 → round 5)

| Round 4 | Round 5 |
| --- | --- |
| §2.5 P1 F / B | TR1 / BR1 (§1) |
| P2 | CL11 (§3.3) |
| P3 | TR3 (TAINT restricted, `ro`), TR3c (FLOW restricted, `ro`), TR3a' (run 1, `rw`) (§1) |
| P3w | TR3a, TR3a' (§1) |
| P4 | TR11 (§3.2) |
| P5 | SR2 (§3.1) |
| P6 | CL12 (§3.3) |
| PG1 F / B | TR6, TR7 / BR4, BR6 |
| PG2 F / B | TR6 / BR4 |
| PG3 F / B | TR4, TR5 / BR5 |
| PG4 | TR10 (§3.2) |
| PG5 | CA1 (§2.1) |
| PG6 | TR14 (§1) |
| LD1 F / B | §2.2: CA14; FLOW: does not occur / BR8 |
| X1 F / B | CT1 / CT8 |
| X2 F / B | CT2 / CT9 |
| X3 F / B | CT3-CT5 / CT10 |
| X4 F / B | CT6, CT6', CT7 / CT8 |
| CS1, CS2, CS3, CS4 | CL4, CL3, CL6 and CL7, CL14 |
| RV1-RV3 | RV1-RV3 (§2.4) |
| RV4 | BR8, BR9 (§3.2) |
| S1, S2, S3 | S1 (§4), S2 (§2.5), S3 (§3.1) |
| S4, NK1 | K.5 (round 17: §8.2, PD7) |
| W1 | TR3a, DS4 |
| W2 | CL13, DS5 |
| W3 | §4 row W3, DS3 |
| W4 | CL10, DS6 |
| W5 | TR7, CL3 |
| W6, W7 | §5 |
| W8 | §4 row W8 |
| W9 | removed: the creation sites are the rows |
| W10 | removed: a reversed conjunction gives `$` or `[any]` (DS10, CO2) |
| TR3 (round 4: `ro`) | TR3 (`ro` in later runs, U-K11 (b)), TR3a' (run 1) |
| TR3b, TR3b' | CL10, TR3 |
| TR12, TR13 | CL11, CL12 |
| BR7 (round 4: `ro`) | BR7 (later runs, `ro`), BR7a (run 1, `rw`), BR7c |
| CA14 (round 4: `ro` with `/∅`) | CA14 (later runs as round 4; run 1 `rw`) |
| §2.6, §2.7 | K.2 (DS table), K.5 (round 17: §8.2) |
| §3 Q1-Q7 | §8.4 |
| §6 | §4 |
| §7 ST1-ST9 | §6 |
| §8 | §5 |
| §9 K1-K13 | §2.3 |
| §10 CT1-CT8 | §1 CT1-CT10 |
| §11 CL1-CL9 | §3.3 CL1-CL14 |
| §12 H1 | §5 |
| §12 H2-H7, H9 | §7.2 |
| §12 H8 | §7.1 HS1-HS3 |
| §13-§15, §19, §20 | §8 |
| §16 | removed: each exclusion rule is in its table (§1, §2.1, §2.3, §4, §5) |
| §17, §18 | §9 |
| §21, §22, §23 | §10, §11, §12 |
| new | DS1-DS16 (K.2), SR1, SK1, CO1, CO2 (§3.1), TR15 (§3.2), CT9, CT10 (§1.2), HS1-HS4 (§7.1), B10-B12 |

Round 6 (one statement per row): TR6', BR4', CL7' and KI2' are split from TR6, BR4, CL7 and KI2.

Round 7 (concrete rows): SR2, TR11, BR8, RV3 and CL14 are "does not occur" notes under their tables; CA3 is the
`SAVED_OPPOSITE` read that occurs (a `wo` view read from above); W3' is split from W3 (the GROUP-mark start).

Round 8 (demand kinds, normalization, cover lift): new DK1-DK4 (§4); XR1-XR3, R1-R4, A2, RF1, RF2 (§5); NZ1-NZ6
(§5.1); LF1-LF9, ST6a-ST6d, ST7a, ST7b, ST9a, ST10, ST11, LJ1-LJ10 (§6); HN1-HN6, DC1-DC14, PD1-PD7 (§7.3);
U-K14-U-K16, P-K5, M11, B14-B20. Changed: ST5-ST7, TR3c, BR7c, DS8, DS15, K.2 verdict 1, NK1, DV-N3, DV1.

Round 9 (NZ examples): NZE1-NZE8 (§5.1), `nz4_read_not_ro`, B21. U-K15 and U-K16: open, NZ fix under design.

Round 10 (user: fix NZ, never the statement rules): NZ-R1-NZ-R3 (§5.1). TR3c, BR7c, DS8, DS15, K.2 verdict 1, the
FLOW D row call case, DV-N3, LF6, M10 and the soundness row no longer depend on U-K16; U-K16 (a) and (c) withdrawn.

Round 11 (`$` start at an `[ro-any]` entry): §4.1 ES1, ES-S1-ES-S5, INV-M, ES1a-ES1g, ESE1-ESE5, ESD1-ESD4; U-K17, B22,
B23; DK2 and PD5 point to ES1; Lean §14. Notation, Kinds and §1-§3: VERIFIED (user), not changed.

Round 12 (TAINT `[ro-any]` entry): §4.2 ES2, E2-S1-E2-S3, PO-E2-1-PO-E2-7, ES2a-ES2g, ES2E1-ES2E5; U-K18, B24.
Round 13 (U-K18 (a) DECIDED): ES2d `x.p.$(markT)` for a must added fact; §4.2.1 C1-C5 (a `$` premise row applies to a
must fact; CURRENT at a TAINT STAR entry), MA1-MA6; PO-E2-8; the ES2 rule block names the TAINT STAR-entry start (a
correction, no cell change); U-K19 (K.5 NK1 conflict) open.
Round 14 (user: "revisit the section 4. I see no updates in the tables"): the §4 rule block, the FLOW matrix (ES1
column), a new TAINT matrix and TAINT position table (ES2 column), the FLOW position table (ES1 cells) and DK1-DK4 now
show the ES1 and ES2 starts; Q-E1 scope; ES2b layer = the layer of the added fact; §8.1 emission row, §8.5 DV-E, PD5,
R3-5.
Round 15 (user: no `$` companion for a `[wo-any]` demand): §4.3 ES3, E3-S1-E3-S4, ES3a-ES3e, ES3E1-ES3E3, E3D1-E3D3;
the §4 rule block, both position tables (`wo` and `rw` columns apart) and DK1-DK4 (a `wo` column); §8.1, DV-E; U-K20.
Round 16 (U-K20 (a) DECIDED; user: "revisit section 4 for the remaining gaps"): ES3 DECIDED, `[rw-any]` keeps the
companion; EM1 (the starts grow with the entry kind) with its check table; the C2 contract paragraph (B25); EX1-EX5
(field limit, STATIC, ZERO, group marks, B must); Q-E1 cells PROPOSED and its TAINT scope; ES1g, ES2g, ESD2, E2-S2,
PO-E2-7, U-K19 consistent with ES3.
Round 16, part 2 (user: "revisit all section before the 4 for the remaining gaps"): §12.2 VG1-VG15, with no edit of the
VERIFIED part; U-K21. §5.1 NZ4, NZE6 and the "does not occur" list, and §8.2 (now two readers: the key rule and C2),
are consistent with ES2 and ES3.
Round 17 (user: "Fix gaps"; U-K21 DECIDED): VG1-VG3, VG7-VG11, VG15 applied in the VERIFIED part; the Notation row "must
start of the added fact" and K.5 dropped (content: §8.2, PD7); VG12 withdrawn; VG13 proposed as `exact_into` in §2.1
(CA15-CA18, U-K22; Lean: `exact_into`, `exact_call_wo`, `exact_star_call_not_wo`, `exact_call_not_ro`, 150 theorems,
`lake build` passes); VG14 proposed as the K.4 entry-kind text (VK1-VK4; the frozen store per run is VERIFIED). §10 open
questions get the column "Preferred by the examples".
Round 18 (user: "Q-E1 -- b, U-K5 -- b, U-K9' -- a"): the three DECIDED; U-K8 (a) void, so (b) is recorded as their
consequence. §4: the Q-E1 cells go back to the must start; the Q-E1 table is a record. TR7 label (U-K5 (b)); §8.4 Q1,
Q5 stay; §8.5 DV-N accepted with B9 first and U-RO1 open.
Round 19 (user: "NZ1 -- why new out is not wo-any? NZE4 -- why not wo-any?"; "NZ3-6 -- provide a concrete edges"):
§5.1 NZ1 option (c), PROPOSED (NC1-NC5, NC-S1, NC-S2, conflicts NC-C1-NC-C3; U-K15); NZ1b; NZ3a-NZ3f, NZ4, NZ5, NZ6a,
NZ6b with one concrete edge each; NZE4, NZE5 cells with (c) and the ES3 reader.
Round 20 (user: "NZ1 ... when we turn into x.* we are remain correct with wo-any ... turn wo into rw at the caller side,
if we lose the exclusion"): U-K15 DECIDED (NZ1 keeps the kind); option (c) and NC1-NC5 of round 19 replaced by LX
(LX1-LX6, LX-S1, LX-S2, LX-C1-LX-C3); §2.1 `callKind` case for a FLOW `$` start, CA19; §1 CT6x, CT8x PROPOSED (U-K23,
the cut in NZE5); U-K22 narrowed to TAINT `$` starts; NZ1, NZ1b, NZ-R2, NZE4, NZE5, ESD1.
