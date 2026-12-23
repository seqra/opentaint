# `[any]` kinds: `[ro-any]`, `[wo-any]`, `[rw-any]`

Status: SPEC, 7 Dec 2026 (round 41: LF9 keeps the join; round 42: DM1 of round 41 reverted; round 43: LJ11 is the
diagonal half of LJ4; round 44, 23 Dec 2026: RT1, §4.7, implemented), branch
`saloed/bidirectional`. No engine change. Lean: `spec/lean/ApSpec/AnyKinds.lean` (namespace `ApSpec.AnyKinds`, on top
of `ApSpec.RoAny`; 164 theorems) and `spec/lean/ApSpec/AnyKindsEmission.lean` (the C2 starts and the C5 image of the NEW
rules; 47 theorems); the executable operations `ApSpec.AnyKindsOps` and their example checks
`ApSpec.AnyKindsOpsExamples` (160 theorems, §11.1); `lake build` passes; axioms: `propext`, `Quot.sound`
only (§11). Notation, Kinds and §1-§3 are VERIFIED (user): a rule of a later section names its conflicts with them.
Round 35 changed the VERIFIED part by the fixes the user named: X1 (§2.2, MD8), X2 (`moveKind`, §2.1), X4 (`entryExcl`,
§4.5); round 37 by X7 (the Notation row "companion": CP1, §4.3.1); round 39 by Y1 (K.2: MD6, DS12) and Y3 (§2: the read,
RX1, RX2; its citations in §2.1); round 40 by Q-B (K.4: only an `rw` row drops a row of another position, §6). History (the requests and decisions per round, rejected options, measurements,
prototype data, and the text moved out of this file): `spec/any-kinds-history.md`.

Requirements:

* R0 (user): "The rule can't slow down anything -- it just replace [any] with something more special. No new
  propagations or edges or demand." Deviations: §8.5.
* R3-4: the maximal sound kind at every creation site: `rw` only where `ro` and `wo` both fail, with a vector for each;
  no new flags.
* R3-5: no new entity for a MUST added fact in C2.
* Reports: confirmed and provisional results change only by DV-N where the produced fact is sound; every source/sink
  pair is kept, a route of a kept pair can go (§8.5).

In short: every CURRENT `[any]` gets the maximal sound kind of its flows. NEW rules read the kinds: the key rule (§2.3)
reads `ro` and replaces one D reply by one N fact; ES1, ES2 and ES3 (§4) read the kind of a demand entry and give
fewer starts. C2 gives no FLOW form (NF1, §4) and reads the run-1 → run-2 static carry with the mark `*` (SC, §7.4).
EA1 (§4.4) gives a STAR added fact strictly above a demand entry the start at its own path, and the intersection
admits that start (IA1-IA4, §5.2). This closes a CURRENT recall gap (EAE1). PO-E2-4 holds without the FLOW form: by
induction for every TAINT pair with a FLOW cover, and by EA1 for the pairs of a TAINT-only edge (§4.2.2), so ES2 needs
no extra condition. The NEW C2 starts keep the C2 contract and EM1, read no new location except at EA1, are read by
the caller and are admitted by C5 (PROVED, §4). An `[any]` caller fact through a row with a STAR target keeps its kind
where the move keeps its region (`moveKind`, §2.1); below a STAR entry C2 reads the entry exclusion as the pair made it
(EE1, §4.5); the C5 exit-depth cut gives the CT kinds (NZ5c, §5.1). C2 gives the `$` companion only at a FLOW entry
(CP1, §4.3.1), and a FLOW `$` entry meets no `[any]` added fact in a run (INV-F$, §4.6). The kind is part of the
fact; at one position the kinds join into one row (Q-A), and only an `rw` row drops a row of another position, so a row
under an `ro` or `wo` row stays (Q-B, DV-K, §6). Open: the engine issue G1 (§10).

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
| `entryExcl` | the intersection of the entry exclusions of the pairs with one STAR entry pattern, as the producer leaf made them (PD1, PD5); C2 reads it below a STAR entry (EE1, §4.5); fixed during a run |
| companion | the start `x.p.$` N (mark `*`) that C2 adds for an added fact strictly below an `[any]` entry `x.p.[kind]` (`RestrictedInitialPolicy.kt:80-84`); NEW: only at an entry with the mark `*` (CP1) and not below a `[wo-any]` entry (ES3) |
| FLOW form | CURRENT: the start `….*/∅` N (mark `*`) that C2 adds for each concrete-mark STAR start (`RestrictedInitialPolicy.kt:77-79`). NEW: none (NF1, §4) |
| static carry | the run-2 demand pair of a static slot `S.p` that the run-1 → run-2 hand-off sets: (`guidancePattern(a)`, the same) for a static fact `a`; NEW: C2 reads it with the mark `*` (SC1, §7.4) |
| `covers`, EM1 | `covers(S₁, S₂)`: every location of a start in `S₂` is inside a start in `S₁`; EM1: the starts of an `rw` entry cover the starts of an `ro` and of a `wo` entry (§4) |
| produced fact | the N fact `callerDst.[any-taint]/∅` of the key rule (§2.3) |
| position | `at` (equal paths), `above` (the other path is longer), `below` (the other path is shorter), `apart` |

| Label | Meaning |
| --- | --- |
| CURRENT / CHANGED / NEW | the rule as now / the CURRENT rule with a kind or one changed result / a new rule |
| OPEN | a question for the user (§10) |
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
| `y.*/factExcl` D, FLOW, restricted run | identity, as N (TR3c); by NZ-R1 (§5.1) no site makes this fact | `normalizeFlowSummaryConclusion` `FlowSummaryNormalization.kt:18-20` in `packRestrictedSelections` `Demand.kt:126` |
| `y.*/factExcl` D, run 1 | none | the run-1 covers drop an exclusion and give a D STAR fact (DS4, DS5); no flag tells it from a D STAR start (DS3) |
| `y.*/factExcl (markT)` D, TAINT, restricted run | identity, as N | every TAINT STAR start is D by construction (DS1), not by a widening; the only later-run widening, the array-element cleaner (DS6), now adds the exclusion and a residual `[rw-any]` (CL10) |
| `y.[any-taint]/factExcl` N | `MustRec(premiseExcl, factExcl)`: `ro` on `Inst(factExcl)` | ap.md §4.1 must rows (`mustRec_iff_ro`) |
| `y.[any-taint]` D | FLOW: does not occur (`normalize` makes it `[any]` D, `Reference.kt:376-377`); TAINT: the must shape is kept, but the fact is a may fact: conditional, widened, or the D layer of a TAINT STAR start (table MD), and nothing is confirmed from it | MD1-MD8 |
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
| MD6 | restricted F | `r = m(a);` | `a.[any-taint](markT)/{g}` N; saved TAINT must record `x.[any-taint](markT)/∅ → ret.[any-taint](markT)/∅` N of `m` | `r.[any-taint](markT)/∅` D | widened: the input is not inside the record premise (`a.g` excluded), so `r` can hold an untainted part; the saved read takes it (RX2, §2), the current read does not | `nativeRecordLanes` `LocalRelationApplication.kt:21-29` (the residual lane), `toDemand` `RunMethodCallServices.kt:623-629` (DS12); a FLOW must record `x.[any-taint]/∅ → ret.[any-taint]/∅` gives this caller fact none (`definiteMustPart` `Summary.kt:42-52`: `{g} ⊄ ∅`); `ds12_md6` |
| MD7 | 1, GROUP only | `a = src();` `// rule: AssignMark(markT, result.<any>)` | ZERO | `a.[any-taint](markT)` D | conditional: in the GROUP mark mode every run-1 TAINT fact is D; the default mode is FULL (`readRun1MarkMode` `RunConfig.kt:52-56`) | `run1Layer` `BlockRunState.kt:312`; `ApManager.kt:83`; `MarkCheck.kt:33` |
| MD8 | restricted F | `r = w(x);` | `x.[any-taint](markT)/∅` N; the callee row `a.*(markT)/∅ → ret.*(markT)/∅` D of a TAINT STAR start (DS8) | `r.[any-taint](markT)/∅` D | the D layer of the start (DS1), not a widening: the must claim holds, the fact stays a may fact (CA14) | `EdgeApplication.kt:136`, `:155` |

**Sites that set the D layer (VERIFIED, grep of `Layer.DEMAND`, `withLayer(Layer.DEMAND)`, `or edgeDemand`,
`demand = true` in `bidi/ap` and `bidi/engine`).**

| # | Site | Runs | Mark | D STAR result? | Code example |
| --- | --- | --- | --- | --- | --- |
| DS1 | start layer: `intrinsicInitialLayer` `AdmittedInitial.kt:11-16`; `initialFacts` `Demand.kt:20-22`; `startFact` `Reference.kt:388` | every run | TAINT | yes: every TAINT STAR start is D | `r = m(a);` with the caller fact `a.[any]` and the callee demand `x.[rw-any](markT)`: start `x.*(markT)` D (CURRENT: and its FLOW form `x.*` N; NF1 removes it); at `x.[ro-any](markT)` ES2 gives `x.$(markT)` D (§4.2) |
| DS2 | the same; admitted layer `admissionLayer` `AdmittedInitial.kt:25-27`, start `BlockRunState.kt:266` | restricted | FLOW | no: a FLOW STAR start is N; for mark `*` the admission keeps the intrinsic layer | `r = m(a);` with the added fact `a.*/∅` N at the demand entry `x.[rw-any]`: start `x.*/∅` N |
| DS3 | run-1 static and GROUP layers: `canonicalAdmission` `AdmittedInitial.kt:35`; `run1Layer` `BlockRunState.kt:311-313`, `:897-900`; `BlockRunState.kt:455`; `LocalRelationApplication.kt:161-165`; `RunMethodLocalServices.kt:429`; `BlockSummaryLinks.kt:287-288`; `LocalStaticInputRequests.kt:57`; `OwnedJoinedStaticWriterBinding.kt:78-106`; `Run1PointResume.kt:256`; `Run1StaticService.kt:420`; `RunMethodCallServices.kt:440`; GROUP projection `ApManager.kt:72,83`, `MarkCheck.kt:33`, `Summary.kt:60` | run 1 only (`config.run1`, `check(mode.run1)`, `isStaticControl` `SubscriptionManager.kt:237-238`, `JoinedStaticGuidance.kt:70`; GROUP is a run-1 mark mode, `RunConfig.kt:45-46`) | FLOW, TAINT | yes: static fields and GROUP-mark facts are D; no widening | `v = C.f;` (run 1) on the static STAR fact `static.C.f.*` D |
| DS4 | run-1 edge cover: `concat` `Reference.kt:362-364`; engine `EdgeApplication.kt:107-108`, `put` `:172-174`, `run1CoverFacts` `Conclusions.kt:102-118` | run 1 | FLOW, TAINT | yes: an exclusion is dropped (widening) | `x.f = z;` (TR3a) |
| DS5 | run-1 cleaner cover: `cleanRes` `Reference.kt:432-439`; engine `Clean.kt:191` (an `[any-taint]` D fact, not STAR) | run 1 | FLOW, TAINT | yes: an exclusion is dropped (widening) | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` (CL13) |
| DS6 | all-marks primitive cleaner strictly below a STAR fact: engine `Clean.kt:202`; `concPart` `Reference.kt:506`. Only a path that ends in an array element: a path that ends in a field is lowered to read, clean, write-back (S16, `lowerCleaner` `JIRRuleForms.kt:615-622`), and the keep edge of the write adds the field to the exclusion | every run | TAINT | CURRENT: yes, the same D fact; the cleaned part keeps its claim of `markT` (widening). NEW: the FLOW rule CL4, `x.*(markT)/{f}` D + `x.f.[rw-any](markT)` D; the claim is kept | `clean(x);` `// rule: RemoveAllMarks(arg(0).f[*])` on `x.*(markT)` D (CL10) |
| DS7 | `layer = c.layer or edgeDemand` `EdgeApplication.kt:81`, `:136`; may edges `MicroEdge.kt:32` (target `[any]` or conjunctive) | every run | FLOW, TAINT | no new one: a may edge has an `[any]` target, or in B a `$` target (`revTails` `Reference.kt:566-580`), so the result is `[any]` or `$`; a conjunctive edge: DS9, DS10; a D input keeps its layer | `y = r(x);` `// rule: CopyAllMarks(arg(0) → result.<any>)` (TR10) |
| DS8 | D callee rows: `applySummaryPart` `Summary.kt:150` (`edgeDemand = g.layer == DEMAND`) | every run | FLOW: no (NZ-R1); TAINT: yes | FLOW: a FLOW D fact at an exit is `[any]` (this table), so a FLOW D row has an `[any]` target; TAINT: the D STAR row of a TAINT STAR start | `r = w(x);` with the callee row `a.*(markT)/∅ → ret.*(markT)/∅` D of the TAINT start `a.*(markT)` (CA14) |
| DS9 | F conjunctive edges: source edges from ZERO (`SourceRuleOccurrence.kt:35-38`); `ConjunctiveEdge` targets `$` or `[any-taint]` (`Primitives.kt:87-93`) | F | TAINT | no | `a = src();` (SR1) |
| DS10 | B reversed conjunctions `StatementSummary.kt:59-66` | B | TAINT | no: a literal is `$` or `[any]` (`Primitives.kt:90`) | `r = q(x, z);` with the CO1 rule, read backward (CO2) |
| DS11 | B condition seeds: `seedFact` `RunMethodLocalServices.kt:487-493` (`targetTree` rejects STAR, `ApOps.kt:170`); tree seed `CaptureTree.kt:69` | B | TAINT | no: `$` or `[any]` | `sink(y);` with the SK1 rule: its B seed (S3) |
| DS12 | native must-record demotion: `nativeRecordLanes` `LocalRelationApplication.kt:21-29`, `:155`; `RunMethodCallServices.kt:99`, `toDemand` `:623-629` | F restricted | TAINT | no: a must record gives `[any-taint]` or `[any]` results | `r = w(x);` with the caller fact `x.[any-taint](markT)/{g}` N and the TAINT must record `a.[any-taint](markT)/∅ → ret.[any-taint](markT)/∅` N: the caller fact is not inside the record premise, so its lane is demoted: `r.[any-taint](markT)/∅` D (MD6; `ds12_md6`) |
| DS13 | record views: `applyRecordLeafPart` `Summary.kt:171`; `mustRecordReadView`, `reverseRecordLeaf` `Reference.kt:92-127` | restricted | FLOW, TAINT | no: the D result of a view is `[any]` | `y = w(x);` read in B through a record view (RV1) |
| DS14 | `limit` `Limit.kt:14-17`, `Reference.kt:396-403`; `above`/`below` D shapes `Reference.kt:283-316`; `normalize` `:375-378`; selected-mark STAR cleaner `Clean.kt:200-201` | every run | FLOW, TAINT | no: `[any]` D, or `$` D (`normalize` makes a FLOW `$` D fact `[any]`) | `y = x.f;` (TR1) |
| DS15 | restriction: `restrictRaw` `Demand.kt:59`, `packRestrictedSelections` `Demand.kt:126-128` | restricted | FLOW, TAINT | FLOW: CURRENT one, NZ4 (§5.1): a FLOW `[any]` row restricted at a `$` exit gives `$` D (mark `*`), and `normalizeFlowSummaryConclusion` makes it `*/∅` D; NEW none: NF1 removes the input at the FLOW-form rows, and no other FLOW row meets a `$` exit (NZ-R1, SC-C3); TAINT: no; the layer of the row is kept | `r = m(a);` with the TAINT entry `a.[rw-any](markT)` and the exit `ret.$(markS)`: the FLOW-form row `a.*/∅ → ret.[rw-any]` D gives `a.*/∅ → ret.$` D (CURRENT: stored as `a.*/∅ → ret.*/∅` D) |
| DS16 | loop precision probe `MethodBlockRuntime.kt:890` | restricted | FLOW, TAINT | no: a query packet (engine only); no fact is emitted | — |

Verdict: can a run have a D STAR fact?

1. FLOW, restricted runs, F and B: no, by NZ-R1 (§5.1). FLOW STAR starts are N (DS2), and no operation gives a D STAR
   result from an N input (DS7-DS16), except NZ4, a widening (VERIFIED in code, not measured). NF1 removes the NZ4 input
   at the FLOW-form rows, and NEW has no other (NZ-R1, VERIFIED in code).
2. TAINT, every run: yes. Every TAINT STAR start is D (DS1); D TAINT STAR rows carry it to callers (DS8). CURRENT: the
   array-element cleaner below (DS6) drops the claim on the cleaned part; NEW: it keeps the claim (CL10).
3. Run 1: yes, FLOW and TAINT, by the covers (DS4, DS5) and the static and GROUP layers (DS3).

Kinds of a read below a D STAR fact: run 1: `rw` (DS3-DS5: a cover can hide a dropped exclusion; TR3a', BR7a). Later
runs: TAINT `ro` (TR3, BR7): its D layer comes from the start, and the only later-run widening keeps the claim (CL10,
`taint_clean_kept_ro`). FLOW (TR3c, BR7c): `ro`; NZ-R1 keeps the input free of widenings.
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

Blurb: two derivations at one position give one row; its kind is the conservative join, and a change of the kind
gives a new fact, which is delivered. A row of another position is dropped only under an `rw` row; an `ro` or `wo` row
drops no other row, so both rows stay (round 40, Q-B; §6).

| join | `ro` | `wo` | `rw` |
| --- | --- | --- | --- |
| `ro` | `ro` | `rw` | `rw` |
| `wo` | `rw` | `wo` | `rw` |
| `rw` | `rw` | `rw` | `rw` |

```
ro, wo < rw                                               -- rw is the top (no claim)
kind1.Holds → (kind1 ⊔ kind2).Holds                       -- conservative: the join holds on each derivation
changes(storedRow) ≤ 1                                    -- a stored kind changes once at most: ro → rw or wo → rw
a change (ro → rw, wo → rw) is a new fact: delivered      -- caller kinds made from the row decay too (DV1)
cover: only an rw row drops a row of another position     -- else both rows stay; no lift (round 40, Q-B, §6)
```

| Theorem | Statement |
| --- | --- |
| `Kind.join_comm`, `Kind.join_assoc`, `Kind.join_idem`, `Kind.join_rw` | a semilattice with top `rw` |
| `Kind.join_holds_left`, `Kind.join_holds_right` | the join is conservative |
| `Kind.join_change_rw`, `changes_rw`, `changes_le_one` | at most one kind change per stored row |
| `fold_perm`, `join_swap` | the joined kind does not depend on the arrival order |
| `fold_ro_iff` | the final kind is `ro` exactly when every derivation is `ro` |
| `liftBelow_sound`, `liftBelow_ro_vector`, `permitted_cover_sound` | the lift of a covered row below: `wo → wo`, `ro → rw`, `rw → rw`; a cover with `lift(covered) ⊑ kind(covering)` is sound for one pair (§6) |
| `insertRw_permits`, `permitted_order_vector`, `insertRw_order_triples` | every drop of the round-40 law is by an `rw` row; a per-pair permission with the join depends on the order (Z1); the round-40 law does not (§6) |

**The entry kind in a run (VERIFIED in code; the C2 index keeps it, PD5).** C2 reads `entryKind` (§4). The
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
| VK2 | run 3: VK1 and (`x.[wo-any](markT)`, `ret.g.*(markT)/∅`), both from B rows of run 2 | `ro ⊔ wo = rw` | `x.*(markT)/∅` D (CURRENT without the FLOW form, NF1) | the builder joins them before `build()`; EM1: the starts cover `x.$(markT)` |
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
| TR3 | restricted: `y = x.f;` | `x.*(markT)/excl` D: a TAINT STAR start (DS1), `f ∉ excl` | `y.[any](markT)` D | `y.[ro-any](markT)` | the D layer comes from the start, not a widening; the array-element cleaner keeps the claim (CL10) | CHANGED (`promotion_ro`, `demand_row_keeps`, `taint_clean_kept_ro`) |
| TR3a | run 1: `x.f = z;` (keep `x.* → x.*/{f}`) | `x.*/∅` N | `x.*/∅` D: the run-1 cover drops `{f}` (DS4) | same | the widening; no `[any]` is made | CURRENT |
| TR3a' | run 1: `y = x.f;` | `x.*/∅` D: the TR3a result (DS4) or the CL13 result (DS5); a static or GROUP-mark start (DS3) is the same D STAR fact | `y.[any]` D | `y.[rw-any]` | `x.f` holds `z` (not `ro`); the old `x.f` is gone (not `wo`) | CHANGED (`demand_star_read_not_ro`, `demand_star_read_not_wo`) |
| TR3c | restricted: `y = x.f;` | `x.*/excl` D, FLOW | `y.[any]` D | `y.[ro-any]` | no later-run FLOW widening (NZ-R1) | CHANGED (`promotion_ro`, `demand_row_keeps`) |
| TR8 | `y = x;` | `x.*/excl` N | `y.*/excl` N | same | a copy | CURRENT |
| TR6 | `y = x;` | `x.[ro-any]`; `x.[wo-any]`; `x.g.[rw-any]` | `y.[any]` D; `y.[any]` D; `y.g.[any]` D | `y.[ro-any]`; `y.[wo-any]`; `y.g.[rw-any]` | a copy keeps the relation | CHANGED (`move_keeps`) |
| TR6' | `y.g = x;` | `x.[ro-any]`; `x.[wo-any]` | `y.g.[any]` D | `y.g.[ro-any]`; `y.g.[wo-any]` | as TR6: the whole value moves | CHANGED (`move_keeps`) |
| TR9 | `x.g = z;` | `x.*/excl` N | `x.*/(excl ∪ {g})` N | same | the keep `x.* → x.*/{g}` | CURRENT |
| TR7 | `x.g = z;`, every run | `x.[ro-any]` or `x.[wo-any]` | `x.[any]` D: an `[any]` fact has no exclusion slot, so the keep loses `{g}` (`ApOut.kt:29`; ap.md §7.4) | `x.[rw-any]` | `x.g` holds `z` (not `ro`); the old `x.g` reaches nothing (not `wo`) | CHANGED (`kill_not_ro`, `kill_not_wo`); no slot `x.[ro-any]/{g}` |
| TR14 | `y = x;` | `x.[ro-any]` | `y.[any]` D with `∅`: `normalize` runs after every step (`Reference.kt:378`) | `y.[ro-any]` D with `∅`: `normalize` keeps the kind | an `[any]` fact already has `∅` | CHANGED (`Reference.kt:378`) |
| CT1 | `b.f = c;` `// field limit 1` | `c.g.*/∅` N (`factExcl ⊆ premiseExcl`); or `c.g.*(markT)/∅` D, TAINT, restricted run | `b.f.g.*` cut to `b.f.[any]` D | `b.f.[wo-any]` | every premise location lands in `b.f.g`; `b.f.h` holds something else (not `ro`) | CHANGED (`cut_star_wo`, `cut_not_ro`) |
| CT2 | `b.f = c;` `// field limit 1` | `c.g.*/{h}` N (`factExcl ⊄ premiseExcl`); or a run-1 D STAR fact `c.g.*/∅` D | `b.f.[any]` D | `b.f.[rw-any]` | the premise location `x.h` reaches no part of `b.f` (not `wo`); `b.f.h` has no source (not `ro`) | CHANGED (`cut_star_exclusion_not_wo`, `cut_not_ro`) |
| CT3 | `b.f = c;` `// field limit 1` | `c.g.[ro-any]` | `b.f.[any]` D | `b.f.[rw-any]` | the cut adds parts with no source (not `ro`); an `ro` value claims no `wo` | CHANGED (`cut_not_ro`, `sub_read_not_wo`) |
| CT4 | `b.f = c;` `// field limit 1` | `c.g.[wo-any]` | `b.f.[any]` D | `b.f.[wo-any]` | the cut keeps every source | CHANGED (`cut_keeps_wo`) |
| CT5 | `b.f = c;` `// field limit 1` | `c.g.[rw-any]` | `b.f.[any]` D | `b.f.[rw-any]` | no claim | CHANGED |
| CT6 | `b.f = c;` `// field limit 1` | `c.g.$` N in a `$` start `x.$` (mark `*`) | `b.f.[any]` D | `b.f.[wo-any]` | the premise root lands in `b.f.g` (`wo`); `b.f.h` has no source (not `ro`) | CHANGED (`exact_start_wo`, `exact_start_not_ro`) |
| CT6x | `b.f = c;` `// field limit 1` | `c.g.$/{h}` N in the FLOW `$` start `x.$` (`x.h = w;` before) | `b.f.[any]` D | `b.f.[rw-any]` | the cut loses `{h}`: the start value of `x.h` reaches nothing, so after the NZ1 re-key `wo` would be false (NZE5); `b.f.h` has no source (not `ro`) | CHANGED (`cut_star_exclusion_not_wo`, `cut_not_ro`) |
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
| BR7 | restricted: `y.f = x;` | `y.*(markT)/excl` D (TAINT), `f ∉ excl` | `x.[any](markT)` D | `x.[ro-any](markT)` | as TR3 | CHANGED (`promotion_ro`) |
| BR7a | run 1: `y.f = x;` | `y.*/∅` D: a run-1 D STAR fact (DS3-DS5, as TR3a') | `x.[any]` D | `x.[rw-any]` | as TR3a' | CHANGED (`demand_star_read_not_ro`, `demand_star_read_not_wo`) |
| BR7c | `y.f = x;` | `y.*/excl` D, FLOW, restricted | `x.[any]` D | `x.[ro-any]` | as TR3c | CHANGED (`promotion_ro`) |
| CT8 | `c = b.f;` `// field limit 1` (reversed `c.* → b.f.*`) | `c.g.*/∅` N in the B start `d.*/∅`; or `c.g.$` N in the B start `d.$` (mark `*`) | `b.f.g.*` cut to `b.f.[any]` D | `b.f.[wo-any]` | every premise location comes from below `b.f` | CHANGED (`cut_star_wo`, `cut_not_ro`; `exact_start_wo`) |
| CT8x | `c = b.f;` `// field limit 1` (reversed `c.* → b.f.*`) | `c.g.$/{h}` N in the FLOW B start `d.$` | `b.f.[any]` D | `b.f.[rw-any]` | as CT6x, reversed | CHANGED |
| CT9 | `c = b.f;` `// field limit 1` | `c.g.*/{h}` N in the B start `d.*/∅` | `b.f.[any]` D | `b.f.[rw-any]` | the premise location `d.h` does not come from `b` | CHANGED (`cut_star_exclusion_not_wo`, `cut_not_ro`) |
| CT10 | `c = b.f;` `// field limit 1` | `c.g.[ro-any]`; `c.g.[wo-any]` | `b.f.[any]` D | `b.f.[rw-any]`; `b.f.[wo-any]` | as CT3, CT4 | CHANGED (as CT3, CT4) |

## 2. Calls: summary application

Blurb: a callee row applied to a caller fact at a call; the kind of the result is the maximal sound kind of the
composition. The key rule (§2.3) is the only NEW rule of summary application; the NEW C2 rules are in §4.

The read: a caller fact reads a row through the part of it that `satisfyingPart` (`Summary.kt:34-62`) selects for the
row premise.

* A `*`-mark must premise `x.p.[any-taint]/E'` reads `definiteMustPart` (`:42-52`, `:65-77`): a must leaf at or above
  `x.p`; above, its exclusion admits the next accessor of `p`; at `x.p`, its exclusion lies inside `E'`.
* Every other premise reads `insidePart` (`:120-140`): a may or must leaf above the premise path whose exclusion admits
  the next accessor; at the path, a may or must leaf (at an `[any]` or `[any-taint]` premise only with its exclusion
  inside the premise exclusion), a STAR leaf (at an `[any]` or `[any-taint]` premise only with `∅`), and a `$` leaf at a
  `$` premise. A STAR leaf above the premise path is read only by a saved record read in the other direction
  (`SAVED_OPPOSITE`, `allowStarInside` `:56`, `:58`, `:128`).
* Where the read takes the region below (`below` `:40`: a record read, run 1, or a restricted run with a `*`-mark or a
  STAR premise), it also reads `applicablePart` (`:95-118`): at the premise path the leaf that the premise tail
  selects (STAR: every leaf; `$`: a `$` leaf; `[any]`: a may or must leaf; `[any-taint]`: a may or must leaf whose
  exclusion contains the premise exclusion), and below the path (none for a `$` premise) the leaves under an accessor
  that the premise exclusion admits (a may or must premise: only the may and must leaves).
* A FLOW caller fact reads only a `*`-mark premise (`:55`). A TAINT part passes the premise mark (`markSubPart`
  `:79-84`): a `*` premise passes every mark (`MarkGate.kt:33`), a concrete mark the marks it covers (`coversAtom`,
  `MarkGate.kt:30-31`).

The read equals the reference `satisfies` (`Reference.kt:188-200`) on every small pattern (`read_sweep`), except:

| # | Case | `satisfies` | `satisfyingPart` | Lean |
| --- | --- | --- | --- | --- |
| RX1 | a restricted run; the caller STAR leaf `x.p.*(markT)/E`, `E ≠ ∅`, at the concrete must premise `x.p.[any-taint](markT)/E'`, `E ⊆ E'` | reads it | does not: `insidePart` takes a STAR leaf at an `[any-taint]` premise only with `∅` (`:135`), and `applicablePart` takes no STAR leaf there (`:106`) | `read_differs` |
| RX2 | a saved record read (`record` `:40`) of a concrete `[any]` or must premise: the caller `a.[any-taint](markT)/{g}` at `x.[any-taint](markT)/∅`, or `a.f.[any-taint](markT)/∅` below `x.[any-taint](markT)/∅` | does not read it | reads it (`applicablePart`); at a must premise the current read does not take it, so the record lane makes its result D (DS12, MD6) | `read_differs`, `ds12_md6` |

### 2.1 Call kind

```
callKind(callerFact, row) :=                       -- row src.*/rowExcl → dst.[rowKind]
  ro  if rowKind = ro and the caller fact covers Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ rowExcl                                 (cover_at)
      | a.*/callerExcl N above src, first(src − a) ∉ callerExcl  (record views only)  (cover_above)
      | a.[ro-any] at or above src                                                   (cover_may)
      | a.$/E of a FLOW $ start at src, read as a.*/E of the re-keyed start x.*/∅ (LX): E ⊆ rowExcl
                                                                          (cover_at; flow_dollar_call_ro)
  wo  if rowKind = wo and the caller fact maps Inst(premiseExcl) into Inst(rowExcl):
        a.*/callerExcl N at src, callerExcl ⊆ premiseExcl, rowExcl ⊆ premiseExcl       (into_at)
      | a.*/callerExcl N below src, callerExcl ⊆ premiseExcl  (read only if first ∉ rowExcl)  (into_below)
      | a.[wo-any] below src, or at src with rowExcl = ∅                              (call_wo, cut_keeps_wo)
      | a.$/E of a FLOW $ start, read as a.*/E of the re-keyed start x.*/∅ (premiseExcl = ∅; LX):
        E = ∅ and rowExcl = ∅ at src (into_at), or E = ∅ and first ∉ rowExcl below src (into_below)
      | a.$ of a TAINT $ start (instance Root) at src, or below src with first ∉ rowExcl  (exact_into)
  rw  otherwise
-- an N must added fact: the key rule (§2.3), or the D reply callerDst.[rw-any] (CA12)
-- a row with a STAR target src.*/E → dst.*/E': moveKind (below, "Moves")
```

`a.*/callerExcl N` stands for every STAR caller fact that keeps its identity claim (K.2): N, or D in a restricted run. A run-1 D STAR caller fact gives `rw`.

`a.$/E of a FLOW $ start`: NZ1 re-keys the start `x.$` to `x.*/∅` and keeps the kind, so the fact reads as `a.*/E` on
`Inst(∅)`: `ro` where `E ⊆ rowExcl` (CA18), `wo` where `E = ∅` (CA15, CA16); for `wo`, `E ≠ ∅` is a lost exclusion: `rw`
(CA19). `a.$ of a TAINT $ start`: a TAINT `$` start is not re-keyed; the fact holds the premise root, so its instance is
`Root` (as CT6), and a read below the root is not `ro` (CA18'). In a restricted run it reads a STAR row at or above it
(`applicablePart` `Summary.kt:104`, `:110`). A `$` fact of a STAR start holds one premise location: `rw` (CA17). CA20 is a
TAINT `$` caller fact of a TAINT `$` start.

A STAR added fact reads only callee premises at or above it; a deeper premise only in a saved record read in the other
direction (`SAVED_OPPOSITE`: `insidePart` `Summary.kt:128`; §2).

| # | Dir | Code | Caller fact | Callee row | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CA1 | F, B | `y = w(x);` | `x.*/∅` N at `a` | `a.*/∅ → ret.[ro-any]` D | `y.[any]` D | `y.[ro-any]` | the caller fact covers the row instance | CHANGED (`call_ro`, `cover_at`) |
| CA2 | F, B | `y = w(x);` | `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` D | `y.[any]` D | `y.[rw-any]` | `{g} ⊄ ∅`: a row that reads `g` gives `y` the value at `x.g`, which is not a premise location (not `ro`); an `ro` row claims no `wo`; with `f`: the loss Q5 | CHANGED (`c1_needs_cover`, `sub_read_not_wo`, `c1_lost_precision`) |
| CA3 | B | `y = w(x);` | `y.*/∅` N above the view premise `ret.f.*/∅` (`SAVED_OPPOSITE` reads it: `insidePart` `Summary.kt:128`) | F record `a.[any-taint]/∅ → ret.f.[any-taint]/∅` N (saved by R1), read through its view `ret.f.*/∅ → a.[wo-any]` D (RV1) | `x.[any]` D | `x.[rw-any]` | the premise locations of `y` outside `y.f` reach no location of `x` (not `wo`); a `wo` view claims no `ro` | CHANGED (`callKind`: no `wo` case above `src`) |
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
| CA15 | F, B | `y = w(x);` | `x.$/∅` N at `a`, a fact of the FLOW `$` start `p.$` (`x = p;` before) | `a.*/∅ → ret.f.[wo-any]` D (a cut, CT1) | `y.f.[any]` D | `y.f.[wo-any]` | read as `x.*/∅` of `p.*/∅` (NZ1): every `p.q` is at `a.q` and lands in the region of `y.f`; `y.f.h` holds something else (not `ro`) | CHANGED (`into_at`, `cut_not_ro`) |
| CA16 | F, B | `y = w(q);` | `q.f.$/∅` N below `a`, a fact of the FLOW `$` start `p.$` (`q.f = p;` before) | `a.*/∅ → ret.f.[wo-any]` D (as CA15); `f` is not in the row exclusion `∅` | `y.f.[any]` D | `y.f.[wo-any]` | read as `q.f.*/∅` (NZ1): every `p.q` is at `a.f.q`, an admitted location of the row instance, so it lands in the region of `y.f` | CHANGED (`into_below`) |
| CA19 | F, B | `y = w(x);` | `x.$/{h}` N at `a`, a fact of the FLOW `$` start `p.$` (`x = p; x.h = z;` before) | `a.*/∅ → ret.f.[wo-any]` D (as CA15) | `y.f.[any]` D | `y.f.[rw-any]` | the exclusion `{h}` is lost: the start value of `p.h` reaches nothing (LX) | CHANGED (`into_at` needs `{h} ⊆ ∅`) |
| CA17 | F, B | `y = w(x);` | `x.$(markT)` D at `a`, a fact of the STAR start `p.*(markT)` (a `$` fact of CL5) | `a.*(markT)/∅ → ret.f.[wo-any](markT)` D (CT1, TAINT) | `y.f.[any](markT)` D | `y.f.[rw-any](markT)` | the fact holds one premise location; the other premise locations reach nothing (not `wo`) | CHANGED (`exact_star_call_not_wo`, `cut_not_ro`) |
| CA18 | F, B | `y = w(x);` | `x.$/∅` N at `a`, a fact of the FLOW `$` start `p.$` (`x = p;` before) | `a.*/∅ → ret.[ro-any]` D (TR1 at `ret = a.f;`) | `y.[any]` D | `y.[ro-any]` | read as `x.*/∅` of `p.*/∅` (NZ1, LX): every `y·rest` comes from `p.f·rest`, a location of the re-keyed instance `Inst(∅)`; an `ro` row claims no `wo` | CHANGED (`flow_dollar_call_ro`; `sub_read_not_wo`) |
| CA18' | F, B | `y = w(x);` | `x.$(markT)` at `a`, a fact of the TAINT `$` start `p.$(markT)` (ES2; `x = p;` before) | `a.*(markT)/∅ → ret.[ro-any](markT)` D (TR3 at `ret = a.f;`) | `y.[any](markT)` D | `y.[rw-any](markT)` | no re-key, the instance is `Root`: `y` holds `p.f·rest`, not the root (not `ro`); an `ro` row claims no `wo` | CHANGED (`exact_call_not_ro`, `sub_read_not_wo`) |
| CA20 | F, B | `y = w(x);` | `x.$(markT)` at `a`, a fact of the TAINT `$` start `p.$(markT)` (ES2; `x = p;` before) | `a.*(markT)/∅ → ret.f.[wo-any](markT)` D (CT1, TAINT) | `y.f.[any](markT)` D | `y.f.[wo-any](markT)` | the root of `p` lands in the region of `y.f`; `y.f.h` holds something else (not `ro`) | CHANGED (`exact_into`, `exact_call_wo`, `cut_not_ro`) |

A kind is `rw` at a call only by `callKind`; a callee must start is not part of the meaning (R3-4).

Does not occur: an `ro` record view, so the `cover_above` case of `callKind` has no JVM instance.
Every view with an `[any]` result has the kind `wo`: it reads an N must record (`mustRecordReadView`
`Reference.kt:91-110`; RV1, RV2), and RV3 does not occur (§2.4). A STAR caller fact above a view premise gives `rw` (CA3).

#### Moves: a row with a STAR target (`moveKind`)

Blurb: an `[any]` caller fact also gives an `[any]` result through a row `src.*/E → dst.*/E'` with a STAR target, a move
of the premise object: `below` at the premise path (W6, `Reference.kt:283`) and at a field below it (`:280`; an
excluded field gives none, `:277`), `above` above it (`:308-309`). The row claims identity on `Inst(E ∪ E')`, so the
kind of the caller fact carries over where no excluded field cuts the region: the call form of TR6 and TR6'
(`move_keeps`). Round 35 (the fix X2 the user named); before it these results were `rw` (no case).

```
moveKind(callerFact, row) :=      -- row src.*/E → dst.*/E' that keeps its identity claim (K.2: N, or D in a restricted
                                  -- run); rowExcl := E ∪ E' (the edge exclusion, summaryEdge);
                                  -- the result is dst·rest.[any] D
  k    a.[k-any] at src·rest below src, first(rest) ∉ rowExcl (else no result)                 (move_keeps)
  k    a.[k-any] at src, rowExcl = ∅                                  (start_identity; ro: call_ro, cover_may; wo: call_wo)
  ro   a.[ro-any] above src, rowExcl = ∅                                                       (cover_may, call_ro)
  ro   a.*/callerExcl N above src, first(src − a) ∉ callerExcl, rowExcl = ∅; SAVED_OPPOSITE only (cover_above, call_ro)
  rw   otherwise: a run-1 D STAR row (no identity claim, K.2); rowExcl ≠ ∅ at or above src (a written field of dst
       holds another value: kill_not_ro; a source that reached an excluded field reaches nothing:
       cut_star_exclusion_not_wo); a wo caller fact above src (a part of a wo value: sub_read_not_wo)
callKind(callerFact, row) := moveKind(callerFact, row) for a row with a STAR target; the cases above otherwise
```

Examples, `y = w(x);` (F and B; `w(a)`, result `ret`); the caller fact comes from the start `p.*/∅` N unless stated:

| # | Callee `w` | Row | Caller fact | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| MV1 | `return a;` | `a.*/∅ → ret.*/∅` N | `x.[ro-any]` D at `a` (`x = p.f;`, TR1) | `y.[any]` D | `y.[ro-any]` | `y·q` is `x·q`, which comes from `p.f·q` | CHANGED (`start_identity`, `call_ro`, `cover_may`; `mv1_mv4`) |
| MV2 | `return a;` | as MV1 | `x.[wo-any]` D at `a` | `y.[any]` D | `y.[wo-any]` | every location that reached `x` reaches `y` | CHANGED (`start_identity`, `call_wo`; `mv1_mv4`) |
| MV3 | `return a;` | as MV1 | `x.f.[ro-any]` D below `a` | `y.f.[any]` D | `y.f.[ro-any]` | the region `y.f` is the region `x.f` | CHANGED (`move_keeps`; `mv1_mv4`) |
| MV4 | `ret = new O(); ret.h = a; return ret;` | `a.*/∅ → ret.h.*/∅` N | `x.[ro-any]` D at `a` | `y.h.[any]` D | `y.h.[ro-any]` | the object `x` moves below `h` | CHANGED (`start_identity`, `call_ro`; `mv1_mv4`) |
| MV5 | `a.g = c; return a;` | `a.*/∅ → ret.*/{g}` N | `x.[ro-any]` D or `x.[wo-any]` D at `a` | `y.[any]` D | `y.[rw-any]` | `y.g` holds `c` (not `ro`); what reached `x.g` reaches nothing (not `wo`) | CHANGED (`kill_not_ro`, `cut_star_exclusion_not_wo`; `mv5_mv7`) |
| MV6 | as MV5 | as MV5 | `x.g.[ro-any]` D below `a` | none: `g` is excluded (`Reference.kt:277`) | none | — | CURRENT (`mv5_mv7`) |
| MV7 | `return a.f;`, from the start `a.f.*/∅` (the entry `a.f.[any]`) | `a.f.*/∅ → ret.*/∅` N | `x.[ro-any]` D above `a.f`; `x.[wo-any]` D | `y.[any]` D | `y.[ro-any]`; `y.[rw-any]` | `y` is the part `x.f` of `x`: `ro` stays, `wo` does not | CHANGED (`cover_may`, `call_ro`; `sub_read_not_wo`; `mv5_mv7`) |
| MV8 | CA14b: `return a;` from the TAINT start `a.*(markT)/∅` D | `a.*(markT)/∅ → ret.*(markT)/∅` D | `x.[ro-any](markT)` D at `a` | `y.[any](markT)` D | restricted `y.[ro-any](markT)`; run 1 `y.[rw-any](markT)` | a TAINT D STAR row keeps its identity in a restricted run, not in run 1 (K.2) | CHANGED (as MV1; `mv8_mv9`) |
| MV9 | `return a.f;`: its B record `ret.*/∅ → a.f.*/∅` N, read in F through the reversed leaf (`SAVED_OPPOSITE`, `insidePart` `Summary.kt:128`; `revEdge`) | `a.f.*/∅ → ret.*/∅` N | `x.*/∅` N above `a.f` (`x = p;`) | `y.[any]` D (`above`: a STAR fact loses its correlation, `:308-309`) | `y.[ro-any]` | `y·q` is `x.f·q`, which is `p.f·q` (the identity `x.*/∅`) | CHANGED (`cover_above`, `call_ro`; `mv8_mv9`); occurrence not traced (as the `cover_above` case of `callKind`) |

Readers: the new `ro` results reach the key rule (§2.3) and, as pair kinds, ES1 and ES2 (§4); the new `wo` results
reach ES3. R0 holds: one result per application, the CURRENT shape. INV-M (§4.1) lists MV1, MV3, MV4, MV7-MV9.

### 2.2 D rows at a call

Blurb: a callee row in the D layer is applied with `edgeDemand` (`Summary.kt:150`). A FLOW (mark `*`) must or `$` fact
through a D edge becomes `[any]` D (LD1: `normalize` `Reference.kt:376-377`; engine `EdgeApplication.kt:90`, `:109-110`,
`:118`). A TAINT must fact keeps its tail and its exclusion in D (`EdgeApplication.kt:155`; K.2: a TAINT `[any-taint]` D
fact is a may fact, MD8) and gets no kind.

| Case | Where | Result kind |
| --- | --- | --- |
| FLOW D row, restricted run | target `[any]` (DS8; NZ-R1) | `callKind` (§2.1); no LD1 case |
| TAINT D row with a STAR target (a TAINT STAR start, DS1) | CA14-CA14c | a must caller fact: a must D fact, no kind (CA14, CA14'); an `[any]` caller fact: `moveKind` (§2.1) in a restricted run, `rw` in run 1 (CA14b) |
| B `$` start `y.$` through the reversed may edge `y.[any] → x.[any]` | BR9 (§3.2); BR8 does not occur | `rw` |

| # | Dir | Code | Caller fact | Callee row | After: OLD | After: NEW | Why | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CA14 | F | `r = w(x);`, `w` is `return a;` | `x.[any-taint](markT)/∅` N | `a.*(markT)/∅ → ret.*(markT)/∅` D, the row of the TAINT start `a.*(markT)` D | `r.[any-taint](markT)/∅` D | same: a must fact, no kind (MD8) | `below` keeps the must tail at a STAR target (`Reference.kt:284`, `EdgeApplication.kt:155`; LD1 is FLOW only); the D layer comes from the start (DS1). `x = o1`, every location of `o1` holds `markT` → `r = o1`: the must claim holds; nothing is confirmed from a D fact (K.2) | CURRENT (`ca14`) |
| CA14' | F | as CA14 | `x.[any-taint](markT)/{g}` N | as CA14 | restricted `r.[any-taint](markT)/{g}` D; run 1 `r.[any-taint](markT)/∅` D (the cover, DS4) | same, no kind | the exclusion moves with the object | CURRENT (`ca14`) |
| CA14b | F | as CA14 | `x.[ro-any](markT)` D at `a` (`x = p.f;` on the start `p.*(markT)/∅` D, TR3) | as CA14 | `r.[any](markT)` D | restricted `r.[ro-any](markT)` (`moveKind`, MV8); run 1 `r.[rw-any](markT)` | the D row keeps the identity in a restricted run (K.2): `r·q` is `x·q` | CHANGED (`start_identity`, `call_ro`; `ca14b_ca14c`) |
| CA14c | F | `r = w(x);`, `w` is `clean(a); return a;` `// rule: RemoveAllMarks(arg(0).f[*])` (CL10) | `x.[any-taint](markT)/∅` N | `a.*(markT)/∅ → ret.*(markT)/{f}` D and the residual `a.*(markT)/∅ → ret.f.[rw-any](markT)` D | `r.[any-taint](markT)/{f}` D and `r.f.[any](markT)` D | `r.[any-taint](markT)/{f}` D and `r.f.[rw-any](markT)` D | the cleaned part `r.f` keeps a may claim of `markT` through the `rw` residual row | CHANGED (the residual: `callKind`; `ca14b_ca14c`) |

### 2.3 The key rule

Blurb: the only NEW rule of summary application (F, restricted runs): an N must added fact that contains the premise instance of an `ro` row
gives the N fact `callerDst.[any-taint]/∅` instead of the D reply `callerDst.[any]`.

```
keyRule(addedFact, row) :=                                   -- summary application at a call, forward restricted run
  addedFact = a.actualPath.[any-taint]/actualExcl, layer N                -- actualPath: after the call maps a to x
  row       = x.starPath.*/premiseExcl → dst.[ro-any]                     -- a row of a STAR start, mark *
  the added fact reads the row                                            -- the read: satisfyingPart (§2)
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
| scope | forward restricted runs, FLOW rows; run 1 has no must starts (C2 runs after run 1), so a run-1 firing would always change the layer |
| engine sites | the added fact above the row premise: `EdgeApplication.kt:89-92`; at the row premise: `EdgeApplication.kt:117-128`; reference `concat` `Reference.kt:333-365` |

The Row cell gives the callee row; a start that another call site made is named there.

| # | Code (caller) | Added fact | Row | Condition | After: OLD | After: NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| K1 | `r = m(a);` | `a.[any-taint]/∅` N at `x` | `x.*/∅ → ret.[ro-any]` D | at, `∅ ⊆ ∅` | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`key_sound_at`, `key_produce_sound`) |
| K2 | `r = m(a);` | `a.[any-taint]/{g}` N at `x` | `x.*/∅ → ret.[ro-any]` D | at, `{g} ⊄ ∅` | `r.[any]` D | `r.[rw-any]` D | CHANGED (CA12, `e12_no_produce`; loss Q1) |
| K3 | `r = m2(a);` | `a.[any-taint]/{g}` N above `x.f` | `x.f.*/∅ → ret.[ro-any]` D; start `x.f.*/∅` exists (an added fact below the entry `x.[any]` at another call) | above, `f ∉ {g}` | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`key_sound_above`, `above_ignores_premise`) |
| K4 | `r = m2(a);` | `a.[any-taint]/{f}` N above `x.f` | `x.f.*/∅ → ret.[ro-any]` D (start `x.f.*/∅` exists, as K3) | `f ∈ {f}`: no read | none | none | CURRENT (`excluded_first_no_produce`) |
| K5 | `r = m(p);` | `p.f.[any-taint]/∅` N below `x` (reads by overlap) | `x.*/∅ → ret.[ro-any]` D; start `x.*/∅` exists (another call) | below: no | `r.[any]` D | `r.[rw-any]` D | CHANGED (CA12) |
| K6 | `r = m(a);` `// run 1` | `a.[any-taint]/∅` N; `a.*/∅` N | `x.*/∅ → ret.[ro-any]` D (run-1 policy start `x.*/∅` N) | run 1: not in scope (no must starts before C2) | `r.[any]` D | `r.[rw-any]` D (a must fact claims no `wo`); `r.[ro-any]` (`cover_at`, CA1) | CHANGED, no key rule |
| K7 | `r = m(a);` | `a.[any-taint](markT)/∅` D, TAINT (`normalize` keeps a concrete-mark must fact in D, `Reference.kt:375-380`; origins MD1-MD7, e.g. the KI2 result) | `x.*/∅ → ret.[ro-any]` D (the K1 row: FLOW, mark `*`) | D: no produce (the key rule needs N) | `r.[any](markT)` D | `r.[rw-any](markT)` D: the D reply of a must caller fact, as CA12 | CHANGED, no key rule (it needs an N added fact) |
| K8 | `r = m3(a);` | `a.[any-taint]/∅` N | `x.*/∅ → ret.f.[wo-any]` D (a cut, CT1) | not `ro` | `r.f.[any]` D | `r.f.[rw-any]` D | CHANGED (CA12) |
| K9 | `r = m(a);` | `a.[any-taint]/∅` N | `x.*/∅ → ret.[ro-any]` D restricted by the concrete-mark exit demand `ret.*(markT)/exitExcl` (§5): the kind is kept | at | `r.[any]` D | `r.[any-taint]/∅` N | NEW (`restrict_ro_kept`; the exit is not read) |
| K10 | `y = m(x);` | `x.*/∅` N; or `x.[wo-any]` (not a must added fact) | `x.*/∅ → ret.[ro-any]` D | not a must added fact | `y.[any]` D | `y.[ro-any]` (`cover_at`); `y.[rw-any]` (a `wo` caller under an `ro` row) | CHANGED, no key rule (§2.1) |
| K11 | `r = n(a);` | `a.[any-taint]/∅` N | `x.*/∅ → ret.*/∅` N | — | `r.[any-taint]/∅` N | same | CURRENT |
| K12 | `r = m(a);` | `a.[any-taint]/∅` N | the row of the must start `x.[any-taint]/∅ → ret.[any-taint]/∅` N | — | `r.[any-taint]/∅` N | same | CURRENT |
| K13 | `y = w(x);` `// B run` | `y.*/∅` N at `ret` (B has no `[any-taint]` added fact, `legalInitial`) | B row `ret.*/∅ → a.[ro-any]` D (BR1 in `w`) | no must added fact | `x.[any]` D | `x.[ro-any]` (`cover_at`) | CHANGED, no key rule (B has no must fact) |

The produced fact has `∅`: the row is `ro` on its whole region.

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
| CL10 | F, B | `clean(x);` `// rule: RemoveAllMarks(arg(0).f[*])` (TAINT; a path that ends in a field is S16, CL11) | `x.*(markT)/excl` D | `x.*(markT)/excl` D: the elements of `x.f` lose `markT`, no exclusion is added (`concPart` `Reference.kt:506`, `Clean.kt:202`) | `x.*(markT)/(excl ∪ {f})` D + residual `x.f.[rw-any](markT)` D: the FLOW rule `wholeFlowClean` (CL4); no residual when the cleaner is one accessor below; run 1: the cover then drops `{f}` (DS5) | the kept fact keeps the identity; the residual: elements cleaned (not `ro`), premise elements reach nothing (not `wo`) | CHANGED: fixes a CURRENT gap; DV5 (`taint_clean_kept_ro`; `kill_not_ro`, `kill_not_wo`) |
| CL11 | F, B | `clean(x);` `// rule: RemoveAllMarks(arg(0).f.g)` | `x.*/∅` N | the transfer lowers the rule (S16) to a read of `x.f.g`, a clean and a write-back; the keep `x.f.* → x.f.*/{g}` of the write-back, read from above, gives `x.*/{f}` N + `x.f.[any]` D | `x.f.[rw-any]` | `x.f.g` holds the cleaned value (not `ro`); the old `x.f.g` reaches no tainted location (not `wo`) | CHANGED (`promotion_edge_exclusion_not_ro`, `promotion_edge_exclusion_not_wo`) |
| CL12 | F, B | `clean(x);` `// rule: RemoveAllMarks(arg(0).f.g)` (S16, as CL11) | `x.$` N (mark `*`, a `$` start) | `x.$/{f}` N, `x.f.[any]` D (excluded identity keep, `isExcludedIdentityKeep` `Reference.kt:293`) | `x.f.[rw-any]` | the premise is the root of `x`; no location below `x.f` is connected to it | CHANGED (`empty_conn_rw`) |
| CL13 | F, run 1 | `clean(y);` `// rule: RemoveAllMarks(arg(0).f[*])` | `y.*/∅` N | `y.*/∅` D (the run-1 cover drops `{f}`, DS5) + residual `y.f.[any]` D | `y.*/∅` D + residual `y.f.[rw-any]` | the widening; a later read is TR3a' | CHANGED (residual as CL4) |

Does not occur: CL14, `cleanResRaw` `Reference.kt:459-462`: `:446-449` return first for every `*`-mark fact, and the
engine FLOW cleaner calls only `wholeFlowClean` (`Clean.kt:112`).

A FLOW fact with a selected-mark cleaner gets a mark exclusion (`*∖markT`) and keeps its tail (`cleanResRaw`
`Reference.kt:446-449`): no `[any]` is made. Sites: `strongKeep` `MicroEdge.kt:51-52`, `fieldCleanStep`
`MicroEdgeBuilder.kt:110`, `lowerCleaner` `JIRRuleForms.kt:615-623`, engine `writeKeep` `EdgeApplication.kt:78-80`, `:88`.

## 4. Initial emission (C2)

Blurb: C2 meets an added fact with a demand entry of the callee and gives the starts (ap.md §6.3,
`RestrictedInitialPolicy.emit` `:15-64`, `emitAdmissions` `:73-87`). It reads `forget` of the added fact. It reads
`forget` of the entry too, except at an `[ro-any]` entry (ES1, ES2) and below a `[wo-any]` entry (ES3), where it reads
`entryKind` (§7.3, PD5), and below a STAR entry, where it reads `entryExcl` (EE1, §4.5). It gives no FLOW form (NF1),
and the companion only at a FLOW entry (CP1, §4.3.1); the run-2 static carry gives the FLOW start of a static value
instead (SC, §7.4). A STAR added fact strictly above an entry gets the start at its own path (EA1); it reads no kind,
and the intersection admits it (IA1-IA4, §5.2). A FLOW `$` entry meets no `[any]` added fact in a run (INV-F$, §4.6).
One function for F and B: `emit` reads the direction only in
`legalInitial` (`:147`), and a B run has no `[any-taint]` start and no must added fact. An entry with a kind exists in F
runs (from a B row) and in B runs (from an F row). Lean: `ApSpec.AnyKindsEmission` (`admissionsNew`, `admissionsCur`).

```
entryKind(x.p.[any](mark)) := ⊔ pairKind of the pairs with this entry pattern         -- PD5; fixed during a run (K.4)
entryExcl(x.p.*(mark))     := ∩ entry exclusion of the pairs with this entry pattern,    -- PD1, PD5; fixed during a run
                              as the producer leaf made it                                 (§4.5)

emitNEW(entry = x.p.tail(markE), added = x.q.tail'(markA)) :=     -- markSub(markE, markA); the first case that applies
  x.q.*(boundMark)/∅                   EA1  tail' = */excl, q a strict prefix of p, excl admits first(p after q),
                                            tail ≠ [any-taint]                                              (§4.4)
  none                                 EE1  tail = */demandExcl, added below x.p, first(q after p) ∈ entryExcl     (§4.5)
  emitCURRENT(x.p.[any](markE), added) RT1  tail = */demandExcl, markE concrete, run > 2; inside demandExcl       (§4.7)
  emitCURRENT(x.p.*(markE), added)     ES2  tail = [ro-any], markE concrete, entryKind = ro, added at or above x.p
    = x.p.$(boundMark)
  none                                 ES2  tail = [ro-any], markE concrete, entryKind = ro, added below x.p   (§4.2)
  emitCURRENT(x.p.*, added) = x.p.$ N  ES1  tail = [ro-any], markE = *, entryKind = ro, added at or above x.p
  the companion x.p.$ N only           ES1  tail = [ro-any], markE = *, entryKind = ro, added below x.p         (§4.1)
  the primary only, no companion       ES3  tail = [wo-any], entryKind = wo, added below x.p                    (§4.3)
  the primary only, no companion       CP1  tail = [any], markE concrete, added below x.p                      (§4.3.1)
  emitAdmissionsCURRENT(forget(entry), forget(added)) without the FLOW form           NF1  otherwise
                                       -- [wo-any] at or above, [rw-any], a mixed entryKind (rw), x.p.*, x.p.$;
                                       -- emission_forget
-- emitCURRENT(x.p.*, ·), the start of a STAR entry: x.p.$(boundMark) at x.p for every added tail, and above x.p for
-- an [any] or [any-taint] added fact whose tail admits first(p after q) (`:37`, `:56`, `:60`)
```

Laws of the NEW starts (PROVED in Lean; `ApSpec.AnyKindsEmission` has one base and no layers, §11):

| # | Law | Statement | Lean |
| --- | --- | --- | --- |
| C2K | the C2 contract | for an added fact whose mark the entry admits (`markSub`), every location that the added fact and the entry region share lies in a start, or a `$` start at a moved entry serves it by object identity: at a FLOW STAR entry (CURRENT, `:37`; ap.md "an EXACT/FLOW/NORMAL identity at the demand prefix") and at a FLOW `[ro-any]` entry (ES1; moved by INV-M, served by NZ1, `dollar_serves_moved`). Exceptions: the locations strictly below a TAINT `[ro-any]` entry, which the FLOW side serves (ES2, E2-S2, §4.2.2), and one CURRENT cell: a FLOW STAR entry gives a start below it in run 2 only (`:43`). A concrete STAR entry needs no exception: it gives the starts of an `[any]` entry, which hold every shared location (RT1, §4.7). The cell `:22` (a FLOW `$` entry with an `[any]` added fact: none) would break it, and it does not occur in a run (INV-F$, §4.6). ap.md §6.3 states only the literal cover (B25) | `c2_contract_new` (`Exempt` holds `:22` and `:43`); RT1: `region_contract`, `region_inside`; VECTOR `c2_contract_current_gap`: CURRENT misses it for a STAR added fact above an entry (EA-S5) |
| EM1 | the starts grow with the kind | for every added fact and position, every location of a start of an `ro` or a `wo` entry lies in a start of the `rw` entry of the same pattern (locations only; the layer may be D): a pattern whose pairs join to `rw` (PD5) serves each pair, and a change `ro → rw` or `wo → rw` only adds starts | `em1`, `em1_join` |
| DK1 | a kind alone removes no location | every kind holds when every location is connected, so a start goes only where the starts that stay cover or serve each common location (C2K) and no route of the added fact is lost. `ro`: the root start serves the moved region (INV-M, ES-S3); TAINT: the FLOW pair serves the value flow (E2-S2, PO-E2-4, PO-E2-8), and the events that only a TAINT fact meets have their own demand edges (E2-S3, PO-E2-6). `wo`: the start at the first field end covers the added fact (E3-S1), and the companion never stands alone (E3-S2). `rw`: E3-S1 and E3-S2 alone would allow dropping the companion; EM1 keeps it at a FLOW entry, and CP1 drops it at a TAINT entry, where no pair of the entry stores its rows (CP-S2) and EM1 still holds (none ⊆ primary ⊆ primary) | `every_kind_allows_full_conn`, `c2_contract_new`, `em1` |
| DK2 | a narrower start only at an `ro` entry | `x.$` for `x.*/∅` or for a must start (ES1b-ES1e, ES2b-ES2e); never `x.*/{g}` or `x.f.*/∅`. A `$` start leaves out no location of a moved region (ES-S3, PO-E2-3) | `dollar_serves_moved` |
| DK3 | no new location without EA1 | every location of a NEW start other than an EA1 start lies in a CURRENT start of the same added fact and entry; EA1 gives a start only where CURRENT gives none (DV-A) | `new_covered_by_current`, `ea1_current_none` |
| DK4 | a start fact has no kind | a start fact is its own premise (identity); the pair kind is a claim about the producer flows, not about the start | `start_identity` |
| RD1 | the caller reads its starts | the added fact reads every NEW start (the read, §2: a STAR or `$` caller fact reads premises at or above it, a MAY or MUST caller fact every premise on its path; a must start comes only from a must added fact, so RX1 does not occur) | `emit_new_readable`; VECTOR `entry_start_unreadable` |
| IM1 | C5 admits its starts | every NEW start has the mark of its entry (a group mark: the bound mark, EX4), since CP1 gives the mark-`*` companion only to a FLOW entry; and every NEW start is in the NEW C5 image (§5.2). Without CP1 a TAINT entry has the companion, which is in no image of that entry (`renderedMark`); its rows reach C5 re-keyed (NZ1) as `x.p.*/∅ → …`, which CURRENT admits under the TAINT entry by the FLOW-form clause (`:123-126`) and NF1 does not (§4.3.1) | `emit_in_image_new`, `new_start_mark`, `emit_in_image_new_all`; vectors `companion_taint_not_in_image`, `nf1_companion_not_in_image`; `cp1_taint_only` |

Cells. **Bold** marks a changed start; each changed cell names its rule.

Matrix at equal paths, FLOW demand entries (mark `*`; VERIFIED for CURRENT, `:30-39`). The added fact has any mark
(`markSub(*, m)`); the start has mark `*` (`boundMark`). Cells: CURRENT start → NEW start. The three kind columns replace
the CURRENT column `x.[any]`. The `x.[ro-any]` column is ES1; the other columns are CURRENT.

| Added fact ↓ \ demand entry → | `x.$` | `x.[ro-any]` (ES1) | `x.[wo-any]` | `x.[rw-any]` | `x.*/demandExcl` |
| --- | --- | --- | --- | --- | --- |
| `a.$` (N or D) | `x.$` | `x.$` (ES1a) | `x.$` | `x.$` | `x.$` |
| `a.*/excl` (N or D) | `x.$` | `x.*/∅` N → **`x.$` N** (ES1b) | `x.*/∅` | `x.*/∅` | `x.$` |
| `a.[ro-any]`, `a.[wo-any]`, `a.[rw-any]` (D) | none (`:22`); does not occur (INV-F$, §4.6) | `x.*/∅` N → **`x.$` N** (ES1c) | `x.*/∅` | `x.*/∅` | `x.$` |
| `a.[any-taint]/excl` (F) | `x.$` | must start `x.[any-taint]/excl` → **`x.$` N** (ES1d) | must start `x.[any-taint]/excl` | must start `x.[any-taint]/excl` | `x.$` |

Matrix at equal paths, TAINT demand entries (mark `markT`; an added fact whose mark `markSub` admits; VERIFIED for
CURRENT, `:30-39`, `emitAdmissions` `:73-87`, layers `admissionLayer` `AdmittedInitial.kt:25-30`). The
`x.[ro-any](markT)` column is ES2; the other columns are CURRENT. "Layer of the added fact": N for
an N added fact, D for a D one.

| Added fact ↓ \ demand entry → | `x.$(markT)` | `x.[ro-any](markT)` (ES2) | `x.[wo-any](markT)` | `x.[rw-any](markT)` | `x.*(markT)/demandExcl` |
| --- | --- | --- | --- | --- | --- |
| `a.$(markT)` (N or D) | `x.$(markT)`, layer of the added fact | `x.$(markT)`, layer of the added fact (ES2a) | `x.$(markT)` | `x.$(markT)` | `x.$(markT)` |
| `a.*(markT)/excl` | `x.$(markT)`, layer of the added fact | `x.*(markT)/∅` D and its FLOW form `x.*/∅` N → **`x.$(markT)`, layer of the added fact** (ES2b) | `x.*(markT)/∅` D and `x.*/∅` N → **`x.*(markT)/∅` D** (NF1) | `x.*(markT)/∅` D and `x.*/∅` N → **`x.*(markT)/∅` D** (NF1) | `x.$(markT)`, layer of the added fact → **`x.*(markT)/demandExcl` D** (RT1) |
| `a.[ro-any](markT)`, `a.[wo-any](markT)`, `a.[rw-any](markT)` (D) | `x.$(markT)` D (`:22` is for mark `*` only; D: an `[any]` added fact gives a D `$` start) | `x.*(markT)/∅` D and `x.*/∅` N → **`x.$(markT)` D** (ES2c) | `x.*(markT)/∅` D and `x.*/∅` N → **`x.*(markT)/∅` D** (NF1) | `x.*(markT)/∅` D and `x.*/∅` N → **`x.*(markT)/∅` D** (NF1) | `x.$(markT)` D → **`x.*(markT)/demandExcl` D** (RT1) |
| `a.[any-taint](markT)/excl` (F) | `x.$(markT)`, layer of the added fact | must start `x.[any-taint](markT)/excl` → **`x.$(markT)`, layer of the added fact** (ES2d; the must result: §4.2.1) | must start `x.[any-taint](markT)/excl` | must start `x.[any-taint](markT)/excl` | `x.$(markT)`, layer of the added fact → **must start `x.[any-taint](markT)/(excl ∪ demandExcl)`** (RT1) |

Other positions, FLOW demand entries (mark `*`):

| Position | Demand `x.p.[ro-any]` (ES1) | Demand `x.p.[wo-any]` (ES3) | Demand `x.p.[rw-any]` | Demand `x.p.*/demandExcl` | Demand `x.p.$` |
| --- | --- | --- | --- | --- | --- |
| above: added fact at `x`, tail `[any]` or `[any-taint]` that admits `first(p)` (`:53-61`) | `[any]`: `x.p.*/∅` → **`x.p.$` N**; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` → **`x.p.$` N** (ES1e) | `[any]`: `x.p.*/∅`; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` | `[any]`: `x.p.*/∅`; `[any-taint]/excl`: must start `x.p.[any-taint]/∅` | `x.p.$` | `[any]`: none (`:22`); does not occur (INV-F$, §4.6); `[any-taint]/excl`: `x.p.$` |
| above: added fact at `x`, tail `*/excl` that admits `first(p)` (EA1, §4.4) | none → **`x.*/∅` N** (EA1a) | none → **`x.*/∅` N** | none → **`x.*/∅` N** | none → **`x.*/∅` N** (EA1c) | none → **`x.*/∅` N** (EA1c) |
| above: added tail `$` (EA1e), or `*/excl` with `first(p) ∈ excl` (EA1d) | none | none | none | none | none |
| below: added fact at `x.p.q` (`:40-51`) | `x.p.f.*/∅` at the first field end (`firstFieldEnd`; a FLOW entry binds mark `*`, so the start is never `$` here) and the companion `x.p.$` N (`:80-84`) → **the companion `x.p.$` N only** (ES1f) | `x.p.f.*/∅` at the first field end and the companion `x.p.$` N → **`x.p.f.*/∅` only** (ES3a) | `x.p.f.*/∅` at the first field end and the companion `x.p.$` N | run 2 only: `x.p.*/∅` (`:17` drops the entry exclusion) → **none through a field of `entryExcl`**, else `x.p.*/∅` (EE1); later runs: none | none |
| another base, apart | none | none | none | none | none |

A FLOW `$` entry meets no `[any]` added fact in a run (INV-F$, §4.6): the cells "none (`:22`)" give the value of `emit`.

Other positions, TAINT demand entries (mark `markT`):

| Position | Demand `x.p.[ro-any](markT)` (ES2) | Demand `x.p.[wo-any](markT)` (ES3) | Demand `x.p.[rw-any](markT)` | Demand `x.p.*(markT)/demandExcl` | Demand `x.p.$(markT)` |
| --- | --- | --- | --- | --- | --- |
| above: added fact at `x`, tail `[any]` or `[any-taint]` that admits `first(p)` (`:53-61`) | `[any](markT)` D: `x.p.*(markT)/∅` D and its FLOW form `x.p.*/∅` N → **`x.p.$(markT)` D** (ES2e); `[any-taint](markT)/excl`: must start `x.p.[any-taint](markT)/∅` → **`x.p.$(markT)`, layer of the added fact** (ES2d) | `[any](markT)` D: `x.p.*(markT)/∅` D and `x.p.*/∅` N → **`x.p.*(markT)/∅` D** (NF1); `[any-taint](markT)/excl`: must start `x.p.[any-taint](markT)/∅` | as `[wo-any](markT)` | `x.p.$(markT)` → **`[any]`: `x.p.*(markT)/demandExcl` D; `[any-taint]/excl`: must start `x.p.[any-taint](markT)/demandExcl`** (RT1) | `x.p.$(markT)` |
| above: added fact at `x`, tail `*(markT)/excl` that admits `first(p)` (EA1, §4.4) | none → **`x.*(markT)/∅` D** (EA1b) | none → **`x.*(markT)/∅` D** | none → **`x.*(markT)/∅` D** | none → **`x.*(markT)/∅` D** (EA1c) | none → **`x.*(markT)/∅` D** (EA1c) |
| above: added tail `$` (EA1e), or `*/excl` with `first(p) ∈ excl` (EA1d), or the mark `*` (EA1f) | none | none | none | none | none |
| below: added fact at `x.p.q` (`:40-51`) | `x.p.f.*(markT)/∅` D at the first field end and its FLOW form `x.p.f.*/∅` N, or `x.p.f.$(markT)` (a `$` added fact whose path ends there); the companion `x.p.$` N → **none** (ES2f) | `x.p.f.*(markT)/∅` D and its FLOW form `x.p.f.*/∅` N, or `x.p.f.$(markT)`; the companion `x.p.$` N → **`x.p.f.*(markT)/∅` D, or `x.p.f.$(markT)`; no companion** (ES3b, ES3c, NF1) | `x.p.f.*(markT)/∅` D and its FLOW form `x.p.f.*/∅` N, or `x.p.f.$(markT)`; the companion `x.p.$` N → **`x.p.f.*(markT)/∅` D, or `x.p.f.$(markT)`; no companion** (NF1, CP1) | run 2 only: `x.p.*(markT)/demandExcl` D and its FLOW form `x.p.*/demandExcl` N → **`x.p.*(markT)/demandExcl` D** (NF1); through a field of `demandExcl`: none (CURRENT; EE1 the same); later runs: none → **as `[any]`: `x.p.f.*(markT)/∅` D, or `x.p.f.$(markT)`** (RT1) | none |
| another base, apart | none | none | none | none | none |

A demand entry with a concrete mark emits the bound mark (`boundMark`). A start is a premise: it has no kind.

NF1 (NEW): C2 gives no FLOW form. CURRENT: next to a concrete-mark STAR start C2 also emits its FLOW form `x.*` N
(`RestrictedInitialPolicy.kt:77-79`), and `canStoreInitial` admits it under the TAINT entry (`:123-126`). NEW:
`emitAdmissions` returns the primary and, at a FLOW entry, the companion (CP1, §4.3.1), and `canStoreInitial` has no
FLOW-form clause: a FLOW start is admitted only under a FLOW entry. In the matrices a cell "`X` D and `Y` N → **`X` D** (NF1)" shows it.

```
emitAdmissionsNEW(demand, actual, layer) := { primary } ∪ { x.p.$ N  if demand = x.p.[any] with the mark *,   -- CP1
                                                                     and actual is strictly below x.p }
canStoreInitial, NF1 part              := validDemand(entry) ∧ primaryImage(start)   -- :113-122; IA1 adds aboveImage (§5.2)
```

| # | What the FLOW form did | NEW | Status |
| --- | --- | --- | --- |
| NF1a | its locations | the primary has the same locations (the FLOW form is the primary with mark `*`, `:78`), so the C2 contract holds | VERIFIED (code read) |
| NF1b | the N FLOW records of a static D added fact in backward run 2 (E19, E20: SC-C1) | the C2 static carry with the mark `*` gives the FLOW start (SC1, §7.4) | MEASURED: E19, E20 |
| NF1c | an N result for an N added fact below the entry at the same call | the D result of the primary; an N result when a deeper demand of a later run gives an EXACT or MUST start | MEASURED: no report change on the probe tests and the gate projects; INFERENCE in general |
| NF1d | an NZ4 input: its rows at a TAINT `$` exit (NZE6) | none: no FLOW row of a restricted run meets a `$` exit (NZ-R1; the static carry exit is STAR, SC-C3) | VERIFIED (code read) |
| NF1e | LJ4: its FLOW row removes the TAINT `[any]` leaves that it covers (§6) | LJ4 acts only where a FLOW start of the same path runs (a FLOW pair, the static carry) | VERIFIED (code read); the effect on work: G1 (§10.1) |
| NF1f | PO-E2-4: "a TAINT STAR start has its FLOW form" (ES2) | the FLOW start that covers the TAINT start (§4.2.2); for a TAINT pair without a FLOW cover (E2V1) EA1 gives the same added fact the FLOW start at its own path (§4.4) | the cover step PROVED (`taint_added_flow_cover`); the FLOW leaf under each TAINT `ro` leaf: INFERENCE (PO4-2, B24); E2V1: MEASURED (proto) |

Cases the tables do not show (CURRENT; the NEW rules do not change them):

| # | Case | Start | Code |
| --- | --- | --- | --- |
| EX1 | the demand entry is over the field limit; an added fact over the field limit | the entry: none; the added fact: C2 cuts it at the field limit first (`limit`, `emitRestrictedInitials` `RestrictedInitialEmission.kt:16`) and emits for each cut leaf: a leaf deeper than the limit is `[any]` D at the limit. Field limit 1, `x.f.g.*/∅` N, cut to `x.f.[any]` D: at `x.[rw-any]` `x.f.*/∅` N and the companion `x.$` N; at `x.[ro-any]` `x.$` N (ES1); at `x.[wo-any]` `x.f.*/∅` N (ES3) | `fitsBudget` `:20` (the entry; a cut fact fits); `c2_cut_carry` |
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
| S1 | F, run 1 | `v = C.f;` | the run-1 mark request for `C.f` meets `static.C.f.[any-taint](markT)` (another method wrote a source value to `C.f`) | start `static.C.f.[any](markT)` D (`startFact` `Reference.kt:389`; `answer` `:535-537`, `ReferenceRequests.kt:28`) | `static.C.f.[ro-any]` | the fact is its own premise | CHANGED (`start_identity`) |
| W3 | run 1 | `v = C.f;` | the static start `static.C.f.*/∅` (`canonicalAdmission` `AdmittedInitial.kt:33-37`: a static base is D in run 1) | `static.C.f.*/∅` D | same | no widening; a read below is still `rw` in run 1 (DS4 cannot be told apart) | CURRENT |
| W3' | run 1, mark mode GROUP | `r = m(a);` | the start `x.*(markT)/∅` (the same site: a concrete mark in GROUP mode is D in run 1) | `x.*(markT)/∅` D | same | as W3 | CURRENT |
| W8 | restricted | `r = m(a);` | added fact `a.*/{g}` at the entry `x.[any]` | start `x.*/∅` | same | kinds are relative to `∅`; the call reads the caller exclusion (CA2) | CURRENT |

No B form of S1 was found: C2 turns every `[any]` demand entry into a STAR start (CURRENT; at an `[ro-any]` entry ES2 and ES1 give a `$` start, which is no `[any]` fact either).

### 4.1 A `$` start at an `[ro-any]` entry (ES1)

Blurb: at an `x.[ro-any]` entry the consumer run analyzes the callee with a `$` start, and NZ1 normalizes the summary
to `*`. CURRENT already gives a STAR entry a `$` start (`emit` `RestrictedInitialPolicy.kt:39` at, `:56` above: `Tail.STAR, Tail.EXACT ->
result(p, Tail.EXACT)`). ES1 gives a FLOW `[ro-any]` entry the start of a STAR entry. A `$` start tracks the root of the
entry; NZ1 (§5.1) extends its rows by object identity, so it serves every location of a MOVED region. Sound: not from
the K.1 meaning of `ro` alone (ES-S1), but for every `ro` that the rules of §1-§3 make (ES-S2), with one gap that a STAR
entry has too (ES-S5).

```
moved(leaf) := every flow of every derivation of the leaf is the flow of its root, extended by the location below the
               root; no flow enters a written first accessor                        -- Moved; dollar_serves_moved
```

Why it can be sound (ES-S2, ES-S4 and ES-S5 are not proved):

| # | Step | Content | Label |
| --- | --- | --- | --- |
| ES-S1 | the K.1 meaning is not enough | `ro` says that every location is connected, not how. After `ret.q = c;` with `ret` = `j.s` and `c` = `j.r`, every location of `ret` is connected to `j`, but the `$` start serves `ret·rest ← j.s·rest` only and misses `ret.q ← j.r` | VECTOR `ro_not_moved_vector` |
| ES-S2 | INV-M: every `ro` leaf that §1-§3 make has moved derivations only | table INV-M; a write below an `ro` fact gives `rw` (TR7, BR6), so the rules never give ES-S1 an `ro` leaf | PROVED for the read below a STAR fact (`read_star_moved`) and the join (`moved_join`); INFERENCE for the other rows |
| ES-S3 | a `$` start serves every flow of a moved leaf | object identity: NZ1 makes the row `x.$ → y.$/E` the row `x.*/∅ → y.*/E` | PROVED `dollar_serves_moved` |
| ES-S4 | a flow below `x` that is not moved belongs to another leaf | a write below makes a separate leaf (`ret.q.[…]` or `ret.q.*`) (TR7); under an `ro` leaf it stays a row of its own (Q-B, §6; round 39: the cover lift made the covering leaf `rw`); the separate leaf has its own pair (D) or is an N row (HS1 hands off no N row) | INFERENCE |
| ES-S5 | a consumer flow below `x` that no producer leaf has (the producer misses a derivation of the consumer) | the CURRENT STAR start re-derives it, the `$` start does not. Example shape: RF1 (a must record keeps one path, MR1). CURRENT has the same gap at a STAR entry | GAP (B23) |

INV-M, every site of §1-§3 that gives `[ro-any]` (read only; §1-§3 do not change):

| Rows | Derivation of the `ro` leaf | Moved | Label |
| --- | --- | --- | --- |
| TR1, TR3, TR3c | `y = x.f;` below a STAR fact: `y` is the object at `premisePath·f` | yes | PROVED `read_star_moved` |
| TR4 | `y = x.f;` below an `ro` fact: a part of a moved object | yes | INFERENCE |
| TR6, TR6', TR14, BR4, BR4' | moves: the same flows | yes | `move_keeps` |
| BR1, BR7, BR7c | B `y.f = x;`: the object `x` moves into `y.f` | yes | INFERENCE |
| BR5 | B `y.f = x;` below an `ro` fact | yes | INFERENCE |
| CA1, CA4, CA14b (restricted), CA18, K6, K10, K13 | a moved callee leaf on a STAR or moved caller fact (CA18: the FLOW `$` fact read as a STAR fact, LX) | yes, by induction over the call depth | INFERENCE |
| MV1, MV3, MV4, MV7, MV8 (§2.1) | the move of a moved caller leaf through a STAR-target row | yes | `move_keeps` |
| MV9 | the part `x.f` of an identity | yes | `read_star_moved` |
| S1 | the start fact: its own premise | yes | `start_identity` |
| the store join (K.4), PD1 | two moved derivations | yes | PROVED `moved_join` |
| restriction above the exit (§5, `ro → ro`) | a part of a moved region | yes | INFERENCE |
| HN2, HN5 (`ro` kept, a wider exit) | the same flows | yes | INFERENCE |
| a same-direction must record read as a row (§2.4) | the one path that the record keeps (MR1) | that path: yes; other paths: ES-S5 | INFERENCE, not traced (B23) |
| TR7, BR6 (writes); CT3, CT10 (cuts); CA2, CA5, CA6, CA10, CA12; DC7; HN1, HN3 | — | not `ro`: `rw` | — |

Examples (the consumer statement is one call; values for one path):

| # | Producer row of `m` (dir); pair | Consumer: statement, added fact | CURRENT start → consumer row | ES1 start → consumer row | Values |
| --- | --- | --- | --- | --- | --- |
| ESE1 | `x.*/∅ → ret.[ro-any]` D (F; TR1 at `ret = x.f;`); (`ret.[ro-any]`, `x.*/∅`) | B: `r = m(a);`, `r.*/∅` N | `ret.*/∅` N → `ret.*/∅ → x.f.*/∅` N (BR3) | `ret.$` N → `ret.$ → x.f.$` → NZ1: `ret.*/∅ → x.f.*/∅` N, the same row | `a = o1`, `o1.f = o2` → `r = o2`: `r·rest` is `a.f·rest` |
| ESE2 | `ret.*/∅ → x.[ro-any]` D (B; BR1 at `ret.f = x;`); (`x.[ro-any]`, `ret.*/∅`) | F: `r = m(a);`, `a.*/∅` N | `x.*/∅` N → `x.*/∅ → ret.f.*/∅` N | `x.$` N → `x.$ → ret.f.$` → NZ1: `x.*/∅ → ret.f.*/∅` N, the same row | `a = o1` → `r.f = o1` |
| ESE3 | `x.*/∅ → ret.[rw-any]` D (F; TR7 at `ret.q = c;` with `ret.[ro-any]`, `c.*/∅` from `x.r`); (`ret.[rw-any]`, `x.*/∅`) | B: `r = m(a);`, `r.*/∅` N | `ret.*/∅` N | `ret.*/∅` N (an `rw` entry: CURRENT) | `ret = o2` (`a.s`), `o2.q = v` (`a.r`): a `$` start would miss `r.q ← a.r` (ES-S1) |
| ESE4 | two pairs of one entry: (`ret.[ro-any]`, `x.*/∅`) and (`ret.[rw-any]`, `z.*/∅`) | B: `r = m(a, b);`, `r.*/∅` N | `ret.*/∅` N | `ret.*/∅` N: `entryKind = ro ⊔ rw = rw` | — |
| ESE5 | `ret.*/∅ → x.[ro-any]` D (B), made through a must record of `w` that keeps the path `ret = x;` only; `w` has also the path `ret = x; ret.g = x.h;` (MR1) | F: `r = m(a);`, `a.*/∅` N | `x.*/∅` N: serves `a.h → r.g` | `x.$` N: serves `a·rest → r·rest` only | ES-S5; INFERENCE: whether a same-direction record gives an `ro` leaf is not traced (B23) |

Does not occur in ES1: a concrete-mark entry. A TAINT `$` start is not re-keyed by NZ1 (FLOW only, NZE8), so ES-S3 does
not hold for it as written. A TAINT `[ro-any]` entry has its own rule, ES2 (§4.2): the FLOW side carries its value flow.

At an `ro` entry a must added fact gets the `$` start and reads the STAR rows that NZ1 makes (K12; ES1d). `wo` and
`rw` claim no moved region, so those entries keep the CURRENT starts.

Dependencies and conflicts:

| # | Item | Content |
| --- | --- | --- |
| ESD1 | NZ1 (the kind is kept) | ES-S3 reads the NZ1 re-key of the `$` premise; a cut under a `$` premise gives `wo` (NZE4) or, with a lost exclusion, `rw` (NZE5, CT6x) |
| ESD2 | the C2 entry index (PD5) | CURRENT keeps no kind there; ES1, ES2 and ES3 read `entryKind`: the index keeps it |
| ESD3 | R0 | ES1 changes starts, not kinds: a consumer run has fewer facts (no reads below the start). Results can change only through ES-S5. Needs a gate before it lands (reports equal; the analysis tests) |
| ESD4 | the key rule (§2.3) | not changed: at an `ro` entry the must added fact reads STAR rows (ES1d), so the key rule fires there only on `[ro-any]` rows that the consumer run makes below its `$` start |

### 4.2 A TAINT `[ro-any]` entry (ES2)

Blurb: an `[ro-any]` producer leaf only read the entry region and missed no write, so a TAINT demand needs only the `$`
start at the entry; a flow below the entry has its own FLOW demand or FLOW summary record (E2-S1-E2-S3). ES2 gives a
TAINT `[ro-any]` entry one start, the `$` start at the entry, and only for an added fact at or above the entry; the FLOW
side serves the value flow below it. The rule holds in both directions (K.3). Without the FLOW form the FLOW side exists
for every TAINT pair whose producer start is covered (§4.2.2), and EA1 covers the pairs that a TAINT-only edge makes
(E2V1, §4.4), so ES2 takes no extra condition. The CURRENT starts of the examples include the FLOW form `….*/∅` N;
NF1 removes it.

Argument (the proof obligations below make each step exact):

| # | Step | Content |
| --- | --- | --- |
| E2-S1 | only reads, no missed writes | the producer `ro` leaf is moved (INV-M): the run only read the region below the entry. A write into it gives `rw` (TR7, BR6; a write through an alias has its own edge), and a separate leaf below stays a row of its own with its own pair and starts (Q-B, §6; ES-S4; round 39: the cover lift made the covering leaf `rw`). So every flow of this leaf below the entry is the flow of the root extended by the location (`dollar_serves_moved`), and a start below the entry is needed only for a written value, which `ro` excludes; the pair of the separate leaf serves its flow |
| E2-S2 | the value flow is on the FLOW side | the TAINT added fact reads FLOW rows (the read, §2: a `*` premise passes every mark, `markSubPart` `Summary.kt:79-84`, `MarkGate.kt:33`). The producer flow below the entry exists for the FLOW start that covers the producer TAINT start (§4.2.2): as a FLOW D leaf it gives a FLOW pair at the entry path or above, which the same added fact meets (ES1 for `ro`, ES3 for `wo`, CURRENT for `rw`; EM1); as a FLOW N leaf it crosses as a FLOW summary record |
| E2-S3 | events that only a TAINT fact meets | a sink, an `IsMarked` condition or a mark conversion that reads below the entry is a read: it emits its own demand edges (target pairs DC14, reversed conjunctions DS10, seed pairs DC12), which keep their own starts |

Proof obligations:

| # | Obligation | Status | Discharge |
| --- | --- | --- | --- |
| PO-E2-1 | every TAINT `[ro-any]` leaf that §1-§3 make is moved (INV-M) | PROVED for the read below a STAR fact (`read_star_moved`) and the join (`moved_join`); INFERENCE for the other rows | B22: a moved-leaf invariant for the step machine (Lean §6) |
| PO-E2-2 | a write through an alias has its own edge, so the rules see it (TR7, BR6: `rw`) | ASSUMED (user) | name the edge and its rows in §1 (a read of the engine alias code) |
| PO-E2-3 | on a moved region the root start serves every flow below the entry | PROVED `dollar_serves_moved` (relation level) | — |
| PO-E2-4 | FLOW side: for every TAINT `[ro-any]` pair there is a FLOW pair at the entry path or above, or a FLOW summary record, for the same flow. A must start gives no TAINT `ro` pair (the FLOW STAR N row of the callee gives an N must leaf at the same path through K12, and HZ1 drops the D leaf: `crossLayerRemaining` `CrossLayerCover.kt`, VERIFIED; the K12 step INFERENCE); the run-1 static start S1 has the FLOW STAR entry of W3 in run 2 (ASSUMED); a TAINT `$` start gives no `ro` leaf (INFERENCE). A TAINT STAR start: the induction of §4.2.2 | the cover step at every position: PROVED (`taint_added_flow_cover`, `ea1_covers_taint_star`); the FLOW leaf under each TAINT `ro` leaf (PO4-2): INFERENCE; false at E2V1 without EA1; E2V1 with EA1: MEASURED (proto) | B24 (PO4-2) |
| PO-E2-5 | the FLOW summary records: an N FLOW row of the producer crosses to the consumer as a record that the TAINT added fact reads | INFERENCE (termination design F70: "complete edges cross as records") | read the record save (R1) and the record read for FLOW rows (§2.4) |
| PO-E2-6 | events that only a TAINT fact meets emit their own demand edges (E2-S3) | ASSUMED (user) | trace one sink and one conversion below an `ro` entry on a proto branch |
| PO-E2-7 | one C2 start serves every pair of an entry pattern: ES2 applies only where `entryKind = ro` (ES3 only where it is `wo`) | the C2 entry index keeps `entryKind` (ESD2, PD5); it is fixed during a run (K.4, VK1-VK4, VERIFIED) | — |
| PO-E2-8 | a must added fact keeps its must result (ES2d, ES2f): the TAINT `$` row gives only its own target (§4.2.1 MP4); the must result below the target comes from the FLOW pair of PO-E2-4, which the same must fact meets: K12 on the NZ1 STAR row of ES1d, ES1e, ES1f, or the CURRENT FLOW must start without ES1 | VERIFIED code path for a given FLOW pair (§4.2.1 MA1-MA6); the FLOW pair: PO-E2-4 | the PO-E2-4 check, extended: count the must added facts at a TAINT `ro` entry that meet no FLOW entry at or above it (expect 0) |

Examples (the consumer statement is one call; values for one path):

| # | Producer row of `m`; pairs | Consumer: statement, added fact | CURRENT starts | ES2 starts; what serves the flow | Values |
| --- | --- | --- | --- | --- | --- |
| ES2E1 | F: `x.*(markT)/∅ → ret.[ro-any](markT)` D and its FLOW form `x.*/∅ → ret.[ro-any]` D (TR3 and TR1 at `ret = x.f;`); the TAINT pair and the FLOW pair at `ret` | B: `r = m(a);`, `r.g.*(markT)/∅` D (ES2f) | `ret.g.*(markT)/∅` D, `ret.g.*/∅` N, `ret.$` N | none from the TAINT entry; the FLOW entry `ret.[ro-any]` gives the same added fact `ret.$` N (ES1f), and its row `ret.*/∅ → x.f.*/∅` N (NZ1) carries `markT` from `r.g` to `a.f.g` | `a.f = o2` → `r = o2`, `r.g` is `a.f.g` |
| ES2E2 | as ES2E1 | B: `r = m(a);`, `r.*(markT)/∅` D (ES2b) | `ret.*(markT)/∅` D, `ret.*/∅` N | `ret.$(markT)` D; the FLOW entry gives `ret.$` N (ES1b) | as ES2E1 |
| ES2E3 | as ES2E1 | B: `r = m(a);`, `r.$(markT)` N (ES2a) | `ret.$(markT)` N, and `ret.$` N from the FLOW entry (ES1a) | same | `r = o2` |
| ES2E4 | B: `ret.*(markT)/∅ → x.f.[ro-any](markT)` D (BR7 at `ret.g = t;`, then BR4' at `t = x.f;`) and its FLOW form | F: `r = m(a);`, `a.[any-taint](markT)/∅` N above `x.f` (ES2d) | the must starts `x.f.[any-taint](markT)/∅` N and `x.f.[any-taint]/∅` N (the FLOW entry) | `x.f.$(markT)` N; the FLOW entry gives `x.f.$` N (ES1e) | `a.f = o2` → `r.g = o2` |
| ES2E5 | two pairs of one entry pattern: (`ret.[ro-any](markT)`, …) and (`ret.[rw-any](markT)`, …) | B: `r = m(a);`, `r.g.*(markT)/∅` D | `ret.g.*(markT)/∅` D, its FLOW form `ret.g.*/∅` N, the companion `ret.$` N | `ret.g.*(markT)/∅` D: `entryKind = rw`, no FLOW form (NF1), no companion (CP1) | — |

ES2E1-ES2E4 assume the FLOW pair at `ret`: CURRENT gets it from the FLOW form, NEW from the FLOW start of `m` that
covers the TAINT start (§4.2.2); in E2V1 that start comes from EA1 (§4.4).

Note: from a TAINT STAR start the store removes a TAINT `[any]` leaf that an `[any]` leaf of a FLOW start of the same
path (CURRENT: the FLOW form) covers at its path or above (`removeFlowCovered` `FlowBackedCoverage.kt:39-55`, `FlowBackedSummaries.normalize`). So ES2E1-ES2E3 need
a TAINT leaf that the store keeps, e.g. a protected leaf after a selected-mark cleaner (`nonSubsumable`); otherwise there
is no TAINT pair and ES2 does not act. The cells do not depend on the origin of the pair.

#### 4.2.1 A `$` premise row read by a must fact

Blurb: ES2d gives a must added fact
the start `x.p.$(markT)`, so the callee rows of this start have a `$` premise. This section follows one such row from
the start to the result at the caller. Result: the row applies, and gives the must fact the target of the row
(`r.$(markT)` for a `$` target) in the layer of the must fact. CURRENT already does this at a TAINT STAR entry (MP1), so
the code path is not new. The TAINT `$` row does not give the must result below the target (`r.[any-taint](markT)`);
the FLOW pair gives it (PO-E2-8, MA1-MA6).

Steps (production code, VERIFIED by reading; the vectors are the reference semantics of ap.md 4.1):

| # | Step | Code | Must fact `a.[any-taint](markT)/E`, F | Label |
| --- | --- | --- | --- | --- |
| MP1 | C2 start | `RestrictedInitialPolicy.emit`: at a STAR or EXACT entry every added tail gives `$` (`:37`); above it an `[any]` or must added fact whose tail admits the rest of `p` gives `$` (`:53`, `:60`) | at `x.p`: `x.p.$(markT)`; above: the same when `E` admits the first accessor of the rest of `p`; layer: the layer of the added fact (`admissionLayer` `AdmittedInitial.kt:25-30`) | VERIFIED; CURRENT at a TAINT STAR entry |
| MP2 | candidate scan | `PublicationIndex.candidateMembers` `:102-107`: in a restricted run, premises at the leaf path or below it (`lookupExtensions`) | the premise `x.p.$(markT)` is a candidate for a must leaf at `x.p` or at a prefix of it | VERIFIED |
| MP3 | match | `satisfyingPart` `Summary.kt:40-41`: a concrete `$` premise in a restricted run reads only `insidePart` (`:120-140`) | at `x.p`: the leaf matches for every `E` (`:137`); above: it matches when `E` admits the next accessor of `p` (`:128`); below `x.p`: no match (no `applicablePart`). Reference: `satisfies` → `inside` (`Reference.kt:188-201`) | VERIFIED |
| MP4 | apply | `EdgeApplication.taint` `EdgeApplication.kt:135-166`, `put` `:168-181` | above: the must leaf on the walk gives `put(layer, mustAboveTail, …)`; at: only the own leaf (`admitsRest` is false for a `$` premise). A `$` target gives `r….$(markT)`, an `[any]` target gives `r….[any](markT)` D, a must target gives a must fact; the layer is the must fact layer, D when the row is D. A `$` premise has no STAR target (`CompiledEdge` init) | VERIFIED; vectors `ApplyEdgeVectorsTest`: "at table" and "above table" (row "must normal", premise tail EXACT), "an exact premise admits only the empty suffix" (below: none) |
| MP5 | targets | `applyTarget` `RunMethodCallServices.kt:513` uses the match of MP3 | a target row (sink) with the premise `x.p.$(markT)` fires for the must fact (E2-S3) | VERIFIED |

Examples (F; the callee `m` is `ret = x.f;` with the pairs at `x.f`; the consumer statement is `r = m(a);`; the CURRENT
start is the must start of a TAINT `[any]` entry, `RestrictedInitialPolicy.kt:35`, `:57`):

| # | Must added fact | CURRENT: start, row, result | ES2: TAINT start, row, result | FLOW pair: start, row, result | Result, ES2 | Label |
| --- | --- | --- | --- | --- | --- | --- |
| MA1 | `a.[any-taint](markT)/{g}` N, above `x.f` | `x.f.[any-taint](markT)/∅` N; `→ ret.[any-taint](markT)/∅` N; `r.[any-taint](markT)/∅` N | `x.f.$(markT)` N; `x.f.$(markT) → ret.$(markT)` N; `r.$(markT)` N (MP4 above) | ES1e `x.f.$` N; NZ1 row `x.f.*/∅ → ret.*/∅` N; K12 above: `r.[any-taint](markT)/∅` N | `r.[any-taint](markT)/∅` N and `r.$(markT)` N inside it: the CURRENT result | equal |
| MA2 | `a.f.[any-taint](markT)/{g}` N, at `x.f` | `x.f.[any-taint](markT)/{g}` N; `→ ret.[any-taint](markT)/{g}` N; `r.[any-taint](markT)/{g}` N | `x.f.$(markT)` N; as MA1; `r.$(markT)` N (MP4 at) | ES1d `x.f.$` N; NZ1 row as MA1; K12 at keeps `E`: `r.[any-taint](markT)/{g}` N | `r.[any-taint](markT)/{g}` N | equal |
| MA3 | `a.[any-taint](markT)/{f}` N, above `x.f` | no start (`E` excludes `f`) | no start (MP1), no match (MP3) | no start | — | equal |
| MA4 | `a.f.[any-taint](markT)/∅` D, at `x.f` (K7; origins MD1-MD7) | `x.f.[any-taint](markT)/∅` D; `r.[any-taint](markT)/∅` D | `x.f.$(markT)` D (MP1: the added fact is D); `r.$(markT)` D | ES1d `x.f.$`; K12 keeps the D layer of the must fact: `r.[any-taint](markT)/∅` D | `r.[any-taint](markT)/∅` D | equal |
| MA5 | `a.f.g.[any-taint](markT)/∅` N, below `x.f` (ES2f) | `x.f.g.*(markT)/∅` D, its FLOW form `x.f.g.*/∅` N and the companion `x.f.$` N; K12 on the FLOW form row: `r.g.[any-taint](markT)/∅` N | none | ES1f companion `x.f.$` N; NZ1 row `x.f.*/∅ → ret.*/∅` N; the must leaf below a STAR premise (`applicablePart`; vector "below table", row "must Ec applies after the input path"): `r.g.[any-taint](markT)/∅` N | `r.g.[any-taint](markT)/∅` N | equal |
| MA6 | `a.[any-taint](markT)/∅` N, above `x.f`; the callee is `sink(x.f);` with a target row of the premise `x.f.$(markT)` | the target row of the must start fires | the target row of `x.f.$(markT)` fires (MP5) | — | the sink is reached | equal |

Not checked: a callee row whose `$` premise is read by a must fact through a saved record (`PersistedSummaryReplay.kt:28`,
`record = true`: `satisfyingPart` reads `applicablePart` as well, `Summary.kt:40`). The match is the same: `applicablePart`
of a `$` premise selects only the exact marks of the leaf at `x.p` (`:105`), and a must leaf has none, while `insidePart`
is read as before (`:41`); VERIFIED for the match. The replay around it is INFERENCE.

#### 4.2.2 PO-E2-4 without the FLOW form

Blurb: the FLOW form gave each TAINT STAR start a FLOW start with the same locations, so PO-E2-4 held at once. NF1
removes it. This section derives PO-E2-4 by induction over the runs, from the run-1 policy starts: a TAINT start that
comes from a covered TAINT pair has a FLOW start that covers it, and its pairs are covered again. A TAINT-only edge can
make a TAINT `[any]` leaf with no FLOW leaf at or above it (E2V1); EA1 covers the consumer start of that pair.

```
cover(P)    P = (e, x) a TAINT pair of store k with an [any] entry and a STAR or [any] exit:
            a FLOW pair (e', x') of store k with e' at or above e and x' ⊒ x (the locations of x inside x'; * meets markT)
covered(T)  T a TAINT STAR start of run k at a call:
            a FLOW start F of run k at the same call, from the same added fact, with exit(F) ⊒ exit(T) and
            loc(F) ⊇ loc(T), or F = e'.$ at an [ro-any] FLOW entry e' at or above T (ES1: object identity, ES-S3)
induction   run 1: every TAINT start is covered                                                   (PO4-1)
            covered(T) ⇒ every TAINT [any] pair of T has a cover, or HZ1 removes it                (PO4-2, PO4-3, PO4-4)
            cover(P)   ⇒ every TAINT STAR start that C2 makes from P is covered                    (PO4-5)
            a pair with a $ exit gives no [any] pair (PO4-6); a mark change gives no ro pair       (PO4-7)
```

| # | Step | Content | Status |
| --- | --- | --- | --- |
| PO4-1 | run 1 | for each non-static input at a call, run 1 first starts the callee with the FLOW policy start `base.*/∅` N and then gives the concrete answers (`Run1Abstraction.emit` `Run1Abstraction.kt:30-46`, `policyInitial` `Demand.kt:30-34`): every run-1 TAINT start at a call is covered. A static input has no callee start (§7.4); the run-1 static start S1 has the W3 start | VERIFIED; S1: ASSUMED |
| PO4-2 | rows | covered(T): for each TAINT `[any]` D leaf of T at a path `q`, F has a FLOW `[any]` D leaf at `q` or above, or an N FLOW must leaf at or above `q`. A statement edge is the same for both marks (`MicroEdge.kt:43-55`); a callee row: induction over the call depth. Exceptions, the TAINT-only edges: an `IsMarked` condition, a conjunction, a conditional source (a FLOW premise has only a FLOW tree, K6 `checkKinds` `BlockRunState.kt:731`, so a FLOW start takes no such edge), and a selected-mark cleaner on a TAINT STAR fact (CL7: TAINT `[any]` D, FLOW `*∖{markT}` N, `FlowClean` `Clean.kt:99-104`) | INFERENCE; the exceptions VERIFIED (code read) |
| PO4-3 | hand-off | a FLOW `[any]` D leaf of F becomes a FLOW pair (HS1). HZ1 drops it only under an N FLOW must leaf at or above it, and only in F (B has no must fact, EX5); there T has the N TAINT must leaf of the same derivation, and HZ1 drops the TAINT D leaf too: no TAINT pair is left | VERIFIED (HZ1, code read); the parallel must leaf: INFERENCE |
| PO4-4 | exit | the pair exit is `guidancePattern` of the premise: `e'.*/∅` (a FLOW STAR exit has no exclusion, NZ2) or `e'.[any]` covers `exit(T)` | VERIFIED (code read) |
| PO4-5 | next run | if (e', x') covers P = (e, x), each added fact that gets a TAINT STAR start from P gets a FLOW start from (e', x'). `e'` at `e`: the same C2 cell. `e'` above `e`: the added fact is below `e'`, which gives the primary at the first field end and the companion (`rw`), the primary (`wo`, ES3) or the companion `e'.$` N (`ro`, ES1f). C5 keeps the FLOW rows inside `x' ⊒ x` (`restrictConclusionOnly` is monotone in the exit, `Reference.kt:236-262`) | VERIFIED (code read); ES1f: ES-S2 |
| PO4-6 | `$` exits | a pair whose exit is `$` (a `$` producer start) gives its consumer no `[any]` leaf: at a `$` exit an `[any]` leaf at or above becomes `$`, and a leaf below goes (`meetConclusion`, `restrictConclusionOnly` `Reference.kt:222-260`). Such a start is TAINT: NZ1 re-keys a FLOW `$` start before the hand-off. A TAINT `$` start gives no `ro` leaf (CA18') | VERIFIED; the `$` start: INFERENCE (§5.1) |
| PO4-7 | marks | a TAINT `ro` leaf has the mark of its start: rule edges give `rw` (TR10, BR9, CO2), and a mark change gives a must or `rw` leaf (MD1). The restriction drops a consumer leaf whose mark does not meet the exit mark (`marksMeet` `Reference.kt:215-220`) | VERIFIED (code read) |

A TAINT `[any]` pair without a FLOW pair at or above its entry comes from the exceptions of PO4-2 (E2V1). Its consumer
TAINT STAR start `e.*(markT)/∅` is still covered when the same added fact meets a FLOW entry `e'` at any position: at or
above `e` by the CURRENT cells, strictly below `e` by EA1, which gives the FLOW start `e.*/∅` with the locations of the
TAINT start (`markSub(*, markT)`; PROVED `taint_added_flow_cover`, `ea1_covers_taint_star`). Such an `e'` exists when the
FLOW producer start has a FLOW leaf under each TAINT `ro` leaf of T: a TAINT-only edge gives `rw` or `$` (PO4-2, PO4-7),
so a TAINT `ro` leaf comes from statement edges, which give the FLOW leaf too (INFERENCE, B24). The consumer pairs of T
then have their FLOW cover again. At a CL7 pair the consumer start passes the same cleaner, which widens its fact at the
exit root to `[rw-any]` and joins its `ro` leaves into `rw` (INFERENCE). MEASURED on E2V1 (proto, NF1 + ES2 + EA1 + IA,
without ES1: the route is confirmed).

E2V1 (VECTOR for PO-E2-4 without EA1: the code shape; an engine trace of a wrapped variant, with the CURRENT facts next
to the NF1 + ES2 facts: `docs/design/any-kinds-e2v1-trace-20261204.md`):

```
// rule: AssignMark(markT, result.<any>) if IsMarked(markT, arg(0).g)          -- a TAINT-only edge, the same mark
m(y):
  ret = cond(y);    // F run k-1: TAINT y.*(markT)/∅ → ret.[any-taint](markT) D (MD1); FLOW y.*/∅: no fact at ret (PO4-2)
  t = y.h;          // TAINT t.[ro-any](markT) D (TR3); FLOW t.[ro-any] D (TR1)
  ret.f = t;        // TAINT ret.f.[ro-any](markT) D; FLOW ret.f.[ro-any] D
  return ret;       // store k (B): TAINT (ret.[rw-any](markT), y.*(markT)/∅) (HN1), (ret.f.[ro-any](markT), y.*(markT)/∅);
                    //              FLOW (ret.f.[ro-any], y.*/∅): no FLOW entry at ret
k(a):
  a.h.q = src();    // F: a.h.q.[any-taint](markT) N
  r = m(a);         // B run k: added r.*(markT)/∅ D (from the B start of k at its exit): TAINT start ret.*(markT)/∅;
                    //   the FLOW entry ret.f is below a STAR added fact: no FLOW start. B rows of the TAINT start:
                    //   ret.f = t → t.[ro-any](markT) (BR7); t = y.h → y.h.[ro-any](markT) (BR4');
                    //   ret = cond(y) → y.g.[rw-any](markT) (CO2); both y leaves are kept at the exit y.*(markT)/∅
                    //   store k+1 (F): TAINT (y.h.[ro-any](markT), ret.*(markT)/∅); no FLOW pair at y.h or above
                    // F run k+1: added a.h.q.[any-taint](markT) N, below the entry y.h: ES2f gives no start;
                    //   no FLOW start, and no FLOW record of m covers y.h → ret.f
  return r;
```

Values: `a.h.q = v` (`v` has `markT`) → `r.f = a.h`, and `k` returns `v` at `r.f.q`.

| Arm | Starts at `m` in F run k+1 for `a.h.q` | The route `a.h.q` → `r.f.q` |
| --- | --- | --- |
| CURRENT | TAINT `y.h.q.*(markT)/∅` D, its FLOW form `y.h.q.*/∅` N, the companion `y.h.$` N | kept |
| NF1 + ES2, without EA1 | none | lost |
| NF1 + ES2 + EA1 | B run k: the added fact `r.*(markT)/∅` above the FLOW entry `ret.f` gets the FLOW start `ret.*/∅` N (EA1), whose row gives the FLOW pair (`y.h.[ro-any]`, `ret.*/∅`) (IA4); F run k+1: the companion `y.h.$` N of that FLOW entry (ES1f) | kept (the engine variant: MEASURED, proto, without ES1) |

### 4.3 The `$` companion: none at a `[wo-any]` entry (ES3), none at a TAINT entry (CP1)

Blurb: CURRENT gives an added fact
below an `[any]` entry two kinds of start: the primary at the first field end (STAR, or `$` for a concrete `$` added
fact that ends there; CURRENT: for a concrete mark also its FLOW form, which NF1 removes) and the FLOW companion `x.p.$` N at the entry path
(`emitAdmissions` `RestrictedInitialPolicy.kt:80-84`). The companion is the "conditional EXACT/FLOW prefix probe" of
`spec/non-empty-may.md` §3.3, there named "an explicit structural exception, selected by the user". ES3 drops it at a
`[wo-any]` entry: sound (E3-S1, E3-S2). These two steps do not read the kind, but a FLOW `[rw-any]` entry keeps the
companion, so that the starts grow with the kind (EM1, §4). CP1 drops it at every entry with a concrete mark: no pair
of a TAINT entry stores its rows (§4.3.1).

| # | Step | Content | Label |
| --- | --- | --- | --- |
| E3-S1 | the primary covers the added fact | `firstFieldEnd` (`:160-165`) gives a prefix `q₁` of the added path, and the primary is `x.p.q₁.*/∅` (no exclusion, every suffix) or the `$` point that equals the added point (`:44-48`). So every location of the added fact is inside the primary: the C2 contract (ap.md §6.3 C2) holds without the companion | VERIFIED (code read); PROVED in the model (`c2_contract_new`) |
| E3-S2 | the companion never stands alone | `emitAdmissions` returns no start without a primary (`:74`) and adds the companion only after it (`:80-84`); a field limit that stops the primary (`firstFieldEnd` null, `fitsBudget`) stops the companion too | VERIFIED (code read) |
| E3-S3 | what the companion gives the added fact | its rows follow the object at `x.p` (a `$` fact is not read below, `Reference.kt:299`; moves keep `$`); NZ1 makes them `x.p.*/∅ → y.*/E`, and the added fact reads its own part of them (`applicablePart` below a STAR premise). The primary at `x.p.q₁` follows the same moves, since the subtree moves with the object. So the companion adds no flow of the added fact | INFERENCE; the result paths are equal, so the global field limit cuts both alike |
| E3-S4 | routes and demand | a companion row can make D leaves (a cut under `$`, CT6) and so demand pairs whose exit is the whole region `x.p.*`; the added fact needs only `x.p.q₁.*`, which the primary rows carry. A route through another field of `x.p` has no added fact at this call. Fewer demand pairs, no lost route of the added fact | INFERENCE |

Examples (F consumer; the consumer statement is one call; values for one path):

| # | Producer row of `m` (B); pair | Consumer: statement, added fact | CURRENT starts → caller result | ES3 starts → caller result | Values |
| --- | --- | --- | --- | --- | --- |
| ES3E1 | `ret.*/∅ → x.[wo-any]` D (RV1 at `ret = w(x);`, `w` is `ret = x;`; DC2); pair (`x.[wo-any]`, `ret.*/∅`) | `r = m(a);`, `a.f.*/∅` N | `x.f.*/∅` N: row `x.f.*/∅ → ret.f.*/∅` N; `x.$` N: row `x.$ → ret.$` N, NZ1 `x.*/∅ → ret.*/∅` N; caller: `r.f.*/∅` N from both | `x.f.*/∅` N: the same row; caller: `r.f.*/∅` N | `a = o1` → `r = o1`, `r.f` is `a.f` |
| ES3E2 | as ES3E1, TAINT: `ret.*(markT)/∅ → x.[wo-any](markT)` D; pair (`x.[wo-any](markT)`, `ret.*(markT)/∅`) | `r = m(a);`, `a.f.*(markT)/∅` D | `x.f.*(markT)/∅` D, `x.f.*/∅` N, `x.$` N; caller: `r.f.*(markT)/∅` D (the TAINT row and the FLOW rows; the added fact is D) | `x.f.*(markT)/∅` D (NF1); caller: `r.f.*(markT)/∅` D | as ES3E1 |
| ES3E3 | two pairs of one entry pattern: (`x.[wo-any]`, `ret.*/∅`) and (`x.[ro-any]`, `z.*/∅`) | `r = m(a);`, `a.f.*/∅` N | `x.f.*/∅` N and `x.$` N | same: `entryKind = wo ⊔ ro = rw` (EM1) | — |

Dependencies:

| # | Item | Content |
| --- | --- | --- |
| E3D1 | ES2f, PO-E2-8 | a TAINT `[ro-any]` entry relies on the FLOW pair for the flow below it. If that FLOW pair is `wo`, ES3 leaves it the primary at the first field end, which covers the added fact (E3-S1); MA5 then reads that STAR row instead of the companion row. INFERENCE. Without the FLOW form the FLOW pair comes from the covering FLOW start (§4.2.2); in E2V1 that start comes from EA1 (§4.4) |
| E3D2 | NZ (§5.1) | fewer FLOW `$` premises reach NZ1 (NZE1-NZE5 keep their shape: they do not depend on the entry kind) |
| E3D3 | R0, gate | fewer starts and demand rows (§8.1, DV-E); results equal by E3-S1-E3-S4; a gate before it lands (reports equal; the analysis tests) |

#### 4.3.1 No companion at a TAINT entry (CP1)

Blurb: no rule of this spec needs the companion at an entry with a concrete mark. CURRENT `emitAdmissions`
(`RestrictedInitialPolicy.kt:80-84`) adds the companion `x.p.$` with the mark `*`, N, at every `[any]` entry, TAINT too,
when the added fact is strictly below the entry: the test reads the entry tail and the paths, not the entry mark. It is
the prefix probe of `spec/non-empty-may.md` §3.3, written for MAY demand of every mark. CURRENT stores its rows under the
TAINT entry by the FLOW-form clause of `canStoreInitial` (`:123-126`). NF1 removes that clause, so without CP1 the
companion of a TAINT entry is work whose rows reach no store. CP1 gives the companion only to an entry with the mark `*`
(a FLOW entry). Same in F and B.

```
emitAdmissionsNEW(demand, actual, layer) := { primary } ∪ { x.p.$ N  if demand = x.p.[any] with the mark *,
                                                                     and actual is strictly below x.p }
```

Steps:

| # | Step | Content | Label |
| --- | --- | --- | --- |
| CP-S1 | C2K holds without it | the primary at the first field end covers the added fact (E3-S1) | VERIFIED (code read); `c2_contract_new` |
| CP-S2 | NF1: no TAINT pair stores its rows | the start `x.p.$` (mark `*`) is in no C5 image of a pair with the entry mark `markT` (`renderedMark` `RestrictedInitialPolicy.kt:133-135`; IM1). Its rows reach C5 re-keyed by NZ1 (`BlockRunState.kt:921` before `:946-951`): `x.p.$ → …` as `x.p.*/∅ → …`, mark `*`. CURRENT admits that row under the TAINT entry by the FLOW-form clause (`canStoreInitial` `:123-126`); NF1 removes that clause, so C5 drops it. A dropped row is not stored: only the admitted pieces reach `addAdmittedAll` (`retainSummary` `BlockRunState.kt:947-969`), and records persist from the stored summaries (`RecordStore.persist`), so no record either | VERIFIED (code read); `companion_taint_not_in_image`, `nf1_companion_not_in_image`, `cp1_taint_only` |
| CP-S3 | a FLOW pair that could store them has its own starts | a FLOW pair whose image holds `x.p.$` has a FLOW entry (mark `*`), which `markSub` admits for the same added fact. At the same path it emits the same companion (one start key); at another path it emits its own primary and companion, which cover the locations it shares with the added fact (C2K per entry) | INFERENCE; C2K PROVED (`c2_contract_new`) |
| CP-S4 | work and events | the callee still runs the companion start and its calls. In B a FLOW fact records the sources it meets; a source that writes the object at `x.p` writes the region of the primary too, so the primary meets it | INFERENCE |

ES2E5 (§4.2):

```
// producer m(x), two pairs of one TAINT entry pattern ret.[any](markT) (B consumer):
//   (ret.[ro-any](markT), x.*(markT)/∅) ro and (ret.[rw-any](markT), x.g.*(markT)/∅) rw: entryKind = ro ⊔ rw = rw
// consumer k, B: r = m(a); added fact r.g.*(markT)/∅ D (below ret)
CURRENT:    ret.g.*(markT)/∅ D, its FLOW form ret.g.*/∅ N, the companion ret.$ N
NF1 alone:  ret.g.*(markT)/∅ D, the companion ret.$ N     -- ret.$ N: no pair of m stores its rows (CP-S2)
NEW (CP1):  ret.g.*(markT)/∅ D
```

Examples (F). The callee `m(x) { x.f.k = w; return x.f; }`; its demand is one or two pairs from the hand-off (§7). The
write below `x.f` makes a pair at `x.f` `rw`; the other kinds are in CP-E5 and CP-E6. The caller calls `r = m(a)` with
the caller fact `a.f.g.*(markT)/∅` D, so the added fact is `x.f.g.*(markT)/∅` D. The rows of `m`: the primary row
`x.f.g.*(markT)/∅ → ret.g.*(markT)/∅` D and the companion row `x.f.$ → ret.$` N, which C5 sees as
`x.f.*/∅ → ret.*/∅` N (NZ1).

| # | Demand of `m` | Added fact | CURRENT | NF1 alone | NEW (CP1) | The companion row at C5 |
| --- | --- | --- | --- | --- | --- | --- |
| CP-E1 | (`x.f.[rw-any](markT)`, `ret.*(markT)/∅`) rw | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | `x.f.g.*(markT)/∅` D, `x.f.$` N | `x.f.g.*(markT)/∅` D | CURRENT: stored as `x.f.*/∅ → ret.*/∅` N (FLOW-form clause). NF1 alone: dropped. NEW (CP1): not made |
| CP-E2 | CP-E1 and the FLOW pair (`x.f.[rw-any]`, `ret.*/∅`) rw | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | `x.f.g.*(markT)/∅` D, `x.f.$` N, `x.f.g.*/∅` N | the same three: the FLOW entry emits `x.f.$` N itself | stored under the FLOW pair: `x.f.*/∅ → ret.*/∅` N (NF1 alone and NEW) |
| CP-E3 | CP-E1 and the FLOW pair (`x.[rw-any]`, `ret.*/∅`) rw | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N, `x.f.*/∅` N, `x.$` N | `x.f.g.*(markT)/∅` D, `x.f.$` N, `x.f.*/∅` N, `x.$` N | `x.f.g.*(markT)/∅` D, `x.f.*/∅` N, `x.$` N | NF1 alone: stored under the FLOW pair as `x.f.*/∅ → ret.*/∅` N. NEW (CP1): the FLOW start `x.f.*/∅` N makes the same stored row |
| CP-E4 | the FLOW pair (`x.f.[rw-any]`, `ret.*/∅`) rw only | `x.f.g.*(markT)/∅` D | `x.f.g.*/∅` N, `x.f.$` N | the same | the same | stored: `x.f.*/∅ → ret.*/∅` N |
| CP-E5 | (`x.f.[ro-any](markT)`, `ret.*(markT)/∅`) ro | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | none (ES2f) | none | — |
| CP-E6 | (`x.f.[wo-any](markT)`, `ret.*(markT)/∅`) wo | `x.f.g.*(markT)/∅` D | `x.f.g.*(markT)/∅` D, `x.f.g.*/∅` N, `x.f.$` N | `x.f.g.*(markT)/∅` D (ES3b) | the same | — |
| CP-E7 | CP-E1 | `x.f.g.$(markT)` N | `x.f.g.$(markT)` N, `x.f.$` N | the same | `x.f.g.$(markT)` N | as CP-E1 |

The primary row `x.f.g.*(markT)/∅ → ret.g.*(markT)/∅` D is stored under the TAINT pair in every form. CP1 changes a
start only where a TAINT `[rw-any]` entry has no FLOW entry at the same path (CP-E1, CP-E3, CP-E7). In CP-E3 the FLOW
start `x.f.*/∅` N of the FLOW entry above gives the stored row that the companion gave, so nothing is lost.

Below the entry, by entry:

| Entry | NF1 alone (with ES1-ES3) | NEW (CP1) |
| --- | --- | --- |
| FLOW `x.p.[ro-any]` (ES1f) | the companion only | the same |
| FLOW `x.p.[wo-any]` (ES3a) | the primary | the same |
| FLOW `x.p.[rw-any]` | the primary and the companion | the same |
| TAINT `x.p.[ro-any](markT)` (ES2f) | none | the same |
| TAINT `x.p.[wo-any](markT)` (ES3b) | the primary | the same |
| TAINT `x.p.[rw-any](markT)` | the primary and the companion `x.p.$` N | **the primary** |

Dependencies:

| # | Item | Content |
| --- | --- | --- |
| CPD1 | EM1, C2K, IM1 | TAINT below: none ⊆ primary ⊆ primary, so EM1 holds (`em1`); C2K holds by the primary (E3-S1, `c2_contract_new`); every NEW start has the entry mark and is in the C5 image (`new_start_mark`, `emit_in_image_new_all`) |
| CPD2 | R0 | fewer starts, no new shape (DV-E, §8.5) |
| CPD3 | gate | CP-S3 and CP-S4 are INFERENCE: a gate before it lands (reports equal; the analysis tests; B30) |

Lean: `es2e5`, `taint_below`, `taint_below_dollar`, `cp1_taint_only`, `cp1_cases`, `cp1_current` (`AnyKindsOpsExamples`);
`new_start_mark`, `emit_in_image_new_all`, `nf1_companion_not_in_image`, `companion_taint_not_in_image`
(`AnyKindsEmission`).

### 4.4 A STAR added fact above an entry (EA1)

Blurb: CURRENT gives a STAR added fact above a demand entry no start: `emit` returns none (`:53-63`), and the entry trie
does not even offer the deeper entries (`FrozenDemandTrie.kt:129-133`). A start at the entry would not help either: a
STAR caller fact reads only callee premises at or above its path (§2: `insidePart` `Summary.kt:128`; CA13). So
the flow of the added fact through the entry is lost, and a true route goes (EAE1). EA1 starts the callee at the path of
the added fact, so the caller reads the rows at its own premise; the intersection admits this start (IA1-IA4, §5.2).
Same in F and B.

The EA1 start (`emitNEW`, §4) is `x.q.*(boundMark)/∅`, in the layer of `admissionLayer` (a STAR start with mark `*` is N,
a concrete STAR start is D, DS1), with no FLOW form and no companion. It reads neither `entryKind` nor the entry tail
(only `[any-taint]` is out); one start serves every entry below the added fact (the start key dedups it).

Steps:

| # | Step | Content | Label |
| --- | --- | --- | --- |
| EA-S1 | the start covers the common locations | the locations of the added fact inside the entry are `x.p·rest`, since the added fact admits `first(p after q)`. The start `x.q.*/∅` has every location below `x.q`, so it covers them literally: the C2 contract (ap.md §6.3 C2) holds | PROVED `c2_contract_new` (the EA1 cell) |
| EA-S2 | the caller reads the rows | the start is at the path of the caller fact, so the read takes its rows at the premise path (§2: `applicablePart` `Summary.kt:104`). The kind of a result is `callKind` at the premise (§2.1: `cover_at`, CA1, CA2), so summary application does not change | PROVED `emit_new_readable`; VERIFIED (code read); MEASURED (proto) |
| EA-S3 | the extra locations | the start also has the locations of `x.q` outside `x.p`. Their rows are flows of the added fact, which holds `x.q·rest` for every admitted `rest`, so they are sound. The restriction keeps those whose conclusion meets the pair exit (IA2) | INFERENCE |
| EA-S4 | no `$` start | ES1 and ES2 replace a start at the entry path by `x.p.$`, whose rows serve the moved region of `x.p` (ES-S3). `entryKind` is a claim on `region(x.p)` only, and a `$` start at `x.q` misses a write below `x.q` that the entry reads (EAV1). So EA1 reads no kind, and EM1 holds | VECTOR `ea1_dollar_vector` (EAV1) |
| EA-S5 | the CURRENT loss | without EA1 the added fact gets no start, the caller reads no row, and the route through the entry goes | VECTOR `c2_contract_current_gap`; MEASURED (EAE1, CURRENT engine) |

EAV1 (B; why EA1 gives no `$` start):

```
m3(y):  ret = new Obj();   // a $ start ret.$ ends here; the STAR start passes the local ret.*/{f} to the allocation
        t = y.h;           // STAR start: t.[ro-any] → y.h.[ro-any] D (BR4')
        ret.f = t;         // STAR start: local ret.*/∅ gives t.[ro-any] D (BR7); a $ start: the root of ret is not moved
        return ret;        // B pair of m3: (ret.f.[ro-any], y.*/∅), pair kind ro (TR1, TR6' in F)
added r.*/∅ N above ret.f at r = m3(a):   ret.$ → no row;   ret.*/∅ → the row ret.*/∅ → y.h.[ro-any] D
```

Cells: the EA1 cells of the §4 matrices (EA1a-EA1f), and two more:

| # | Case | EA1 | Label |
| --- | --- | --- | --- |
| EA1g | two entries `x.p`, `x.p'` below one added fact `x.*` | one start `x.*/∅`, bound to the pairs of both entries (IA1, IA3) | NEW start |
| EA1h | an entry at `x` and an entry `x.p` below it | the cell at `x` and `x.*/∅`; the EA1 start covers the start at `x` (`x.$` at an `ro` entry) | NEW start; one start more at an `ro` entry (INFERENCE) |

Examples (each one MEASURED on `proto/flow-twin-20261204` `96a8a7cbb`, `-Dopentaint.protoAbove=1`; the program is
`E2V1Sample`, the test `E2V1TraceDiagTest`, limits `1,1,2,3,4`; trace: `docs/design/any-kinds-e2v1-trace-20261204.md`):

| # | Shape | Without EA1 | With EA1 and IA |
| --- | --- | --- | --- |
| EAE1 | plain: `m3` as EAV1; `k3(a) { r = m3(a); w = new Obj(); w.f = r; return w; }`; `entry3`: `a.h.q` gets `src()`, then `x = k3(a); sink(x);` | CURRENT and NF1 + ES2: B run 2, the added fact `r.*/∅` N is above `m3`'s entry `ret.f.[ro-any]`: no start, no link; no `SOURCE_HIT`; F run 3 has no D row: `NO_DEMAND_EDGE`, the report is empty, and the true route `a.h.q` → `x.f.f.q` is lost | `m3`: start `ret.*/∅` N, row `ret.*/∅ → y.h.[ro-any]` D; `k3`: `ret.f.*/∅ → a.h.[ro-any]` D; `SOURCE_HIT` at `h.q = src()`; F run 3: records `m3: y.h.*/∅ → ret.f.*/∅` N and `k3: a.h.*/∅ → ret.f.f.*/∅` N; F run 5: an N hit, confirmed (CURRENT, NF1 and NF1 + ES2) |
| EAE2 | wrapped E2V1 (`m` with the `cond` rule; `k` as `k3`) | NF1 + ES2: ES2f at `k` in F run 3, the report is empty. CURRENT keeps the route only through the FLOW form of `m`'s TAINT start | B run 2: `k`'s FLOW fact `r.*/∅` gets `m: ret.*/∅` N, and `k` gets the FLOW pair (`a.h.[ro-any]`, `ret.f.*/∅`). The TAINT leaf `a.h` joins the FLOW row (LJ4), so `k`'s F run-3 entry is FLOW only and ES2f does not act; the route goes through the record `k: a.h.*/∅ → ret.f.f.*/∅` N; confirmed (all three arms) |
| EAE3 | direct (`entry` calls `m`; the added fact at `m` is `[any]`) | confirmed | confirmed: EA1 does not apply |

Examples by added fact (F; the callee `n(z)` has the FLOW pair (`z.g.[rw-any]`, `ret.*/∅`) rw, unless the row says
otherwise; the call is `n(r)`, and the added fact is the caller fact of `r` bound to `z`; C2K needs a start for every
location that the added fact and the region `z.g` share):

| # | Demand of the callee | Added fact | CURRENT | NEW | Why (C2K) |
| --- | --- | --- | --- | --- | --- |
| EAC1 | (`z.g.[rw-any]`, `ret.*/∅`) | `z.*/∅` N | none: C2K fails (EA-S5) | `z.*/∅` N (EA1). Its row `z.*/∅ → ret.*/∅` N is stored under the pair (IA1); CURRENT would drop it (EAD4) | the added fact holds `z.g` |
| EAC2 | the same | `z.*/{h}` N | none | `z.*/∅` N (EA1: `{h}` admits `g`) | the added fact holds `z.g` |
| EAC3 | the same | `z.*/{g}` N | none | none | the added fact excludes `g`: it holds no location of `z.g` |
| EAC4 | the same | `z.$` N | none | none | a `$` fact holds only the root of `z`, which is not in `z.g` |
| EAC5 | the same | `z.$(markT)` D | none | none | the same; this is the NEW input `r.$(markT)` D of NZE6c (§5.1) |
| EAC6 | the same | `z.[rw-any]` D | `z.g.*/∅` N | `z.g.*/∅` N (`:53-61`) | an `[any]` added fact gets the start at the entry |
| EAC7 | the same | `z.*(markT)/∅` D | none | `z.*/∅` N (EA1; the FLOW entry binds the mark `*`) | the added fact holds `z.g` |
| EAC8 | (`z.g.[rw-any](markT)`, `ret.*(markT)/∅`) rw | `z.*(markT)/∅` D | none | `z.*(markT)/∅` D (EA1, DS1) | the added fact holds `z.g` |
| EAC9 | (`z.g.[rw-any]`, `ret.*/∅`) and (`z.h.[rw-any]`, `y.*/∅`) | `z.*/∅` N | none | one start `z.*/∅` N for both entries (EA1g) | the added fact holds `z.g` and `z.h` |
| EAC10 | B: `m3`'s pair (`ret.f.[ro-any]`, `y.*/∅`) ro | `ret.*/∅` N at `r = m3(a)` | none: the true route `a.h.q` → `x.f.f.q` is lost (EAE1) | `ret.*/∅` N; its row `ret.*/∅ → y.h.[ro-any]` D is stored (IA1) | the added fact holds `ret.f` |

Lean: `eac_above_cases`, `eac_current_and_rows`, `nze6c`, `nze6c_new`.

Dependencies:

| # | Item | Content |
| --- | --- | --- |
| EAD1 | R0, DK3 | EA1 gives a start where CURRENT has none (`ea1_current_none`): new propagation, rows and demand (DV-A, §8.5). It reads no kind, so no kind gives a new start (DK3) |
| EAD2 | §2.1 (VERIFIED) | unchanged: the read (§2), `callKind` and CA13 hold; EA1 makes the start at the caller fact's path that CA13's caller reads |
| EAD3 | §4.2.2 | the TAINT STAR added fact at a TAINT entry `e` also gets the FLOW start `e.*/∅` from a FLOW entry below `e`, so the break of the PO-E2-4 induction goes (§4.2.2); ES2 takes no extra condition |
| EAD4 | the intersection | needs IA1-IA4 (§5.2). With the emission part only, the start runs but no row of it is stored (VECTOR `ea1_not_in_current_image`; MEASURED) |
| EAD5 | ES1 | the proto has no ES1. In EAE2 ES1f would give `k`'s run-3 `ro` FLOW entry `a.h` the companion only, which drops the run-3 D row `a.h.q.*/∅ → ret.f.f.[any]`, the source of the run-4 pair (B28) |
| EAD6 | gate | a gate before it lands: reports (recall can grow: EAE1), time, memory, and the analysis tests (B27); exits grow (IA4, B29) |

Code (proto, for the implementation proposal): the `emit` cell after `:62`; the entry trie (`FrozenDemandTrie.kt:131`)
keeps the DFS for a STAR added fact; IA1 and IA3 in §5.2.

### 4.5 The entry exclusion below a STAR entry (EE1)

Blurb: a pair made from a STAR leaf `x.p.*/demandExcl` with the mark `*` loses its exclusion three times:
`guidancePattern` (`StaticGuidance.kt:50-57`), `DemandStore.Builder.add` (`DemandStore.kt:443`) and `emit`
(`normalizeDemandFieldExclusion`, `RestrictedInitialPolicy.kt:17`). So CURRENT gives an added fact below a FLOW STAR
entry through an excluded field the run-2 start `x.p.*/∅` (`:42-43`), although no flow of the pair passes that field.
EE1 (round 35, the fix X4 the user named: "emit(x.f.*/{h}, x.f.h.*/∅) - should be none") keeps the exclusion as a
payload: the pair carries it next to its kind, equal pairs meet it (PD1), and the C2 entry index keeps `entryExcl`, the
intersection over the pairs of one entry pattern (PD5). Below a STAR entry `emit` tests the added path against
`entryExcl`; the start stays `x.p.*/∅` (W7, HN5). A TAINT STAR entry keeps its exclusion in CURRENT (the normalization
is for the mark `*` only), so EE1 changes FLOW entries only. Same in F and B.

```
// callee m(x), B run 2; a FLOW pair whose entry the producer leaf made as x.f.*/{h}
//   (CURRENT: the entry x.f.*/∅; NEW: the entry x.f.*/∅ with entryExcl {h})
// caller k: r = m(a); the added fact a.f.g.*/∅ N, or a.f.h.*/∅ N (x.f.g, x.f.h after the call binding)
emit(x.f.*/{h}, x.f.g.*/∅)                = x.f.*/∅ N    -- CURRENT and NEW
emit(x.f.*/{h}, x.f.h.*/∅)                = x.f.*/∅ N    -- CURRENT (:17 drops {h}); NEW: none (EE1)
emit(x.f.*(markT)/{h}, x.f.h.*(markT)/∅)  = none         -- CURRENT and NEW: a TAINT entry keeps {h}
two pairs x.f.*/{h} and x.f.*/{g}:          entryExcl = ∅: x.f.h.*/∅ gets x.f.*/∅ N (the pair with {g} reads x.f.h)
```

| # | Step | Content | Label |
| --- | --- | --- | --- |
| EE-S1 | C2K | the region of a pair entry `x.f.*/{h}` has no location `x.f.h·q`, so an added fact below `x.f.h` shares no location with the entry of a pair whose exclusion holds `h`. With the intersection, every pair whose region the added fact meets keeps the start | INFERENCE; the cells: `flow_below_run2` |
| EE-S2 | R0 | fewer starts; a start that stays is the CURRENT one (`x.p.*/∅`): no new premise key | VERIFIED in the model (`flow_below_run2`) |
| EE-S3 | the payload | the demand store is built at the barrier and frozen during a run (`DemandStore.Builder`, `FrozenDemandTrie`), so `entryExcl` is fixed in a run, as `entryKind` (K.4). An entry with no pair (the static carry SC1, the run-2 static completion, §7.4) has `entryExcl = ∅`: CURRENT | VERIFIED (code read) |
| EE-S4 | where it acts | the case is the run-2 start below a STAR entry (`:43`). A FLOW STAR entry comes from a FLOW D STAR leaf, which no restricted run of NEW makes (NZ-R1), so from run 1, and run 1 drops the exclusions of STAR facts by its covers (DS4, DS5; TR3a). No producer leaf was found that gives a FLOW STAR entry an exclusion, so EE1 may change no run; it makes `emit` meet C2K on the region that the producer made | INFERENCE (not traced) |

Lean: `emitNew` (EE1), `flow_below_run2`, `taint_below_run2`.

### 4.6 FLOW `$` entries (INV-F$)

Blurb: C2 takes two inputs, the added fact (the caller fact at the call) and the demand entry (the pair of the callee
from the hand-off, or a static entry of run 2). A propagated FLOW `$` fact reaches C2 as the added fact at every call it
meets (XF2). On a static field it also reaches C2 as an entry, through the run-2 static carry, and there only with its
own leaf as the added fact (XF6). The hand-off never makes a FLOW `$` entry (XF3-XF5). So the cell `emit :22`, a FLOW
`$` entry with an `[any]` added fact, does not occur in a run. Same in F and B.

```
INV-F$: in a run, C2 gets no FLOW $ entry together with an [any] added fact.
        A FLOW $ entry comes only from the run-2 static carry, with its own $ leaf as the added fact (XF6).
```

`:22` would break C2K: the region of the entry `x.p.$` is the location `x.p`. An `[any]` added fact at or above `x.p`
may hold it, so the two share `x.p`, and `:22` gives no start that holds it. INV-F$ keeps this cell out of every run, so
C2K has no exception for it (§4). The entry sources (VERIFIED, code read; for the static completion by the run-1 shapes
only):

| Entry source of C2 | A FLOW `$` entry? | Code |
| --- | --- | --- |
| local, scoped and control demand rows | no: `Builder.add` rejects it ("A typed abstract demand entry has ANY or STAR tail"); `validateIncoming` checks every row at the run start | `DemandStore.kt:454-456`, `:489`, `:96-116`; the entry trie holds only these entries (`index` `:543-558`) |
| the local scan of run 3 onward | no: the same trie | `scanLocalInitials` `DemandStore.kt:139-155` |
| the run-2 static carry | yes, with its own leaf only: a FLOW `$` static actual gives the entry `guidancePattern(actual)`, the same `$` pattern, offered against that leaf and no other (XF6); an `[any]` actual gives an `[any]` entry. So never a FLOW `$` entry with an `[any]` added fact | `staticCarry` `DemandStore.kt:403-408`, `:177` |
| the run-2 static completion (writer, reader, bridge entries) | not made, by the shape of run 1, not by a check. An entry is the `to` endpoint of a run-1 guidance edge (`StaticGuidance.kt:793`, `PackedGuidanceCatalog.kt:114`). Normalized seeds pass `normalizeFlowSummary` (EXACT → STAR). Raw seeds (lost static-write rows `JoinedStaticGuidance.kt:100`, writer-binding outputs `OwnedJoinedStaticWriterBinding.kt:110`) have no tail check, but run 1 makes no FLOW `$` leaf: FLOW initials are STAR (`Run1RequestMatching.kt:95`), JVM FLOW edges have STAR or `[any]` targets (`JIRRuleForms.kt:110`, `:566`), an edge with a concrete premise drops a FLOW fact (`MarkGate.kt:20`), a D EXACT result becomes `[any]` (`EdgeApplication.kt:101`, `:110`, `:118`) | `StaticEntryLookup.kt`, `StaticGuidance.kt:501-522` |
| other callers of `emitAdmissions` | none in production: `InitialEmissionResults.offer`, `InitialDemandResults.has` and `requireFamily` (`DemandResultCoverage.kt:181`, `:208`, `:212`) serve the sources above; `emitInitials` (`Demand.kt:45`) and `Reference.kt:155` have no main caller | — |

Program (F, run 2; `$` is the EXACT tail, the mark `*`):

```
m(x) {            // a call of m gave the FLOW $ start x.$ N (the companion below a FLOW [rw-any] entry, or ES1)
  y = id(x);      // id(a): the pair (a.[rw-any], ret.*/∅) rw and the D row a.*/∅ → ret.*/∅ D
  S.f = x;        // a static field: the caller fact S.f.$ N
  g();            // g reads S.f
  return y;
}
n(x) { return x; }   // with the start x.$ N: the row x.$ → ret.$ N
```

| # | Step | The facts | Code |
| --- | --- | --- | --- |
| XF1 | the start | `x.$` N at the entry of `m` | `emitAdmissions` `RestrictedInitialPolicy.kt:80-84` (the companion); ES1 (§4.1) |
| XF2 | C2 at `y = id(x)` | the ADDED fact `a.$` N (`x.$` N bound to `a`) against the entry `a.[rw-any]`: the start `a.$` N (CURRENT and NEW) | `emit` `:29-37` |
| XF3 | the summary application at `y = id(x)` | `x.$` N through the D row `a.*/∅ → ret.*/∅` D: `y.[any]` D (CURRENT), `y.[rw-any]` D (NEW, LD1). Through an N row `a.*/∅ → ret.*/∅` N it stays `y.$` N | the result layer is the caller layer or the row layer (`EdgeApplication.kt:81`); a D result of an EXACT or must caller fact has the tail ANY (`:101`, `:109`, `:117`) |
| XF4 | the exit rows of `m` and `n` | `x.$ → ret.[any]` D (`m` returns `y`) becomes `x.*/∅ → ret.[any]` D; `x.$ → ret.$` N (`n`) becomes `x.*/∅ → ret.*/∅` N (NZ1) | `normalizeFlowSummary` before C5 and the store (`BlockRunState.kt:921`); the stores reject a FLOW EXACT summary (`assertCanonicalFlowSummary`: `RunSummaries.kt:71`, `RecordStore.kt:265`, `PublicationIndex.kt:25`) |
| XF5 | the hand-off to run 3 | the D row of `m` gives the pair (`ret.[any]`, `x.*/∅`): the ENTRY of run 3 is `ret.[any]`, not `ret.$`. The N row of `n` is not handed off (HS1) | `selectedForHandoff` `Demand.kt:136-140` (N rows only for a multi-premise premise and a backward ZERO premise); `projectSummaryGuidance` `HandoffCompactor.kt:111-125`; `guidancePattern` keeps the tail (`StaticGuidance.kt:50-57`); a FLOW `$` entry would stop the run at the check `DemandStore.kt:454-456` |
| XF6 | C2 at `g()` | the leaf `S.f.$` N is the added fact; the static carry offers the ENTRY `S.f.$` against this leaf only: the start `S.f.$` N (the `$`-at-`$` cell) | `staticCarry` `DemandStore.kt:403-408`, offered at `:177`; `emit` `:29-37` |
| XF7 | the cell that INV-F$ rules out | a FLOW `$` entry with an `[any]` added fact: none (`:22`). No step above makes this pair | `emit :22` |

Not traced end to end: the run-2 static completion (the table above: absent by the run-1 shapes), and the N rows of a
backward ZERO premise and of a multi-premise premise. `normalizeFlowSummary` does not re-key them (the ZERO premise has
the concrete mark ZERO, `ApManager.kt:144`; a premise set is not FLOW, `Premise.kt:19`); a FLOW `$` leaf there would
stop the run at `DemandStore.kt:454-456` (INFERENCE: no run stops there).

```
// the cells are values of emit, not run states
emit(entry = x.f.$ (mark *), added = x.[rw-any] D)        = none      -- :22; the location x.f lies in no start
emit(entry = x.f.$ (mark *), added = x.[any-taint]/{g} N) = x.f.$ N   -- :53-54, :60; f ∉ {g}
emit(entry = x.f.*/∅,        added = x.[rw-any] D)        = x.f.$ N   -- :60; a STAR entry: :22 does not apply
```

For the implementation (optional; no flag in either form): a check at the raw static seeds that a FLOW endpoint has no
EXACT tail, so that INV-F$ holds by a check and not only by the run-1 shapes (B31); or drop `:22`, so that `emit` meets
C2K for a FLOW `$` entry too (`x.p.$` N; no change in a run).

Lean: `flow_above_any` (the `emit` value), `flow_above_must`, `flow_dollar_entry_life` (XF2-XF7); `Exempt` in
`c2_contract_new`.

### 4.7 A concrete STAR entry (RT1)

Blurb: after run 2 a concrete STAR entry gives the starts of an `[any]` entry, inside its own exclusion. CURRENT gave
`x.p.$(markT)` at or above the entry and no start below it, and left the rest of the region to the FLOW pair of the same
entry. That FLOW pair can exclude the mark. Then no start carried the mark below the entry, and a true flow was lost.

```
RT1: entry = x.p.*(markT)/demandExcl, run > 2, markSub(markT, markA), added = x.q.tail'(markA)/excl
  at x.p, or above it if the added fact admits first(p after q):
    x.p.$(boundMark)                                   tail' = $, at x.p only
    x.p.*(boundMark)/demandExcl                  D     tail' = * or [any]; above the entry PJ gives the * case
    x.p.[any-taint](boundMark)/(demandExcl ∪ excl)     tail' = [any-taint], F (above: demandExcl); in B the * case
  below x.p, first field f = firstFieldEnd, f ∉ demandExcl:
    x.p.f.$(boundMark)                                 tail' = $ and q = p.f
    x.p.f.*(boundMark)/∅                         D     otherwise; the next runs refine it
```

Who removes the mark from the FLOW row (`CleanReach.EXACT` at `x`, `Clean.kt`):

| # | Maker | Rule | Example |
| --- | --- | --- | --- |
| RT1a | a cleaner of the value itself | `RemoveMark(markT, arg(0))` without `[*]` | `clean(x); return x;` |
| RT1b | the reset of a user rule that assigns the mark | `rewriterSteps` (`JIRCallPlanBuilder.kt`): each `AssignMark(markT, result)` first removes `markT` at `result` | the propagator `$RES = (Object $*OBJ).toString()` |

```java
// rule: AssignMark(markT, result) if ContainsMark(markT, arg(0).[*])       -- a user rule: markT is reset at result
static Box pass(Box x) { return x; }
static Box render(Box x) { return pass(x); }
static void rendered() { Box r = render(sourceDeep()); observe(r.value); }   // sourceDeep: result.value.value has markT
```

| Run | CURRENT | RT1 |
| --- | --- | --- |
| F1, B2 | the FLOW row of `render` excludes `markT`; the pair `arg.value.*(markT) → ret.value.*(markT)` | same |
| F3, added `arg.value.value.$(markT)` N | no start in `render` | `arg.value.value.$(markT)` N |
| End | no result, `NO_DEMAND_EDGE` | confirmed in F3 |

* **Why the first field only.** A start at the added position (`x.p.q.$`) is also sound, but it is not bounded. In a loop
  each iteration can add one field in front of the path. `PathTraversalServletSamples.UnsafeFileUploadServlet#doPost`
  then had 1,717 starts in B6 and did not end F9. With RT1 an entry has at most two starts below it for each field
  (`below_two`). A path of `n` fields below the entry needs up to `n - 1` more pairs of runs.
* ES2 stays: an `[ro-any]` entry keeps the `$` start. The survivor of an exact cleaner is `[rw-any]` (`Results.taint`
  has the default kind `rw`), so its entry gives the STAR start. PO-E2-4 stays an obligation. INFERENCE: no exact
  cleaner gives an `ro` leaf without a FLOW pair (no counterexample in the generated programs of the report).
* A FLOW STAR entry keeps the `$` start: each mark that its row excludes has its own TAINT pair.
* The STAR start is D. A TAINT STAR fact is always D, so no N fact of this form loses its layer. A must fact below the
  entry gives a D start, as at an `[any]` entry.
* Hand-off: a concrete STAR entry and a `$` entry no longer have the same C2 image. They keep separate keys
  (`HandoffServiceKeys`), and an `[any]` entry does not replace a STAR one.
* Convergence needs HZ1 to compare protected rows ([must-cover-apply-implementation.md](must-cover-apply-implementation.md)
  II.2, 23 Dec 2026). The STAR start below the entry is D. It repeats a flow that a must start of the same callee gives in
  N. After the reset RT1b both results are protected. If HZ1 skips protected rows, the caller hands the D row off in each
  round (`Thing2#doSomething` of OWASP Benchmark; test `ResetHandoffConvergenceTest`).
* Lean: `ApSpec.RegionEntry` (`region_contract`, `region_inside`, `below_two`, vectors `old_gap_below`, `old_gap_at`;
  `emitRt` gives the oracle values).
* Report: `docs/reports/bidirectional-star-entry-region-20261223.md`.

## 5. Summary with demand intersection

Blurb: `restrict` / `restrictConclusionOnly` / `meetConclusion` of a row against the exit (`Reference.kt:222-260`), after
`normalizeDemandFieldExclusion` (`Reference.kt:148-151`: a FLOW STAR exit has `exitExcl = ∅`). The same code in F and B;
a restricted row keeps its layer (DS15). The premise side (`canStoreInitial`, `insideDemand`) reads `forget`
of the entry; the exit-depth cut (NZ5c, §5.1) reads the depth of the exit. The exit comes from the premise of the producer row (§7.3); the restriction does not read the pair kind.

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
-- the pair kind is not read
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

The exit kind is `reverse(pair kind)` (§7.3), a claim of the producer run. The restriction does not refine the row
kind by it: a producer row can miss a derivation of the consumer row (an N store keeps only the covering
fact, MR1), so `rw` → `reverse(pairKind)` can be false (RF1).

| # | Dir | Code (consumer `m`) | Pair, pair kind | Restricted row | After: OLD | After: NEW | With the pair kind (not adopted) | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| RF1 | F | `r = w(a);` (`return r;`); `w` is `ret = x.f; if (c0) ret.g = c; return ret;` | (`a.[wo-any]`, `ret.*/∅`), `wo`: the B row `ret.*/∅ → a.[wo-any]` D of `m` reads the view `ret.*/∅ → x.[wo-any]` D of the record `x.[any-taint]/∅ → ret.[any-taint]/∅` N of `w` (RV1); the must store of `w` keeps this record of the run without the write and drops the covered `ret.[any-taint]/{g}` of the run with it (MR1) | `a.*/∅ → ret.[rw-any]` D: the row `x.*/∅ → ret.[rw-any]` D of `w` joins `ro` (no write, TR1) and `rw` (the write, TR7) (CA10) | `a.*/∅ → ret.[any]` D | `a.*/∅ → ret.[rw-any]` D | would give `a.*/∅ → ret.[ro-any]` D: false when the write runs (`ret.g` holds `c`); the producer row misses this derivation of the consumer row | CURRENT kind kept (`refine_other_derivation_vector`) |
| RF2 | B | `r = w(a);` (`return r;`) | (`ret.[ro-any]`, `a.[wo-any]`), `ro`: from the F row `a.[any-taint]/{g} → ret.[ro-any]` D of `m` (a must premise, DC4; XR1) | `ret.*/∅ → a.[rw-any]` D | `ret.*/∅ → a.[any]` D | `ret.*/∅ → a.[rw-any]` D | would give `ret.*/∅ → a.[wo-any]` D; whether the producer has every derivation of the consumer is not checked | CURRENT kind kept |

NEW keeps the row kind; RF1 is a case where the pair kind would give a false `ro`.

### 5.1 Summary edge normalization

Blurb: in a restricted run each summary edge passes these steps, in this order, before the store
(`retainBlockSummary` → `boundedSummaryResult` → `retainSummary`, `BlockRunState.kt:887-970`). The same code in F and
B. The hand-off normalizations are in §7.3. The block boundary has no cut: `boundedSummaryResult` passes
the facts as they are (`BlockRunState.kt:904-909`); the intersection cuts each restricted tree at the exit depth plus
one (NZ5c), with the cut kinds of §1 (CT1-CT7).

| # | Step | Code | Edge in | Edge out: OLD | Edge out: NEW | Label, Lean |
| --- | --- | --- | --- | --- | --- | --- |
| NZ1 | the complete FLOW pair gets the STAR key: premise `$` → `*`, a `$` conclusion tree → `*` | `normalizeFlowSummary` `FlowSummaryNormalization.kt:6-16`, at `BlockRunState.kt:921` and `LoopConsumerObservation.kt:77` | `x.$ → ret.f.[wo-any]` D (CT6: `ret.f = c;` `// field limit 1`, `c.g.$/∅` N) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | CHANGED: the kind is kept: the code moved the object `x` with its subtree below `ret.f` |
| NZ1b | as NZ1 | as NZ1 | `x.$ → ret.f.[rw-any]` D (CT6x: `c.g.$/{h}` N, the cut loses `{h}`) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[rw-any]` D | kind kept; the loss of `{h}` was turned into `rw` at the cut (LX) |
| NZ1c | as NZ1 | as NZ1 | `x.$ → ret.[ro-any]` D (CA18: `ret = w(x);`, `w` is `ret = a.f;`) | `x.*/∅ → ret.[any]` D | `x.*/∅ → ret.[ro-any]` D | kind kept: CA18 computed `ro` on the re-keyed instance `Inst(∅)` (LX) |
| NZ1' | as NZ1 | as NZ1 | `x.$ → ret.$` N (`ret = x;` in the `$` start `x.$`, mark `*`) | `x.*/∅ → ret.*/∅` N | same | CURRENT: no `[any]` |
| NZ2 | the exit pattern: a FLOW STAR exit loses its exclusion (W7) | `normalizeDemandFieldExclusion` `Reference.kt:148-151` in `restrictConclusionOnly` `:237` | the exit `ret.*/∅` of a stored pair; the row `x.*/∅ → ret.g.[ro-any]` D | the exit `ret.*/∅`; the row is kept: `x.*/∅ → ret.g.[any]` D | `x.*/∅ → ret.g.[ro-any]` D | CURRENT: no change, `DemandStore.add` already normalized the exit (`DemandStore.kt:443-444`; §7.3) |
| NZ3a | the restriction of a leaf, at the exit | `restrict`, `restrictConclusionOnly` `Reference.kt:222-260` | `x.*/∅ → ret.[ro-any]` D; exit `ret.*/∅` | `x.*/∅ → ret.[any]` D | `x.*/∅ → ret.[ro-any]` D | CHANGED (`restrict_forget`) |
| NZ3b | above the exit, `ro` | as NZ3a | `x.*/∅ → ret.[ro-any]` D; exit `ret.g.*/∅` | `x.*/∅ → ret.g.[any]` D | `x.*/∅ → ret.g.[ro-any]` D | CHANGED (`ro_narrow`) |
| NZ3c | above the exit, `wo` | as NZ3a | `x.*/∅ → ret.[wo-any]` D; exit `ret.g.*/∅` | `x.*/∅ → ret.g.[any]` D | `x.*/∅ → ret.g.[rw-any]` D | CHANGED (`sub_read_not_wo`, `sub_read_cut_not_ro`) |
| NZ3d | below the exit | as NZ3a | `x.*/∅ → ret.f.[wo-any]` D; exit `ret.*/∅` | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | CHANGED (kind kept) |
| NZ3e | below the exit, excluded | as NZ3a | `x.*(markT)/∅ → ret.f.[ro-any](markT)` D; exit `ret.*(markT)/{f}` | none | none | CURRENT |
| NZ3f | a `$` exit | as NZ3a; `marksMeet` `Reference.kt:215-220` | `x.*/∅ → ret.[rw-any]` D; exit `ret.$(markT)` | `x.*/∅ → ret.$` D | `x.*/∅ → ret.$` D, no kind | CURRENT; then NZ4 |
| NZ4 | a FLOW `$` conclusion becomes `*` | `normalizeFlowSummaryConclusion` `FlowSummaryNormalization.kt:18-20` in `packRestrictedSelections` `Demand.kt:126` | `x.*/∅ → ret.$` D (NZ3f) | `x.*/∅ → ret.*/∅` D | `x.*/∅ → ret.*/∅` D, no kind | CURRENT gap: a FLOW D STAR row made by a widening (NZE6-NZE8). NEW: no input (NZ-R1) |
| NZ5 | one tree per group key | `mergeAddDelta` `Demand.kt:128-130` | `x.*/∅ → ret.g.[ro-any]` D and `x.*/∅ → ret.h.[ro-any]` D (NZ3b at the exits `ret.g.*/∅` and `ret.h.*/∅`) | one tree: `x.*/∅ → ret.g.[any]`, `ret.h.[any]` D | one tree: `x.*/∅ → ret.g.[ro-any]`, `ret.h.[ro-any]` D | CHANGED (kinds kept) |
| NZ5c | the exit-depth cut: each restricted tree is cut at the counted depth of the pair exit plus one, at most the field limit | `DemandStore.offerDataPair` `DemandStore.kt:277-291` (`ops.limit` → `limitFacts`) | `x.*/∅ → ret.f.g.*/∅` N; exit `ret.*/∅` (budget 1) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | CHANGED: the CT kind (`cutC5`, C5C1-C5C7; `c5_cut`) |
| NZ6a | the store, equal position | `addAdmittedAll` `BlockRunState.kt:963` | `x.*/∅ → ret.[wo-any]` D; stored `x.*/∅ → ret.[ro-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D (`ro ⊔ wo`); one re-delivery | CHANGED (ST2) |
| NZ6b | the store, a covered row | as NZ6a | `x.*/∅ → ret.f.[ro-any]` D; stored `x.*/∅ → ret.[ro-any]` D | the new row is dropped | the new row is dropped; the stored row becomes `x.*/∅ → ret.[rw-any]` D (`ro ⊔ lift(ro)`); one re-delivery | CHANGED (ST6a) |

#### The exit-depth cut (NZ5c)

C5 cuts each restricted tree at the counted depth of the pair exit plus one, at most the field limit
(`DemandStore.offerDataPair` `:277-291`: `budget = depth + 1`, or `fieldLimit` when `depth ≥ fieldLimit`;
`ops.limit` → `limitFacts`). A leaf deeper than the budget becomes `[any]` D at the budget; it gets the cut kind of §1,
with the row premise as the start. Round 35 (X10). Order: NZ1 → the restriction (NZ2, NZ3, NZ4, NZ5 in
`packRestrictedSelections`) → NZ5c → NZ6.

```
cutC5(premise → leaf, exit) := limit(leaf, budget)       -- budget = counted(exit) + 1, at most fieldLimit
  kind of a cut leaf (the CT rows, the row premise as the start):
    [k-any]                    wo → wo (CT4); ro, rw → rw (CT3, CT5)
    */E, an identity leaf      E ⊆ premiseExcl → wo (CT1); else rw (CT2)
    $ of a TAINT $ premise     wo on Root (CT6); a $ leaf of a STAR premise → rw (CT6')
    [any-taint]/E              rw (CT7)
-- a FLOW $ premise is */∅ here (NZ1 runs first), so a FLOW $/E leaf is the */E case (LX: CT6, CT6x)
-- leaves that the cut moves to one path become one leaf, and their kinds join (K.4)
```

```
// callee m(x), forward restricted run (field limit 5), the start x.*/∅ N
P p = new P(); p.g = x;
O ret = new O(); ret.f = p;
return ret;                     // raw row x.*/∅ → ret.f.g.*/∅ N
// the pair (x.[rw-any], ret.*/∅): the exit ret.*/∅ has 0 counted fields, so the budget is 1
```

| # | Raw row | Exit (budget) | Published: OLD | Published: NEW | Rule |
| --- | --- | --- | --- | --- | --- |
| C5C1 | `x.*/∅ → ret.f.g.*/∅` N | `ret.*/∅` (1) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[wo-any]` D | CT1: every `x·q` is at `ret.f.g·q` (`cut_star_wo`); `ret.f.h` has no source (`cut_not_ro`) |
| C5C2 | `x.*/∅ → ret.f.g.*/{h}` N (`p.g.h = w;` after `p.g = x;`) | `ret.*/∅` (1) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[rw-any]` D | CT2 (`cut_star_exclusion_not_wo`) |
| C5C3 | `x.*/∅ → ret.f.g.[ro-any]` D (`p.g = x.k;`, TR1) | `ret.*/∅` (1) | `x.*/∅ → ret.f.[any]` D | `x.*/∅ → ret.f.[rw-any]` D | CT3 (`cut_not_ro`, `sub_read_not_wo`) |
| C5C4 | `x.[any-taint]/∅ → ret.f.g.[any-taint]/∅` N (the must start) | `ret.*/∅` (1) | `x.[any-taint]/∅ → ret.f.[any]` D | `x.[any-taint]/∅ → ret.f.[rw-any]` D | CT7 |
| C5C5 | `x.$(markT) → ret.f.g.$(markT)` N (a TAINT `$` start) | `ret.*(markT)/∅` (1) | `x.$(markT) → ret.f.[any](markT)` D | `x.$(markT) → ret.f.[wo-any](markT)` D | CT6 (`exact_start_wo`) |
| C5C6 | `x.*/∅ → ret.f.g.h.*/∅` N | `ret.f.*/∅` (2) | `x.*/∅ → ret.f.g.[any]` D | `x.*/∅ → ret.f.g.[wo-any]` D | CT1 |
| C5C7 | `x.*/∅ → ret.f.*/∅` N | `ret.*/∅` (1) | kept | kept | no cut |

Execution of C5C1: `x = o1` → `ret = o3`, `o3.f = o2`, `o2.g = o1`: every location of `o1` lands in the region of
`ret.f` (`wo`); `ret.f.h` holds no value of `o1` (not `ro`). Lean: `c5_cut` (`cutKind`, `limitNew`, `Policy.c5Budget`).

Does not occur:

* NZ5 with two kinds at one position: a compact tree has no leaf below an `[any]` leaf (`compactPacket`
  `Groups.kt:163`), so the move above the exit meets no other leaf at the exit path (INFERENCE).
* NZ4 for a TAINT row: a concrete-mark `$` stays `$` (`normalizeFlowSummaryConclusion` reads only the mark `*`).
* NZ4 at a TAINT exit (NF1): a FLOW row is restricted only under a FLOW pair (a concrete entry admits no FLOW start,
  `renderedMark` `RestrictedInitialPolicy.kt:133-135`), and a hand-off FLOW pair has no `$` exit (NZ1). CURRENT: the
  FLOW-form rows (`:77-79`) of a TAINT STAR start at a `[wo-any](markT)` or `[rw-any](markT)` entry or below a TAINT
  STAR entry are such rows (NZE6).
* NZ4 at the static carry rows: NZ1 re-keys a FLOW `$` start before C5, so the carry exit is `S.p.*/∅` (SC-C3).

#### Requirements of the NZ steps

A change of the NZ steps does not change the statement rules of §1-§3.

| # | Requirement | Status |
| --- | --- | --- |
| NZ-R1 | no FLOW D STAR fact in a restricted run: NZ4 does not turn a `$` cut from a may region into `*` | TR3c, BR7c, DS8, DS15 and K.2 verdict 1 rely on it (NZE6a). Met: no FLOW row of a restricted run meets a `$` exit. The FLOW-form rows go (NF1); a FLOW start is admitted only under a FLOW entry (NF1); a stored FLOW pair has a STAR or `[any]` exit (`validateIncoming` `DemandStore.kt:96-108`); a static guidance pair has a run-1 STAR or `[any]` original as its exit (`StaticGuidance.kt`); the static carry exit is STAR (SC-C3). VERIFIED (code read; NF1 is NEW) |
| NZ-R2 | the NZ1 re-key keeps a kind only where it holds on `Inst(∅)`: it makes no `wo` false (NZE5) and needs no change of a statement rule | met by LX: NZ1 keeps every kind, and a `wo` that would be false on `Inst(∅)` is already `rw` where the exclusion was lost (at a call CA19; at a cut CT6x, CT8x). CT6, CT8 keep `wo` for `$/∅` |
| NZ-R3 | R0: one row in, one row out at the same position | met: NZ-R1 needs no new step; NZ4 keeps its CURRENT shape and has no NEW input |

#### NZ1 keeps the kind; `wo` turns into `rw` where an exclusion is lost (LX)

A row of a FLOW `$` start `x.$` follows the object `x`: the code only puts fields in front of it, so the re-keyed row
`x.*/∅ → …` keeps the kind (NZ1). The exclusion `E` of a `$/E` fact (a write below `x`) is lost where the fact becomes
`[any]`; there `wo` turns into `rw`, as at C2, where a start drops the caller exclusion (W8, CA2).

```
NZ1(x.$ → leaf.[kind]) := x.*/∅ → leaf.[kind]
LX: in a FLOW $ start a $/E fact counts as the STAR fact */E of the re-keyed start x.*/∅. An [any] result made from
    it at a call at src is ro if E ⊆ rowExcl (CA18, flow_dollar_call_ro); it is wo only if no exclusion is lost:
      a call at src (CA15)       E = ∅ and rowExcl = ∅        (into_at)
      a call below src (CA16)    E = ∅ and first ∉ rowExcl    (into_below)
      a cut (CT6, CT8)           E = ∅                        (cut_star_wo)   -- E ≠ ∅: CT6x, CT8x
    otherwise rw (CA19; CT6x, CT8x)
-- a TAINT $ start (ES2: x.p.$(markT)) is not re-keyed (premise.isFlow = mark *, Premise.kt:19): its kinds stay on Root
```

| # | Code | Fact before (FLOW `$` start `x.$` unless stated) | Result | Stored row after NZ1 | Rule |
| --- | --- | --- | --- | --- | --- |
| LX1 | `ret.f = c;` `// field limit 1` | `c.g.$/∅` N | `ret.f.[wo-any]` D | `x.*/∅ → ret.f.[wo-any]` D | CT6 |
| LX2 | `ret.f = c;` `// field limit 1` | `c.g.$/{h}` N | `ret.f.[rw-any]` D | `x.*/∅ → ret.f.[rw-any]` D | CT6x |
| LX3 | `ret = w(c);` | `c.$/∅` N at `a`; row `a.*/∅ → ret.f.[wo-any]` D | `ret.f.[wo-any]` D | `x.*/∅ → ret.f.[wo-any]` D | CA15 |
| LX4 | `ret = w(c);` | `c.$/{h}` N at `a`; row as LX3 | `ret.f.[rw-any]` D | `x.*/∅ → ret.f.[rw-any]` D | CA19 |
| LX5 | `ret = w(c);` | `c.$/∅` N at `a`; row `a.*/{g} → ret.f.[wo-any]` D | `ret.f.[rw-any]` D | `x.*/∅ → ret.f.[rw-any]` D | `into_at` fails: `rowExcl ≠ ∅` |
| LX7 | `ret = w(c);` | `c.$/∅` N at `a`; row `a.*/∅ → ret.[ro-any]` D (`ret = a.f;` in `w`) | `ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]` D | CA18 |
| LX6 | `ret.f = c;` `// field limit 1` | `c.g.$(markT)` in the TAINT `$` start `x.$(markT)` (`x.h = w;` before it: a TAINT `$` fact has no exclusion, `Reference.kt:281-282`, `:382`; the claim is the root) | `ret.f.[wo-any](markT)` D, on `Root` | no re-key: `x.$(markT) → ret.f.[wo-any](markT)` D | CT6 |

| # | Item | Content |
| --- | --- | --- |
| LX-S1 | soundness | a write below `x` adds the field to `E` (alias writes as in a STAR start, NZE3). An `ro` with `E ⊆ rowExcl` holds on `Inst(∅)` (`flow_dollar_call_ro`); a `wo` with `E = ∅` holds on `Inst(∅)` (`cut_star_wo`, `call_wo`); a lost exclusion gives `rw` (`cut_star_exclusion_not_wo`), as for a STAR start |
| LX-S2 | reader | only ES3 reads `wo` (as a pair kind): a kept `wo` lets it drop a companion (NZE4); no result changes. The `ro` of CA18 is read by the key rule (§2.3) and, as a pair kind, by ES1 (§4.1) |
| LX-S3 | where the exclusion is lost | at a call the caller sees `$/E` (CA19). At a cut inside the callee only the cut sees `E`, and the caller sees the stored row alone (NZE5): so the cut rows CT6x, CT8x |
| LX-S4 | the VERIFIED part | Notation and K.2 still hold: a `$` fact claims the premise root; LX reads the kinds of its calls and cuts on the re-keyed instance: `wo` stricter (CA19, CT6x, CT8x), `ro` at a call (CA18) |
| LX-S5 | FLOW and TAINT `$` facts | a FLOW `$` caller fact takes `into_at`, `into_below` (CA15, CA16) and `flow_dollar_call_ro` (CA18); `exact_into` and `exact_call_not_ro` are only for a TAINT `$` start (CA20, CA18') |

#### Examples (NZE)

Blurb: principal cases of NZ1 and NZ4, one edge per row. NZE6-NZE8 have the CURRENT FLOW-form origin; NEW has no NZ4 input (NZ-R1). A `$` that the step turns into `*` is one of two things; this
decides the gap:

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
| NZE4 | NZ1, premise re-key, a cut | `ret.f = c;` `// field limit 1` with `c.g.$/∅` N in the `$` start `x.$` (after `c.g = x;`; CT6) | `x.$ → ret.f.[wo-any]` D: the cut drops E (`limit` `Reference.kt:396-403`) | `x.*/∅ → ret.f.[any]` D; NEW: `[wo-any]`, the kind is kept | `x = o1`, `o1.h = v1`, `c = o3` → `ret.f = o3`, `o3.g = o1`, `o1.h = v1` | `wo` on `Inst(∅)`: every `x.q` is at `ret.f.g.q`: holds (`cut_star_wo`) |
| NZE5 | NZ1, premise re-key, a cut | as NZE4, the input `c.g.$/{h}` N (the `$` fact of `x` after a write of `x.h` (TR7), stored at `c.g` (TR6')) | `x.$ → ret.f.[wo-any]` D: `wo` on `Root` holds (`o1` is at `ret.f.g`); NEW: the cut loses `{h}`, so `x.$ → ret.f.[rw-any]` D (CT6x) | `x.*/∅ → ret.f.[any]` D; NEW: `[rw-any]`; without LX the kept `wo` would be false | `x = o1`, `o1.h = v1` → `ret.f = o3`, `o3.g = o1`, `o1.h = w` | `wo` on `Inst(∅)`: `x.h` (`v1`) is at no location: false (`cut_star_exclusion_not_wo`) |
| NZE6 | NZ4, at the exit | the FLOW-form row `x.*/∅ → ret.[rw-any]` D (the read TR1 at `ret = x.f;`, then the write TR7 at `ret.g = w;`; the start `x.*/∅` N is the FLOW form of the TAINT start `x.*(markT)/∅` at an `x.[rw-any](markT)` or `x.[wo-any](markT)` entry, not at `x.[ro-any](markT)`: ES2) restricted at the exit `ret.$(markT)` (`marksMeet` `Reference.kt:215-220`) | `x.*/∅ → ret.$/∅` D: `ret` may hold a value from `x` | `x.*/∅ → ret.*/∅` D, no kind; reads below it: `ro` (TR3c, decided) | `x = o1`, `o1.f = o2`, `o1.g = v4`, `o2.g = v5`, `w = v3` → `ret = o2`, `o2.g = v3` | identity `ret.q = x.q` (a D STAR fact keeps it, K.2): false (`ret = o2`, not `o1`; `ret.g = v3`, `x.g = v4`). The `$` before it holds (`o2` is `x.f`) |
| NZE7 | NZ4, above the exit | the row of NZE6 restricted at the exit `ret.g.$(markT)` | `x.*/∅ → ret.g.$/∅` D | `x.*/∅ → ret.g.*/∅` D, no kind | as NZE6 | identity `ret.g.q = x.q`: false (`ret.g = v3`) |
| NZE8 | NZ4 not applied (contrast) | the TAINT row `x.*(markT)/∅ → ret.[rw-any](markT)` D of the same code, at the exit `ret.$(markT)` | `x.*(markT)/∅ → ret.$(markT)` D | same: a concrete mark stays `$` (`FlowSummaryNormalization.kt:18-20`) | as NZE6 | `ret` may hold `markT` from `x`: holds as a may |

Readers of the edges after the step (one statement at a caller `k` of `m`):

| # | Reader | Input fact | Result: CURRENT | Result: NEW (spec now) | Class |
| --- | --- | --- | --- | --- | --- |
| NZE1 | `r = m(p);` | `p.f.*/∅` N, below the premise | `r.f.*/∅` N (the `x.$` premise would not read it: `premiseAdmits` `Reference.kt:266-267`) | same | correct |
| NZE2 | `y = r.g;` | `r.*/{f}` N (from `r = m(p);` with `p.*/∅` N) | `y.[any]` D | `y.[ro-any]` (TR1): holds (`y = v2`) | correct |
| NZE4 | `y = m(p);` | `p.*/∅` N (CA7) | `y.f.[any]` D | `y.f.[wo-any]`: holds | correct |
| NZE5 | `y = m(p);` | `p.*/∅` N (CA7) | `y.f.[any]` D | `y.f.[rw-any]` (CT6x); without CT6x `y.f.[wo-any]`: false, and the B run would read the pair kind `ro`: false | correct with CT6x; without it a false claim that ES3 reads (its starts stay sound: E3-S1, E3-S2) |
| NZE6a | `y = r.g;` | `r.*/∅` D, FLOW (from `r = m(p);` with `p.*/∅` N; INFERENCE: the caller FLOW fact needs a subscription to the FLOW-form rows and no covering FLOW `ret.[any]` row, B14) | `y.[any]` D | `y.[ro-any]` (TR3c): false, `y = v3` (from `w`) has no source in `p` (`nz4_read_not_ro`). If `k` returns `y`, K1 at `res = k(q);` with `q.[any-taint]/∅` N produces `res.[any-taint]/∅` N: false | NZ4 with the TR3c `ro`: unsound (a false N must fact). NF1 removes this input, and NEW has no other (NZ-R1) |
| NZE6b | `y = r.g;` | `r.*(markT)/∅` D (the FLOW row composed with `p.*(markT)/∅`, `compose` `Reference.kt:367-372`) | `y.[any](markT)` D | `y.[ro-any](markT)` (TR3): false | a false TAINT claim; no reader (the key rule reads FLOW rows only) |
| NZE6c | `n(r);` with the callee entry `z.g.[any]` (below the added fact) | `r.*/∅` D (CURRENT); the `$` D edge would give `r.[any]` D (`normalize` `Reference.kt:375-377`, LD1) | no start (`RestrictedInitialPolicy.kt:53-61`): the gap EA-S5, C2K fails; from `r.[any]` D: `z.g.*/∅` | no `r.*/∅` D input (NZ-R1): the same code gives `r.$(markT)` D, which gets no start, as C2K allows (EA1e); for an `r.*/∅` D input EA1 gives `z.*/∅` N (§4.4) | CURRENT: the gap EA-S5. NEW: no NZ4 input (NZ-R1), and EA1 closes the gap for a STAR added fact |
| NZE7 | `y = r.g;` | `r.g.*/∅` D (from `r = m(p);` with `p.*/∅` N) | `y.*/∅` D (a move) | `y.*/∅` D, identity; a read `z = y.k;` gives `z.[ro-any]` (TR3c): false | as NZE6a |
| NZE8 | `y = r.g;` | `r.$(markT)` D | none (a `$` fact is not read below) | none | correct |

NZE6c, the trace (F; the callee `n(z)` has an F pair with the entry `z.g.[rw-any]`):

```
// m(x): ret = x.f; ret.g = w;     F; the TAINT start x.*(markT)/∅ D (DS1) at an x.[rw-any](markT) entry,
//   CURRENT also its FLOW form x.*/∅ N; the pair exit of m is ret.$(markT)
// callee n(z): an F pair with the entry z.g.[rw-any] (a hand-off, §7)
// caller k:  r = m(p);  n(r);     the caller facts p.*/∅ N (FLOW) and p.*(markT)/∅ D (TAINT)
```

| Step | CURRENT | NEW |
| --- | --- | --- |
| `m`'s rows at the exit `ret.$(markT)` | the FLOW-form row `x.*/∅ → ret.[rw-any]` D restricted to `ret.$` D, then NZ4: `x.*/∅ → ret.*/∅` D (NZE6); the TAINT row `x.*(markT)/∅ → ret.$(markT)` D (NZE8) | no FLOW form (NF1): the TAINT row only (NZE8) |
| the caller facts after `r = m(p);` | `r.*/∅` D from `p.*/∅` N (a FLOW D STAR fact made by a widening, NZE6a); `r.$(markT)` D from `p.*(markT)/∅` D | `r.$(markT)` D (`nze6c_new`); `p.*/∅` N has no FLOW row to read: the TAINT entry does not admit the mark `*` (`markSub`), and NF1 removes the FLOW-form start that CURRENT shares with it (NZE6a) |
| C2 at `n(r);` for `r.*/∅` D | none (`:53-61`): breaks C2K (EA-S5) | does not occur (NZ-R1); with this input EA1 gives `z.*/∅` N, which covers `z.g` (EA-S1) and which the caller reads (EA-S2) |
| C2 at `n(r);` for `r.$(markT)` D | none | none (EA1e; `:53` needs `[any]` or `[any-taint]`): C2K holds, since the `$` fact holds only the root of `r`, which is not in the region `z.g` |

Execution, one path: `p = o1`, `o1.f = o2`, `w = v3` → `r = o2`, `o2.g = v3`. `r.g` holds `w`, not a value of `p`: the
CURRENT loss costs no route here, because the D STAR fact `r.*/∅` is itself a false identity claim (NZE6); with
another callee in place of `m` (EAE1) the same none loses a true route.

Lean: `nze6c`, `nze6c_new`; the added facts above an entry: EAC1-EAC10 (§4.4).

Where the step is right and where not:

| Step | CURRENT shape (no kinds) | NEW kind | Examples |
| --- | --- | --- | --- |
| NZ1 conclusion `$/E` → `*/E` | sound: the `$` is the identity of a moved object; the same row as a STAR start, with its alias limit | none: a `$` leaf has no kind | NZE1-NZE3 |
| NZ1 premise `x.$` → `x.*/∅` | sound: the rows follow the root object, so they hold for its subtree; the re-key lets the row read caller facts below `x` | the kind is kept; it holds on `Inst(∅)` because LX computes it there: `ro` at a call (CA18), and `rw` where an exclusion is lost for `wo` (CA19; at a cut CT6x) | NZE4, NZE5 |
| NZ4 `$` → `*` | gap at the CURRENT FLOW-form rows: the `$` is one location of a may region, the D STAR fact claims identity; D only, so no CURRENT result is unsound; one C2 difference at the next call is not traced (NZE6c) | no input (NZ-R1). With an input, a read below the fact by the TR3c, BR7c `ro` would be false, and the key rule could produce a false N must fact | NZE6, NZE7; contrast NZE8 |

No gap:

* NZ2: the exit loses its exclusion, so the restriction keeps more rows (a wider demand); the kind is kept.
* NZ3: the `$` result of an `[any]` leaf is a may location; it is right as a `$`. The gap is NZ4 after it.
* NZ5, NZ6: equal keys only; kinds join, or lift (§6).
* HN1-HN6 (§7.3): the pair kind is already `rw`, or `wo` → `rw`, where an instance widens. A pair of a re-keyed premise
  carries the NZ1 kind (NZE5).

Does not occur:

* NZ4 on an identity `$`: NZ1 runs first (`BlockRunState.kt:921`, `LoopConsumerObservation.kt:77`), and a `*` leaf stays
  whole at a `$` exit (`meetConclusion` `Reference.kt:223`).
* NZ4 on a FLOW `[any-taint]/E` leaf at a `$` exit: a FLOW must start is not admitted under a concrete entry
  (`canStoreInitial` `RestrictedInitialPolicy.kt:113-126`), and no FLOW `$` exit exists: NZ1 re-keys a B FLOW `$`
  premise before the hand-off (INFERENCE).

### 5.2 The start above its entry (IA)

Blurb: CURRENT binds a start to a demand pair only when the start is a C2 image inside the entry. The checks are
`canStoreInitial` → `insideDemand` (`RestrictedInitialPolicy.kt:113-127`, `Reference.kt:210-213`), used by
`EntryRestrictionTicket.prepare` (`Demand.kt:98-102`) and `restrict` (`Reference.kt:230-234`). It finds the pairs of
a start among the entries at or above the start path (`byEntry.lookupPrefixes`, `DemandStore.kt:79`, `:247`). The EA1
start (§4.4) is above its entry. Without IA1-IA4 it runs, but no row of it is stored (MEASURED). NEW (user:
"if we update emission rules, we also need to update summary intersection rules"). Same in F and B.

```
canStoreInitialNEW(entry, start) := canStoreInitialCURRENT(entry, start) ∨ aboveImage(entry, start)      -- IA1
aboveImage(x.p.tail(markE), x.q.*(markS)/∅) := q is a strict prefix of p ∧ tail ≠ [any-taint] ∧ renderedMark(markE, markS)
pairsOf(start)    := { pair | entryPath(pair) at, above or below the start path, the same base }        -- IA3; C5 decides
restrict(start → conclusion, pair) := start → restrictConclusionOnly(conclusion, pair.exit)              -- IA2: premise kept
handoff(start → leaf, a selected D row) := (guidancePattern(leaf), start)                                -- IA4: CURRENT code
```

| # | Rule | Content | Code (proto `96a8a7cbb`) | Label |
| --- | --- | --- | --- | --- |
| IA1 | C5 image | `canStoreInitial` accepts a STAR `/∅` start of the same base at a strict prefix of the entry path, with a rendered mark (the EA1 image, `canEmitInitial` too); `insideDemand` is not asked for it | `AboveProto.image` in `canEmitInitial` and in `canStoreInitial`'s `fits` | NEW; PROVED: every NEW start with the entry mark is in the image (`emit_in_image_new`); VECTOR: CURRENT has no EA1 start in it (`ea1_not_in_current_image`) |
| IA2 | the row | the premise of a row of the EA1 start stays `x.q.*/∅`: it is not narrowed to `x.p`. The conclusion is restricted by the pair exit, as every row is (§5 cells, NZ3; the kinds of §5 are unchanged) | none: `restrictConclusionOnly` reads only the exit | NEW rule, CURRENT code; VECTOR: a premise at the entry path is not read (`entry_start_unreadable`) |
| IA3 | the pair lookup | the pairs of a start are found among the entries at, above and below its path; IA1 decides which pair binds the start | `byEntry.around` in place of `lookupPrefixes` at `DemandStore.kt:79`, `:247` | NEW; PROVED: `lookupPrefixes` finds every CURRENT image (`image_cur_lookup`), `around` every NEW one (`image_new_around`); VECTOR: `lookupPrefixes` misses the EA1 start (`ea1_lookup_prefixes_misses`) |
| IA4 | hand-off | a selected D row of the EA1 start gives the pair (`guidancePattern(leaf)`, `x.q.*/∅`): its exit is the start, wider than the old entry `x.p`. The pair kind follows §7.3 (`k0`; `x.q.*/∅` is a FLOW STAR exit with `∅`, so HN5 does not widen) | CURRENT code | CURRENT |

Why the premise is kept (IA2): a premise narrowed to `x.p.*` lies below the caller fact `x.q.*`, which reads only
premises at or above it (§2.1, CA13). The row would not be read, and the route would be lost as without EA1.

What IA costs: the rows of the start from the locations of `x.q` outside `x.p` are kept when they meet the exit, and
the next run gets the wider exit `x.q.*/∅` (IA4). Kinds: the §5 cells read the conclusion and the exit only, so IA
changes no kind (`restrict_forget`). The kinds of the rows are relative to the start premise `x.q.*/∅`, as for every
start (§2.1 reads them at the caller premise, EA-S2).

| # | Pair of `m` (consumer run) | EA1 start | Row | Restricted row | Next pair (IA4) | Label |
| --- | --- | --- | --- | --- | --- | --- |
| IAE1 | (`ret.f.[ro-any]`, `y.*/∅`), B run 2 (EAE1) | `ret.*/∅` N | `ret.*/∅ → y.h.[ro-any]` D | the same: `y.h` is below the exit `y.*/∅` | F: (`y.h.[ro-any]`, `ret.*/∅`), pair kind `ro` | MEASURED (proto) |
| IAE2 | (`ret.f.[ro-any]`, `y.g.*/∅`) | `ret.*/∅` N | `ret.*/∅ → y.h.[ro-any]` D | none: `y.h` is apart from the exit `y.g` (§5 cells) | — | INFERENCE (code read) |
| IAE3 | two pairs (`ret.f.[ro-any]`, `y.*/∅`) and (`ret.g.[rw-any]`, `z.*/∅`) (EA1g) | one start `ret.*/∅` N, bound to both pairs (IA3) | `ret.*/∅ → y.h.[ro-any]` D, `ret.*/∅ → z.[rw-any]` D | each row under the pair whose exit it meets | F: (`y.h.[ro-any]`, `ret.*/∅`) and (`z.[rw-any]`, `ret.*/∅`) | INFERENCE |

## 6. Summary storage: subsumption

Blurb: the kind is part of the fact (round 40). At an equal position the kinds join into one row (Q-A); a join that
changes the kind gives a new fact, which is delivered (DV1). A row of another position is dropped only under an `rw` row
(the CURRENT `[any]`) or, as CURRENT, under a row without a kind; an `ro` or `wo` row drops no other row, and both rows
stay (Q-B, DV-K). The same law in F and B. Round 41: a derivation that excludes a mark adds no flow for it, so the join
keeps the joined kind (LF9, ST10, ST11).

```
insertNEW(store, row) :=                                                                  -- round 40; round 41: LF9
  if a stored row has position(row) then
       that row becomes kind(stored) ⊔ kind(row)            -- Q-A: one row; a changed kind is a new fact (DV1)
                                                            -- LF9: no rw for a mark that one derivation excludes
       if it became rw: it drops the rows that it covers    -- the CURRENT cover of an [any] row
  else if a stored row drops row then row is dropped
  else row :: (store without the rows that row drops)
drops(stored, row) := covers(stored, row) (CURRENT) and kind(stored) ∈ {rw, none}   -- none: STAR, `$`, [any-taint]
forget(insertNEW): the CURRENT rows and the rows that an ro or wo row covers (DV-K); the same facts
```

A stored row and a new row with one position and kinds `ro` and `wo` are two facts until the join makes the `rw` row;
the store keeps one row per position. With every kind `rw` the law is CURRENT (`insertKeep_rw`).


Why only `rw` drops a row. `lift(covered)` (LF1-LF9 below) is the kind that the flows of one covered row give on the
region of the covering row. A cover with `lift(covered) ⊑ kind(covering)` is sound for that pair
(`permitted_cover_sound`), but a store law cannot use it:

* Z1 (order). With the join of Q-A, a row that an `ro` or `wo` row dropped cannot join a later row at its own position:
  `x.*/∅ → ret.[wo-any]` D, then `x.*/∅ → ret.f.[ro-any]` D, then `x.*/∅ → ret.f.[wo-any]` D give
  `ret.f.[rw-any]` and `ret.[wo-any]`; the order `ret.[wo-any]`, `ret.f.[wo-any]` (dropped, LF1), `ret.f.[ro-any]` gives
  `ret.f.[ro-any]` and `ret.[wo-any]` (`permitted_order_vector`; on the real order rows of §11.1, TAINT and FLOW:
  `insertPermitted_order_vector`).
* Z2 (derivations of a row without a kind). A STAR row holds the derivations of the STAR rows that it covered: CURRENT
  `subsumes` lets `x.*(markT)/∅ → ret.*(markT)/∅` D cover `x.*(markT)/∅ → ret.*(markT)/{g}` D. LF5 reads "the covering
  kind stays" from the `/∅` row, but the `/{g}` derivation gives `rw` (LF5). The round-39 lift-join gave
  `ret.[ro-any](markT)` after the order `/{g}`, `/∅`, `[ro-any]`, and `ret.[rw-any](markT)` after the order `[ro-any]`,
  `/{g}`, `/∅`: in the first order `ro` is claimed on a derivation that is not `ro` (`z2_vector`, `insertLift39_order_vector`).
* An `rw` row claims nothing, so every drop by it is sound (`insertRw_permits`), and the round-40 store does not depend
  on the order (`insertRw_order_triples`; on real rows `insertNew_order_taint`, `insertNew_order_flow`).

The lift of one covered derivation (per pair; round 40 does not apply it in the store, it gives Z1 and Z2):

| # | Covered row | Position | `lift` | Why | Lean |
| --- | --- | --- | --- | --- | --- |
| LF1 | `x.*/∅ → ret.f.[wo-any]` D | below | `wo` | a wider region keeps `wo` | `liftBelow_sound` (`cut_keeps_wo`) |
| LF2 | `x.*/∅ → ret.f.[ro-any]` D | below | `rw` | in this derivation `ret.g` has no source (not `ro`); an `ro` row claims no `wo` | `liftBelow_ro_vector`, `sub_read_not_wo` |
| LF3 | `x.*/∅ → ret.f.[rw-any]` D | below | `rw` | no claim | `rw_holds` |
| LF4 | `x.*(markT)/∅ → ret.f.*(markT)/factExcl` D (identity, DS1) | below | `wo` if `factExcl ⊆ premiseExcl` (every premise location lands below `ret.f`), else `rw` | as the cuts CT1, CT2 | `cut_star_wo`, `cut_not_ro`, `cut_star_exclusion_not_wo` |
| LF5 | `x.*(markT)/∅ → ret.*(markT)/factExcl` D (identity) | at, tail `*` | `factExcl = ∅`: `ro` and `wo` both hold for this derivation; `factExcl ≠ ∅`: `rw` | identity on `Inst(factExcl)`: an excluded location has no source, and its premise location has no target | `start_identity`, `ro_region_widen_vector`, `cut_star_exclusion_not_wo` |
| LF6 | `a.*/∅ → ret.*/∅` D, FLOW (an NZ4 output) | at or below | — | does not occur in NEW (NZ-R1) | — |
| LF7 | `x.*(markT)/∅ → ret.$(markT)` D | at | `rw` | one premise location (CT6') | `exact_target_not_ro`, `exact_target_not_wo` |
| LF8 | `x.*(markT)/∅ → ret.[any-taint](markS)/∅` D (MD1-MD7) | at or below | `rw` | a D must fact is a may fact (K.2) | `rw_holds` |
| LF9 | `x.*/∅ → ret.[ro-any]∖{markA}` D, under `x.*/∅ → ret.[ro-any]` D | at | `ro` (round 41; round 40: `rw`) | per mark on the may union (K.1): `markA` has the flows of the covering row only, so it keeps the covering kind; every other mark has the flows of both rows, and the covered row gives them its kind. Round 40 read the covered derivation alone, where `markA` has no flow (`empty_conn_rw`) | `SubsumptionDelay.join_per_mark`, `SubsumptionDelay.lf9_keep_ro`, `lf` |

| # | Dir | Stored row | New row | After: OLD | After: NEW (round 41) | Label, reason |
| --- | --- | --- | --- | --- | --- | --- |
| ST1 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]` D (a second derivation) | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[ro-any]` D | CHANGED |
| ST2 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[rw-any]` D; `x.*/∅ → ret.[wo-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED; DV1: the `rw` row is a new fact, delivered once (`changes_le_one`) |
| ST3 | F, B | `x.*/∅ → ret.[rw-any]` D | `x.*/∅ → ret.[ro-any]` D; `x.*/∅ → ret.[wo-any]` D; `x.*/∅ → ret.[rw-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED, no delivery |
| ST4 | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.[wo-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[wo-any]` D | CHANGED |
| ST5 | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.[ro-any]` D; `x.*/∅ → ret.[rw-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D | CHANGED; DV1, as ST2 |
| ST6 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[rw-any]` D (below, same layer) | new row dropped | both rows stay | CHANGED (Q-B; DV-K) (`st6`) |
| ST6a | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[ro-any]` D (below) | new row dropped | both rows stay | CHANGED (Q-B; DV-K) |
| ST6b | F, B | `x.*/∅ → ret.[wo-any]` D | `x.*/∅ → ret.f.[wo-any]` D (below) | new row dropped | both rows stay | CHANGED (Q-B, Z1: LF1 holds for the pair; DV-K) |
| ST6c | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.f.[wo-any]` D (below) | new row dropped | both rows stay | CHANGED (Q-B; DV-K) |
| ST6d | F, B | `x.*/∅ → ret.[rw-any]` D | `x.*/∅ → ret.f.[ro-any]` D; `x.*/∅ → ret.f.[wo-any]` D; `x.*/∅ → ret.f.[rw-any]` D | new row dropped | new row dropped; the stored row stays `x.*/∅ → ret.[rw-any]` D | CURRENT |
| ST7 | F, B | `x.*/∅ → ret.f.[rw-any]` D | `x.*/∅ → ret.[ro-any]` D (above) | stored removed, new added | both rows stay | CHANGED (Q-B; DV-K) (`st7`) |
| ST7a | F, B | `x.*/∅ → ret.f.[wo-any]` D | `x.*/∅ → ret.[wo-any]` D (above) | stored removed, new added | both rows stay | CHANGED (Q-B, Z1; DV-K) |
| ST7b | F, B | `x.*/∅ → ret.f.[wo-any]` D | `x.*/∅ → ret.[ro-any]` D (above) | stored removed, new added | both rows stay | CHANGED (Q-B; DV-K) |
| ST7c | F, B | `x.*/∅ → ret.f.[ro-any]` D | `x.*/∅ → ret.[rw-any]` D (above) | stored removed, new added | same | CURRENT |
| ST7d | F, B | `x.*/∅ → ret.[ro-any]` D and `x.*/∅ → ret.f.[ro-any]` D (ST6a) | `x.*/∅ → ret.[wo-any]` D | one row `x.*/∅ → ret.[any]` D | one row `x.*/∅ → ret.[rw-any]` D: the join (Q-A) gives `rw`, which drops `ret.f.[ro-any]` | CHANGED; DV1 (`st7d`) |
| ST8 | F, B | `x.*/∅ → ret.*/∅` N | `x.*/∅ → ret.[ro-any]` D | two rows (layers differ) | same | CURRENT (`O1FlowStar.star_not_cover_may`) |
| ST9 | F, B | `x.*(markT)/∅ → ret.[rw-any](markT)` D | `x.*(markT)/∅ → ret.*(markT)/∅` D; `x.*(markT)/∅ → ret.f.*(markT)/∅` D (TAINT; in run 1 also FLOW, DS4, DS5) | the `[any]` row covers it | the `[any]` row covers it; it stays `[rw-any]` | CURRENT kind |
| ST9a | F, B | `x.*(markT)/∅ → ret.[ro-any](markT)` D | `x.*(markT)/∅ → ret.f.*(markT)/∅` D (TAINT identity, below) | the `[any]` row covers it | both rows stay | CHANGED (Q-B; DV-K) (`st9`) |
| ST9b | F, B | `x.*(markT)/∅ → ret.[ro-any](markT)` D | `x.*(markT)/∅ → ret.*(markT)/∅` D (TAINT identity, at) | the `[any]` row covers it | both rows stay | CHANGED (Q-B, Z2: the STAR row can hold a `/{g}` derivation; DV-K) (`z2_vector`) |
| ST10 | F, B | `x.*/∅ → ret.[ro-any]∖{markA}` D | `x.*/∅ → ret.[ro-any]∖{markB}` D (one root and tail, other mark exclusions) | one row `x.*/∅ → ret.[any]` D: the mark exclusions intersect (`FlowGroup.insert` `Groups.kt:37-49`) | one row `x.*/∅ → ret.[ro-any]` D: the intersection, the join `ro ⊔ ro` (round 41, LF9; round 40: `ret.[rw-any]`, DV1); a `[wo-any]∖{markB}` row gives `ret.[rw-any]` (K.4) | CHANGED (an equal position, Q-A; LF9) (`st10_st11`) |
| ST11 | F, B | `x.*/∅ → ret.[ro-any]` D | `x.*/∅ → ret.[ro-any]∖{markA}` D (at, more excluded marks) | new row dropped | new row dropped; the stored row stays `x.*/∅ → ret.[ro-any]` D (round 41, LF9; round 40: it became `ret.[rw-any]`, DV1) | CHANGED (kinds; LF9) (`st10_st11`) |

PROVED: `st10_st11` (round 41: LF9), `insertNew40_order` (the round-40 law gives the same claims in each order);
`insertKeep_rw` (with every kind `rw` the store is CURRENT), `insertRw_permits` (every drop is by an `rw` row),
`keep_both_grows` (Q-B: two rows where CURRENT keeps one), `rejoin_removes`, `st7d` (a join to `rw` drops the rows
below), `changes_le_one`; bounded checks: `insertRw_order_triples`, `insertNew_order_taint`, `insertNew_order_flow`
(one store for every order); vectors: `permitted_order_vector` (Z1), `z2_vector`, `insertLift39_order_vector` (Z2),
`proto_store_grows`, `proto_store_order_dependent` (round 2: `ro` in the group key and no `rw` cover). The engine form:
`ApSpec.AnyKindsImpl` (`group_eq_spec`, `delivery_eq_spec`). Re-delivery: DV1 (§8.5).

Where else a cover meets kinds (VERIFIED in code):

| # | Site | What covers what | NEW (round 40) |
| --- | --- | --- | --- |
| LJ1 | `FlowGroup.subtractSubsumed` `Groups.kt:183`, `compactPacket` `:163`, `canonicalize` `:86` | a FLOW `[any]` leaf covers leaves at or below it (same layer, mark exclusion ⊆) | only an `rw` leaf covers; an `ro` or `wo` leaf covers only the equal leaf of its own kind (the same fact), and its tree is not compacted: ST6-ST7d |
| LJ2 | `FlowGroup.insert` `Groups.kt:37-49` | two FLOW trees with one root and tail and other mark exclusions: one tree with the intersection | an equal position (Q-A): one tree with the intersection; its kind is the join of the kinds: a derivation that excludes a mark adds no flow for it (round 41, LF9; ST10, ST11) |
| LJ3 | `TaintGroup.canonicalize` `Groups.kt:285`, `subtractSubsumed` `:372` | a TAINT `[any]` leaf covers `$`, `*`, `[any-taint]` and `[any]` leaves at or below | only an `rw` leaf covers (ST9); an `ro` or `wo` tree covers only its own equal leaves and is not compacted (ST9a, ST9b). |
| LJ4 | `removeFlowCovered` `FlowBackedCoverage.kt:39-57` via `FlowBackedSummaries.normalize` `:136-149` and `addPacket` `:95-131` | the FLOW `[any]` row of the FLOW form of a premise covers TAINT `[any](markT)` leaves (and TAINT STAR leaves at equal paths) of the TAINT premise at or below (`flowInitialForCoverage` `:8-14`: the same locations; FLOW premises at prefix paths: `coveringFlows` `FlowBackedSummaries.kt:19-33`) | only an `rw` FLOW leaf removes TAINT leaves; the FLOW row never changes. The stores with `replaceCovered = true` (B17, CLOSED): RunSummaryStore summaries and port summaries (`BlockRunState.kt:55`, `:60`), PublicationIndex (`BlockSummaryLinks.kt:125`, `RunManager.kt:77`), RecordStore (`RecordStore.kt:145`); MethodEdges has `replaceCovered = false` (`:89`, `:121`). NF1: it acts only where a FLOW start of the same path runs (a FLOW pair, the static carry); CURRENT gives one next to every TAINT STAR start (NF1e) |
| LJ5 | `removeAlignedFlowCovered` `AlignedFlowRelations.kt:26-40` | N STAR rows only | no `[any]`: no kind |
| LJ6 | `mergeMustOverlap` `Groups.kt:142`, `promotion` `:105`, `mergeSpanExclusions` `:323` | `[any-taint]` and STAR leaves only | no `[any]`: no kind |
| LJ7 | `mergeAddDelta` in `packRestrictedSelections` `Demand.kt:128-130`, `finalMembershipPart` `AlignedFlowRelations.kt:44-65` | a union at equal positions, no cover | join (Q-A; NZ5) |
| LJ8 | H1S, `subsumeTaintLane` `Groups.kt:398` via `HandoffLaneNormalization` `:11-46` | TAINT rows of one lane lose covered coordinates at the hand-off; no merge | only an `rw` leaf (or a leaf without a kind) removes a coordinate; under an `ro` or `wo` row both rows stay and make their own pairs (PD3) |
| LJ9 | HZ, `crossLayerRemaining` `CrossLayerCover.kt:21-62` | N rows cover D leaves of the same premise | none: the covered D part leaves the hand-off; the N row is not handed off (HS1) |
| LJ10 | records (`RecordStore`) | N must records | no `[any]`: no kind |
| LJ11 | `DiagonalRelations.compact` `DiagonalRelations.kt:236-262`, called from `FlowBackedSummaries.kt:63` with each FLOW row of `coveringFlows` (`:24-29`); `subtract` `:285-292` has no other caller (VERIFIED) | the diagonal half of LJ4: a FLOW row of the FLOW form of a premise removes the TAINT diagonal rows of that premise that it covers (`[any]`: at or below, `subtractCovered`; STAR: equal leaves, `subtractExact`; the `tail` argument is the tail of the covered row, not a kind) | as LJ4 (round 43): only an `rw` FLOW leaf (or a STAR leaf, no kind) removes TAINT diagonal rows; an `ro` or `wo` FLOW row removes none, and both rows stay (Q-B); the FLOW row never changes; `subtract` does not change |

## 7. Hand-off

Blurb: at the end of a run the selected rows become the demand pairs of the next run. The hand-off reads positions and
layers. NEW: the kind of the producer row crosses as the pair kind, a payload outside the pattern key (§7.3).
C2 reads it as `entryKind` (§4, PD5); the restriction does not. The run-1 → run-2 hand-off also sets the
static carry (§7.4).

### 7.1 Subsumption rules

| # | Rule | Site | CURRENT | NEW | Lean |
| --- | --- | --- | --- | --- | --- |
| HS1 | F77 selection: D rows, multi-premise rows, B ZERO rows | `selectedForHandoff` `Demand.kt:134-138` | reads the layer and the premise | same: reads no kind | `handoff_forget` |
| HS2 | HZ1: a non-ZERO single-premise D row keeps only the `[any]` part that the N rows of the same premise do not cover; ZERO, multi-premise, N and REACH rows do not change | `RunSummaries.demandEdges` `RunSummaries.kt:33-43`, `crossLayerRemainingAny` `CrossLayerCover.kt:64-67` | positions | same: reads `forget`; the kept part keeps its kind | `handoff_forget` |
| HS3 | H1S1: TAINT rows of one lane lose the coordinates that the other rows of the lane cover (in-layer law); no merge | `HandoffLaneNormalization` `HandoffLaneNormalization.kt:16-46`, `HandOff.kt:49-53` | positions | same: reads `forget`; only an `rw` row (or a row without a kind) removes a coordinate; under an `ro` or `wo` row both rows stay and make their pairs (LJ8, PD3) | `handoff_forget`, `insertRw_permits` |
| HS4 | rows of one key in one store | §6 | one row | one row per position; kinds join (K.4, Q-A); only an `rw` row drops a row of another position (§6) | `insertKeep_rw`, `insertRw_permits` |

The key rule does not remove callee rows: the callee D row stays and is handed off as now (H9).

### 7.2 Other mechanics

| # | Mechanism | Dir | CURRENT | NEW | Label, reason |
| --- | --- | --- | --- | --- | --- |
| H4 | hand-off F → B: a selected row becomes a demand pair (entry, exit) of the next run: the D row `x.*/∅ → ret.[ro-any]` of `m` gives the B pair (entry `ret.[any]`, exit `x.*/∅`) (`projectSummaryGuidance` `HandoffCompactor.kt:111-125`, called at `BlockHandOff.kt:39-50`; `guidancePattern` `StaticGuidance.kt:50-57`) | F → B | the pair (`ret.[any]`, `x.*/∅`) | the pair (`ret.[ro-any]`, `x.*/∅`): pair kind `ro` (DC1); B reads `wo` on `ret` (§7.3) | CHANGED: a payload (`transport_sound`); C2 reads it (PD5) |
| H5 | hand-off B → F, as H4: the B row `ret.*/∅ → a.[ro-any]` D (K13) gives the F pair (entry `a.[any]`, exit `ret.*/∅`) | B → F | the pair (`a.[any]`, `ret.*/∅`) | the pair (`a.[ro-any]`, `ret.*/∅`): pair kind `ro`; F reads `wo` on `a` | as H4 |
| H3 | saved records (R1: N singleton records), e.g. `a.[any-taint]/∅ → ret.[any-taint]/∅` N | F, B | N rows: no `[any]` | nothing to carry | CURRENT |
| H7 | record views: in B, `y = w(x);` reads the F record `a.[any-taint]/∅ → ret.[any-taint]/∅` N through the view `ret.*/∅ → a.[any]` D (RV1, RV2); a B → F view does not occur (RV3, §2.4) | F → B | `x.[any]` D | `x.[wo-any]` | CHANGED (`must_view_wo`, `transport_sound`) |
| H2 | store and prepared output programs (the caller-side compiled rows), e.g. the row `x.*/∅ → ret.[ro-any]` D of `m` in the program applied at `r = m(a);` | F, B | the row `x.*/∅ → ret.[any]` D | the row keeps `ro` as the payload of its `[any]` leaf | CHANGED (`transport_sound`: same direction, identity) |
| H6 | the C2 entry index, C5 keys, guidance patterns, e.g. the entry `x.[any]` of `m` in `entries` (`DemandStore.kt:550`) | F, B | patterns | the patterns have no kind; the pair keeps the kind; the C2 entry index keeps `entryKind`, a payload outside the key (PD5) | CHANGED: the index payload |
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
| HN7 | a mark-`*` STAR entry loses its exclusion (`guidancePattern`, `DemandStore.kt:443`) | entry | `x.p.*/demandExcl` | `x.p.*/∅`; NEW: the pair keeps `demandExcl` as a payload, read by EE1 (§4.5) | none: a STAR entry has no pair kind (DC10) | — |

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
| PD1 | `DemandStore.Builder.add`: `seen.add(method to owned)`, `scopedRows.add(key to owned)` `DemandStore.kt:464` | two equal pairs after normalization, one key | one pair; pair kinds join; the entry exclusions meet (∩, EE1) | two F rows of `m`: `x.[any-taint]/{g} → ret.[ro-any]` D (DC4) and `x.[any-taint]/∅ → ret.[wo-any]` D (DC6) both give (`ret.[any]`, `x.[any]`): `ro ⊔ wo = rw` |
| PD2 | `controlRows`, `scopedControls` `DemandStore.kt:498` | equal control pairs | join (`rw ⊔ rw = rw`) | DC11 from two B ZERO rows |
| PD3 | H1S `HandoffLaneNormalization` (before projection) | a TAINT row covers another row of its lane | only an `rw` covering row removes the coordinate; under an `ro` or `wo` row both rows stay, and each makes its pairs with its own kind (LJ8, round 40) | `x.*(markT)/∅ → ret.[ro-any](markT)` D and `x.*(markT)/∅ → ret.f.*(markT)/∅` D: the pair of the `[ro-any]` leaf has kind `ro`; the STAR leaf makes its pair with no kind (DC10) |
| PD4 | HZ `crossLayerRemainingAny` (`RunSummaries.kt:33-43`) | N rows cover a part of a D row | the kept part keeps its kind; the covered part leaves (LJ9) | — |
| PD5 | the C2 entry index `entries.add(demand.entry, demand.entry)` `DemandStore.kt:550` | many pairs, one entry pattern | CURRENT: no kind, C2 reads `forget` (§4). NEW: the index keeps `entryKind`, the join of the pair kinds, a payload outside the key; ES1, ES2 and ES3 read it (§4); and `entryExcl`, the intersection of the entry exclusions, which EE1 reads (§4.5) | `ret.[ro-any]` and `ret.[wo-any]` of two pairs: one entry `ret.[any]` |
| PD6 | `byEntry`, `byExit` `DemandStore.kt:551-552` | a pair id per pair | the pair keeps its kind | — |
| PD7 | C5 keys, guidance and cleaner patterns, request answers, sink literals, `meet` (`HandoffServiceKeys.kt:72,77`, `StaticGuidance.kt:52`, `RunMethodCallServices.kt:282`, `meet` `Reference.kt:135-142`, `answer` `:535-540`) | patterns | no kind | — |

### 7.4 The run-1 → run-2 static carry (SC)

Blurb: run 1 does not take a static value into a callee or a loop block: the static walker turns such a row into a
guidance seed (`erasesRun1StaticSummary` `BlockRunState.kt:973-975`, `:943-944`). The run-1 → run-2 hand-off sets the
shared static carry instead (`HandOff.kt:125`): in run 2 a static fact at a call asks the callee for the flow of its own
slot. An instance value has a FLOW start in run 1 and so a FLOW pair after the hand-off; the carry is the run-2 form of
that start for a static value. CURRENT gives the carry the mark of the fact: a static `[any](markT)` fact gets the
concrete STAR start `S.p.*(markT)/∅` D, which C5 rejects (the run-2 STAR/STAR clause needs `1 < 1`, `canEmitInitial`
`RestrictedInitialPolicy.kt:101-104`), and only the FLOW form carries the value (E19, history §9). NEW: C2 reads the
carry with the mark `*` (SC1), so the FLOW form has no job left (NF1b).

```
SC1  carryC2(a) := (g, g),  g := guidancePattern(a) with the mark *     -- C2, from the added leaf a (DemandStore.initials :177)
SC2  carryC5(j) := CURRENT: (guidancePattern(j), the same)               -- C5 route 3, from the start j after NZ1 (DemandStore.intersect :253)
SC3  run 2 only (validateIncoming :98); the carry rows cross to run 3 as records and pairs (H3, H4)
```

| # | Static added fact (run 2) | C2 start: CURRENT | C2 start: NEW (SC1) | C5 (SC2, CURRENT) | Label |
| --- | --- | --- | --- | --- | --- |
| SC1a | `S.p.[any](markT)` D (every static fact of the B run 2 is D) | `S.p.*(markT)/∅` D and the FLOW form `S.p.*/∅` N | `S.p.*/∅` N | `S.p.*/∅`: admitted by the EXACT image; exit `S.p.*/∅` | CHANGED: one start, N |
| SC1b | `S.p.$(markT)` | `S.p.$(markT)`, the layer of the fact | `S.p.$` N | NZ1 re-keys the start to `S.p.*/∅` before C5: as SC1a; exit `S.p.*/∅` (SC-C3) | CHANGED: a FLOW `$` start |
| SC1c | a FLOW fact (mark `*`) | CURRENT | same: the mark is already `*` | CURRENT | CURRENT |
| SC1d | a TAINT start of a hand-off pair at `S.p` | — | — | its own carry (CURRENT), and its own pair | CURRENT |

| # | Claim | Content | Status |
| --- | --- | --- | --- |
| SC-C1 | the need of the FLOW form is served | E19 (`TwinProbeStaticCopyTest`, the static test) and E20 (`LoopBlocksIntegrationTest`, two loops) report their findings without the FLOW form | MEASURED |
| SC-C2 | C5 admits the starts of SC1 | `S.p.*/∅` (mark `*`, `∅`): the run-2 STAR/STAR clause fails, the EXACT image `S.p.$` under `S.p.*/∅` passes (`canStoreInitial` `:114-120`; `canEmitInitial` `:97-100`); `S.p.$`: EXACT under EXACT at C2, and C5 reads its NZ1 key `S.p.*/∅` as for SC1a | VERIFIED (code read); MEASURED by SC-C1 |
| SC-C3 | the carry exit is STAR: no NZ4 at the carry rows | C5 builds the carry pair from the premise after NZ1. `retainSummary` normalizes the FLOW pair (`normalizeFlowSummary` `BlockRunState.kt:921`; the loop path `LoopConsumerObservation.kt:77`) before C5 (`:946-951`); a FLOW premise has a FLOW tree (K6, `checkKinds` `BlockRunState.kt:731`), so a FLOW `$` start `S.p.$` reaches C5 as `S.p.*/∅`, and `staticCarry(member)` (`DemandStore.kt:253`) gives the exit `S.p.*/∅`. A prepared plan is not used in run 2 or under a carry (`DemandStore.kt:67-69`). A STAR exit keeps an `[any]` leaf at its path (`meetConclusion`), so NZ3f and NZ4 do not occur. CURRENT is the same for a FLOW `$` static fact (SC1c) | VERIFIED (code read) |
| SC-C4 | no TAINT start from the C2 carry | a TAINT fact reads the FLOW rows of its slot with its own mark (the read, §2: `markSubPart` `Summary.kt:79-84`, `MarkGate.kt:33`), as it reads the run-1 FLOW records of an instance value. TAINT starts at a static slot come only from hand-off pairs (SC1d) | INFERENCE |
| SC-C5 | less demand | the FLOW starts give N rows (records, H3) where the CURRENT carry made a D pair per static slot fact | MEASURED (history §10.1) |

| # | Risk | Effect | Check |
| --- | --- | --- | --- |
| SC-K1 | a mark event of the callee on the slot (a cleaner of one mark, an `IsMarked` condition) is not read by a FLOW row; the CURRENT TAINT `$` start of SC1b read it | a TAINT fact passes where CURRENT cleaned it: a possible extra finding (precision, not soundness); the same trade-off as for an instance value | the gate: reports equal (MEASURED on the gate projects) |

Code (NEW): at `DemandStore.kt:177` C2 offers the carry entry with the mark `*` (`guidancePattern(leaf)` with
`MarkSlot.STAR`); `staticCarry` stays for C5. No other site changes.

# Part B. Analysis, examples, open questions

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
| emission (§4) | F, B | equal, except ES1-ES3 and CP1 (DV-E), NF1 (DV-F), SC1 (DV-S) and EE1 (none through an excluded field, §4.5); every location of a NEW start lies in a CURRENT start (DK3) | fewer: a `$` start for a STAR start or for a must start; below: none or one; NF1: one N start less per concrete STAR start; SC1: one N start for a TAINT start and its FLOW form | ES2b: an N STAR added fact gives an N `$` start for a D STAR start | `emission_forget` (other entries), `new_covered_by_current`, `c2_contract_new`, `em1` |
| emission above an entry (§4.4, EA1) | F, B | a STAR start where CURRENT has none (DV-A) | more: one start per STAR added fact above an entry, and its rows | none | `ea1_current_none`, `emit_new_readable` |
| demand intersection (§5) | F, B | equal: the exit kind and the pair kind are not read; IA1-IA4 (§5.2) admit the EA1 start and keep its premise (DV-A) | equal for every other start | none | `restrict_forget`, `emit_in_image_new`, `image_new_around` |
| summary edge normalization (§5.1) | F, B | equal (NZ1 changes a kind, NZ4 a claim; NZ5c gives a cut leaf its CT kind) | equal | none | `restrict_forget`, `wo_inst_widen_vector` |
| storage (§6) | F, B | the facts are equal; a row under or over an `ro` or `wo` row stays (DV-K) | more rows (DV-K); DV1: one more delivery per change of a stored kind (a new fact) | none | `insertKeep_rw`, `insertRw_permits`, `keep_both_grows`, `insertRw_order_triples`, `changes_le_one`, `delivery_eq_spec` |
| hand-off (§7) | F, B | equal: the pair kind is a payload; equal pairs join (PD1, PD2) | equal | none, except H9 | `handoff_forget`, `transport_sound` |

Semantic scope: the changes are the kind payload (both directions), the key rule (§2.3), the C2 rules ES1, ES2,
ES3 and CP1 (DV-E), NF1 (DV-F), the static carry SC1 (DV-S), EA1 with IA1-IA4 (DV-A), EE1 (§4.5), CL10 (DV5) and the
store law (§6: Q-A, Q-B, DV-K). Unchanged: paths, tails, exclusions and layers of every other result; premise
matching; sources, sinks, marks, mark checks; restriction (except IA1 and IA3 for the EA1 start, DV-A); hand-off form (a pair carries a payload, §7.3) and saved
records; FL+1 caps, run order. Changed by round 40: equality and hash include the kind (it is part of the fact).

| Hidden-change check | Result |
| --- | --- |
| data-class equality and hash | the kind is part of the fact (round 40): it is in `equals`, `hashCode`, the group key and every key that holds the tail; two kinds at one position are two facts until the store joins them (Q-A). The split of `proto_store_grows` (round 2: `ro` in the group key, no `rw` cover) does not recur: `rw` drops `ro` and `wo` rows (ST6d, ST7c), and the join leaves one row per position |
| demand pair equality | the pair kind is outside `DemandPattern` equality, `seen`, `scopedRows`, `controlRows` and the entry index (PD1-PD7); with it inside, one pair per kind: more demand rows |
| transports | every transport of a row carries the kind (H2, H7); a transport that loses it gives `rw` = CURRENT |
| reversal | a row read in the other direction has `reverse(kind)` (K.3) |
| new events | DV1: a change of a stored kind (`ro → rw`, `wo → rw`) is a new fact, delivered once (`changes_le_one`; engine: `delivery_eq_spec`, `deliveries_le_two`); a cover changes no kind |
| new rows | DV-K: a row that an `ro` or `wo` row covers stays (Q-B, §6) |
| result changes | DV-N (§8.3, §8.5): reports can change where the produced fact is sound |
| new assumption | none in the rules; A1 is an assumption of the analysis only (§8.3) |
| new flag | none (R3-4) |

### 8.2 Carriers and readers of the kind

Blurb: what holds a kind, what reads it, and where `wo` comes from.

Carriers: the kind is part of an `[any]` fact (round 40, user: "keep inside the fact"): of a fact, a row leaf, a record
and a view, in their equality and hash and in the group key. A demand pair carries the kind of its leaf; pairs with one
pattern key join their kinds (PD1, the hand-off form of Q-A; B15). Patterns have no kind (PD7). The default `[any]`
tails of D FLOW leaves (`ApOut.kt:27,34`, `Conclusions.kt:25,77,85`, `ApManager.kt:147,151`, `DiagonalDelta.kt:17`) carry
the kind of the leaf; they are not a kind source.

Readers:

* the key rule (§2.3) reads the kind of a FLOW row;
* C2 (§4) reads `entryKind`, the joined pair kind of an `[any]` entry (PD5): ES2 at a TAINT `[ro-any](markT)` entry and
  ES3 at a `[wo-any]` entry, ES1 at a FLOW `[ro-any]` entry. C2 reads the pair kind as
  written, the producer claim, not `reverse(pairKind)` (K.3); the C2 index keeps it (PD5); it is fixed during a run
  (K.4).

Re-delivery (K.4) reads a change of a kind, not a kind. The restriction does not read the pair kind. So the TAINT row kinds and the run-1 `rw` change no result. The pair kinds change the
starts: fewer starts by ES2 and ES3, with the results equal by E2-S1-E2-S3 and E3-S1-E3-S4 (gate E3D3). CL10
changes the shape of a TAINT D fact (DV5).

`wo`: computed at CT1, CT4, CT6, CT8 (cuts; also at the C5 cut, NZ5c), RV1, RV2 (views), CA7-CA9 (calls; CA15, CA16 by
LX; moves: MV2), S1 and S3 (identity; stored as `ro`); RV3 and BR8 do not occur (§2.4, §3.2). Carried by moves, the
store join (`wo ⊔ wo = wo`), the restriction at or below the exit (§5), records, prepared programs and demand pairs
(§7.3). Read by `reverse`, and as a pair kind by ES3 (§4.3); a change `wo → rw` is re-delivered (K.4).
No rule reads a row `wo` or a reversed `ro`.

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

The analysis kinds (`stepCovered` in the Lean model) give `rw` wherever the must start can lose the covering result;
they are below the NEW kinds (`covered_step_le`, `covered_run_le`).

### 8.4 What the premise-instance meaning loses

Blurb: kinds are relative to the premise instance; C2 gives every FLOW STAR start `∅` (§4); the key rule and `callKind`
read the exclusion of the caller fact. Two cases lose a claim that a start with the caller exclusion would keep.

| # | Code | Caller fact | Callee row | CURRENT | NEW | With a start `x.*/{g}` | Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Q1 | `r1 = m1(a);` | added fact `a.[any-taint]/{g}` N at `x` | `x.*/∅ → ret.[ro-any]` D, `ret` from `x.f` (E12) | `r1.[any]` D | `r1.[rw-any]` D: `{g} ⊄ ∅`, no produce (K2) | the produced `r1.[any-taint]/∅` N | `e12_target_tainted`, `e12_premise_not_inside`, `e12_no_produce` |
| Q5 | `y = w(x);` | `x.*/{g}` N at `a` | `a.*/∅ → ret.[ro-any]` D, `ret` from `a.f` | `y.[any]` D | `y.[rw-any]` (CA2) | `y.[ro-any]` (`cover_at`) | `c1_lost_precision` |

Q1 and Q5 need a STAR start with the exclusion of the caller fact; C2 gives `x.*/∅` (VERIFIED, §4), and a second start
`x.*/{g}` fails R0.count. So they stay: a MUST added fact keeps the must start at `[wo-any]` and `[rw-any]` entries, and
there is no slot `[ro-any]/excl`. Key-rule firings lost by Q1 are not measured (B7).

### 8.5 Deviations from R0

| # | Deviation | Size | Status |
| --- | --- | --- | --- |
| DV1 | Kind decay (conservative join, Q-A): when a join changes a stored kind, the store holds a new fact (`ro → rw`, `wo → rw`) and delivers it to the callers that applied the row. `ro → rw` (ST2, ST7d; round 41: not ST10, ST11, LF9): there the key rule no longer fires, so they get the D reply; the produced fact of the first delivery stays (sound on its derivation), so such a caller has one fact more than CURRENT. `wo → rw` (ST5, as ST2): the caller kinds made from the row (`wo` of CA7-CA9, `ro` after a reversal, RV1) become `rw`. A cover changes no kind (round 40). No new edge, start or demand row. | at most one change per row (`changes_le_one`); the engine delivers a position at most twice (`deliveries_le_two`) | B2 |
| DV-K | Keep both (Q-B, round 40): a row that an `ro` or `wo` row covers stays (ST6-ST7b, ST9a, ST9b; LJ1, LJ3, LJ4, LJ8, LJ11), where CURRENT keeps one row. Each extra row is covered by a stored row, so its results are facts that CURRENT also gives (subsumed); they are delivered, so callers get more subsumed facts, and the hand-off more pairs (LJ8). A join to `rw` drops the kept rows (ST7d) | rows per `ro` or `wo` row with a covered row; not measured | B16 |
| DV-N | Layer change: a produced fact that no N result of the must start of the same added fact covers (§8.3) | see below | B9 first |
| DV-E | Starts at an `[ro-any]` entry (§4): ES2 (TAINT) and ES1 (FLOW) give the `$` start of a STAR entry at or above the entry, and below it no start (ES2) or the companion `x.p.$` N only (ES1). At a `[wo-any]` entry ES3 drops the companion below the entry, and at a TAINT entry CP1 drops it (§4.3.1). The consumer run has fewer facts: no reads below the start. Results stay equal only with PO-E2-1..8 (ES2), ES-S2..S5 (ES1), E3-S3, E3-S4 (ES3) and CP-S3, CP-S4 (CP1); the C2 contract of the starts is PROVED (`c2_contract_new`), the INFERENCE steps are not | fewer starts and consumer facts; not measured | a gate before they land (ESD3, E3D3, CPD3); ES2: §4.2.2 with EA1 |
| DV-F | NF1: no FLOW form next to a concrete-mark STAR start (§4); an N result below the entry can come later or as D (NF1c) | one N start less per concrete STAR start | MEASURED: reports equal on the gate projects; G1 (§10.1) |
| DV-S | SC1 (§7.4): in run 2 a static TAINT added fact gets the FLOW start of its slot, where CURRENT gives a TAINT start (SC1a, SC1b); a mark event of the callee on the slot is not read (SC-K1) | fewer starts and D pairs (SC-C5) | MEASURED: reports equal on the gate projects |
| DV-A | EA1 (§4.4) with IA1-IA4 (§5.2): a STAR added fact strictly above a demand entry gets the start at its own path, where CURRENT gives none; the start's rows are kept under the entry's pairs by the exit only, and its D rows hand off pairs whose exit is the start (wider than the old entry). New propagation, rows and demand. Reports can gain findings that CURRENT loses (EAE1: a recall fix, not a precision change) | one start per STAR added fact above an entry, and its rows; wider exits after it; not measured on projects | MEASURED on E2V1 (EAE1-EAE3, proto); a gate before it lands (EAD6, B27, B29) |
| DV3 | Memory: one kind field per fact (a tree header), both directions; the DV-K rows | bytes; DV-K rows not measured | B16 |
| DV5 | CL10: the TAINT array-element cleaner gives two D facts (`x.*(markT)/(excl ∪ {f})`, `x.f.[rw-any](markT)`) where CURRENT has one; in run 1 the kept fact equals CURRENT and the residual is extra. Reads give the same facts as CURRENT (the residual gives what the STAR fact gave at `f`). INFERENCE, not traced: at a call the residual is one more added fact (a start below the entry, §4) and at the exit one more D row | one more D fact per such cleaner on a TAINT STAR fact; not measured | B13 |

| DV-N item | Content |
| --- | --- |
| what | the caller gets the N fact `callerDst.[any-taint]/∅` where CURRENT has only the D fact `callerDst.[any]` |
| cases | DV-N1 (E16), DV-N2 (concrete-mark exit), DV-N4 (nested callee without its own must start), DV-N5 (A1 fails); DV-N3 does not occur (NZ-R1) |
| effects | N propagation instead of D after the caller; at the next calls C2 emits must starts instead of STAR starts; sinks reached in N: confirmed instead of provisional findings (a report change); less demand: no D reply, D witness, `DemandTarget` row or hand-off row for it; routes reached only in D go (allowed: every source/sink pair is kept) |
| soundness | `key_produce_sound`: the produced fact holds on the flows; a restricted FLOW run has no D STAR fact (K.2, NZ-R1); a report change is a precision gain, not an unsound finding |
| gate | DV-N report changes are allowed where the produced fact is sound (`key_produce_sound`); the other changes keep the "no unverified precision gain" gate; B9 is measured before it lands; every source/sink pair is kept, a route of a kept pair can go |

### 8.6 Must-record normalization (N0)

Blurb: a FLOW must record stays an N record (N0); `mustRec_iff_ro` is its meaning.

```
MustRec(fromExcl, toExcl, conn) ⇔ ro from Inst(fromExcl) to Inst(toExcl)          -- mustRec_iff_ro
MustRec(∅, ∅, conn) ⇔ the row src.*/∅ → dst.[ro-any]                               -- normalized_record_key
```

N0: the record is N, persisted by R1, not handed off (as now). Its B view is `wo` (RV1); a saved record result at the
caller covers a produced fact by `subsumes` like any N result. R0: exact.

MR1 (CURRENT): a must store keeps only the covering record. Of two derivations at one target, the one without a write
(`x.[any-taint]/∅ → ret.[any-taint]/∅` N) covers the record of the one with the write (`ret.[any-taint]/{g}`), and only
the first is kept. A row of the same callee joins both derivations (`x.*/∅ → ret.[rw-any]` D, CA10), so a record and a
row can disagree on a path (`n2_join_loses_disjunction`; RF1, ES-S5).

### 8.7 Overlap with landed rules

Every landed rule below stays next to the key rule; SA1 applies first. SA1 removes covered replies that the key rule
does not.

| Rule | What it does | Overlap with the key rule |
| --- | --- | --- |
| SA1 | drops D replies covered by saved-record results at a ZERO caller premise, per leaf | both act on a caller D reply; SA1 drops it when another result of the same leaf covers it, for every row kind; the key rule replaces it by an N fact, for `ro` rows only; prototype: disjoint replies (MEASURED) |
| SA2 / SA4 | block form of SA | none: the key rule acts at a call |
| SA3 | cover set | the produced fact is an N result; a covering result in the set subsumes it |
| SA7 | identity order | the key rule is order-free (`fold_perm`), except DV1 timing |
| HZ1 (HS2) | at the hand-off, leaves out the parts of non-ZERO D rows covered by same-premise N rows | sees fewer caller D rows; callee rows unchanged (H9) |
| H1S1 (HS3) | lane normalization of TAINT hand-off rows | reads `forget` |
| D2 | SA on ZERO only | the key rule acts at non-ZERO premises too, only for `ro` rows: the kind proves the taint at the row, with no look-up of results |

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

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = x.f;` `// in m1` | `x.*/∅` N | row `x.* → ret.[any]` D | row `x.* → ret.[ro-any]` D | TR1 |
| `y = x.g;` `// in m2` | `x.*/∅` N | row `x.* → ret.[any]` D | row `x.* → ret.[ro-any]` D | TR1 |
| `y = x.f;` `// in m1` | `x.[any-taint]/{g}` N, the must start | row `x.[any-taint]/{g} → ret.[any-taint]/∅` N | same | — |
| `y = x.g;` `// in m2` | `x.[any-taint]/{g}` N, the must start | none: `g` is excluded | same | — |
| `r1 = m1(a);` | added fact `a.[any-taint]/{g}` N; the `m1` rows | `r1.[any-taint]/∅` N + `r1.[any]` D | `r1.[any-taint]/∅` N + `r1.[rw-any]` D | K2, Q1 |
| `r2 = m2(a);` | added fact `a.[any-taint]/{g}` N; the `m2` rows | `r2.[any]` D | `r2.[rw-any]` D | K2 |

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

B has no key rule; the hand-off carries these kinds to the next F run as pair kinds (§7.3), and C2 reads them (§4).

**E15. A record view (RV1).** The callee `w` has the F must record `a.[any-taint]/∅ → ret.[any-taint]/∅` N:
persisted by R1, not handed off; its claim is `ro` (`mustRec_iff_ro`).

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `y = w(x);` (B) | `y.*/∅` N; the B view of the record `ret.*/∅ → a.[any]` D | `x.[any]` D | `x.[wo-any]`: the view is `wo` (`must_view_wo`) | RV1 |

The hand-off gives an F pair with the pair kind `wo` (DC2); C2 reads it (ES3, §4.3).

**E16. A layer change (DV-N1).** Callee `m2`, entry `x.[any]`; only one call, `s = m2(b);`.

| Statement | Fact before | CURRENT | NEW | Ref |
| --- | --- | --- | --- | --- |
| `s = m2(b);` | added fact `b.f.[any-taint]/∅` N, below the entry | C2: STAR start `x.f.*/∅` + `x.$`; no must start | same | §4 |
| `y = t.g;` | `t.*/∅` N in the STAR start `x.f.*/∅` | row `x.f.* → ret.[any]` D | row `x.f.* → ret.[ro-any]` D | TR1 |
| `s = m2(b);` | added fact `b.f.[any-taint]/∅` N; the row above | `s.[any]` D | `s.[any-taint]/∅` N (K1 form at `x.f`): no covering N result, DV-N1 | K1 |
| `k(s);` | CURRENT `s.[any]` D, NEW `s.[any-taint]/∅` N; entry `x.[any]` of `k` | C2: an `[any]` added fact at the entry gives the STAR start `x.*/∅` | a must added fact at the entry gives the must start `x.[any-taint]/∅` | §4 |
| `sink(s);` | CURRENT `s.[any]` D, NEW `s.[any-taint]/∅` N | reached in D (the backward run must confirm it) | reached in N: a report change (INFERENCE) | — |

## 10. Open questions

Each question has one motivating example: the code, the facts, and the result of each option. "Preferred" names the
option that the examples of this spec support.

### 10.1 G1. A Stirling run-7 storm without the FLOW form (engine; fixed later)

With NF1 (proto branch), Stirling backward run 7 sometimes gets about 1.4 M C2 offers at
`EmlProcessingUtils#decodeMimeHeader` (CURRENT about 20 k) in a loop-block replay (`LoopOutputRestriction`); run 9 then
stops at the time limit and loses 2 results and 2 provisional ones. FLOW form off: 3 storms in 13 launches; on: 0 in
13 (p ≈ 0.11). The FLOW form adds work in every run, so the link is weak; the only way a FLOW-form row removes work is
LJ4 (NF1e). Not a rule question: NF1 and SC1 stand, and the storm is fixed later. Data: history §10.1 (G1a-G1f).

## 11. Lean model

`spec/lean/ApSpec/AnyKinds.lean` (151 theorems; its own section numbers, §1 Meaning to §14 `$` start) and
`spec/lean/ApSpec/AnyKindsEmission.lean` (47 theorems, the C2 starts and the C5 image of §4 and §5.2). Constructive:
`#print axioms` gives none, `propext` or `Quot.sound` for every theorem; `lake build` passes.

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
| `$` caller facts (§2.1) | `exact_into`, `exact_call_wo`, `exact_star_call_not_wo`, `exact_call_not_ro`, `flow_dollar_call_ro` |
| key rule | `covers_same`, `key_rule_count`, `key_rule_paths`, `key_rule_subsumed`, `key_rule_layer_change`, `drop_form_uncovered` |
| `$` start at an `ro` entry (ES1) | `dollar_serves_moved`, `read_star_moved`, `moved_join`, `ro_not_moved_vector` |
| demand intersection | `restrict_forget`, `restrict_ro_kept`, `restrict_must_start_empty`, `restrict_star_exclusion` |
| analysis lemmas (§8.3) | `view_start`, `view_step`, `view_run`, `ro_run_must_start_normal`, `coveredCallAt_d`, `stepCovered_may_rw`, `kindLe_ite`, `kindLe_ite2`, `covered_step_le`, `covered_run_le`, `covered_ro_kind_ro`, `produce_where_must_start_covers`, `ro_run_cover_must_start` |
| analysis vectors (DV-N) | `write_keep_vector`, `cleaner_vector`, `demand_row_not_covered`, `callee_without_must_start_not_covered` |
| store (round 40) | `insertKeep_rw`, `insertRw_permits`, `keep_both_grows`, `rejoin_removes`, `insertRw_order_triples`, `permitted_order_vector`; round 2: `insert_forget`, `insert_count`, `proto_store_grows`, `proto_store_order_dependent` |
| transports, hand-off, emission | `transport_sound`, `transport_round_trip`, `handoff_forget`, `emission_forget` |
| normalization | `normalized_record_key`, `n2_loses_normal_exclusion`, `n2_join_loses_disjunction`, `n2_star_run_extra_fact` |
| demand kinds (§4, §5, §5.1, §7.3) | `every_kind_allows_full_conn`, `ro_inst_widen`, `wo_inst_widen_vector`, `ro_region_widen_vector`, `refine_sound`, `refine_start_below_not_ro`, `refine_below_exit_not_wo`, `refine_other_derivation_vector`, `nz4_read_not_ro` |
| cover lift (§6; per pair, not in the round-40 store) | `liftBelow_sound`, `liftBelow_ro_vector`, `Kind.le_holds`, `permitted_cover_sound`, `permitted_vectors`; round 8 lift-join: `cover_join_sound`, `insertLift_forget`, `insertLift_count` |

`AnyKindsEmission` (§4, §5.2):

| Group | Theorems |
| --- | --- |
| positions, locations, the CURRENT primary | `pos_self`, `pos_above`, `pos_below`, `pos_at_eq`, `pos_above_eq`, `pos_below_eq`, `pos_apart`, `pos_first_end`, `admits_empty`, `admits_any`, `admits_cons_iff`, `start_locs_root`, `ea1_true_iff`, `ea1_kind`, `primaryCur_kind`, `markSub_of_primary`, `primary_mark`, `below_primary`, `star_primary`, `any_primary_at`, `ro_root_in_rw` |
| the C2 contract (C2K) | `c2_contract_new`; vector `c2_contract_current_gap` |
| EM1, DK3 | `em1`, `em1_join`, `new_covered_by_current`, `ea1_current_none` |
| the C5 image (IM1, IA1, IA3) and CP1 | `primary_image`, `emit_in_image_new`, `companionNew_sub`, `companionNew_flow`, `new_start_mark`, `emit_in_image_new_all`, `companion_taint_not_in_image`, `image_cur_lookup`, `image_new_around`; vectors `ea1_not_in_current_image`, `ea1_lookup_prefixes_misses`, `nf1_companion_not_in_image` |
| the caller reads the starts (RD1, IA2) | `reads_at_or_above`, `primary_readable`, `emit_new_readable`; vector `entry_start_unreadable` |
| EA1 (EA-S4, the PO-E2-4 step) | `flow_entry_flow_starts`, `taint_added_flow_cover`, `ea1_covers_taint_star`; vector `ea1_dollar_vector` |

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
| M10 | the step machine is the F restricted STAR start; `stepKind` does not read the layer, which is exact because a restricted D STAR fact keeps its claim (K.2); run 1, B and the other starts use the relation-level theorems | one `concat` for F and B; NZ4 makes a FLOW D STAR fact by a widening, which the step machine does not model; NEW has no NZ4 input (NZ-R1) |
| M12 | the emission model: one base, paths as lists, two marks (`*` and one concrete mark), the `$`, `*`, `[any]` and `[any-taint]` tails; a start or a location is a path with a condition on the suffix (`LocsRel`); `Serves` stands for the `$` start at a moved entry, whose soundness is `dollar_serves_moved` | layers, field limits (EX1, EX2), static and ZERO bases (EX3), group marks (EX4), the exclusion of a STAR entry and the `[any-taint]` entry are not modeled |
| M11 | the pair kind and the lift are claims at the relation level (`Kind.Holds` on one instance and one region); `insertKeep` and `insertRw` have an abstract cover relation | DC7 (a multi-premise row, M1) is not modeled (B20); LJ4 (a cover across premises) needs no claim since round 40: only an `rw` row covers |

### 11.1 The executable operations and the example checks

`spec/lean/ApSpec/AnyKindsOps.lean` (definitions only) is an executable model of the engine facts, the engine checks,
the three operations and the hand-off, each in a CURRENT form and a NEW form (the rules of this spec, computed on top of
the CURRENT shape of `forget` of the inputs). The CURRENT form follows the engine path. Where the engine differs from
`Reference.kt`, the model follows the engine and a vector shows the difference (`read_sweep`, `run1_cover_keeps_tail`).

| Part | Engine | Lean |
| --- | --- | --- |
| a fact leaf: base (variable, static, ZERO), path (field, `[*]`, class), tail (`$`, `*`, `[any]` with its kind, `[any-taint]`), mark (`*∖X` or concrete), exclusion, layer | `leafViews`, `PathFact` | `Pat`, `Fact`, `Fact.wf` |
| the engine trees: `Reach`, `FlowTree` (exclusion, mark exclusion, tail), `TaintTree` (`exact`/`any` marks per node, `anyTail`, protection class, the canonical header); the kind of each `[any]` leaf | `Conclusions.kt`, `ApManager.taintTree` `:154-158` | `Facts`, `Facts.leafFacts`, `Facts.wf`, `GroupKey`, `factsOf`, `mergeFacts` (`mergeAddDelta`), `packFacts` (NZ5) |
| the checks: a premise member, a compiled row, a demand pair, a run | `InitialAp` `Premise.kt:20-33`, `CompiledEdge.init` `EdgeApplication.kt:22-34`, `DemandStore.Builder.add` `:431-465`, `RunConfig` `:42` | `Pat.wfPremise`, `Edge.wf`, `Row.wf`, `Pair.wf`, `HPair.wf`, `Policy.wf`; on the examples: `wf_examples` |
| 1. initial emission: demand entry + added fact → starts (C2, §4, §4.4, §4.5, §7.4) | `emitRestrictedInitials` (the field-limit cut first, `RestrictedInitialEmission.kt:16`), `DemandStore.initials` (the entry index; the run-2 carry `:177`), `emit`, `emitAdmissions`, `admissionLayer`, `canEmitInitial` | `c2Cur` (the cut, the entries, the carry `carryEntryCur`); `c2New` (EA1, EE1, ES1-ES3, NF1 with CP1, the entry kind, SC1 `carryEntryNew`) |
| 2. summary intersection: raw row + demand pairs → published rows (C5, §5, §5.1, §5.2) | `DemandStore.intersect` (the entry index; route 3, the static carry `:253`), `offerDataPair` `:271-300`, `restrict`, `packRestrictedSelections` (`factsOf`: `normalize`) | `publishCur` (NZ1, `lookupPrefixes`, `canStoreInitial`, `restrictConclusionOnly`, NZ4, `normalize`, the exit-depth cut, `carryPairs`); `publishNew` (IA1 `aboveImage`, IA3 `around`, `restrictNew`, `limitNew` with `cutKind`: NZ5c), `publishFactsNew` (trees) |
| the store (§6; not one of the three operations) | `FlowBackedSummaries`, `FlowGroup`, `TaintGroup` | `storeCur`, `storeNew` (the lift, LJ2): a position-level model (M13 below) |
| 3. summary application: caller fact + row → results (§2) | the read `satisfyingPart` `Summary.kt:34-117`, `leafKinds`, `EdgeApplication`, `run1CoverFacts`, `nativeRecordLanes`, `completeBackwardSource`, `Cut.CALL`, `targetArmLayer` | `selects` (the read), `concatProd` (the reference `concat` with the engine run-1 cover), `applyRaw` (the record lanes, the B discharge), `applyCur` (the call cut), `applyNew` (`callKind` with `moveKind`, the key rule, `limitNew`), `targetFires`, `atCall`; record views `viewNew` |
| the hand-off: selected rows → demand pairs (§7, §7.3) | `selectedForHandoff` `Demand.kt:134-138`, `projectSummaryGuidance` `HandoffCompactor.kt:111-125`, `projectTargetGuidance` `:127-131`, `Builder.add` | `handoffCur`, `handoffNew` (`pairKind`, the EE1 payload), `handoffTarget`, `buildCur`, `buildNew` (PD1, PD2), `entryKindOf` (PD5) |

Model limits (named in the file): a tree is the set of its leaves; one premise member in C5 and in application (a
premise set only in the hand-off; the ND application `applyCombinationPart` is not modeled); `Catalog.plain` and the
FULL mark mode (no group atoms in `MarkExclusions`); the protection class only on the tree; the run-1 static service,
the run-1 mark requests, and the run-2 static completion of C2 (`StaticEntryLookup`) and of C5 (seed pairs,
`StaticPairLookup`; a seed pair can be given as a `Pair`); HS2 and HS3 act on positions only (`handoff_forget`).

| # | Model | Engine |
| --- | --- | --- |
| M13 | the store keeps one row per position, merges FLOW `[any]` leaves per leaf, merges before the cover test, and covers within one premise and one layer (`insertCur`, `insertNew`) | the store merges FLOW `[any]` trees only when their roots are equal (`Groups.kt:37-51`); it subtracts covered parts before it merges (`:29-30`); it also merges STAR and must trees by the union of their exclusions (`Groups.kt:37-51`, `mergeSpanExclusions`, `fillMustHole` `:323-370`); its cover reads the premise exclusion (`AlignedFlowRelations.kt:13,35`); it covers FLOW rows across premises (`FlowBackedSummaries.kt:19-29,42-60,100,105`) and TAINT rows by the FLOW rows of the same locations, across premises and layers (`:108-149`, LJ4); it re-checks the rows that a widened row covers (`canonicalize`); it keeps protected and plain TAINT lanes apart (`Groups.kt:220`); it offers the pairs in the order control pairs, `byEntry`, carry, seed, walk. The ST and LF examples hold in both |

`spec/lean/ApSpec/AnyKindsOpsExamples.lean` checks the examples of this spec by `decide` (160 theorems): the §4
matrices (FLOW and TAINT columns, at, above, below, apart, run 2), ES1-ES3, EA1, EAV1, EE1, MA1-MA6, VK, SC1, SC2,
SC-C2, SC-C3, CA1-CA20, CA14-CA14c, MV1-MV9, K1-K13, RV1-RV2, the §5 cells, RF1-RF2, NZ1-NZ6, NZ5c (C5C1-C5C7), LX,
NZE (NZE6b: the input), IAE1-IAE3, LF, ST1-ST11 (round 41: LF9), SB3, DV-N2, XR1, HN, HS1, DC1-DC14, PD1, PD2, PD5, H4, H5, DS12, MD6,
the §9 rows (E16: also `k(s);`), XF2-XF7 (§4.6), CP-E1-CP-E7 (§4.3.1), EAC1-EAC10 (§4.4), the tree form (`trees_*`), the
engine checks on the examples (`wf_examples`), the read (`read_differs`, `read_sweep`), the run-1 cover, the B
discharge and the call cut (`run1_cover_keeps_tail`, `b_discharge_call_cut`), and the C2 field cut (`c2_cut_carry`).
Not checked: the §1 and §3 statements (relation level: `AnyKinds.lean`; E3 and E14 are statement rows), the run-1
services (S1, S2, W3), the ND application, and the MEASURED traces.

The precision checks gave these differences (round 38). Y1, Y3 and Y4 are applied, and their theorems state the spec
value; Y2 is closed with no change:

| # | Example | Spec | Model (engine path) | Lean | Status |
| --- | --- | --- | --- | --- | --- |
| Y1 | MD6 (K.2): `r = m(a);` with `a.[any-taint](markT)/{g}` N and the saved FLOW must record `x.[any-taint]/∅ → ret.[any-taint]/∅` N | `r.[any-taint](markT)/∅` D (the residual lane, DS12) | no result: a `*`-mark must premise is read by `definiteMustPart` in every lane (`Summary.kt:42-52`), which needs `{g} ⊆ ∅`; the residual lane exists only for a concrete-mark must record, as DS12: `x.[any-taint](markT)/∅ → ret.[any-taint](markT)/∅` N gives `r.[any-taint](markT)/∅` D, and the current read gives none | `ds12_md6` | APPLIED: MD6 takes the TAINT record of DS12 (K.2); DS12 VERIFIED in the model |
| Y2 | §2.2 blurb (LD1), DS4, DS14 | a FLOW `$` or must fact through a D edge becomes `[any]` D; the run-1 cover is `concat` (`Reference.kt:362-364`), which applies LD1 | run 1, a STAR target at the premise path with an edge exclusion (`EdgeApplication.kt:107-108`), and every run-1 result with an exclusion (`run1CoverFacts` `Conclusions.kt:104-118`): D with `∅`, the tail kept. `p.$` N through `x.*/{g} → ret.*/{g}` (N or D row) gives `r.$` D; `concat` gives `ret.[any]` D. No kind changes (a `$` result has no kind); a run-1 FLOW `$` or must caller fact at this site is not traced | `run1_cover_keeps_tail` | CLOSED, no change: `$` has no field after it, so `r.$` holds `{g}`; and run 1 has no exclusions, so the input does not occur |
| Y3 | the read cited as `satisfies` (`Reference.kt:185-201`) at CA3, MV9, RD1, E2-S2, EA-S2, EAD2, SC-C4, the §2.1 blurb, the §4 rule block, the §4.4 blurb | the read of a row by a caller fact | the engine reads with `satisfyingPart`; it equals `satisfies` on every small pattern except (a) a STAR leaf `x.p.*/E` with `E ≠ ∅`, `E ⊆ E'` at a concrete must premise `x.p.[any-taint](markT)/E'` (`satisfies` reads it, the engine does not: `insidePart` `Summary.kt:131-134`) and (b) a saved record read of a concrete `[any]` or must premise, which adds the applicable part (the residual lane of Y1, DS12). No example of this spec falls in (a) or (b) except DS12 | `read_differs`, `read_sweep` | APPLIED: §2 names `satisfyingPart` as the read, with RX1 (a) and RX2 (b); the sites cite it |
| Y4 | EX1 (§4) | an added fact over the field limit: no start (`fitsBudget` `:20`) | C2 cuts the added fact at the field limit before `emit` (`emitRestrictedInitials` `RestrictedInitialEmission.kt:16`): the cut `[any]` D leaf gets the starts of an `[any]` added fact. At field limit 1, `x.f.g.*/∅` N at the entry `x.[any]` gives `x.f.*/∅` N and `x.$` N; `emit` alone gives none | `c2_cut_carry` | APPLIED: EX1 (§4) |

The checks gave these differences (round 33). Round 35 applied X1, X2, X4 (as EE1), X5, X6, X9 and X10; round 37
applied X3 (INV-F$), X7 (CP1) and X8. Every theorem states the spec value:

| # | Example | Spec (round 33) | Model | Lean | Status |
| --- | --- | --- | --- | --- | --- |
| X1 | CA14 (§2.2, VERIFIED) | OLD `r.[any](markT)` D, NEW `ro`/`rw` | `r.[any-taint](markT)/∅` D (`/{g}` with `{g}`; run 1 `/∅`): `below` keeps the must tail at a STAR target and `normalize` keeps a concrete-mark must fact (LD1 is for `*` only); a must fact, no kind | `ca14`, `ca14b_ca14c` | APPLIED: CA14-CA14c, MD8, the §2.2 blurb |
| X2 | `callKind` (§2.1, VERIFIED) | — | an `[ro-any]` caller fact through a STAR identity row gives `rw` (no `callKind` case); `ro` holds | `mv1_mv4`, `mv5_mv7`, `mv8_mv9` | APPLIED: `moveKind`, MV1-MV9 |
| X3 | §4 FLOW, above, `[any]` added fact, `x.p.$` column (CURRENT) | `x.p.$` | none: `emit :22` (EXACT entry, ANY added, mark `*`) precedes the position test | `flow_above_any` | APPLIED: INV-F$ (§4.6); the cell is "none (`:22`); does not occur" |
| X4 | §4 FLOW, below, STAR column, run 2 | `x.p.*/demandExcl` | `x.p.*/∅` (`normalizeDemandFieldExclusion`); TAINT keeps `demandExcl` | `flow_below_run2` | APPLIED as EE1 (§4.5): none through a field of `entryExcl` |
| X5 | ES2E3 | `ret.$(markT)` N | also `ret.$` N (FLOW entry, ES1a) | `es2e3` | APPLIED |
| X6 | ES2E4, CURRENT | the TAINT must start | also the FLOW must start `x.f.[any-taint]/∅` N | `es2e4` | APPLIED |
| X7 | ES2E5, NEW | "CURRENT" | CURRENT without the FLOW form (NF1) | `es2e5` | APPLIED: CP1 (§4.3.1); NEW is the primary only |
| X8 | NZE6c, NEW | "same" (none) | `z.*/∅` N (EA1) | `nze6c`, `nze6c_new` | APPLIED: NZE6c (§5.1); EAC1-EAC10 (§4.4) |
| X9 | LX6 | `c.g.$(markT)/{h}` | does not occur: a concrete `$` fact has no exclusion (`normalize`) | `lx_cuts` | APPLIED |
| X10 | C5 exit-depth cut (`offerDataPair:277-291`) | not in §5, §5.1 | modeled with the CT kinds (`wo` at `*/∅`) | `c5_cut` | APPLIED: NZ5c (§5.1) |

## 12. Blind spots

| # | Question | How to check |
| --- | --- | --- |
| B1 | OWASP `doSomething` (history §10.3, E5): the must start of the added fact exists (VERIFIED) and the row kind is `ro` (MEASURED); left: the same-demand condition (SB2) | trace the demand of the finer start `arg(1).String#bytes.*` at the offer |
| B2 | DV1 volume (also `wo → rw`) | count re-deliveries per run, split by cause (proto branch only) |
| B3 | `rootMayRenewal` end run (history §10.3, E8): call 1 is DV-N1 | run the suite with the instance condition |
| B4 | Conductor cost: DV-N facts and the must starts after them (prototype data: history §5) | b7 rows and run-7 time, solo runs |
| B5 | Routes (DV-N) | route sets of 2 launches per project |
| B6 | A1 on real code (SB2) | on a proto branch: for each firing above the entry, check that a covering N result exists at the caller |
| B7 | The loss Q1 (added facts with `actualExcl ≠ ∅` at the STAR premise) | split `KEY_MUST_X_RO_N` by the exclusion of the added fact on the proto branch |
| B8 | CLOSED (round 40, user): the kind is part of the fact; `Results.flow` keys (`FlowKey`, `TaintKey`, `ApOut.kt:19-20`) hold it next to the tail, so two kinds give two trees until the store joins them (Q-A) | — |
| B9 | DV-N size and report effect | on a proto branch: count produced facts, the subsumed ones (SB1-SB3) and the rest by case; compare confirmed and provisional findings per project with CURRENT |
| B10 | S3: the B seed is emitted under the ZERO premise (`RunMethodLocalServices.kt:493`), not under its own literal; `ro` relative to a ZERO premise is not modeled | define `conn` for a ZERO premise in B; no B reader of kinds exists, so `rw` is the safe fallback |
| B12 | The DS table is a grep of `bidi/ap` and `bidi/engine`; `bidi/interp`, `bidi/store` and `bidi/driver` were read only at the named sites | a full grep of the three packages for the same four patterns |
| B13 | DV5: extra starts and D rows from the CL10 residual | count CL10 applications on TAINT STAR facts and the starts the residual makes (proto branch only) |
| B14 | NZ-R1 is a code-read claim (SC-C3 included): with NF1 no restricted run makes a FLOW D STAR row | proto branch with NF1 and SC1: count the leaves that `normalizeFlowSummaryConclusion` changes in `packRestrictedSelections` per run (expect 0) |
| B15 | The pair kind as a payload: `DemandPattern` is a data class, and `seen`, `scopedRows` and `controlRows` are sets; a join needs a map keyed by the pair (PD1, PD2) | an implementation proposal; check that no other site (`HandoffCompactor`, `SeedIndex`) copies a pair without its kind |
| B16 | DV-K size (round 40): the rows that an `ro` or `wo` row keeps (Q-B), their applications and hand-off pairs; the key-rule firings that the round-39 lift-join would have removed | proto branch: count kept rows per store and run (by ST row), compare rows, time and memory with CURRENT on the gate projects |
| B17 | CLOSED (round 40): the stores with `replaceCovered = true` are read (LJ4); only an `rw` FLOW leaf removes TAINT leaves and the FLOW row never changes, so no TAINT derivation is lifted into a FLOW claim | — |
| B18 | XR2, DC13: a run-1 S1 static `[any]` premise with a non-static target reaches a run-2 hand-off (INFERENCE) | trace one such row on the proto branch |
| B20 | DC7: the kind of a multi-premise row relative to one member (the model has one premise instance, M1) | extend the model with premise sets, or keep `ro → rw` per member |
| B22 | INV-M (§4.1): the rows marked INFERENCE (TR4, BR1, BR5, BR7, the calls, the restriction, HN2, HN5) | a moved-leaf invariant for the step machine (Lean §6) and the call induction |
| B23 | ES1: (1) does a same-direction must record give an `ro` leaf (ESE5, ES-S5)? (2) CLOSED (round 44): a TAINT `$` start at a STAR entry does **not** serve the region below it when the FLOW row excludes the mark (RT1, §4.7) | (1) trace the kind of a record read as a row (§2.4) on a proto branch |
| B24 | ES2 (§4.2): the proof obligations PO-E2-1, PO-E2-2, PO-E2-4 (§4.2.2: PO4-2, PO4-3; the cover step with EA1 is PROVED, `taint_added_flow_cover`; left: that a FLOW entry exists under each TAINT `ro` leaf), PO-E2-5, PO-E2-6, PO-E2-8 | the discharge column of the PO-E2 table; for the EA1 cover: on a proto branch with EA1, count the TAINT STAR starts made from a TAINT `[ro-any]` pair without a FLOW pair at or above its entry that get no FLOW start from the same added fact (expect 0) |
| B25 | ap.md §6.3 C2 states a literal location cover; CURRENT at a STAR entry and ES1/ES2 at an `ro` entry serve the locations below a `$` start through object identity (NZ1, ES-S3), ES2f through the FLOW pair; this spec states and proves the contract as "covered or served" (§4, C2K; `c2_contract_new`) | restate C2 in ap.md as C2K, with the identity argument |
| B27 | EA1 + IA (§4.4, §5.2, DV-A) on real code: extra starts, rows and demand; findings that CURRENT loses | proto branch (`-Dopentaint.protoAbove=1`): the gate projects (reports, time, memory, solo runs) and the analysis tests; count EA1 starts per run |
| B28 | EA1 with ES1: in EAE2 ES1f gives `k`'s F run-3 `ro` FLOW entry `a.h` the companion only, which drops the D row of the primary `a.h.q.*/∅` (the source of the run-4 pair) | trace EAE1 and EAE2 with an ES1 toggle: does the record read at the sink (cut at limit 2) still hand off demand? |
| B30 | CP1 (§4.3.1): CP-S3 (a FLOW pair that could store the companion rows has its own starts) and CP-S4 (no event is lost) are INFERENCE | on a proto with NF1: count the companion starts at TAINT-only entries and their rows that C5 drops; with CP1: reports equal, the analysis tests pass |
| B31 | INV-F$ (§4.6): the run-2 static completion (raw seeds) and the N rows of a ZERO or multi-premise premise are not traced end to end | a proto check at the raw static seeds and at `DemandStore.kt:454-456` on the gate projects: expect no hit |
| B29 | IA4: the next pair's exit is the EA1 start `x.q.*/∅`, wider than the old entry; demand can grow per run | count the pairs per run with and without EA1 on acyclic code (the acyclic convergence criterion) |

### 12.1 Known issues (not in scope)

TAINT cleaner rows that differ from the FLOW rule for the same locations. Sound (the result is D), but less precise
than FLOW. Kinds: the CURRENT shapes have the kinds of CL7' (KI1) and K.2 (KI2).

| # | Code | Fact before | TAINT, CURRENT | FLOW rule for the same locations | Effect of an alignment |
| --- | --- | --- | --- | --- | --- |
| KI1 | `clean(x);` `// rule: RemoveMark(markT, arg(0).f[*])` | `x.*(markT)/excl` D | `x.[any](markT)` D, `rw` (`Clean.kt:200-201`, 44065531e: "loses suffix correlation") | `x.*(markT)/(excl ∪ {f})` D + `x.f.[rw-any](markT)` D, as CL10 | kinds only (`ro` reads outside `x.f`); no report change expected |
| KI2 | `clean(a);` `// rule: RemoveAllMarks(arg(0).f[*])` | `a.[any-taint](markT)/E` N (the cleaner is two accessors below `a`) | `a.[any-taint](markT)/E` D (ap.md §4.7 W8; `Clean.kt:202`) | `a.[any-taint]/(E ∪ {f})` N + chain `a.f.[any-taint]/{[*]}` N (CL9, `wholeFlowClean` `Reference.kt:467-470`) | N instead of D after such cleaners |
| KI2' | `sink(a);` `// rule: sink(arg(0).g) if IsMarked(markT, arg(0).g)` | the KI2 result, `g ∉ E`: `a.[any-taint](markT)/E` D (CURRENT); or `a.[any-taint](markT)/(E ∪ {f})` N (aligned) | from the D fact: `a.g` is reached in D, a provisional finding | from the N fact: `a.g` is reached in N | a report change (precision gain): needs a gate decision |
