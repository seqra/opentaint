<!-- Detailed record of the [ro-any] experiment (user design, 1-2 Dec 2026). Integrated summary: spec/next-iteration-l1-f1-o1.md §2.12. Evidence paths are under /drive-testcomp/opentaint-go-rules/next-l1f1o1-20261201/ro/ (not in the repository). Prototype: proto/ro-any-20261201 (af5e1ad4a, 4401b036e, 2302eea48). -->

# RO/WO/RW MAY ([ro-any]) — investigation of the user design (1-2 Dec 2026)

Task: the user design "replace [any] with [ro-any], [wo-any], [rw-any]; apply `x.* -> y.[ro-any]` to `x.[any-taint]` to
get `y.[any-taint]` NORMAL; normalize the must FLOW record `x.[any-taint] -> y.[any-taint]` to `x.* -> y.[ro-any]`".
Method: spec/design-guide.md, spec/proof-guide.md. Labels: VERIFIED (run or code read), MEASURED, PROVED (Lean),
INFERENCE, ASSUMED; rules CURRENT / CHANGED / NEW.

Branch `proto/ro-any-20261201` (worktree `ro/wt`, removed at the end), base `9b7934531` (saloed/bidirectional).
Commits: `af5e1ad4a` PROTOTYPE ro-any step 1 (flag `-Dopentaint.protoRoAny=census|on`, default off; env
`OPENTAINT_PROTO_RO_ANY`; route census port `-Dorg.opentaint.bidi.sinkRouteCensus=true`; Lean `ApSpec/RoAny.lean`);
`4401b036e` DIAG `-Dopentaint.protoRoAny.lastRun=N` (route census at a shorter run limit) and the step-2 volume
counters; `2302eea48` this record as `docs/design/ro-any-may-20261201.md` and the two scripts. Evidence: this directory (`red/` reduced runs, `runs/` project launches without JFR, `routes/` route
census, `fixture/`, `suites/`, `queue*.sh`/`queue*.log`, `census.py`, `routes_every.py`).

## Summary

| Item | Verdict | Key numbers |
| --- | --- | --- |
| F1-OWASP | **The harmful D IS the "ro lost" class.** The key rule (RO4) with the store law (RO5) ends OWASP. | on: NO_DEMAND_EDGE run 7 in 2/2 launches, identical routes in both (CURRENT: RUN_LIMIT 11, 5 route sets in 5 launches); SARIF equal (2633, flows equal); hand-off b7 0/0 (CURRENT 93/103); wall 190-194 s vs 190-194 s; RSS 9.5 G both |
| O1 (fixture `arrayLoopDoSome2`) | Not the ro class: the loop is fed by wo/rw rows (writes, limit cuts) | POLICY 13 unchanged; RO4 turns 1 of 9 D replies per forward run into N |
| F1-Stirling | Not the ro class (EXACT rows, replay order) | on: slow in launch 1, fast in launch 2 (off: slow, slow); SARIF byte-equal; routes equal; runs 8/10: 0 key N |
| L1 (Conductor) | Not the ro class; RO4 makes it slower | TIMEOUT run 8 both; run 6 4m47s -> 5m34s, run 7 23 s -> 1m16s, b7 9,999/43,169 -> 10,880/49,965; SARIF and routes equal |

Gate (any change of confirmed or provisional results fails): reports equal on every project and on the rule suite
(786/0/0). Routes: OWASP loses 50 routes that every CURRENT launch serves (32 D all covered; 8 N `[any-taint]` covered;
10 N deep EXACT below a kept `N arg(0).[any-taint]`, not covered by the reference law); all sinks stay N-reached. The
dataflow suite has 3 pin failures (2 acyclic baselines end earlier with equal or covered routes: `rootMayRenewal`
9 -> 7, `globalCutGrowth` 5 -> 3; one pair test finds its route two runs earlier). WI: **not WI as is** (F.5); the
decision is the same route question as SO in f1 (U-RO1). Step 2 (normalization) is not implemented: it changes the
layer and premise of must records (U-RO2). The first census verdict ("ro lost is not the maker") was a measurement
bug (B.0) and is withdrawn.

## A. Semantics (NEW: the [ro-any] tail; [wo-any] and [rw-any] stay the CURRENT plain `[any]`)

### A.0 Notation

| Term | Meaning |
| --- | --- |
| premise instance | The value at the premise root `P` of one application. A STAR premise `P.*` stands for every instance. A must instance `P.[any-taint]/E` taints each location below `P` whose first accessor `E` admits (the empty suffix is admitted). |
| `src t s` | The row relation under one instance: the location `t` below the row target holds the value of the location `s` below `P`. |
| hidden read path | For a row `P.* → y.q.[any]` made by a read `y = x.b…` from a STAR fact `x.*` at the premise root: the path `b…` below `P`. Its first accessor is `b`. |
| `R` | The ro requirement: a finite set of first accessors (`first R`) or `ALL` (the actual exclusion must be empty). `R admits E` ⇔ `E ∩ first R = ∅` (or `E = ∅` for `ALL`). |
| must view | The CURRENT propagation of the same step with the STAR input replaced by `[any-taint]` (layer NORMAL). |

### A.1 Definitions (NEW)

| Tail | Definition (relative to the premise instance) | CURRENT equivalent |
| --- | --- | --- |
| `y.[ro-any](R)` | Every location below `y` has a source below `P`, and the source path starts with an accessor in `R` (any path for `ALL`). Equivalently: for every must instance `P.[any-taint]/E` with `R admits E`, the must view gives `y.[any-taint]` NORMAL. | `y.[any]` DEMAND |
| `y.p.[wo-any]` | Every location below `P` reaches some location below `y.p` (the value of `P` sits somewhere below `y.p`). | `y.p.[any]` DEMAND |
| `y.[rw-any]` = plain `[any]` | Some flow from `P` reaches some location below `y`. No per-location claim. | `[any]` (unchanged) |

The ro tail is a DEMAND (MAY) tail. Its only new use is the application rule (A.2). It is never NORMAL by itself.

### A.2 Application rule (NEW)

Apply the row `P.* → y.[ro-any](R)` to an input fact `a` at the premise.

| Input `a` at the premise root | Result | Condition |
| --- | --- | --- |
| `x.[any-taint]/E`, NORMAL, leaf at the premise root | `y.[any-taint]` NORMAL, empty exclusion | `R admits E` |
| `x.[any-taint]/E`, `R` does not admit `E` | `y.[any]` DEMAND (CURRENT) | — |
| `x.[any-taint]` NORMAL, leaf above the premise path (the input covers all of `P`) | `y.[any-taint]` NORMAL | none (the hidden accessors are below `P`, where the input has no exclusion) |
| `x.[any-taint]` only below the premise root (deeper leaf) | `y.[any]` DEMAND (CURRENT) | the second accessor of the hidden path is unknown |
| `x.[any-taint]` DEMAND | `y.[any]` DEMAND (CURRENT) | — |
| `x.*` STAR NORMAL at the premise root | `y.[ro-any](R)` DEMAND | `R admits` the exclusion of `x.*` |
| `x.[ro-any](R')` at the premise root | `y.[ro-any](R')` DEMAND | — |
| anything else | `y.[any]` DEMAND (CURRENT) | — |

When `R` is empty (`r` empty, no first accessor), the row is a move; a move from a STAR fact keeps STAR in CURRENT, so an ro
row with no first accessor comes only from the normalization (A.3) and has `R = ALL` there.

PROVED: `RoAny.key_rule_sound` (the rule), `RoAny.excluded_first_no_image` (VECTOR: without the exclusion check the
rule is unsound), `compose_ro`, `compose_star`.

### A.3 Normalization (NEW, step 2)

CURRENT normalizes `x.$ → y.$` FLOW to `x.* → y.*` (`FlowSummaryNormalization.kt`). NEW: normalize the must FLOW record
`x.[any-taint]/Ef → y.[any-taint]/Et` to `x.* → y.[ro-any](ALL)` when `Ef = Et = ∅`.

ap.md (must premise): "each admitted end comes from some admitted start". With `Ef = Et = ∅` this is exactly ro(ALL):
PROVED `RoAny.normalize_iff`. With `Ef ≠ ∅` the requirement is "`E ⊆ Ef`", which `R` cannot express (it is not a
finite first-accessor set); with `Et ≠ ∅` the target has an exclusion, which an ANY header cannot hold. Both stay CURRENT.

Difference in use: the must record applies only to must inputs; the normalized row is keyed `x.*` and also applies to
STAR inputs (result `y.[ro-any]` DEMAND). The STAR key `x.*` has its own CURRENT rows for STAR inputs; the normalized row
joins that premise group.

### A.4 Composition table (conservative; the must view decides)

Rule: a step keeps ro if and only if its must view gives `[any-taint]` NORMAL with an empty exclusion at the same
position, and the step's DEMAND comes only from the STAR → MAY conversion (not from a DEMAND input or a DEMAND edge).

| Step on an ro (or STAR, at the premise root) input | Must view | ro after the step | Label |
| --- | --- | --- | --- |
| read `y = x.b…` from STAR `x.*` (the above() case) | `y.[any-taint]` (edge target STAR / must) | NEW ro(`{b}`) | PROVED `read_makes_ro` |
| read from an ro value | `[any-taint]` | ro kept | PROVED `compose_ro` |
| move `y = x` | `[any-taint]` | ro kept | PROVED `move_keeps_ro` |
| STAR identity edge (no exclusion) | `[any-taint]` | ro kept | INFERENCE (same as move) |
| strong write keep `x.*/{f}` on the ro target | `[any-taint]/{f}` (an exclusion) | plain | PROVED VECTOR `write_breaks_ro` |
| write into a field of an ro value (alias targets untouched) | CURRENT keeps the must fact untouched | CURRENT must semantics (see A.7) | ASSUMED (mirrors CURRENT) |
| field-limit cut | DEMAND `[any]` | plain (= wo) | by construction |
| edge to EXACT | `y.$` NORMAL | plain | conservative |
| summary edge to plain `[any]` (W6) | `[any]` DEMAND | plain | by construction |
| summary edge to ro(R') | `[any-taint]` | ro(R') for a STAR input; ro(input R) for an ro input | PROVED `compose_star`, `compose_ro` |
| summary edge to `[any-taint]` (must target) | `[any-taint]` | ro kept if the target exclusion is empty | INFERENCE |
| cleaner | — | plain (the cleaner outputs are built without ro) | conservative |
| DEMAND input, DEMAND edge (`may` rule edge) | `[any]` | plain | by construction |
| TAINT trees | — | plain (step 1 tracks ro on FLOW trees only) | conservative |
| joins | the engine keeps facts as sets; a join is the union of facts | each fact keeps its own bit | model difference (A.7) |

### A.5 Store cover law (NEW)

| Stored | New | CURRENT | NEW |
| --- | --- | --- | --- |
| plain `[any]` at `y` or a prefix | ro at `y` or below | covered | **not covered** (`plain_not_ro`) |
| ro(R) at `y` or a prefix | ro(R') at `y` or below | covered | covered iff `R ⊆ R'` or `R' = ALL` (`cover_sound`, `prefix_ro`) |
| ro(R) at `y` or a prefix | plain `[any]` | covered | covered |
| NORMAL STAR at a prefix | ro below | different layer (not in the FLOW group law) | unchanged (cross-layer cover is SA's job) |

Why the store law: without it, the arrival order decides if an ro row survives. A plain `[any]` first drops a later ro
row at the same position, and the application then gives DEMAND instead of NORMAL. That is a new order dependence of the
F1 kind. The law is a precision and order law, not a soundness law: a lost ro row gives the CURRENT DEMAND answer.

### A.6 Reverse views

`ro(ALL)` reversed is `wo` (PROVED `ro_rev_wo`). A wo row applied to a must input gives no per-location claim, so a
reversed record view stays plain `[any]`. `mustRecordReadView` (Reference.kt: a FLOW must record `p.[any-taint] →
g.[any-taint]` read in the opposite direction gives `g.* → p.[any]` DEMAND) is a wo view: it stays CURRENT. In the
prototype the views are `Pattern` based and carry no ro bit, so they are plain by construction.

### A.7 Model differences and blind spots

| Item | Model | Engine | Effect |
| --- | --- | --- | --- |
| Per-location claim | `∀ t ∃ s` over one instance | the must view of CURRENT (may-path semantics: facts are a union over paths, alias writes leave untouched bases) | ro is as sound as CURRENT must propagation, not more. ASSUMED. |
| Field limit | not modeled | a cut gives plain `[any]` | conservative |
| Marks | one bit | mark sets, mark gates | the rule keeps the CURRENT mark gate |
| Hidden second accessor | not tracked | a must input below the premise root gives DEMAND | conservative |

## B. Census (flag `census`: ro tracked, CURRENT store and application, scratch applications at the offers)

### B.0 Measurement bug found and fixed (VERIFIED)

The first census (p5 runs before 22:45, project arms `census-*` of queue4) reported 0 ro rows at every must offer.
Cause: two rebuild sites dropped the ro bit between the summary store and the application:
1. `Summary.kt` `summaryPart` rebuilt the applied part with `m.flowTree(...)` without `ro`;
2. the restriction (`Demand.kt` `restrictFacts` / `EntryRestrictionTicket.restrict`) goes through `Pattern`/`Conclusion`
   and `factsOf`, which has no ro bit. Every summary row of a restricted run passes it.
Also `ApManager.runtimeFact` rebuilt without ro. All three now keep ro (a restriction only narrows target positions with
the premise unchanged: `RoAny.prefix_ro`). After the fix the stored doSomething row
`arg(1).String#bytes.* -> ret.[any]` arrives at the offers as ro (RO_STORE `ro=ro{11}`).
The earlier tentative verdict "ro lost is not the maker" was an artifact of this bug and is WITHDRAWN.

### B.1 Census after the fix (p5 = OWASP servlets 00996/01000/01009/01446/01474, `red/p5-census3`)

| Run | must-input offers | ro rows / plain rows | D replies CURRENT | D replies key rule | key N (above premise) | still D: input deeper than premise |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 20 | 20 / 0 | 20 | 10 | 10 | 10 |
| 5 | 12 | 12 / 0 | 12 | 6 | 6 | 6 |
| 7, 9, 11 | 48 | 24 / 24 | 48 | 42 | 6 | 18 |

Answer to "is ro lost the maker of the harmful D?" on p5: YES for half of the run-3 D replies (10 of 20): the row is
read-only, CURRENT applies it as plain `[any]` and replies DEMAND. The other half are must inputs below the premise root
(the second hidden accessor is unknown: CURRENT DEMAND by design).

### B.2 Project census after the fix (`runs/census3-*`, one launch each, MEASURED)

Offer counters: scratch applications at the forward restricted must-input offers; "D CURRENT" and "D key rule" count
applications with a DEMAND result.

| Project | must-input offer applications (ZERO caller) | with an ro row | D CURRENT | D key rule | removed | SA1 leaves: D CURRENT / after SA1 / key rule / key rule + SA1 | must FLOW records (Ef = Et = {}) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| OWASP (11 runs) | 427 (6) | 232 | 427 | 347 | 80 (19 %): run 3 16, runs 5-11 16 each | 29 / 26 / 29 / 26 | 6,232 (6,232) |
| Stirling (11 runs) | 1,157 (118) | 128 | 1,086 | 1,033 | 53 (5 %), all in run 3 | 243 / 217 / 241 / 217 | 6,046 (4,118) |
| Conductor (runs 1-7) | 56,850 (16) | 6,963 | 56,370 | 53,740 | 2,630 (4.7 %); run 7: 1,281 of 24,084 | 44 / 22 / 44 / 22 | 29,030 (17,698) |

Answers (MEASURED unless marked):
- "Is ro lost the maker of the harmful D?" OWASP: yes for the cycle; the removed 16 D replies per forward run are the
  doSomething rows `arg(1).String#bytes.* -> ret.[any]` ro (INFERENCE from the p5 row dump, 01000/01009), and removing
  them ends the analysis at run 7 (C.1). Stirling: 53 of 1,086, none
  in runs 5-11; the decodeMimeHeader/safeMimeDecode runs 8/10 have no key-rule site (0 N; 52,390 / 30,323 must x plain
  applications, ~520,000 limit cuts each). Conductor run 7: 1,281 of 24,084 D applications. The SA-P census counted
  30,779 removed replies at run 7 (per leaf); the ro-only part is at most 1,281 / 30,779 = 4.2 % (INFERENCE: different
  counting basis, SA-P is not on this branch). O1 fixture: 1 of 9 per forward run (below).
- SA1 overlap: at the SA1 leaves (ZERO caller premise) the key rule removes 0 (OWASP, Conductor) or 2 (Stirling, both
  also removed by SA1). RO4 and SA1 act on disjoint D replies.
- replace* rows (L1, Conductor runs 4/6): no offer site in backward runs; runs 4 and 6 have 287 / 55 must inputs below an
  ro premise and 66,279 / 203,147 must x plain applications: the L1 breadth is plain rows.
- Step-2 site: must FLOW records per run, all with Ef = Et = {} on OWASP, 68 % on Stirling, 61 % on Conductor.

O1 fixture census (`fixture/ds2-c4`, arrayLoopDoSome2, census + store law): per forward run 3-9 offers, 3-6 plain rows,
2-3 ro rows; the key rule turns 1 D reply per run into N (`arg(0).b.* -> ret.[any]` ro{b} x `arg(0).[any-taint]`).
The other 8 of 9 D replies come from plain rows made by writes and limit cuts (`ret.a.[any]`, `ret.a.b.[any]`,
`ret.b.[any]` under `arg(0).b.b.*`, and the must premise `arg(0).b.[any-taint] -> ret.a.[any]`): wo/rw by
construction. The cycle stays (POLICY 13).

## C. Prototype

### C.1 Step 1 measurements (flag `on` = RO1-RO7)

| Case | off (CURRENT) | on (key rule + store law) |
| --- | --- | --- |
| p5 end | RUN_LIMIT run 11 (p5-off1, p5-off2, p5-off-rc) | **NO_DEMAND_EDGE run 5** (p5-on3, p5-on-rc) |
| p5 SARIF | 37 results | 37 results, flows equal |
| p5 routes | 125 (93 N, 32 D, 37 sinks) | 78 (67 N, 11 D, 37 sinks); lost 47, gained 0, sinks lost 0: 21 D covered by a kept route; 26 N EXACT not covered (deep `...String#bytes...` EXACT leaves at 3 sinks that stay N-reached) |
| O1 fixture (54 entries) | arrayLoopDoSome2 POLICY 13, crossCaller POLICY 13 | reports equal; arrayLoopDoSome2 POLICY 13, crossCaller POLICY 13 (unchanged); arrayLoopDoSome2AnyOnly NO_DEMAND_EDGE run 3 -> run 5 |

Route classification at equal run count (VERIFIED, `red/p5-off-r5`: CURRENT with the diagnostic run limit 5,
`-Dopentaint.protoRoAny.lastRun=5`): CURRENT up to run 5 has 99 routes (67 N, 32 D); on has 78 (67 N, 11 D). The N
sets are equal; on loses 21 D routes, every one covered by a kept route at the same sink (11 EXACT, 10 STAR); it gains
nothing; SARIF equal. In this launch pair the 26 N EXACT routes of the full off arm come from CURRENT runs 7-11, which
on does not run (one launch per arm; on the full OWASP project CURRENT's route set also varies by launch, see below).

OWASP full project, launch 1 (`runs/off-ow-1`, `runs/on-ow-1`, VERIFIED):

| Arm | End | Analysis | Wall | Peak RSS | SARIF | Routes (N/D, sinks) |
| --- | --- | --- | --- | --- | --- | --- |
| off | RUN_LIMIT run 11 | 2m 04s | 194 s | 9.48 GiB | 2633 | 8930 (5874/3056, 3149) |
| on | **NO_DEMAND_EDGE run 7** | 1m 59s | 190 s | 9.52 GiB | 2633, flows equal | 8859 (5840/3019, 3149) |

Launch 2 (`runs/on-ow-2`): NO_DEMAND_EDGE run 7, 2m 00s, 194 s wall, 9.47 GiB, SARIF equal, routes IDENTICAL to
on-ow-1 (digest `da608c217b2203d6`). CURRENT gives 5 different route sets in 5 launches (8908..8976).
Hand-off kept/rows per barrier: off-ow-1 b5 79/79, b7 93/103 (b9 and b11 repeat b7: the cycle); off-ow-r7 b5
108/108, b7 141/157; on-ow-1 and on-ow-2 b5 18/18, b6 25/31, **b7 0/0**.

Routes off -> on: lost 71, gained 0, sinks lost 0. D: 34 covered in layer; 3 `arg(i).[any]` D routes (trust-boundary,
servlets 01374/01375/01616) have the N route `arg(i).[any-taint]` at the same position in both arms (covered across
layers). N: 8 `arg(0).String#bytes.[any-taint]` covered by `arg(0).[any-taint]`; 26 deep EXACT not covered (the p5
servlets; the run-limit-7 CURRENT arm `off-ow-r7` checks if they come only from runs 9-11).

OWASP routes against CURRENT's own launch spread (VERIFIED, `routes_every.py`; CURRENT arms: off-ow-1, off-ow-r7 =
CURRENT with run limit 7, f1 cur-ow-1..3): CURRENT launches serve 8908 to 8976 routes (8930, 8975, 8954, 8975, 8909);
off-ow-r7 alone has 46 more routes than off-ow-1 (42 deep N EXACT): CURRENT varies by launch, not by run count.
Routes that EVERY CURRENT launch serves and on does not: 50 (sinks lost 0, on has no route outside CURRENT's union):

| Layer, tail | Count | Cover in on |
| --- | --- | --- |
| D ANY / EXACT / STAR | 11 / 11 / 7 | covered in layer by a kept route at the same sink |
| D ANY | 3 | the N route `arg(i).[any-taint]` at the same position (01374, 01375, 01616) |
| N ANY_TAINT | 8 | covered by `arg(0).[any-taint]` at the same sink |
| N EXACT | 10 | NOT covered by the reference law (`subsumes`: ANY_TAINT covers only ANY_TAINT); all at `sql-injection@BenchmarkTest01009:45`, deep EXACT leaves below `arg(0)` (`...String#bytes.ElementAccessor:*.$`), where on keeps `N arg(0).[any-taint]` |

This is the class of SO in f1 ("closing OWASP and losing those routes are one effect"): the sink stays N-reached; a
route that every CURRENT launch serves is lost. It fails the serve-every-route rule; it passes the sink-reachability
criterion. User decision.

Suites (on), VERIFIED:
- rule suite: OK 786 | Skip 0 | FP 0 | FN 0 | Disabled 22 (`suites/rule-on`).
- dataflow module: 2837 tests, 3 failures (`suites/dataflow-on`), all pins of earlier ends or earlier routes:
  `AcyclicTerminationBaselineTest.globalCutGrowth` end 5 -> 3, `rootMayRenewal` end 9 -> 7 (both NO_DEMAND_EDGE,
  1 confirmed entry, as CURRENT; the other 4 baselines stay RUN_LIMIT 101); `MustCoverApplyPairTest` T22
  twoSourcesOneCall: same end (NO_DEMAND_EDGE@5), same entries, same hand-off; one more route
  `var(1).0.[any-taint]` already in run 1 (CURRENT: from run 3). Route census of these tests (`suites/unit-acyclic-{off,on}`, `routes/unit-acyclic-*`): every
case has equal routes except `global cut`, where on drops `observe@entry:3 D var(2).[any]` and
`D var(2).Box#f.[any]` and keeps `N var(2).[any-taint]` at the same position (covered). `root MAY` ends at run 7 with the
SAME routes (SO in f1 lost `N var(2).Box#f.MUST` here). The pair tests have equal route sets (T22 only finds its route
two runs earlier).

Stirling-PDF, launch 1 (`runs/off-st-1`, `runs/on-st-1`; reference SARIF f1 `census-st-1`, VERIFIED):

| Arm | Form | ifds | engine | r8 / r10 | b5 / b7 / b8 / b11 (kept/rows) | RSS | SARIF | Routes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| off | slow | 107.1 s | 79.8 s | 12.1 / 15.2 s | 895/970, 717/759, 591/687, 864/959 | 9.7 G | byte-equal, 34 | 1320 |
| on | slow | 111.5 s | 86.6 s | 12.5 / 15.6 s | 895/970, 728/782, 599/694, **949/1076** | 9.4 G | byte-equal, 34 | 1320, identical |

| off, launch 2 | slow | 110.8 s | 79.7 s | 12.1 / 15.1 s | 895/970, 717/759, 591/687, 864/959 | 9.5 G | byte-equal, 34 | 1320, identical |
| on, launch 2 | **fast** | 87.4 s | 56.2 s | 4.3 / 5.1 s | 852/902, 656/675, 489/577, 611/627 | 9.6 G | byte-equal, 34 | 1320, identical |

The on arm shows both forms (slow in launch 1, fast in launch 2): the Stirling split stays launch-dependent.

Key rule volume on Stirling (on): N from the rule 1069 at the premise + 84 above it, against 541,939 must x plain-row
applications (0.2 %); runs 8/10 (the decodeMimeHeader runs): 0 key N, 52,390 / 30,323 must x plain, 521,301 /
520,349 limit cuts. The b11 hand-off grows by 85 kept / 117 rows (store law keeps ro and plain rows apart).

Conductor, 1 launch each (`runs/off-cond-1`, `runs/on-cond-1`, VERIFIED):

| Arm | End | r4 | r5 | r6 | r7 | b6 kept/rows | b7 kept/rows | Wall | RSS | SARIF | Routes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| off | TIMEOUT run 8 (17m 34s) | 1m 31s | 7.5 s | 4m 47s | 23.0 s | 28,053/83,497 | 9,999/43,169 | 1122 s | 9.91 G | 7 | 90 (16 N, 74 D, 44 sinks) |
| on | TIMEOUT run 8 (17m 34s) | 1m 34s | 11.4 s | **5m 34s** | **1m 16s** | 32,039/95,880 | 10,880/49,965 | 1121 s | 9.94 G | 7, flows equal | 90, identical |

Key rule on Conductor (on): run 3 205 N, run 5 9,241 + 7,609 (above) N, run 7 12,234 + 17,778 N (run 7 counters
include the trace phase); ro rows stored 190,051 against 1,595,979 plain.

### C.2 Step 2 (normalization): not implemented

The must FLOW record `x.[any-taint]/{} -> y.[any-taint]/{}` would be stored as `x.* -> y.[ro-any](ALL)` (DEMAND).
This moves a NORMAL must record into the DEMAND layer and into the STAR premise group, so it changes the hand-off
(DEMAND summary edges are handed off; NORMAL records cross as records) and the must-start machinery (SA1, MUST starts).
It is an unselected change of layer and premise matching (proof-guide "semantic scope"); see U-RO2.

What is known without the prototype:
- Equivalence: `normalize_iff` (PROVED) for Ef = Et = {}; records with Ef or Et not empty cannot be expressed by a
  first-accessor requirement and stay CURRENT.
- Site and volume (B.2): OWASP 6,232 records, all normalizable; Stirling 6,046 (4,118); Conductor runs 1-7 29,030
  (17,698).
- Expected effect on the four items: none on the must-input application (RO4 with R = ALL gives the same NORMAL
  `[any-taint]` as the must record); new DEMAND `[ro-any]` rows for STAR inputs at `x.*` (more DEMAND, not less);
  fewer premise keys. It does not touch the wo/rw rows that feed the O1 fixture, the EXACT rows of Stirling or the
  L1 breadth (INFERENCE).

## D. Lean model

`spec/lean/ApSpec/RoAny.lean` (imported by `spec/lean/ApSpec.lean`; check log `lean-check.log`). Constructive, axioms
none or `propext`. Theorems and their rules: see F.4. Counterexample vectors: `excluded_first_no_image` (the key rule
without the exclusion check taints a location that the must instance excludes), `write_breaks_ro` (a write keep must
drop ro), `plain_not_ro` (a plain row must not cover an ro row).

## E. Attack on the prototype (self-review against the diff `9b7934531..af5e1ad4a`)

The directive asks for a fresh reviewer subagent. This worker must not spawn subagents. CONFLICT: the review below is a
self-review, so it is anchored on the author's reading. A fresh reviewer is still open (decision U-E).

| # | Attack | Result | Label |
| --- | --- | --- | --- |
| E1 | Census mode is not neutral: `applySummaryPart` passes `edgeDemand = false` for ANY rows when tracking | Every ANY output is DEMAND in CURRENT (`put`: tail ANY gives DEMAND; flow above/else branches give DEMAND for tail ANY), so the flag only changes the layer that the ro rule reads. census arms: p5 SARIF = off (37, flows equal); OWASP census3 RUN_LIMIT 11, SARIF = off (2633, flows equal); Stirling census3 SARIF byte-equal | VERIFIED (runs), INFERENCE (code) |
| E2 | `FlowTree.equals`/`GroupKey` include `ro` (proof-guide: equality changes deduplication) | Off: `ro` is always null, equality unchanged. Census/on: ro and plain rows at one position are two rows. On: the store law then lets ro cover plain, not plain cover ro. Cost is measured by `STORE_RO_ROWS` and peak memory | VERIFIED (off), MEASURED (cost) |
| E3 | The key rule above the premise ignores the input exclusion | The walk admits `fromPath[d]` (the premise accessor) before the above branch; the hidden reads are below the premise path, where the input has no exclusion (`key_rule_sound` with E = {}) | INFERENCE |
| E4 | Key rule at the premise with deeper input leaves | The at-premise must leaf covers every deeper leaf of the same tree; the rule returns before the CURRENT D output. TAINT: only the marks of the premise leaf move to N, the rest stays D | INFERENCE |
| E5 | ro survives a write into a field of an ro value through an alias | The engine keeps no alias facts; CURRENT must propagation has the same limit. ro is as sound as CURRENT must, not more | ASSUMED (model difference A.7) |
| E6 | ro lost on paths the census cannot see | The bit is dropped (conservative, CURRENT result) by: the prepared output programs (`PreparedOutputPrograms.kt`, `restrictConclusionOnly`), saved records and hand-off records (`Pattern` based), cleaners, TAINT trees, limit cuts. The measured gains are a lower bound | VERIFIED (code) |
| E7 | First census reported 0 ro rows at offers | Bug: `summaryPart`, the restriction and `runtimeFact` rebuilt without ro. Fixed in `af5e1ad4a`; the first verdict was withdrawn | VERIFIED |
| E8 | Store law order dependence | A plain row that arrives first stays and still answers D next to a later ro row. This D is real (the callee has a rw route at that position), so the law only stops the loss of an ro row, not the plain answer | INFERENCE |
| E9 | Restriction keeps ro through `keepRo` with a different premise | The admitted piece is stored under the original premise (`retainSummary`: `store.addAdmittedAll(premise, piece)`); restriction only narrows target positions: `prefix_ro` | INFERENCE |
| E10 | ro requirement of a row with several leaves | `Results` and `FlowGroup` key on ro, so one tree has one requirement; `leafKinds` passes `g.ro` to each leaf edge | VERIFIED (code) |

## F. Design record

### F.1 Verdict per item

| Item | Root cause (from f1/o1 records) | Effect of [ro-any] step 1 (key rule + store law) | Verdict |
| --- | --- | --- | --- |
| **F1-OWASP** | the cycle servlets 00996/01000/01009 keep a D reply alive; CURRENT runs to RUN_LIMIT 11, state depends on the launch (5 route sets in 5 launches) | ends at **run 7 NO_DEMAND_EDGE in 2/2 launches**, identical routes in both launches; SARIF equal (2633, flows equal); b7 0/0 (off 93/103 .. 141/157) | The harmful D reply IS the "ro lost" class: a read-only callee row (`arg(1).String#bytes.* -> ret.[any]`, ro{11}: one accessor read below `bytes`) applied as plain `[any]` to a must input. VERIFIED (census: 10 of 20 run-3 D replies on p5, 80 of 427 on OWASP; ablation = the flag). Cost: 50 routes that every CURRENT launch serves are lost (18 N, 32 D; sinks stay N-reached; 10 N deep EXACT not covered by the reference law). |
| **O1** (plain-Java fixture `arrayLoopDoSome2`) | D answer of a STAR premise on a MUST start whose target is its entry (o1 record); replay order (f1) | unchanged: POLICY 13; the key rule converts 1 of 9 D replies per forward run; the other 8 come from plain rows made by writes (`r.a = p`) and limit cuts (wo/rw) | NOT the ro class. The fixture loop is fed by wo/rw rows, which the user design keeps plain by definition. On OWASP the ro part was enough; the fixture is not a faithful reduction of the OWASP stop. |
| **F1-Stirling** | order-dependent extra EXACT row in decodeMimeHeader/safeMimeDecode via saved block records (premise-group slots) | form still launch-dependent: on = slow (launch 1) and fast (launch 2); runs 8/10 have 0 key-rule N, 52,390/30,323 must x plain applications and ~520,000 limit cuts | NOT the ro class (the maker is an EXACT row and the replay order). Not fixed. |
| **L1** (Conductor replace* breadth) | breadth over ~42-49 Object-container fields; no row property separates it from acyclic refinement | Conductor still TIMEOUT at run 8 (both arms); run 6 5m34s and run 7 1m16s against off 4m47s / 23s; b7 10,880/49,965 against 9,999/43,169; SARIF and routes equal; key rule fires 21,752 + 25,391 times | NOT the ro class; the key rule adds NORMAL must facts and ro rows, so Conductor gets slower. Not fixed. |

User question "is ro lost the maker of the harmful D?": on OWASP yes (counts above); on the O1 fixture, Stirling and Conductor
no (wo/rw rows, EXACT rows and breadth).

### F.2 Rules (step 1 prototype, `af5e1ad4a`)

| Id | Rule | Label | Site | Volume (largest measured) |
| --- | --- | --- | --- | --- |
| RO1 | A FLOW `[any]` tree carries `RoReq` (first accessors of the hidden read paths, or ALL); `FlowTree`, `GroupKey`, `Results` key on it | NEW | per FLOW tree | Conductor on: 190,051 ro rows stored against 1,595,979 plain |
| RO2 | Creation: read below a STAR NORMAL fact (above() case), must view `[any-taint]` with no exclusion, not a may edge | NEW | per FLOW edge application, above case | Conductor census: 68,228; Stirling on: 80,802 |
| RO3 | Composition: keep on moves, STAR edges without a write keep, ro summary rows at the premise (`compose_ro`/`compose_star`), must targets without exclusion; lose on writes, limit cuts, plain rows, DEMAND inputs, may edges, EXACT targets, cleaners, TAINT trees | NEW | per FLOW edge application with an ANY input | Stirling on: 714,364 kept (STAR edges) |
| RO4 | Key rule: must input `[any-taint]/E` NORMAL at the premise root meets an ro(R) row and R admits E, or the input is above the premise path: result `y.[any-taint]` NORMAL (FLOW and TAINT) | CHANGED (CURRENT: `y.[any]` DEMAND) | per summary application with a must input | p5 run 3: 10 of 20 offers; OWASP on: run 1 582, run 3 16 (above), run 7 with the trace phase 598; Stirling: 1,153 (against 541,939 must x plain); Conductor: 47,143 |
| RO5 | Store law: plain `[any]` does not cover an ro row; ro covers plain and ro with a stronger requirement | CHANGED (`FlowGroup.subtractSubsumed`) | per summary row insertion | Stirling b11 +85 kept / +117 rows in launch 1 |
| RO6 | Transport: `summaryPart`, restriction (`keepRo`), `runtimeFact` keep ro | NEW (needed by RO4) | per summary part | — |
| RO7 | `applySummaryPart` passes `edgeDemand=false` for ANY rows so RO4 reads the input layer | CHANGED (neutral in CURRENT: every ANY output is DEMAND) | per summary application | — |
| RO8 | Step 2 normalization `x.[any-taint]/{} -> y.[any-taint]/{}` to `x.* -> y.[ro-any](ALL)` | NOT IMPLEMENTED | per must FLOW record | OWASP 6,232 (all normalizable); Stirling 6,046 (4,118); Conductor runs 1-7 29,030 (17,698) |

### F.3 Semantic scope

Changed: the result of a must input applied to an ro row (DEMAND `[any]` to NORMAL `[any-taint]`); summary storage
equality and cover (ro and plain rows apart). Unchanged: every rule with the flag off (`ro` is always null; equality,
hashing and cover are CURRENT); field transfer, premise matching, layers of all other facts, sources and sinks.
Hidden change found by the attack: none beyond E1/E2. The NORMAL `[any-taint]` result makes new MUST starts in the
callee chain (Conductor cost); that is the selected change, not a hidden one.

### F.4 Proofs and model differences (see D)

`spec/lean/ApSpec/RoAny.lean` (in `af5e1ad4a`, `lean-check.log`): `key_rule_sound` (RO4), `excluded_first_no_image`
(VECTOR: RO4 without the exclusion check is unsound), `normalize_iff` (RO8 equivalence for Ef = Et = {}),
`read_makes_ro`, `move_keeps_ro`, `compose_ro`, `compose_star` (RO2, RO3), `write_breaks_ro` (VECTOR: RO3 must drop
ro at a write keep), `plain_not_ro` (VECTOR: RO5 must not let plain cover ro), `weaker_first`, `weaker_all`,
`cover_sound`, `prefix_ro` (RO5, RO6 restriction), `ro_rev_wo` (reverse views stay plain). All constructive; axioms:
none or `propext`. Model differences: one premise instance and one target position per row; no aliasing (E5); no field
limit (cuts are plain by construction); marks are one bit; joins are outside the model. RO6/RO7 are transport and
layer bookkeeping, not modeled.

### F.5 WI classification

**Not WI as is.** The prototype closes F1-OWASP (run 7, launch-stable, SARIF equal) but:
1. it loses 50 routes that every CURRENT launch serves on OWASP (the serve-every-route rule; same class as SO in f1);
2. it makes Conductor slower (run 7 x3.3, run 6 +16 %, b7 rows +16 %) without ending it;
3. it does not change O1 (fixture), F1-Stirling or L1;
4. step 2 (RO8) is not implemented (open decision U-RO2).
Withdrawal condition (if the user selects RO4+RO5 under the sink-reachability criterion): withdraw when a reference
project loses a reached sink or a confirmed/provisional report entry, when Conductor or Stirling wall time or peak
memory is worse than CURRENT in a solo launch, or when a must input meets an ro row whose hidden read the input
excludes (a soundness vector of `excluded_first_no_image` in a real trace).

### F.6 Relation to the landed rules (SA, HZ, H1S, D2)

No landed rule is proposed for removal. Overlaps:
- SA1 covers DEMAND replies at `[any-taint]` offers with saved covers (ZERO caller premise, per leaf). RO4 removes D
  replies at must offers by a different proof (the row is read-only). B.2: at the SA1 leaves RO4 removes 0 (OWASP,
  Conductor) or 2 that SA1 also removes (Stirling). No SA1 leaf becomes redundant; the two rules are complementary.
- HZ / H1S: unchanged; RO4 reduces the DEMAND rows that reach the hand-off (OWASP b7 0/0).
- D2: no interaction found.

### F.7 Blind spots

- ro is dropped (conservative) by the prepared output programs, saved records, hand-off records, cleaners and TAINT
  trees: the measured RO4 volume is a lower bound.
- Conductor: one launch per arm (both TIMEOUT at run 8, so run 8 progress is not compared).
- One OWASP route reference per launch; CURRENT's spread is measured from 6 launches (2 here, 1 run-limit arm,
  3 from f1 on `ada5b7bb0`).
- No fresh reviewer (E).
- Step 2 not measured natively.

### F.8 Open user decisions

| Id | Question |
| --- | --- |
| U-RO1 | Accept RO4+RO5 under the sink-reachability criterion (OWASP ends at run 7, 50 every-launch routes lost, all sinks stay N-reached), or keep serve-every-route (then RO4 is withdrawn)? Same question as U2 for SO in f1. |
| U-RO2 | Step 2 (RO8) moves a NORMAL must record into the DEMAND layer and the STAR premise group. This changes the hand-off form (DEMAND summary edges are handed off; NORMAL records cross as records) and the must-start machinery (SA1 offers, MUST starts). Select the intended behavior for (a) STAR inputs that meet the normalized row (new `y.[ro-any]` DEMAND rows), (b) callers that subscribe to the must premise, (c) the hand-off of the normalized row, before a prototype. |
| U-RO3 | Conductor cost of RO4 (run 7 x3.3, run 6 +16 %, no change of the end): accept, or require a cost bound before WI? (SA1 and RO4 act on disjoint replies, so an SA1-based limit does not apply.) |
| U-RO4 | The fixture `arrayLoopDoSome2` loop is fed by wo/rw rows (writes, cuts). Keep it as the O1 acceptance case, or replace it by a reduction of the OWASP read-only row (`doSomething` reads `bytes` elements)? |
| U-E | Run a fresh reviewer on `af5e1ad4a` (this worker could not spawn one). |
