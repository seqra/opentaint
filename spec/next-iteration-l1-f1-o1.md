# Next iteration: L1, F1 and O1 — root causes and designs

Status: **DESIGN, complete; user decisions open (§6)**. 1 December 2026.
Base: `saloed/bidirectional` at `e3f1d7d59` (rules SA1-SA4, SA7, HZ, H1S landed as planned; engine code = the
measured landing build `4e3f0c60c`). Selection: the user chose L1, F1 and O1 from
[the next-iteration proposal](../docs/design/bidirectional-next-iteration-mustcover-20261130.md) on 1 December 2026.
Method: [design-guide.md](design-guide.md) (real trace, ablation, native prototype, measurement, reviewer attack,
WI, proofs) and [proof-guide.md](proof-guide.md).

Detailed design records (traces, all arms, all tables):
[L1](../docs/design/next-iteration-l1-loop-restriction-20261201.md),
[F1](../docs/design/next-iteration-f1-replay-order-20261201.md),
[O1](../docs/design/next-iteration-o1-owasp-cycle-20261201.md).
Raw evidence: `/drive-testcomp/opentaint-go-rules/next-l1f1o1-20261201/{l1,f1,o1}/` (not in the repository).

> The three items have two root causes. **F1 and O1 have one maker**: a replay of saved records sends a finer
> result before the result that covers it, and a monotone store never takes the finer result back. The order is
> partly launch-dependent (F1: Stirling-PDF forms, OWASP states) and partly fixed (O1: the OWASP cycle).
> **L1 has two parts**: the loop restriction repeats the same work inside a run (a memo removes it exactly), and
> the demand of one recursive Conductor method grows as a product of model fields, which the current design allows.
> Each proposed rule keeps every confirmed and provisional result. The open decisions are the user's: how much of
> the replay order to change (it decides whether OWASP ends), and how to bound recursive growth (§6).

## 0. Notation

| Term | Meaning |
| --- | --- |
| `bN` | The hand-off at barrier N: the demand rows that run N gives to run N+1. |
| replay | In a restricted run (runs ≥ 2), the application of the saved records of earlier runs at one offer: the call replay (`replayPersistedSummaries`, `engine/RunMethodCallServices.kt`) or the block replay (`MethodBlockRuntime.replaySaved`, `selectSavedRecords`). |
| cover / finer result | Result K covers result R when the store law (`FlowGroup`, `TaintGroup`, N.6 of [must-cover-rules.md](must-cover-rules.md)) removes R after K. R is the finer result. |
| monotone store | A store that sends only the fresh part of a fact and never takes back a sent part (`BlockRunState.admitOutputs`, the block completion store). |
| replay structure | The order that CURRENT uses in every launch: one offer leaf at a time; per leaf, entry records before exit views; in the trie walk, prefix nodes before descendants (`PathTrie.around`). |
| launch-dependent order | The order inside one structure class: identity-hash slots of premise groups (`RecordStore.rebuildIndexes`, `IdentityHashMap`), first-come accessor ids (`AccessorTable`), hash-map child order (`PathTrie`). |
| form / state | Stirling-PDF form: fast (engine 53-58 s) or slow (79-81 s). OWASP state: kept origins at b5 (53, 79, 82 or 108). |
| route | A (source, sink, fact) path that the analysis serves; route census = `SinkRouteCensus` (prototype diagnostic of `proto/f1-somin-20261201`). |
| `replace*` | `ParametersUtils#replace`, `replaceList`, `replaceVariables` of Conductor: mutual recursion over `Object` maps and lists. |
| dominated row | A hand-off row X of one owner with another row Y whose entry and exit are both more general (L1 §L1b-0). |
| Labels | CURRENT / CHANGED / NEW / WITHDRAWN per rule row. VERIFIED (code or measured), OBSERVED (in named launches), PROVED (Lean), INFERENCE, ASSUMED. |

## 1. Summary

| Item | Root cause | Proposed rule | Effect (measured) | WI |
| --- | --- | --- | --- | --- |
| F1 | The launch-dependent order inside one structure class lets a finer result pass before its cover (Stirling-PDF call replay at `getFilename`; OWASP block-1 replay of `doPost`). VERIFIED (16 of 16 OWASP predictions; forced-order ablation). | **SO-min** (M1-M3): sort only the launch-dependent orders, general-first; keep the replay structure. | Stirling-PDF fast form 2 of 2; OWASP one hand-off in 4 of 4 launches (state 53); every route of CURRENT kept; no pin change; cost < 1 s (OWASP, Stirling-PDF), 53 s CPU on Conductor. | **WI** (user decision U1) |
| O1 | The fixed replay structure sends finer results before their covers in 3 servlets in every launch; the finer result makes a finer helper start whose DEMAND reply renews the block-entry demand every 2 runs. VERIFIED (hand-off dumps), INFERENCE for the exact structure step. | **SO** (S1): one general-first order for the whole replay of one offer (changes the structure). | OWASP ends by empty demand at run 7 (3 of 3; landed: run limit 11); Conductor b7 −20%, run 7 17.5 s; reports equal; **drops 26 OWASP routes and 1 fixture route that CURRENT serves in every launch** (reached sinks equal; why a reordering changes routes: §2.10); pin `rootMayRenewal` 9 → 7. | **Conditional** (U2: extend the 29 Nov route relaxation) |
| L1 part 1 | The loop restriction repeats identical observations (13-19×) and restrictions (3-4×) inside one run; inputs are frozen in a run. VERIFIED. | **L1-O + L1-R**: memos per work quantum. | Conductor runs 4 / 6: −53% / −28%; Stirling-PDF −10%; 0 mismatches in shadow mode; reports equal. Run 8 still times out. | **WI** |
| L1 part 2 | The hand-off demand of `replace*` grows as a product of up to 49 `Object`-container model fields (216 → 519 → 5,461 → 17,159 rows); depth grows by one field per round trip (FL+1), breadth has no bound except K. No property of the rows separates it from acyclic refinement. VERIFIED (dumps, fixtures). | None without a user decision: (i) accept, (ii) **L1-W** scope switch, (iii) **L1-B** partial. | L1-W: Conductor completes 11 runs in 222 s, reports equal; L1-B: runs 4 / 6 2.5× / 2.1× faster, run 8 still times out. | U3 |

## 2. F1 and O1: the replay order

### 2.1 Real traces (VERIFIED)

| Site | Project, owner | Records (same offer) | CURRENT order | Effect when the finer result goes first |
| --- | --- | --- | --- | --- |
| Call replay | Stirling-PDF, `EmlParser$EmailAttachment#getFilename()` offered `<this>.filename.MUST/xss` in `EmlProcessingUtils#appendAttachmentsSection` (36 offers per entry, runs 5-11) | R_s `<this>.filename.*/FLOW → ret.*`; R_d `<this>.filename.MUST/FLOW → ret.{[], Matcher#group, Matcher#input, String#bytes}.MUST` | identity-hash slot order of the premise groups (launch-dependent) | deep actual `filename.String#bytes.MUST` → deep starts of `safeMimeDecode` and `decodeMimeHeader` (886 starts in run 5) → slow form: `decodeMimeHeader` takes 11.7 / 14.8 s in runs 8 / 10 against 4.0 / 4.8 s |
| Block replay | OWASP, block 1 of `doPost` (the `getParameterNames` region) in `BenchmarkTest01117`, `01446`, `01474`, `01985` | R_s `arg(0).X#<get-default>.*/FLOW → var(9).*`; R_d `….MUST/FLOW → var(9).{six deep}.MUST` | identity-hash order; premise objects are shared, so the ServletRequest and HttpServletRequest groups flip together: 2 × 2 = 4 states | deep `var(9)` results enter the completion store, reach the loop entry, block 6 and the deep start `arg(1).String#bytes.*` of `$Test#doSomething` (states 79, 82, 108) |
| Replay structure (fixed) | OWASP `BenchmarkTest00996`, `01000`, `01009` (block 3/4, `var(27)`); fixture `rootMayRenewal` | an entry record gives the deep result before the exit view (or prefix-node record) that gives its cover | the same in every launch | the deep starts of `doSomething` exist in every launch (state 53 still cycles); `rootMayRenewal` ends at run 9, not 7 |

The order predicted the OWASP state in 16 of 16 (test, launch) pairs over 5 traced launches. Forced order (ablation,
Stirling-PDF, SA2 in the build): cover first → fast 2 of 2; deep first → slow 2 of 2. VERIFIED.

### 2.2 Root cause (one maker, two symptoms)

1. A replay applies the records of one offer in an order. Part of the order is the replay structure (fixed). Part
   is launch-dependent (identity hash, first-come accessor ids, hash-map child order). VERIFIED (code).
2. When a record that gives a finer result applies before the record that gives its cover, the finer result
   reaches a monotone store first and goes on. When the cover arrives first, the store drops the finer result.
   VERIFIED (code, traces).
3. **F1** is the launch-dependent part: the same build gives different hand-offs in different launches. With SA2
   in the build the slow Stirling-PDF form is more frequent (6 of 8 launches, against 2 of 10 without SA2; landing
   report §4.2-4.3); SA2 changes which objects are hashed on which worker, not the order rule. INFERENCE (frequency
   OBSERVED).
4. **O1** is the steady-state consequence at the coarse MUST offer of the helper:
   the finer result makes a finer STAR start `doSomething: arg(1).String#bytes.*`; its FLOW DEMAND row
   `→ ret.[any]` (a real demand: per instance, `p.*` does not cover `p.[any]`, PROVED `O1FlowStar.star_not_cover_may`)
   also applies to the coarse MUST offer `var(7).[any-taint]`, where it resumes as a DEMAND reply next to the
   covering NORMAL reply; the DEMAND witness at the sink targets the block entry (the MUST start's target is its
   entry, PROVED `O1SaAnyPremise.Vec.must_target_is_entry`); the backward answer renews the same start. Period 2
   from run 7. VERIFIED (owner trace, reduced projects with the same counts, plain-Java fixture `arrayLoopDoSome2`).
5. The cover gaps G-a, G-b, G-c of the earlier proposal are passengers: they go when the finer start goes.
   VERIFIED (hand-off dumps under SO and under SA-P). The first O1 draft named D2 (SA only under ZERO) as the
   defect; that is a later point of the same chain (SA under every premise removes the product, not the maker).

### 2.3 Rules

| Id | Label | Rule |
| --- | --- | --- |
| M0 | CURRENT, unchanged | No batch: each record and view resumes at once. The replay structure stays: one offer leaf at a time; per leaf, entry records before exit views; prefix trie nodes before descendants. |
| M1 | NEW (SO-min) | The offer leaves go in a canonical leaf order (CURRENT: trie child order = first-come accessor ids). Call replay and block replay. |
| M2 | NEW (SO-min) | Inside one structure class (one trie node; all descendants), the records go general-first by conclusion (`GeneralFirstOrder`), then by premise, then by direction (CURRENT: identity-hash order of premise groups, hash-map child order). |
| M3 | NEW (SO-min) | The views of one record and the loop scalars of one record conclusion go in a canonical order. |
| S1 | NEW (SO, conditional) | All results of one replay (call or block) are collected as one batch and delivered whole to the existing path in one general-first order, across the structure classes. Nothing is removed or merged. |
| K1 | NEW (both) | The general-first key: leaves ranked by path length, tail rank, exclusion size for every tail (the `FlowGroup` EXACT rule), mark, then full accessor identities (declaring class, name, type) and mark identities; results compare their sorted leaf lists; at a common prefix the longer list goes first. No object identity. |
| RB1-RB8 | WITHDRAWN | Batch with a scratch store that drops covered results: removal before the field bound and the loop restriction drops DEMAND images that CURRENT sends in every order (review; Lean vector). |
| T1 | NOT WI | A canonical index order only: keeps the prefix-first structure and the first-come leaf order; OWASP stays in state 53. |
| SA-P1, SA-P2 | NOT WI | SA under every premise: ends OWASP at run 7, but Conductor run 7 +17% to +43% and b7 rows +2% to +7% in two paired launch pairs; SA-P2 never acts on OWASP. D2 stays. |
| W, W1 | WITHDRAWN | Skip the DEMAND witness when a saved NORMAL target of the same premise and sink exists: W loses a confirmed sink under a `PremiseSet` premise (deep ND attack); W1 fails 18 dataflow tests (second routes). |

SO-min is one execution of CURRENT: it changes only orders that CURRENT itself changes between launches (PROVED
`SortOnly.somin_keeps_structure`). SO is not: it changes the replay structure (PROVED counterexample
`SortOnly.Vec.so_drops_structural_route`). Why a pure reordering changes the facts and the routes: §2.10.

### 2.4 Measurements (single launches unless stated; reports equal to CURRENT in every launch)

| Gate | CURRENT | SO-min | SO |
| --- | --- | --- | --- |
| OWASP end | run limit 11; b5 state 53 / 82 / 108 by launch | run limit 11; state 53 in 4 of 4 launches (3 natural index orders), equal hand-offs b3-b11 | `NO_DEMAND_EDGE` run 7 in 3 of 3 (+2 with the fixed key); b5 18, b6 25 |
| OWASP routes | 8,909-8,975 (launch-dependent) | 8,909 = the CURRENT launch with the cover-first index order | 8,883: 26 routes of `BenchmarkTest01009` (10 NORMAL, 16 DEMAND) that CURRENT serves in every launch are gone; reached sinks equal |
| Module fixtures (321 analyses) | 1,083 routes | 1,083 | 1 route lost (`rootMayRenewal`) |
| Stirling-PDF | landed build: slow in 6 of 8 launches (engine 79-81 s), fast in 2 (54-58 s) | fast 2 of 2 (engine 52.9-53.7 s), SARIF byte-identical | fast 2 of 2 (54.1-54.9 s), equal to SO-min b4-b11 |
| Conductor | runs 6 / 7: 279-361 / 23.6-30.0 s (landed and native-control launches); b7 43.0k-43.2k rows; timeout run 8 | 307-354 / 28.6-30.1 s; b7 45.4k-45.5k (+5%, not explained); timeout run 8 | 247 / 17.5 s; b7 34.4k (−20%); timeout run 8 |
| Dataflow suite (2,837) | pass | pass | 2,836: `rootMayRenewal` ends at run 7, pinned 9 (same report) |
| Acyclic baselines | `global cut` 5, `root MAY` 9 | the same | `root MAY` 7 |
| Rule suite | 786 / 0 / 0 | 786 / 0 / 0 | 786 / 0 / 0 |
| Order cost (CPU) | — | OWASP 0.22 s, Stirling-PDF 0.96 s, Conductor 53 s (45 s in run 8, which times out in every build) | Conductor 24.7 s |

Why SO closes OWASP and SO-min does not (OBSERVED, census): b5 of SO (18) and SO-min (53) differ at 10 owners, all
in `00996`, `01000`, `01009`; with SO-min (as with CURRENT in every launch) `doSomething` keeps the deep starts and
the callers keep their targets. The OWASP end and the lost routes are one effect: SO does not send the deep actuals
that CURRENT's fixed structure sends.

### 2.5 Execution site and volume

| Operation | Site | Volume |
| --- | --- | --- |
| M1-M3 sort | per offer leaf and structure class, restricted runs only (not run 1) | OWASP 146,000 sorts / 665,258 records; Stirling-PDF 246,699 / 897,678; Conductor 17.4 M records in run 8 |
| K1 key | per record (cached by identity, bounded per thread) | the cache cuts the Conductor sort time 5× (281.6 → 53.1 s CPU) |
| S1 batch | per offer: hold all results of the replay | largest call batch 32 (OWASP) / 122 (Stirling-PDF); largest block batch 137 / 752; Conductor run 8: 25.3 M block results (19.8 s order time); batch memory not measured |

ThingsBoard is not needed: its failure is in run 1, and the replay (and so M1-M3, S1) exists only in restricted
runs. VERIFIED (code).

### 2.6 Semantic scope

| Behavior | CURRENT | SO-min | SO |
| --- | --- | --- | --- |
| Set of replay results | unchanged | unchanged | unchanged |
| Order inside a structure class | launch-dependent | fixed, general-first | fixed, general-first |
| Replay structure (entry before exit view, prefix first) | fixed | **unchanged** | **CHANGED**: one global order |
| Facts that reach a store first | launch-dependent | one launch-independent choice that CURRENT also makes in some launch | a choice CURRENT never makes for structure-split pairs |
| Routes | launch-dependent | equal to one CURRENT launch | 26 OWASP routes and 1 fixture route fewer than every CURRENT launch; reached sinks equal |
| Field bound, demotion, loop restriction, stores, hand-off, run 1 | unchanged | unchanged | unchanged |

### 2.7 Proofs and model differences

`spec/lean/ApSpec/SortOnly.lean` (builds; axioms `propext`, `Quot.sound` at most): `key_monotone` (the leaf key never
puts a covered leaf before its cover, with the `FlowGroup` EXACT-exclusion rule), `leMin_trans`, `leMin_total`,
`somin_keeps_structure`, exact launch independence when the key has no ties, SO's sent facts and CURRENT's cover
each other, `Vec.so_drops_structural_route`. `ReplayBatch.lean` keeps the 26 Nov theorems and adds the vector where
RB loses a DEMAND image (the reason for withdrawing RB). O1: `O1FlowStar.lean` (STAR does not cover MAY per
instance; the MUST-actual caller cover is sound), `O1SaAnyPremise.lean` (SA-P analysis; "adds no fact" holds only at
the resume point because of SA7), `O1Witness.lean` (target joins after a removed DEMAND arm; vectors `Nd`, `Single`,
`SingleOrphan`).

Not proved (model differences): the SO-min class function matches the production trie walk (ASSUMED, tested by the
equal OWASP route set); ties inside a class for multi-premise records keep their arrival order; whole results that
cover each other or are not in normal form have no general-first order (documented); "general-first" is an order of
results as they leave the replay, before the field bound, the demotion and the caller-side stages.

### 2.8 Withdrawal conditions

SO-min: any change of a confirmed or provisional result, or of the route set against the CURRENT launch with the
same (cover-first) order; Stirling-PDF not in one form over 3 launches; order cost above 2% of the engine time on
OWASP or Stirling-PDF. SO: as SO-min, except the route condition, which becomes "the set of reached sinks (sink
statement and rule) is equal" if the user extends the relaxation (U2).

### 2.9 Remaining order sources (blind spots)

Outside one replay: OWASP b2 and Stirling-PDF b2/b3 differ between launches (worker schedule; they do not reach b4);
a backward MAY row of `ProcessExecutor#runCommandWithOutputHandling` keeps `Collection#elements` in one launch and
`Iterable#elements` in another; the two SO-min Conductor launches differ at b7 (10,185 / 10,226 kept). These do not
change a form or a state in the measured launches.

### 2.10 Why a reordering changes the facts and the routes

SO-min and SO only reorder. They add, remove and merge no replay result (M1-M3, S1). In a plain IFDS fixpoint
(S := S ∪ {f}; propagate f when it is new) the order is irrelevant: the least fixpoint is unique. This engine is not
a plain union fixpoint. Three properties make the facts that it SENDS depend on the order.

**1. Admission with cover, no retraction** (VERIFIED, code: `BlockRunState.completeOutput` → `admitOutputs` →
`edges.addAll`; `FlowGroup.addAll` in `ap/Groups.kt` returns only `newPart(row, before)`). Let E(s, p) be the stored
rows of statement s under premise p. For an arriving fact f:

  send(f) = the part of f that E(s, p) does not cover (the store law: `FlowGroup` / `TaintGroup`, the tree form of
  `subsumes` in `ap/Reference.kt:587`, with the MUST merges);
  E(s, p) := canonical(E(s, p) ∪ {f}).

A stored row or a sent part is never taken back. For two results g and f of one replay, where g covers f:

| Order | Sent to the successors | Stored value up to cover |
| --- | --- | --- |
| f, then g | f, then the fresh part of g | g |
| g, then f | g only (f has no fresh part) | g |

The stored value is the same; the set of sent facts is not. VERIFIED for the real pairs: Stirling-PDF R_s / R_d at
`getFilename`, OWASP block-1 `var(9).*` / `var(9).X.MUST` (§2.1).

**2. The fact that reaches an entry decides the start** (VERIFIED, code `RestrictedInitialPolicy.emit`, rule C2;
traces §2.1 and O1 §2.2). In a restricted run a callee (or block) start is emitted from a pair (demanded entry d,
arriving actual a). For the demand d = `arg(1).[any]` (MAY) of `doSomething`:

| Arriving actual a | Emitted start | Kind |
| --- | --- | --- |
| short: `arg(1).[any-taint]` (a MUST actual at the demanded path) | `arg(1).[any-taint]` | the MUST start (TAINT) |
| deep: `arg(1).String#bytes.[any-taint]` (one field below the demanded path) | `arg(1).String#bytes.*` | a STAR start (FLOW), one field deeper |

The short actual covers the deep one (`[any-taint]` at a prefix), but the start of the deep actual is not covered by
the start of the short one: it is a FLOW start of another kind, and its DEMAND row `→ ret.[any]` is a real question
(PROVED `O1FlowStar.star_not_cover_may`). So a covered actual can make an uncovered question. Stores are per premise
(`edges.addAll(node, premise, facts)`), so nothing under the MUST start removes the rows of the STAR start.
Stirling-PDF: 886 deep starts of one owner in run 5; OWASP: the 10 owners that differ between SO and SO-min at b5 are
these starts and the targets of their callers.

**3. The deep premise gives deeper results** (VERIFIED, code). The field bound is relative to the premise (C5:
FL(Dp)+1; C2: FL(Dc)+1), so a deeper premise allows deeper results. A NORMAL `[any-taint]` fact never covers an
EXACT fact (`subsumes`, rule DD16), so the deeper EXACT results stay separate facts up to the sink.

So the order decides which facts exist downstream, not only when they arrive. Each extra fact is reached through a
more general fact as well, so the reached sinks do not depend on the order (OBSERVED in every launch below).

**Routes.** The census counts a route as a distinct triple (sink statement and rule, layer, fact leaf at the sink)
(`SinkRouteCensus`). It counts the extra facts of points 1-3. OWASP route lists (`f1/routes/<launch>`, compared by
`f1/routecover.py`: the reference law on the census text; all DEMAND covers found are `[any]` covers, which need no
exclusion condition):

| From → to | Routes | Missing in "to" | DEMAND missing: covered by a kept DEMAND `[any]` route, same sink and mark | NORMAL missing (EXACT leaves): not covered by the law | Reached sinks lost |
| --- | --- | ---: | --- | ---: | ---: |
| CURRENT `cur-ow-2` → CURRENT `cur-ow-3` | 8,975 → 8,909 | 67 | 9 of 9 | 58 | 0 |
| CURRENT `cur-ow-1` → CURRENT `cur-ow-3` | 8,954 → 8,909 | 46 | 4 of 4 | 42 | 0 |
| CURRENT `cur-ow-2` → CURRENT `cur-ow-1` | 8,975 → 8,954 | 21 | 5 of 5 | 16 | 0 |
| CURRENT `cur-ow-3` → SO-min `min-ow-1` | 8,909 → 8,909 | 0 | — | — | 0 |
| CURRENT `cur-ow-3` → SO `so2-ow-1` | 8,909 → 8,883 | 26 | 16 of 16 | 10 | 0 |
| CURRENT `cur-ow-2` → SO `so2-ow-1` | 8,975 → 8,883 | 93 | 25 of 25 | 68 | 0 |

Reading (OBSERVED):
- CURRENT loses up to 67 routes from one launch to the next. The sets of two CURRENT launches are not even nested:
  `cur-ow-3` has 1 DEMAND route that `cur-ow-2` lacks. These differences are the F1 defect.
- SO-min gives the route set of the CURRENT launch with the cover-first index order, with 0 differences.
- The 26 routes that SO lacks are in all 3 CURRENT launches. All 26 are at one sink, `BenchmarkTest01009#doPost:45`
  (sqli). The 16 DEMAND ones are covered by the kept `D arg(0).[any]` route at the same sink. The 10 NORMAL ones are
  EXACT leaves 3-4 fields deep (for example `arg(0).CharSequence#content.String#bytes.[element].$`). No kept NORMAL
  route covers them by the law, but the sink stays NORMAL-reached with the same mark (`arg(0).[any-taint]`,
  `arg(0).$` and 10 other EXACT leaves). They come from the deep starts of `doSomething` that CURRENT's fixed
  structure makes in this servlet in every launch (§2.4).

So a reordering changes routes because the engine keeps the first arrival as a separate fact and builds new premises
on it. SO-min and SO differ only in which arrival orders they allow. SO-min allows only orders that CURRENT also takes
in some launch. SO also allows orders that CURRENT never takes: a cover first across the replay structure. The SO
difference is of the same kind as the one between two CURRENT launches, and smaller (26 against up to 67 routes). It
is still a decision (U2), because the 26 routes are in every CURRENT launch.

**Cover first at an entry: gain and cost.**
- Gain (OBSERVED): fewer starts, so fewer questions and fewer demand rows. Stirling-PDF takes the fast form; OWASP
  ends at run 7 with SO; Conductor b7 rows −20% with SO; `rootMayRenewal` ends at run 7, not 9. In every gate the
  reports are equal and the reached sinks are equal. It removes the O1 maker (the uncovered STAR question).
- Cost 1, routes: the deep start's own results are lost. These are deeper EXACT leaves and routes; each one is
  reached through the short start as well (§2.10 table). They are lost only under "serve every route", not under "a
  reached sink stays reached" (U2).
- Cost 2, precision depth (INFERENCE, not measured as a loss): the field bound counts from the premise. Under the
  short start, the callee answers one field less deep (`[any-taint]` / `[any]` where the deep start gives EXACT
  leaves). A step that needs that depth gets it later by demand refinement (one field per round trip), as with L1-C
  (`RowCover.exact_service_changes`: covered, not equal). No gate shows a delay. The measured cases end earlier.
- Limit: an order rule can put the cover first only inside one replay (one offer). When the cover comes from another
  offer, another path or a later run, the deep actual has already passed (§2.9).

### 2.11 Alternative: cover only in the summary store (union in the method stores)

Proposal (user question, 1 Dec 2026): the statement stores of a method keep every fact (set union, no cover); only
the summary store applies cover.

What it changes (INFERENCE from §2.10; no prototype):
- With a union store, both orders of §2.10 send f and g. That is the "f, then g" row in every case: each finer result
  always goes on. The method-level fixpoint becomes a plain union fixpoint, so the order inside one method no longer
  matters.
- The outcome is therefore the largest one: it contains the sent facts of every CURRENT launch (INFERENCE: the
  propagation is monotone in the set of facts; SA and HZ, which remove a fact when another one covers it, are the
  exceptions).

Evidence for that outcome (OBSERVED, forced orders, §2.1, §2.4):

| Site | Finer result always first (= union at that store) | Cover first |
| --- | --- | --- |
| Stirling-PDF, `getFilename` replay (`abl-first-1..2` / `abl-last-1..2`) | slow form 2 of 2 (runs 8 / 10: 12.0-12.1 / 15.1-15.2 s) | fast form 2 of 2 |
| OWASP, block-1 replay of `doPost` (`cur-ow-2`: R_d first in all four servlets / `cur-ow-3`) | state 108: b7 157 rows, b8 240 rows, 8,975 routes, run limit 11 | state 53: b7 63, b8 90, 8,909 routes, run limit 11 |
| OWASP `00996`, `01000`, `01009` (finer result first in every launch) | the deep starts of `doSomething` and the O1 cycle | (only SO gives this order; it ends OWASP at run 7) |

Verdict:
- F1: the launch dependence goes away, but every launch takes the slow form (Stirling-PDF) and the largest OWASP state.
- O1: not solved. O1 is made by a covered finer result that goes on (§2.2 item 4). With a union store it always goes
  on, so the cycle is in every launch.
- Routes: every route of every CURRENT launch is kept (the opposite end from SO).
- The order dependence moves up one level; it does not go away. The summary store has the same admission rule:
  `RunSummaryStore.addAdmittedAll` returns only the new part per premise, and the callers of the same run subscribe
  to these parts (VERIFIED, code). A finer summary row that arrives first is applied by the callers and never taken
  back. A cover is independent of the order only when it acts on a complete set: at a barrier (the saved records and
  the hand-off rows; maximal rows do not depend on the order, PROVED `RowCover.kept_same_members`) or on one replay
  batch (§2.3 S1; the RB form that removes results was withdrawn).
- A cover at the barrier does not remove the F1 records either. R_d has a MUST premise, and a MUST pattern is more
  general only than itself (§3.3.3), so no other record covers R_d for every offer. The finer result comes from
  applying both records to one offer, not from one record that another record covers.
- Cost: the cover in the method stores is also the engine's compression (`FlowGroup` / `TaintGroup` merges, the
  `[any]` / `[any-taint]` cover). The FL+1 caps bound the depth, not the breadth (§3.2), so a union store has no
  bound on the breadth of the facts that it keeps.

So there are three launch-independent choices of which facts are sent. Union keeps the most facts and every route,
with OWASP and Stirling-PDF in their worst forms. SO-min keeps the facts of one CURRENT order. SO keeps the fewest
facts: OWASP ends, and 26 covered or deep routes are dropped. Only the last one removes the O1 maker.

### 2.12 Experiment: read-only MAY (`[ro-any]`), user design of 1 Dec 2026

Hypothesis (user): the order is a symptom. The cause is that a MAY result cannot say "read only". A read below a STAR
fact (`y = x.f` under `x.*`) gives `y.[any]` DEMAND (`ap/Reference.kt` `above()`: "a `*` fact loses its correlation").
NEW tail `y.[ro-any](R)`: every location below `y` has a source below the premise, through a first accessor in R.
Key rule (RO4): `x.* → y.[ro-any](R)` applied to `x.[any-taint]/E` NORMAL, with R admitting E, gives `y.[any-taint]`
NORMAL instead of `y.[any]` DEMAND. Normalization (RO8, user): store the FLOW must record `x.[any-taint] → y.[any-taint]`
as `x.* → y.[ro-any](ALL)`. Record: [ro-any] design record
(`docs/design/next-iteration-ro-any-20261202.md`); prototype `proto/ro-any-20261201` (`af5e1ad4a`, flag
`-Dopentaint.protoRoAny=census|on`); Lean `spec/lean/ApSpec/RoAny.lean` (`key_rule_sound`, `normalize_iff`,
`read_makes_ro`, `move_keeps_ro`, `compose_ro`, `compose_star`, `cover_sound`, `prefix_ro`; vectors
`excluded_first_no_image`, `write_breaks_ro`, `plain_not_ro`; no classical axioms).

Step 1 (RO1-RO7: the tail, the key rule, the store law "a plain `[any]` does not cover `[ro-any]`") was measured.
Step 2 (RO8) was not built (U-RO2).

| Item | Is "read-only lost" the maker of the harmful DEMAND? (census, after a transport bug was fixed) | Effect of step 1 | Verdict |
| --- | --- | --- | --- |
| F1-OWASP / OWASP cycle | Yes: the `doSomething` row `arg(1).String#bytes.* → ret.[any]` is read-only; 80 of 427 DEMAND replies at must offers are removed (16 per forward run). | `NO_DEMAND_EDGE` at run 7 in 2 of 2 launches, the same routes in both (CURRENT: run limit 11; 5 route sets in 5 launches); SARIF equal (2,633); b7 0 rows | Fixed, at the cost of 50 routes that every CURRENT launch serves (40 covered by a kept route; 10 deep EXACT NORMAL leaves at `BenchmarkTest01009#doPost:45`, not covered by the law; every sink stays NORMAL-reached). The same class as SO. |
| O1 fixture `arrayLoopDoSome2` | No: 1 of 9 DEMAND replies per run is read-only; 8 come from writes and field-limit cuts (wo / rw by definition). | unchanged (`POLICY` run 13) | Not this class. The fixture is not a faithful reduction of the OWASP cycle (U-RO4). |
| F1-Stirling-PDF | No: the slow backward runs 8 / 10 have no site for the key rule (0 NORMAL; 52,390 / 30,323 must × plain applications, about 520,000 limit cuts). | still launch-dependent (slow in launch 1, fast in launch 2); reports and routes equal | Not this class; the replay order (§2.2) stays the maker. |
| L1 (Conductor `replace*`) | No: the breadth is in plain rows; at run 7 the key rule removes 1,281 of 24,084 DEMAND applications (at most 4% of the 30,779 replies that SA-P removed). | still times out at run 8; run 6 4m47s → 5m34s, run 7 23 s → 1m16s, b7 rows +16% (the new NORMAL `[any-taint]` results make new MUST starts) | Not this class; slower. |

Gates (step 1): reports equal on every project; rule suite 786 / 0 / 0; dataflow suite 2,837 with 3 pinned end runs
earlier (`rootMayRenewal` 9 → 7 with equal routes; `globalCutGrowth` 5 → 3, 2 DEMAND routes covered by a NORMAL route;
pair test T22 two runs earlier). SA1 and RO4 remove disjoint replies; no landed rule becomes redundant. WI: **not WI as
is** (route loss, Conductor cost, no effect on three of four items).

Correction (my answer of 1 Dec): I claimed that after RO8 the Stirling-PDF record R_s (`<this>.filename.* → ret.*`)
would cover R_d at the record level. That is wrong. The normalized row is a DEMAND `[ro-any]` row and R_s is a NORMAL
row (different layers of one premise group), and a STAR row does not cover a MAY row per premise instance (PROVED
`O1FlowStar.star_not_cover_may`). For a must input RO8 gives the same NORMAL results as the must record
(`normalize_iff`), so it does not change the Stirling-PDF replay. A record-level cover would need a new cross-layer law
with its own proof.

Follow-up (2 Dec 2026): the complete spec of the kinds as a pure replacement of `[any]` (R0: no new fact, edge, start
or demand) is `spec/any-kinds.md` (Lean `ApSpec/AnyKinds.lean`). It supersedes the step-1 prototype rules RO4 and RO5.

Answer to the hypothesis: the lost read-only information is one maker of harmful DEMAND (the OWASP cycle), not the
general one. The replay order (§2.2) stays the maker of F1-Stirling-PDF, and the O1 fixture and L1 are made by writes,
limit cuts and breadth.

## 3. L1: Conductor backward runs

### 3.1 Real trace (OBSERVED, standard configuration, census-only flag)

| Run | Engine s | Restriction s | Scalars | Observations | `replace*` share of work | `replace` A1 hand-off rows |
| ---: | ---: | ---: | ---: | ---: | --- | ---: |
| 2 | 39.3 | 2.3 | 43k | 43k | — | 216 |
| 4 | 99.7 | 72.6 | 3.10 M | 7.50 M | 85% | 519 |
| 6 | 320.0 | 188.8 | 7.56 M | 17.7 M | 91% | 5,461 |
| 8 | 521 (timeout) | 417.2 | > 15.2 M | > 40.3 M | 93% | 17,159 |

### 3.2 Root cause

Part 1 (repeated work), VERIFIED:
- The cost per restricted scalar is constant: 23, 25, 27 µs in runs 4, 6, 8 (one baseline observation, about 2.6
  trials).
- Inside one run the same restriction repeats 3-4 times and the same observation 13-19 times; 69% of the hits cross
  work quanta. Across runs the keys overlap only 1-24%. All inputs of an observation are frozen in a run (the demand
  store snapshot, the read-only record store, `normalTargets` of the previous barrier).
- The restriction is necessary: without trials (ablation A3) run 4 takes 145 s, and run 6 did 805 s of work before it
  was stopped (native 330 s).

Part 2 (growth), VERIFIED:
- The number of scalars follows the `replace*` hand-off rows. A field-limit cap of 5 in runs 7-8 (ablation A1) does
  not change the run-8 hand-off (17,171 rows): the growth is breadth, not depth.
- Shape (b5 → b7, owner A1): premises ×3.2 (144 → 462), conclusions ×1.8; 317 of 318 new premises are an old
  premise plus one field; the alphabet (40-42 fields: `Iterator#Element`, `Map$Entry#Value`, `Map#MapValue`, …) is
  complete at b5. The forward NORMAL facts at the loop head grow the same way (398 → 1,942 → 3,041 prefix points).
- Maker: the C5 relative cut (backward) and the C2 first-field emitter (forward) refine one field per round trip,
  through the loop and the recursion `replace ↔ replaceList` over `Object` values; each level can be any alphabet
  field. These are the FL+1 caps working as designed: they bound depth per round trip, not breadth.
- 95-97% of the rows are dominated by a more general row of the same owner. But a dominated row can be the
  refinement step to an exact point or a MUST cover: 11 fixtures (3 earlier + 8 from the review: DTO shapes with
  2-9 tainted sibling fields, a 5-call chain) need them.
- No property of the rows separates the growth from acyclic refinement: a repeated field step covers at most 2.2% of
  the dominated `replace*` rows and also hits acyclic rows; self provenance also holds in acyclic sequential calls;
  a finite chain of N calls grows for about N runs, so any window rule fails on a longer chain. Only the call
  structure (a cycle through the owner) separates them. INFERENCE from these censuses.

Statement: the run-8 timeout is the K-driven fact explosion of recursive `Object`-container code that the current
design admits; the repeated restriction work multiplies its cost.

### 3.3 Rules

| Id | Label | Rule (definition in §3.3.1-§3.3.6) |
| --- | --- | --- |
| L1-O | NEW, WI | Memo of loop observations per work quantum. |
| L1-R | NEW, WI (rule P2' with a quantum lifetime) | Memo of loop restrictions per work quantum. |
| L1-C | WITHDRAWN (base of L1-B, L1-W, L1-K) | Drop every dominated hand-off row: fails 9 of 11 fixtures. |
| L1-B | NEW, partial (U3) | L1-C, but keep a dominated row whose forward-premise side is backed by a forward NORMAL fact. |
| L1-W | NEW, scope switch (U3) | L1-C only for owners whose method is on a call cycle. |
| L1-K | WITHDRAWN | L1-C only below nodes wider than W: fails acyclic fixtures for every fixed W. |
| L1 run memo | WITHDRAWN | L1-O / L1-R with a run lifetime: OOM in run 6 (no cap); +1.0 GB in run 6 and 7.5× GC pauses in run 8 (cap 131,072 × 2 generations). |

The examples use two programs.

```java
// Conductor, ParametersUtils (shortened). replace and replaceList call each other: a call cycle.
Map<String, Object> replace(Map<String, Object> input, DocumentContext ctx, String taskId) {
    Map<String, Object> result = new HashMap<>();
    for (Entry<String, Object> e : input.entrySet()) {          // the loop block of replace (BlockId 2)
        Object value = e.getValue(), newValue;
        if (value instanceof String)    newValue = replaceVariables(value.toString(), ctx, taskId);
        else if (value instanceof Map)  newValue = replace((Map<String, Object>) value, ctx, taskId);
        else if (value instanceof List) newValue = replaceList((List<?>) value, taskId, ctx);
        else                            newValue = value;
        result.put(e.getKey(), newValue);
    }
    return result;
}
Object replaceList(List<?> values, String taskId, DocumentContext ctx) { /* the same per list item, calls replace */ }

// Fixture rootMayRenewal (AcyclicTerminationBaselineTest, endsAt = 9). No loop, no recursion.
void entry() { l0.f = source();  l1 = choose(l0);  l2 = choose(l1);  observe(l2); }   // sink: l2.[any], mark T
Object choose(Box x) { Box t; if (*) t = x.f.g; else { t = new Box(); t.f = x; } return t; }
```

#### 3.3.1 The loop restriction (CURRENT) and its inputs

Notation. In run N the state σ_N = (demand store snapshot D_N, saved record store R_N, NORMAL targets T_{N−1} of the
previous barrier) does not change (VERIFIED, code). A key k = (enclosing scope, loop, original premise, value v).

- Observation: obs_N(k) = (adjacent initials, enclosing results, repeat initials, labelled admissions) that v
  reaches in the loop's consumers (`LoopConsumerObservation.observe`). It reads only σ_N and pure caches, so in run N
  it is a function of k.
- Cut: cut_b(v) = v cut to its first b fields with the tail `[any]`, in the DEMAND layer (`ops.limit(v, b)`).
- Trial: trial_N(c, base) = ⊥ when the early admission probe rejects c against base; else obs_N(c).
- Restriction of a loop-output scalar v of depth d (`LoopOutputRestriction.restrictScalar`):

  R_N(v) = ⊥ (drop) when obs_N(v) = ∅;
  R_N(v) = cut_b*(v) with b* = min { b ∈ [1, d) : trial_N(cut_b(v), obs_N(v)) = obs_N(v) }, when b* exists;
  R_N(v) = v otherwise.

  In words: replace the loop output by its shallowest cut that the loop's consumers cannot tell apart from it.

Illustration (shape of the A1 rows at b7; not one traced scalar). The loop of `replace` gives the scalar
v = `var(3).Iterator#Element.Map#MapValue.Map$Entry#Value.*` (d = 3). R_N computes obs_N(v) = B ≠ ∅, then
trial_N(`var(3).Iterator#Element.[any]`, B) (the probe rejects: a consumer of a sibling field admits the cut), then
trial_N(`var(3).Iterator#Element.Map#MapValue.[any]`, B) = B, so R_N(v) = the 2-field cut. Each call costs one
observation plus about 2.6 trials (23-27 µs per scalar). The 40 sibling rows below `var(3).Iterator#Element` (§3.3.3)
can send their outputs through the same loop exit, so the same key comes back (INFERENCE: the census counts the
repeats, not their cause): 12.9-18.8 observations and 2.9-4.1 restrictions per distinct key in runs 4-8 (OBSERVED,
§3.2).

#### 3.3.2 L1-O and L1-R: memos per work quantum (NEW, WI)

Definition. Each method runtime holds M_O : key ⇀ observation and M_R : restriction key ⇀ list of values. Both are
empty at the start of each work quantum (`MethodBlockRuntime.work`) and at release.

- observe_M(k) = M_O(k) when k ∈ dom M_O; else o := obs_N(k), M_O := M_O[k ↦ o], return o.
- trial_M(c, base) = M_O(c) when c ∈ dom M_O and M_O(c) ≠ base (no probe, no observer);
  when M_O(c) = base, the probe still runs (hardening R6) and a rejection gives ⊥;
  when c ∉ dom M_O, the native trial with observe_M.
- R^M_N(v) = M_R(k_R) when k_R ∈ dom M_R; else R_N(v) computed with observe_M and trial_M, stored under
  k_R = (scope, loop, exit, original premise, bounded value, gate). Only loop exits with ordinal ≥ 0, not run 1, row
  gate on (the other outputs bypass the restriction).

Why it is exact. Invariant Sound: every stored entry is the native value of its key (M_O(k) = obs_N(k)). It holds
because σ_N does not change in run N, so a later call with the same key computes the same value. Then:
- a hit returns obs_N(c), the value that the native call would compute;
- the trial decides "accept" exactly when native does: native accepts iff the probe does not reject and
  obs_N(c) = base; the hardened memo accepts iff M_O(c) = obs_N(c) = base and the probe does not reject. The same
  condition. (INFERENCE for the hardened form. The Lean model is the form without the hardening; there
  `trial_decides` needs ProbeSound: a rejected probe means obs_N(c) ≠ base.)
- by induction over the cuts, R^M_N(v) = R_N(v), and the memo stays Sound (PROVED `restrict_eq`, `run_eq`;
  `RestrictionMemoImpl.runImpl_eq` for L1-R).

Two obligations stay outside the proofs: obs_N reads nothing that changes inside a run, and the observation after a
completed probe equals the plain observation (CompletedAgrees). Both are checked in shadow mode: 13.7 M trial
decisions and 3.5 M restriction hits on Conductor, 0 mismatches.

Illustration. In the run-6 quantum of owner A1, the first scalar with key k = (block 2, loop, original, v) computes
obs_N(v) and the two trials and stores them. A later output with the same k in the same quantum reads M_O and M_R:
no observer, no probe (the hardening probe only when the stored observation is an acceptance). Measured: run 4 restriction time 44.5 s → 10.7 s; run 6
121.5 s → 66.1 s.

Why one quantum, not one run: a quantum bounds the memo (at most 25k live entries per owner and quantum in runs
4-7, 167k in run 8). A run memo has more hits (31% of the run-memo hits are in the same quantum, 69% in an earlier
one) but held +1.0 GB in run 6 and gave 7.5× GC pauses in run 8 (withdrawn).

#### 3.3.3 Rows, generality and domination (definitions for L1-C, L1-B, L1-W, L1-K)

- A hand-off row of owner o at barrier N: X = (e ⇒ p). Forward barrier: e = a forward conclusion leaf, p = a forward
  premise member. Backward barrier: e = the backward conclusion (forward-premise side), p = the backward premise.
- Group G = (owner, protection flag): all rows of one owner at one barrier.
- More general entry e' ⊒ e: e' = e, or e' is MAY at a prefix of path(e) (at path(e) itself only when e is not MAY).
- More general exit p' ⊒ p: p' = p, or p' is STAR or MAY at a strict prefix of path(p), or STAR or MAY at path(p)
  when p is EXACT.
- Both orders need the same base and mark slot and empty exclusions. MUST tails, ZERO, Target and static bases are
  only ⊒ themselves.
- Dom_G(X) ⟺ ∃ Y ∈ G, Y ≠ X, Y.e ⊒ X.e ∧ Y.p ⊒ X.p.
- Forward-premise side side_N(X) = X.p at a forward barrier, X.e at a backward barrier: the side that the C2
  first-field emitter admits in the next forward run.

Real example (OBSERVED, Conductor native dump, barrier 7, owner A1 of `replace`, loop block 2, entry port 40;
8,010 FLOW rows in the group):

```text
Y  = ( var(3).MAY                                ⇒ var(3).Iterator#Element.* )
X  = ( var(3).Map#MapValue.Iterator#Element.MAY  ⇒ var(3).Iterator#Element.Map#MapValue.* )
X' = ( var(3).Map#MapValue.Iterator#Element.MAY  ⇒ var(3).Iterator#Element.Map$Entry#Value.* )
...  40 distinct next fields below var(3).Iterator#Element for this entry (Map#MapValue, Map$Entry#Value,
     Iterator#Element, WorkflowModel#tasks, HttpHeaders#headerValue, ...)
```

Y.e = `var(3).MAY` ⊒ X.e (MAY at a prefix), and Y.p = `var(3).Iterator#Element.*` ⊒ X.p (STAR at a strict
prefix). So Dom_G(X), and the same holds for each of the 40 siblings. Each sibling asks the same question as Y about
one more field of an `Object` value. The C5 relative cut and the C2 first-field emitter add one such field per
round trip, so this node widens at every barrier (§3.2).

#### 3.3.4 L1-C: drop every dominated row (WITHDRAWN; the common base)

Keep_C(G) = { X ∈ G : ¬ Dom_G(X) } (the maximal rows).

What it would give: the kept set does not depend on arrival order (PROVED `kept_same_members`); each dropped row has
a kept row at least as general (PROVED `exists_kept_above'`), so an owner is empty iff it was empty before and the
NO_DEMAND_EDGE end test does not change (PROVED `kept_eq_nil_iff`). Under a monotone-service hypothesis, each answer
of a dropped row is covered by an answer of a kept row (PROVED `service_covered`).

Why it is withdrawn: covered is not equal (PROVED counterexample `exact_service_changes`). A more general row gets a
shallower C5 cut and a shallower C2 emission. In acyclic code a dominated row is often the next step of the
refinement to an exact point. In `rootMayRenewal` at b3, X = (`ret.MAY ⇒ x.f.*`) is dominated by
Y = (`ret.MAY ⇒ x.*`). X is the step to the MUST cover of `x.f` (the MUST leaf `l0.f` of call 1) that lets rule SA end
the analysis at run 9. L1-C drops X, and the fixture runs to run 101. 9 of 11 width fixtures fail (§3.4).

#### 3.3.5 L1-B: keep the backed rows (NEW, partial; U3)

Backing record of owner o = (method, block), filled in each forward run by the C2 offers and cumulative over the runs:
- B(o) = every prefix of every leaf path of the forward NORMAL actual facts that C2 offered to o;
- M(o) = the leaf paths of those facts with a MUST tail.

backed(o, q) ⟺ path(q) ∈ B(o) (a NORMAL leaf at q or below q) ∨ ∃ π prefix of path(q), π ∈ M(o) (a NORMAL MUST
leaf above q).

Keep_B(G) = Keep_C(G) ∪ { X ∈ G : Dom_G(X) ∧ backed(o, side_N(X)) }.

Why we may drop the other rows: an exact point needs a forward NORMAL fact. The exact C2 admission needs a NORMAL
actual at the demand path or below it, and the MUST cover (rule SA) needs a NORMAL MUST leaf at a prefix. A row whose
forward-premise side has neither cannot take the refinement to an exact point, and a kept row at least as general
answers for it (PROVED `exists_keptB_above`). Keep_B ⊇ Keep_C, and with all rows backed L1-B changes nothing
(PROVED `keptB_all_backed`).

Illustration, `rootMayRenewal`: at b3, side_3(X) = `x.f`, and `x.f` ∈ M(choose) (the MUST leaf `l0.f` that call 1
offers), so X is kept and the fixture ends at run 9 as native. In `replace`, side_7(X) =
`var(3).Iterator#Element.Map#MapValue`; from b5 on, more than 99% of the dominated `replace*` rows are backed (the
forward NORMAL facts at the loop head grow too: 398 → 1,942 → 3,041 prefix points), so L1-B keeps them. That is why
L1-B is safe but gives no bound.

Gap (blind spot): B(o) is empty at barrier 2 (run 1 does not use C2), so at barrier 2 Keep_B = Keep_C. The
OWASP end at run 7 under L1-B comes only from these b2 drops, and 2 dataflow count tests that pin the b2 row counts
fail.

#### 3.3.6 L1-W: L1-C on call cycles only (NEW, scope switch; U3)

Let CG_N be the graph of subscribed calls at barrier N (caller method → callee method, contexts ignored), and
Cyc_N = the methods in a strongly connected component of CG_N that has an edge inside it (iterative Tarjan per
barrier, `engine/L1CallCycles.kt`).

Keep_W(G) = Keep_C(G) when method(owner(G)) ∈ Cyc_N; Keep_W(G) = G otherwise.

Illustration: `replace → replace` (value instanceof Map) and `replace → replaceList → replace` put {`replace`,
`replaceList`} in Cyc_N, so the 40 siblings of §3.3.3 are dropped and Y answers for them. `choose` of
`rootMayRenewal` has no call cycle, so every row is kept and the fixture is native. Conductor has 1,373 methods on
call cycles.

Why it is allowed if the user accepts the scope (argument, INFERENCE): outside a cycle the refinement of an owner
follows its finite chain of calls and stops (`nestedSavedReplay`: 3 calls, growth for 3 runs); inside a cycle each
round trip can enter the owner again and refine without a bound, so only there is the more general row Y the only
bounded answer. The dropped rows are covered by Y (as in §3.3.4).

Costs: a scope switch (the class rejected before); a finding that needs refinement inside a recursion can change
(no gate shows one); it misses growth from loops alone; it depends on call resolution to see the cycle.

#### 3.3.7 L1-K: L1-C below wide nodes only (WITHDRAWN)

width_G(s, n) = the number of distinct next fields below path n among the side-s patterns (entry or exit) of G.
Drop X ⟺ ∃ Y ∈ G with Y dominating X and a side s where Y.s is at a strict prefix n of X.s and width_G(s, n) > W.

Idea: the fixture refinements have width 1 at each node (one path to the exact point); the `replace*` nodes have up
to 42 children (§3.3.3: 40).

Why it is withdrawn: the width is the number of tainted fields of one object, not a property of the refinement.
Counterexample `rootWide`: the producer taints `x.f` and four siblings `x.h1..h4`; at b3 the node `x` has 5 children,
so W = 4 drops `ret.MAY ⇒ x.f.*` (the step to the MUST cover of `x.f`) and the fixture runs to 101 instead of 9;
`rootWide9` (8 siblings) breaks W = 8; `nestedWide9` turns a confirmed result into a provisional one. A DTO with
W + 1 tainted fields is ordinary acyclic code, so no fixed W is WI.

### 3.4 Measurements (single launches; reports equal with code flows in every row)

| Arm | Conductor | OWASP | Stirling-PDF | Suites |
| --- | --- | --- | --- | --- |
| native | timeout run 8; runs 4 / 6: 99.7 / 320.0 s | run limit 11, 120.2 s | run limit 11, 91.5 s (slow form) | — |
| L1-O + L1-R | timeout run 8 (about 1.4× further); runs 4 / 6: 46.9 / 231.4 s; heap run 6 5,855 MB (native 5,807) | 131.8 s (the extra is in run 1, where L1 does nothing; runs 6-11 0.80 s against 1.21 s) | 82.3 s (−10%) | dataflow 2,837 pass in memo mode and in shadow mode (a mismatch throws); shadow on Conductor: 13.7 M trial decisions, 3.5 M restriction hits, 0 mismatches |
| L1-B | timeout run 8; runs 4 / 6 2.5× / 2.1× faster | `NO_DEMAND_EDGE` run 7, 120.4 s (only through its barrier-2 drops, where it acts as L1-C) | run limit 11, 65.2 s | 11 fixtures native; 2 count-test failures in the dataflow suite; rule suite equal |
| L1-W | **run limit 11, 221.6 s** | run limit 11, 121.7 s | run limit 11, 64.9 s | dataflow 0 failures; 11 fixtures native; rule suite equal |

Stirling-PDF wall times mostly show the F1 form of the launch (fast 54-67 s, slow 79-92 s), not the L1 rule; the
L1-O + L1-R effect there is the restriction time (runs 4-11: 14.8 s → 4.5 s).

Execution site and volume (L1-O / L1-R, Conductor A1): lookups at each baseline observation and trial (run 6:
11.3 M + 10.6 M) and each gated loop output (9.36 M); at most 25k live entries per owner and quantum in runs 4-7,
167k in run 8; one structural hash and one map probe per lookup; a hit saves 4.5 µs (observation) or 23-27 µs
(restriction). ThingsBoard is not needed: in run 1 the restriction returns before any observation (VERIFIED).

### 3.5 Proofs and model differences

`spec/lean/ApSpec/ObservationMemo.lean` (builds; `propext` only): `trial_decides`, `restrict_eq`, `run_eq`; two
counterexample theorems show that both assumptions are needed — a rejected probe means a different observation
(ProbeSound), and the observation after a completed probe equals the plain observation (CompletedAgrees). Both
are checked in shadow mode, not proved for production (the key leaves out the completed bundle). L1-R reuses
`RestrictionMemoImpl.runImpl_eq` (quantum clear = its `clear`). `spec/lean/ApSpec/RowCover.lean`: L1-C kept set is
order-independent, every dropped row has a kept row at least as general, the empty-demand end test does not change,
answers are covered but not equal (counterexample); L1-B keeps everything L1-C keeps and more backing keeps more
rows.

Withdrawal (L1-O / L1-R): any shadow mismatch; any result change; heap after GC +0.25 GB in any run of any
reference project attributable to the memo.

## 4. A finding on the landed SA (cleaners)

A reviewer found that a cleaner one field below a MUST node gives the NORMAL cover `r.[any-taint]/{f}` with an
exclusion, while the MAY DEMAND `r.[any]` holds no exclusion (`ap/Clean.kt:190-202`). After SA removes the DEMAND
reply `r.[any]` at a call (covered there by `r.[any-taint]`), a later `sink(r.f)` has no DEMAND witness.
CONFIRMED in code for the landed SA under ZERO (`replyRemoved = 1` in 3 of 4 `cleanZero*` fixture entries). Fixture
(8 cleaner entries × 6 modes, including SA off): reports and end runs equal in every mode. With RemoveAll the native
DEMAND witness is refuted by backward run 2, so it cannot confirm; EXACT and BELOW cleaners keep `r.b`. So no
confirmed sink can be lost; at most a provisional entry of an unresolved DEMAND witness at the run limit can differ.
INFERENCE (argument + fixture). User question U4.

## 5. Reviewer attacks (design-guide rule 10)

| Target | Attack | Outcome |
| --- | --- | --- |
| O1 SA-P | Conductor cost; cleaners (A-MONO); `PremiseSet` premises; SA7 widening; escaped finer leaves | Cost CONFIRMED (SA-P1); cleaner exposure CONFIRMED in code, no confirmed loss (§4); W unsound under `PremiseSet`; SA7 claim corrected; no new D-layer starts (census 0). SA-P not WI. |
| F1 RB1-RB8 | removal before the field bound / restriction; resume order; key | CONFIRMED: RB withdrawn; key fixed (K1); the attribution diagnostic found 0 lost images on OWASP and the baselines, so the gains were the order. |
| F1 SO | is it CURRENT with one order; ties; cover-first after transformation | CONFIRMED: SO changes the structure and drops routes (→ SO-min, U2); ties fixed (full identities); claims corrected; no delayed side effect; no soundness bug. |
| L1 | memo exactness; L1-K | L1-O, L1-R exact (attack failed; hardening adopted); L1-K CONFIRMED wrong (counterexamples → fixtures), withdrawn. |

## 6. Decisions for the user

| Id | Question | Options | Recommendation |
| --- | --- | --- | --- |
| U1 | F1: land SO-min? | (a) SO-min; (b) keep CURRENT and gate with several launches per form | (a): one launch per project becomes representative; no route, result or pin changes. |
| U2 | O1: close OWASP? Closing it and dropping the 26 OWASP second routes (+1 fixture route) are one effect. The 26 are at one sink; the 16 DEMAND ones are covered by a kept `[any]` route; the 10 NORMAL ones are deep EXACT leaves of a sink that stays NORMAL-reached; CURRENT itself differs by up to 67 routes between launches (§2.10). | (a) SO, with the 29 Nov relaxation ("a reached sink stays reached") extended from the MUST-cover rule to the replay order, and the `rootMayRenewal` pin 9 → 7; (b) SO-min only: OWASP stays at the run limit (its cycle serves routes that CURRENT serves in every launch); (c) SA-P1 (not WI: Conductor cost; probably drops the same routes, not measured) | Land SO-min first (U1). Then (a) if the relaxation is acceptable: it also gives Conductor b7 −20% and run 7 −30%. Otherwise (b). |
| U3 | L1: bound the recursive growth? | (i) L1-O + L1-R only (Conductor still times out); (ii) + L1-W, an explicit scope switch for recursion (Conductor completes in 222 s; the rejected class); (iii) + L1-B (no bound; close its barrier-2 gap first) | (i) now (WI). (ii) only if the user accepts a scope switch for recursion. (iii) after its barrier-2 gap is closed. |
| U4 | Landed SA and cleaners (§4) | (a) accept (at most a provisional entry at the run limit); (b) pin a fixture first | (b): pin the `cleanZero*` fixtures, then (a). |
| U5 | Pins | `rootMayRenewal` 9 → 7 only with SO (U2a); the 11 L1 width fixtures and the O1 cleaner / ND / `crossCaller` fixtures as new native pins | Add the new fixtures with any landing. |
| U6 | `[ro-any]` (§2.12): (a) accept RO4 + RO5 under "a reached sink stays reached" (OWASP ends at run 7; 50 every-launch routes lost; Conductor run 7 23 s → 76 s); (b) withdraw; (c) first decide the behavior of RO8 (the normalized row for STAR inputs, callers of the must premise, its hand-off) and build step 2; (d) replace the O1 fixture by a reduction of the OWASP read-only row; (e) a fresh reviewer on `af5e1ad4a` | — | (b) for now: it fixes one of four items, slows Conductor, and has the same route question as SO (U2). Keep the census and the Lean model. |

D2 (SA only under ZERO) stays: the O1 investigation no longer needs to reverse it.

## 7. Checklist ([design-guide.md](design-guide.md))

| Item | F1 / O1 | L1 |
| --- | --- | --- |
| Failure class and real trace | §2.1 | §3.1 |
| Ablation on the real case | forced order (Stirling-PDF), T1, block batch only, SA-P | A1 (limit cap), A3 (no trials), L1-C |
| Native prototype, findings / time / memory | §2.4 (SO-min 4 OWASP, 2 Stirling-PDF, 2 Conductor launches) | §3.4 |
| Execution site and volume | §2.5 | §3.4 |
| Semantic scope | §2.6 | memo: none changed; L1-W / L1-B: hand-off rows only |
| Proof scope and model differences | §2.7 | §3.5 |
| Withdrawal condition | §2.8 | §3.5 |
| WI | SO-min WI (U1); SO conditional (U2) | L1-O + L1-R WI; L1-B / L1-W user decision (U3) |
| Proofs | `SortOnly`, `ReplayBatch`, `O1FlowStar`, `O1SaAnyPremise`, `O1Witness` | `ObservationMemo`, `RowCover` |

## 8. Blind spots

- Most project measurements are single launches (design-guide rule 6). Conductor has 1-2 launches per arm; the
  SO-min Conductor b7 +5% is not explained.
- SO batch memory is not measured. SO-min holds no batch.
- The exact structure step that gives the deep starts in `00996`, `01000`, `01009` is inferred (no owner trace for
  these tests); the `rootMayRenewal` trace shows the same class.
- SA-P's route loss is not measured (it gives the same OWASP hand-offs as SO).
- L1-O exactness rests on ProbeSound and CompletedAgrees, checked in shadow mode only.
- L1-W depends on call resolution for the cycle and misses loop-only growth.
- ThingsBoard is not launched for any item (all rules act only in restricted runs; its failure is in run 1).
- Order sources outside one replay remain (§2.9).

## 9. Branches (local, not pushed)

| Item | Branch | Head | Content |
| --- | --- | --- | --- |
| F1 | `proto/f1-somin-20261201` | `ada5b7bb0` | SO-min (`protoSortMin`), SO (`protoSortOnly`), route census, `SortOnly.lean` |
| F1 | `proto/f1-sortonly-20261201`, `proto/f1-blockbatch-20261201`, `proto/f1-proto-20261201`, `proto/f1-20261201`, `proto/f1-blocktrace-20261201`, `proto/f1-owasp-20261201` | | SO part 3, RB, census, traces, ablations |
| O1 | `proto/o1-20261201` | `6a9aa2c56` | SA-P, W/W1, census, cleaner / ND / `crossCaller` fixtures, O1 Lean |
| O1 | `proto/o1-bbfixture-20261201` | `80885b0a2` | the fixture on the F1 block-batch build |
| L1 | `proto/l1-20261201` | `6b7b025ba` | census, memo, shadow, A1, A3, `ObservationMemo.lean` |
| L1 | `proto/l1b-backed-20261201`, `proto/l1c-recurrence-20261201` | `b17ae854c`, `b149a4788` | L1-B, L1-K, L1-W, `RowCover.lean`, the width fixtures |
