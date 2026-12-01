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
| O1 | The fixed replay structure sends finer results before their covers in 3 servlets in every launch; the finer result makes a finer helper start whose DEMAND reply renews the block-entry demand every 2 runs. VERIFIED (hand-off dumps), INFERENCE for the exact structure step. | **SO** (S1): one general-first order for the whole replay of one offer (changes the structure). | OWASP ends by empty demand at run 7 (3 of 3; landed: run limit 11); Conductor b7 −20%, run 7 17.5 s; reports equal; **drops 26 OWASP routes and 1 fixture route that CURRENT serves in every launch** (reached sinks equal); pin `rootMayRenewal` 9 → 7. | **Conditional** (U2: extend the 29 Nov route relaxation) |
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
`SortOnly.Vec.so_drops_structural_route`).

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

| Id | Label | Rule |
| --- | --- | --- |
| L1-O | NEW | Each method runtime keeps a map from the observation key (enclosing scope, loop, original premise, value) to the observation. `observe` reads it first; `trial` reads it first and on a hit skips the probe. Hardening (review): when the cached observation equals the baseline, the cheap probe still runs. The map is cleared at the end of each work quantum and at release. |
| L1-R | NEW (rule P2' with a quantum lifetime) | A map from (scope, loop, exit, original, bounded value, gate) to the restricted values; loop exits with ordinal ≥ 0, not run 1, row gate on. Same lifetime. |
| L1-B | NEW, partial (U3) | At the hand-off, drop a dominated row only when no forward NORMAL fact backs its forward-premise side. Gap: at barrier 2 the backing record is empty, so it acts as L1-C there (blind spot). |
| L1-W | NEW, scope switch (U3) | Drop dominated rows (L1-C) only for owners whose method is on a cycle of the subscribed calls. |
| L1-C | WITHDRAWN | Drop every dominated row: fails 9 of 11 fixtures. |
| L1-K | WITHDRAWN | Drop dominated rows below nodes wider than W: changes a confirmed result to provisional and stops an acyclic program from converging (run 9 → 101) for any fixed W (review counterexamples, now fixtures). |
| L1 run memo | WITHDRAWN | A memo for the whole run: OOM in run 6 (no cap); +1.0 GB in run 6 and 7.5× GC pauses in run 8 (cap 131,072 × 2 generations). |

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
| U2 | O1: close OWASP? Closing it and dropping the 26 OWASP second routes (+1 fixture route) are one effect. | (a) SO, with the 29 Nov relaxation ("a reached sink stays reached") extended from the MUST-cover rule to the replay order, and the `rootMayRenewal` pin 9 → 7; (b) SO-min only: OWASP stays at the run limit (its cycle serves routes that CURRENT serves in every launch); (c) SA-P1 (not WI: Conductor cost; probably drops the same routes, not measured) | Land SO-min first (U1). Then (a) if the relaxation is acceptable: it also gives Conductor b7 −20% and run 7 −30%. Otherwise (b). |
| U3 | L1: bound the recursive growth? | (i) L1-O + L1-R only (Conductor still times out); (ii) + L1-W, an explicit scope switch for recursion (Conductor completes in 222 s; the rejected class); (iii) + L1-B (no bound; close its barrier-2 gap first) | (i) now (WI). (ii) only if the user accepts a scope switch for recursion. (iii) after its barrier-2 gap is closed. |
| U4 | Landed SA and cleaners (§4) | (a) accept (at most a provisional entry at the run limit); (b) pin a fixture first | (b): pin the `cleanZero*` fixtures, then (a). |
| U5 | Pins | `rootMayRenewal` 9 → 7 only with SO (U2a); the 11 L1 width fixtures and the O1 cleaner / ND / `crossCaller` fixtures as new native pins | Add the new fixtures with any landing. |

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
