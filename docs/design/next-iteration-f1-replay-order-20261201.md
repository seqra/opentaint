<!-- Detailed design record of item F1 (next iteration, 1 Dec 2026). Integrated design: spec/next-iteration-l1-f1-o1.md. Relative evidence paths (`f1/...`, `tools/`, `runs/`, ...) are under /drive-testcomp/opentaint-go-rules/next-l1f1o1-20261201/f1/ (not in the repository). -->

# F1. Launch-dependent hand-offs: root cause and design

Status: complete (part 4). Branches `proto/f1-somin-20261201` (SO-min, route census), `proto/f1-20261201` (census, traces, ablations, T1), `proto/f1-proto-20261201`
(prototype RB1-RB5, OwnerTime, Lean), `proto/f1-blocktrace-20261201` (block-replay trace). Raw evidence: `f1/`.

**In brief (after part 4, the current state).**
- **Root cause: unchanged, VERIFIED** (one cause, two sites; below).
- **The review of SO was right:** SO is not an execution of CURRENT. CURRENT has a launch-independent replay
  structure (entry records before exit views, prefix trie nodes first); SO's global order changes it and drops second
  routes that CURRENT serves in every launch (`rootMayRenewal` 1 route, OWASP `BenchmarkTest01009` 26 routes; reached
  sinks equal). Key fixes done: full accessor identity, EXACT exclusion (FlowGroup rule), cached texts.
- **NEW rule SO-min (M0-M3):** sort only the launch-dependent parts (offer leaves; records inside one trie-node
  class; views; loop scalars); keep CURRENT's structure; no batch. Measured: OWASP launch-independent from b3 (3 of 3,
  three index orders), state 53, run limit 11; its routes equal, route for route, those of the CURRENT launch with the
  cover-first index order (8,909 routes); module fixtures: routes equal to CURRENT (321 analyses), 2,837 / 2,837
  tests; Stirling-PDF fast 2 of 2; rule suite 786/0/0; Conductor: findings equal, runs 6/7 in the native range, b7
  +5% rows (SO −20%); cost under 1 s on OWASP / Stirling-PDF, 53 s CPU on Conductor (45 s in run 8).
- **OWASP does not close with SO-min.** The OWASP end of SO and the routes that SO drops are one effect (§F1.34).
- **User decision U7:** SO-min (recommended; keeps routes) or SO (closes OWASP; drops second DEMAND/NORMAL routes to
  reached sinks, needs the route relaxation of 29 November extended to SO).

**In brief (after part 3, superseded by part 4).**
- **Root cause (one, two sites), VERIFIED.** A replay of saved records for one offer applies the records in the
  record index order, and that order comes from an `IdentityHashMap` (`RecordStore.rebuildIndexes`), first-come
  accessor ids and the trie walk (prefix nodes first). When a deep record replays before its cover, the deep result
  reaches a monotone store first and goes on. Site 1, Stirling-PDF: a call replay. Site 2, OWASP: the block replay
  of block 1 of `doPost` (16 of 16 predictions).
- **Rule SO (replaces RB1-RB8):** every replay of saved records for one offer (call and block) is one batch; the
  whole batch goes on, in one launch-independent general-first order, to the existing path. Nothing is removed. SO
  is CURRENT with one arrival order, at every downstream step (Lean, by construction).
- **Measured with SO:** OWASP ends by empty demand at run 7 in 3 of 3 launches (three different index orders),
  hand-offs equal at every barrier; Stirling-PDF fast 2 of 2; Conductor runs 6/7 faster, b7 −20% rows, cost 24.8 s;
  findings equal everywhere; rule suite 786/0/0; one pin change (`rootMayRenewal` 9 → 7).
- **The review refuted RB1-RB8** (removal before the field bound and the loop restriction). Its gains on OWASP and
  `rootMayRenewal` were the order (SO gives the same), and on these cases the removal lost no field-bound image.
- **O1 still closes with SO** (OWASP run 7, 3 of 3).

**In brief (after part 2, superseded by part 3).**
- **One root cause for F1, two sites.** `RecordStore.rebuildIndexes` enters the saved records in the iteration order of
  an `IdentityHashMap` of premise groups; this order changes between launches. A replay of saved records for one
  offer applies a deep MUST record before its STAR cover in some launches; the monotone store downstream then keeps
  the deep result. Site 1, Stirling-PDF: a call replay (`EmlParser$EmailAttachment#getFilename`). Site 2, OWASP: a
  block replay (block 1 of `doPost`, the `getParameterNames` region before the loop). VERIFIED by traces (16 of 16
  OWASP test-launch predictions) and by ablation.
- **One rule, RB1-RB8:** every replay of saved records for one offer (call and block) is one batch in the
  general-first normal form. Prototype: Stirling-PDF fast and equal at every barrier from b4 on (2 of 2); OWASP equal
  hand-offs in 3 of 3 launches with three different index orders, and OWASP **ends by empty demand at run 7**
  (native: run limit 11); reports equal everywhere; rule suite equal; one pinned module test changes its end run
  (9 → 7). Cost: small on Stirling-PDF/OWASP, 120 s on Conductor (needs a cheaper path).
- **SA-P of O1** removes the consequences on both projects (OWASP b5 = the RB1-RB8 hand-off, Stirling-PDF fast 3 of
  3), not the order source. **Conductor run 7** of `proto-cond-1` was an outlier (replicate 26.9 s).

**In brief (part 1, kept).**
- Stirling-PDF, root cause VERIFIED: one saved-record replay at `EmlParser$EmailAttachment#getFilename` applies its two
  records in the identity-hash slot order of their premise groups. When the deep MUST record replays before its STAR
  cover, its deep result goes on (the store is monotone). It gives deep starts in `decodeMimeHeader`: the slow form
  (+25 s engine time).
- Rule RB1-RB5 (H2 v3 port, one replay = one batch in a general-first normal form) fixes the Stirling-PDF form:
  4 of 4 launches fast, with equal forward hand-offs. It is WI as a **user decision** (H2 was postponed).
- **RB1-RB5 does not fix the OWASP state split** (states 53, 79, 108 in 3 prototype launches). The OWASP split has
  the same failure class (a covered deep MUST result goes on), but at a block record of a loop, and the order inside
  one replay is the same in both states. Its order source is **not pinned** (§F1.2.3, §F1.12).

## F1.0 Notation

| Term | Meaning |
| --- | --- |
| `bN` | The hand-off at barrier N: the demand rows that run N gives to run N+1 (`BIDI_HANDOFF_COMPACTION run=N`). |
| kept origin | One `HandoffOrigin` that the compactor keeps at a barrier (`compactor.select(...).kept`): an owner, a premise and its rows. |
| owner | (method, block scope, exit). A method row has scope `null`. |
| form (Stirling-PDF) | **fast**: runs 8 and 10 take 3.8-5.3 s; engine time (sum of runs 1-11) 54-58 s; b5 842-852 kept origins. **slow**: runs 8 and 10 take 11.8-15.3 s; engine time 79-81 s; b5 895-905 kept origins. |
| state (OWASP) | The kept origins at b5 / b7 / b8. Four states occur: 53/57/30, 79/…, 82/…, 108/141/96 (origins), or by rows 53/63/90, 79/103/154, 82/117/176, 108/157/240. |
| record index order | The order of the saved records at one node of the entry trie of a method (`PathTrie`, `LinkedHashSet`). `RecordStore.rebuildIndexes` fills it in the iteration order of `FlowBackedSummaries.groups`, an `IdentityHashMap`. |
| fresh part | The part of a fact that a statement store does not hold yet. A statement sends only the fresh part to its successors and never takes back a part that it sent (`BlockRunState.admitOutputs`). |
| deep actual | An actual at a call whose access path is longer than that of another actual of the same base at the same call, for example `x.String#bytes.MUST` next to `x.MUST`. |
| deep start | A callee start (initial) whose premise is a deep path, for example `arg(0).String#bytes.*`, next to a start `arg(0).*` of the same callee. |
| Labels | VERIFIED (code or measured data), OBSERVED (seen in the named launches), INFERENCE, ASSUMED, PROVED (Lean). |

## F1.1 Failure class and real trace

**Failure class.** One build, one input, two launches give two different hand-offs. The difference starts inside one
run, and from there each later forward run repeats it. On Stirling-PDF the bigger hand-off is the slow form (+25 s,
+35% analysis). On OWASP it is the bigger cycle state. The reports are equal in all forms and states (landing report
§4.2). The effect makes every gate on these projects a sample from a distribution.

**Census** (`f1/evidence-census.md`; build `proto/f1-20261201` `05b9771d8` = `e3f1d7d59` + a diagnostic that logs each
kept hand-off origin from b2 on; 4 Stirling-PDF and 3 OWASP launches). VERIFIED.

| Project | Launches | b2 | b3 | b4 | First barrier that splits the forms | Owners that differ there |
| --- | --- | --- | --- | --- | --- | --- |
| Stirling-PDF | slow 1, 3, 4; fast 2 | differ in each launch (35-72 owners; worker schedule) | 2-3 owners differ | slow1 = fast2 = slow3 (slow4: 4 rows of `ProcessExecutor`) | **b5** | `EmlProcessingUtils#decodeMimeHeader` (5 owners: root + 4 block scopes), `EmlParser#safeMimeDecode` (1) |
| OWASP | state D (108) 1; state A (53) 2, 3 | ow1 = ow2 (ow3: 111 owners differ) | equal | equal | **b5** | 18 owners in 6 servlets (`BenchmarkTest01117`, `01446`, `01474`, `01985`, `01988`): `doSomething` and `doPost` |

- In both projects, b4 is equal in the launches that split. So run 5 (forward, restricted) makes the split from
  equal demand. The b2/b3 differences (worker schedule) do not reach b4.
- The rows of the bigger form have **new premises**; they are not rows that another row of the same lane covers:
  - Stirling-PDF slow: `safeMimeDecode` and `decodeMimeHeader` have root rows with the premise
    `arg(0).String#bytes.*` (xss and FLOW), and `decodeMimeHeader` has block rows with the premises
    `var(21).String#bytes.*`, `var(21).String#content.*`, `var(23).Matcher#group.*`, `var(23).Matcher#input.*` (FLOW).
    The fast launch has no row of its own at b5.
  - OWASP state D: each `doSomething` has rows with the premises `arg(1).String#bytes.*/FLOW` and
    `arg(1).String#<string-bytes>.*/FLOW`; each `doPost` has Target rows with the premises
    `var(N).String#bytes.*`, `var(N).String#bytes.$`, `var(N).String#<string-bytes>.*`, … The state-A launches have
    no row of their own at b5.
- So the proposal F1 (a FLOW normal form of the rows of one lane at the hand-off) cannot remove these rows: a lane
  normal form compares rows of one premise only. The hypothesis of the next-iteration proposal is **refuted** as the
  fix. VERIFIED (census).

## F1.2 Root cause

### F1.2.1 Stirling-PDF: the chain in run 5

Trace launches `trace-st-1` and `trace-st-2` (build `228c2fe9a` = census build + owner traces
`-Dorg.opentaint.bidi.ownerTrace=safeMimeDecode|decodeMimeHeader|getFilename|appendAttachmentsSection`; both
launches are in the slow form: runs 8 / 10 = 12.3 / 15.2 s and 12.0 / 15.1 s). Raw lines: `f1/evidence-trace-st.txt`.

1. **Two saved records of one callee.** VERIFIED (REPLAY lines). The callee `EmlParser$EmailAttachment#getFilename()`
   has two FORWARD records on the field `filename`:
   - R_s: premise `<this>.filename.*/FLOW`, conclusion `{ret.*/FLOW}` (a STAR record);
   - R_d: premise `<this>.filename.MUST/FLOW`, conclusion
     `{ret.[].MUST | ret.Matcher#group.MUST | ret.Matcher#input.MUST | ret.String#bytes.MUST}/FLOW` (a MUST record
     with deep leaves).

   Both records are in the store from run 5 on. In run 3 the replay at this callee applies only `<this>.*/FLOW`.
2. **One offer, three records, a fixed order in the launch.** VERIFIED. In run 5 the caller
   `EmlProcessingUtils#appendAttachmentsSection` (block 2, entries 24 and 74) offers `<this>.filename.MUST/xss`
   (36 offers per entry). Each replay applies the records in the order n=0 `<this>.*/FLOW`, n=1 R_d, n=2 R_s
   (20 of 20 replays in each of the runs 5, 7, 9, 11, in both launches).
3. **The order is the identity-hash slot order.** VERIFIED. `RecordStore.rebuildIndexes` fills the entry trie in the
   iteration order of `FlowBackedSummaries.groups` (an `IdentityHashMap`, 22 premise groups for this method, table
   length 128). The slot of a key is `((h << 1) - (h << 8)) & 127` with `h = System.identityHashCode(premise)`. The
   computed slots of the 22 premises are in the order of the trace (collisions go to the next free slot):

   | Launch | ZERO premise hash | R_d hash → slot | R_s hash → slot | Replay order |
   | --- | ---: | --- | --- | --- |
   | trace-st-1 | 1151792015 | 645629973 → 42 | 935187953 → 98 | R_d, R_s |
   | trace-st-2 | 1828386369 | 78013722 → 52 | 974662515 → 102 | R_d, R_s |

   The hashes of the same premise objects differ between the launches. The slot depends only on the six low bits of
   the hash.
4. **The deep result goes on.** VERIFIED (code), OBSERVED (OFFER lines). R_d replays first. Its results
   `ret.String#bytes.MUST/xss`, `ret.[].MUST/xss`, … resume the caller (`resumeCallees`, once per record). The
   statement store after the call has no fact that covers them, so they go on. R_s gives `ret.MUST/xss` after them.
   That fact covers the deep results, but a statement sends only the fresh part of a fact and never takes back a sent
   fact (`BlockRunState.admitOutputs`). So the caller holds the deep actual `filename.String#bytes.MUST/xss`.
5. **A deep actual gives a deep start.** OBSERVED. At the next call `EmlParser#safeMimeDecode(filename)` the caller
   offers `arg(0).String#bytes.MUST/xss` next to `arg(0).MUST/xss`. Start admission (C2) gives the initials
   `arg(0).String#bytes.*/FLOW`, `arg(0).$/FLOW`, `arg(0).String#bytes.*/xss` (DEMAND); START lines with `fresh=true`
   for `arg(0).String#bytes.*/FLOW` and `/xss`. `safeMimeDecode` then offers `arg(0).String#bytes.*` to
   `EmlProcessingUtils#decodeMimeHeader`, and its loop blocks get the starts `var(21).String#bytes.*`,
   `var(21).CharSequence#content.*`, `var(21).Matcher#group.*`, … (886 START lines for this owner in run 5).
6. **The hand-off keeps the deep premises.** VERIFIED (census, §F1.1). These starts make the rows of the slow form
   at b5: new premises in `safeMimeDecode` and in five owners of `decodeMimeHeader`.
7. **The decision repeats in each forward run.** VERIFIED. The premise objects and their identity hashes live for the
   whole launch, so each rebuild of the index gives the same order (runs 7, 9, 11: the same n=1 R_d, n=2 R_s).
8. **The slow runs are the backward runs 8 and 10 on one owner.** VERIFIED (JFR, `f1/evidence-jfr-*.txt`). In the
   slow launch `census-st-1`, run 8 takes 11.8 s and 405 of 452 samples are on one worker; run 10 takes 14.8 s and
   504 of 536 samples are on one worker. Inclusive: `ApOps.limit` 58-61%, `FlowGroup.addAll` 32-39%,
   `FlowGroup.subtractSubsumed` 18% (run 10). In the fast launch `census-st-2`, runs 8 and 10 take 4.0 and 4.8 s, also
   on one worker (113 of 149, 117 of 146 samples). The owner is `EmlProcessingUtils#decodeMimeHeader(String)`.
   VERIFIED (OwnerTime, `-Dorg.opentaint.bidi.ownerTime=true`, launches `abl-first-1` / `abl-last-1`): 11.7 s of
   12.0 s in run 8 and 14.8 s of 15.1 s in run 10 in the slow form; 4.0 s and 4.8 s in the fast form.

### F1.2.2 Why the order changes between launches

- HotSpot (JDK 17, default `-XX:hashCode=5`) gives an object its identity hash at the first request. The value
  comes from a thread-local xorshift state. A thread gets its seed at creation from a global generator with a fixed
  start. So the value depends on the thread that first asks and on the count of the earlier requests on that
  thread. INFERENCE (HotSpot source, not measured here).
- The first request for a premise object is its first `groups.put` (the first saved record of that premise), on the
  worker that saves it. The worker and its earlier requests depend on the schedule. INFERENCE.
- The values change between launches. VERIFIED (table above: the ZERO premise has 1151792015 and 1828386369).
- So the form is a function of the schedule of runs 1-4, through two six-bit numbers per pair.

**Why SA2 changes the frequency of the slow form.** The landing report gives 6 of 8 slow launches with SA2 and 2 of
10 without SA2. The two-sided Fisher test gives p = 0.054. INFERENCE: SA2 does not order the records; it changes
which objects are hashed on which worker, and it changes the rows (b5 of the fast form: 892 with SA2, 903-919 without).
Any change of the code can move the distribution of the slot pair. The ablation (§F1.3) tests this: with the order
fixed by hand, the form must follow the order, with SA2 in the build. Result: it does (6 of 6 launches).

**Why the slow form is slow** (question c). VERIFIED (OwnerTime, `-Dorg.opentaint.bidi.ownerTime=true`, launches
`abl-first-1` and `abl-last-1`). One owner takes the time of the backward runs 8 and 10:
`EmlProcessingUtils#decodeMimeHeader(String)`: 11.7 s and 14.8 s in the slow form, 4.0 s and 4.8 s in the fast form
(the next owner: 0.2-0.3 s). A method is one work unit on one worker, so the run waits for this owner. Its loop
blocks hold the extra FLOW DEMAND rows of the deep premises (`var(21).String#bytes.*`, …), and the statement store of
these FLOW facts (`FlowGroup.addAll`, `ApOps.limit`) takes the time.

### F1.2.3 OWASP: the same class of records, another order source

Launches `trace-ow-1` (state A, 53 origins at b5), `btrace-ow-1` (state 82) and `btrace-ow-2` (state D, 108);
`btrace-*` use build `4c2601cbe` = prototype build (prototype off) + a block-replay order trace (`BLOCK_REPLAY`).
Raw lines: `f1/evidence-trace-ow.txt`.

- **The same pair of records, at the block replay.** OBSERVED. The `getParameterNames` loop block of `doPost`
  (`BenchmarkTest01474` block 2, `BenchmarkTest01985` block 2) has a STAR record `var(9).*/FLOW → var(7).*/FLOW` (the
  cover) and two MUST records `var(9).Enumeration#Element.MUST/FLOW` and `var(9).Enumeration#elements.MUST/FLOW →
  {var(7).[] | CharSequence#content | String#<string-bytes> | String#bytes}.MUST/FLOW` (deep leaves). This is the R_s /
  R_d pair of Stirling-PDF, on a block record and not on a call record.
- **The replay order in one offer is the same in both states.** OBSERVED. For the offer `var(9).MUST/sql-injection`
  of `01474` the order is n=3 cover, n=4 and n=5 deep records in state 82 (no deep start of `01474`) and in state D
  (deep start of `01474`). The identity hashes differ (1395482585 and 2005284218 for the same premise).
- **The states differ in the offers.** OBSERVED. In state D the block gets the deep MUST actuals
  `var(9).[].MUST`, `var(9).CharSequence#content.MUST`, `var(9).String#<string-bytes>.MUST`, `var(9).String#bytes.MUST`,
  `var(9).Enumeration#elements.MUST`, `var(9).Enumeration#Element.MUST` right after `var(9).MUST`; in state 82 these
  offers are exact (`var(9).String#bytes.$`, …). The loop back edge (`var(7).* → var(9).*`) carries a deep `var(7)` MUST
  result back to the block entry as a deep `var(9)` MUST actual. Then block 6 gets the starts
  `var(7).String#bytes.*`, `var(7).CharSequence#content.*`, … and `doSomething` the start `arg(1).String#bytes.*`:
  the rows of state D (§F1.1).
- **Part 1 left this open; part 2 pins it (§F1.14).** The loop block was the wrong place to look. The deep
  `var(9)` MUST actuals at the loop entry are results of the **block before the loop** (block 1 of `doPost`, the
  `getParameterNames` call), not of the back edge. The order source is the record index order of that block replay:
  the same identity-hash order as on Stirling-PDF, at `MethodBlockRuntime.replaySaved`, which RB1-RB5 does not
  batch. RB1-RB5 gave the states 53, 79 and 108 in three launches (§F1.6), which agrees with this.

## F1.3 Ablation on the real case

Build `6af9d941a` (base `e3f1d7d59` with SA2 + diagnostics, prototype off). The ablation sorts the saved records of
one replay by their premise tail (`ablateReplayOrder`, stable sort, `PersistedSummaryReplay.kt`):
`mustLast` puts the ANY_TAINT (MUST) premises last, so R_s replays before R_d; `mustFirst` puts them first, so R_d
replays before R_s. Both are global (every replay), so they are an intervention on the order, not a rule.

| Arm | Launches | Runs 8 / 10 s | Owner `decodeMimeHeader` in runs 8 / 10 | b5 kept/rows | b11 kept/rows | SARIF | Form |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `mustLast` (R_s first) | 2 (`abl-last-1..2`) | 3.9-4.2 / 4.7-5.1 | 4.0 / 4.8 s | 842/892 in each | 601/617 in each | byte-identical | fast in each |
| `mustFirst` (R_d first) | 2 (`abl-first-1..2`) | 12.0-12.1 / 15.1-15.2 | 11.7 / 14.8 s | 905/980 in each | 874/969 in each | byte-identical | slow in each |
| native, census + trace | 6 (`census-st-1..4`, `trace-st-1..2`) | 11.8-12.3 / 14.8-15.2 (5), 4.0 / 4.8 (1) | – | 895-905 / 970-980 (5), 852/902 (1) | 864-874 / 959-969 (5), 611/627 (1) | byte-identical | slow 5, fast 1 |

Launch count: 2 per arm. Each arm forces one order, so each launch tests the prediction "order → form"; 4 of 4
launches agree, and so do the 8 native launches with a trace or a census (the slow form when R_d enters the index
first). At the native rate (fast 1 of 6), 2 fast `mustLast` launches by chance have a probability below 0.03.

VERIFIED: the form follows the replay order of this pair, with SA2 in the build. The forced fast form is one
hand-off (842/892 at b5 in each launch), smaller than the native fast form of `census-st-2` (852/902): a native
launch can also lose on a second pair (§F1.12).

## F1.4 Rules

One rule. It is rule H2 v3 of `docs/design/owasp-cycle-stirling-split-20261126.md` §6.10, ported to the current code
(`e3f1d7d59`). The user postponed H2 on 28 November "for simplicity". This section gives it again as a **user
decision**, with the new evidence of §F1.1-§F1.3: the lane normal form F1 cannot remove the rows (new premises), the
order source is the identity hash, and SA2 changed the frequency of the slow form.

| Id | Label | Rule |
| --- | --- | --- |
| RB0 | CURRENT | In a restricted run, an offer at a call replays the saved records of the callee (`replayPersistedSummaries`). The order is the record index order (identity-hash slot order of the premise groups). After each record and each record view, the caller resumes with the results of that record (`resumeCallees`). The statement after the call sends only the fresh part of each fact and never takes back a sent fact. |
| RB1 | NEW | **One replay is one batch.** In a restricted run, the results of all records and record views that the replay of one offer gives are collected; the caller does not resume during the replay. Native results and pending-demotion results stay in two separate lists. |
| RB2 | NEW | **Lanes.** The results of one list are grouped by lane: (caller premise, identity candidate). REACH results pass unchanged. A lane with one result passes unchanged. |
| RB3 | NEW | **General-first order.** In a lane, the results are sorted by: (1) the shortest leaf path, ascending; (2) the tail of the result (FLOW tail or TAINT any-tail): ANY, ANY_TAINT, STAR, EXACT; (3) the leaf count, descending; (4) the canonical text key of the result (kind, tail, exclusion, layer, base, the sorted leaf keys of the hand-off order). The order does not use object identity. |
| RB4 | NEW | **Scratch store.** In this order, the results of a lane arrive at one new `ConclusionGroup` (the statement-store law of a restricted run). A result that has no fresh part there is removed. A result with a fresh part stays **whole** (no cut, no merge). |
| RB5 | NEW | **One resume.** The caller resumes once with the native results that stay, then once with the pending-demotion results that stay (with the demotion tag, as in CURRENT). |
| RB0' | CURRENT, unchanged | Run 1, live summaries (`applySummary`), saved-cover replays of SA3 (`savedCoverSet`), the block replay (`MethodBlockRuntime.replaySaved`) and the hand-off do not change. |

Rule RB4 is CURRENT with one fixed arrival order (theorem 1 of `ReplayBatch.lean`). The order of RB3 makes the
arrival order a function of the result set, not of the store order (theorem 5). Prototype: branch `proto/f1-proto-20261201` (`6af9d941a`)
`ProtoReplayBatch.kt` and `RunMethodCallServices.kt` (`flushReplayBatch`, `normalizeReplay`), flag
`-Dorg.opentaint.bidi.protoReplayBatch=true`.

## F1.5 Execution site and volume

| Operation | Site | Runs | Volume, Stirling-PDF `proto-st-1` (runs 2-11) | Time |
| --- | --- | --- | --- | --- |
| Batch open / close | `RunMethodCallServices.enterCallees`, once per offer that replays saved records | restricted runs (2+) | 222,578 batches, 269,505 records and views | in the next row |
| Lane sort + scratch store | `normalizeReplay`, per lane with 2+ results | restricted runs | 29,080 lanes, 71,892 results in them, 33,107 results removed | 547 ms in total (run 3: 309 ms; runs 5-11: 11-25 ms each) |
| Resume | `resumeCallees`, once per batch and list (CURRENT: once per record) | restricted runs | 273,101 results in, 239,994 out | not measured apart |

Run 1 has no batch (it uses `runnerPort.subscribe`, not the replay). OWASP and conductor volumes: §F1.6.

## F1.6 Prototype measurements

All rows: `f1/evidence-launches.txt` (`f1/forms.py`). `eng` = sum of the engine times of runs 1-11; `IFDS` = the IFDS
phase. Build `6af9d941a` for `abl-*` and `proto-*` (flag on for `proto-*`), `05b9771d8` / `228c2fe9a` for the native
launches, `f5de1c8bb` for `idx-*` (T1). The machine is shared: `proto-ow-3` ran at load 11-13 (another user's fuzzer),
so its time is not comparable.

**Stirling-PDF** (11 runs, RUN_LIMIT in every launch):

| Arm | Launches | Form | eng s | Runs 8 / 10 s | b5 kept/rows | b7 | b11 | SARIF |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Native (CURRENT) | 6 | slow 5, fast 1 | 79.2-81.3 (slow), 55.2 (fast) | 11.8-12.3 / 14.8-15.2; 4.0 / 4.8 | 895-905/970-980; 852/902 | 717-727/759-769; 655/672 | 864-874/959-969; 611/627 | byte-identical (34) |
| RB1-RB5 (`proto-st-*`) | 4 | fast in each | 54.0-58.0 | 3.8-4.5 / 4.5-5.3 | 842/892 in each | 645/662 in each | 601/617 in each | byte-identical |
| T1 canonical index (`idx-st-*`) | 3 | fast in each | 54.6-55.0 | 4.2-4.3 / 5.1-5.2 | 842/892 in each | 645/662 | 601/617 | byte-identical |

Census of the prototype launches (`census.py`, per-owner digests of the kept origins, `f1/evidence-census-proto-st.txt`):
b5, b7, b9 and b11 are equal in each of the 4 launches. b6, b8 and b10 (after the backward runs) differ in 2-6 owners
by 1-2 block rows (FLOW DEMAND rows of the loop blocks of `decodeMimeHeader` and `processInlineImages`; 547-550 rows
at b8). b2-b4 differ as in CURRENT (worker schedule). T1 (3 launches) has the same picture: b5-b11 forward hand-offs
equal, b6/b8 differ in 4-9 owners. RB1-RB5, T1 and `mustLast` give **the same** forward hand-offs b5, b7, b9, b11
(three-way census `proto-st-2`, `idx-st-1`, `abl-last-1`: 0 differing owners). So RB1-RB5 fixes the form and the
forward hand-offs; a small backward residue stays (§F1.12).

Launch count: 4 prototype launches against a native slow rate of 5 of 6. If the prototype had no effect, 4 fast
launches in a row would have a probability of (1/6)^4 < 0.001 at the native rate; with the forward hand-offs equal in
each launch, 4 launches are enough to show that the form is fixed. More launches cannot show that the form is fixed
for every hash seed; theorem 5 covers that part under D3/D4.

Peak RSS: 9.3-9.5 GB (native 9.4-9.6 GB).

**OWASP** (11 runs, RUN_LIMIT in every launch; the time does not depend on the state):

| Arm | Launches | States at b5 (kept origins) | eng s | SARIF |
| --- | --- | --- | --- | --- |
| Native (CURRENT) | 7 | 53 (3), 82 (1), 108 (3) | 93.8-98.3 | equal as a multiset with code flows (2,633); byte order differs |
| RB1-RB5 | 3 | **53, 79, 108** | 96.4-98.9 (`proto-ow-3`: load) | equal (2,633) |
| T1 canonical index | 2 | 53, 53 | 95.2-97.0 | equal (2,633) |

VERIFIED: **RB1-RB5 does not fix the OWASP state split** (three states in three launches). This agrees with
§F1.2.3: the OWASP order source is not the record order of one replay. T1 gave state 53 twice; with 3 of 7 native
launches in state 53, two launches do not show that T1 fixes it.

Prototype volume on OWASP: 27,023-28,125 batches, 45,189-51,163 records, 80,259-86,639 results, 7,484-8,272 lanes,
8,171-12,469 removed, 203-367 ms.

**Conductor** (times out in backward run 8 in every build; 1,080 s budget). One launch per arm on build `6af9d941a`
(flag off: `base-cond-1`; flag on: `proto-cond-1`), plus the native launches of the other forks with the same census
diagnostics (`o1/projects/landed-conductor`, build `e3f1d7d59` + diagnostics):

| Launch | Runs 1-8 s | b5 kept/rows | b7 kept/rows | SARIF |
| --- | --- | --- | --- | --- |
| `base-cond-1` (native) | 23.4, 48.1, 9.4, 92.8, 7.7, 328.8, 30.0, 478.7* | 7,171 / 18,882 | 10,034 / 43,159 | 7, reference |
| `landed-conductor` (native, O1 fork) | – | 7,250 / 19,999 | 10,027 / – | – |
| L1 `census-conductor` (native) | 18.8, 39.3, 7.8, 99.7, 8.3, 320.0, 26.3, 521.1* | 7,092 / 18,722 | 9,917 / 42,847 | byte-identical |
| `proto-cond-1` (RB1-RB5) | 19.7, 42.4, 8.3, 102.5, 7.6, 361.3, 79.4, 407.3* | 7,320 / 20,048 | 10,057 / 43,141 | byte-identical (7) |

OBSERVED: the Conductor hand-off at b5 also changes between native launches (18,722-19,999 rows in three native
launches). The three-way census (`base`, `proto`, `landed`) differs in 35 owners at b5, and every pair of launches has
rows that the third launch does not have (`f1/evidence-cond-b5.txt`). The prototype launch (20,048) is at the top of
this native spread, next to `landed-conductor` (19,999). INFERENCE: RB1-RB5 does not fix the Conductor variance either;
one launch cannot show if it changes the Conductor form. Run 7 took 79.4 s against 26.3-30.0 s in the native launches;
with one launch this is NOT attributed (a parent-build launch of 26 November had run 7 at 75.0 s, landing report
`bidirectional-mustcover-landing-20261130.md`, parent table). Prototype volume on Conductor (runs 2-8): 1,378,031 batches,
2,989,739 results, 999,431 removed, 12.3 s in total (6.1 s in run 8).

**Rule suite** (docs/rule-testing.md step 4, `scripts/rule-run.sh`, prepared project of the landing gate, prototype
on through `JAVA_TOOL_OPTIONS`, 590 batches in the log): 786 success, 0 false negatives, 0 false positives, 22 disabled
— equal to the landing gate (`mustcover-landing-20261130/rule-suite-final`). `f1/rule-suite-proto/`.

**Dataflow module suite** (prototype on): 2,837 tests, **1 failure**:
`AcyclicTerminationBaselineTest.rootMayRenewal` expects the end at run 9 and gets run 7 (`NO_DEMAND_EDGE`, report
1 confirmed, 0 provisional, the same as the expected report). With the flag off the test class passes (6 of 6,
`f1/unit-acyclic-off`). So RB1-RB5 ends this acyclic case two runs earlier with the same report; the test pins the run
number. The class alone with the flag on (`f1/unit-acyclic-on`) fails in the same way: `root MAY run=7
reason=NO_DEMAND_EDGE confirmed=1 provisional=0`; flag off: `run=9`, the same report. VERIFIED: RB1-RB5 makes this
acyclic case converge two runs earlier with the same report. The other 5 cases of the class do not change (run, pairs,
targets, report). A landing changes the pinned run of this case from 9 to 7.

## F1.7 Semantic scope

| | CURRENT | NEW | Invariant / proof |
| --- | --- | --- | --- |
| CHANGED: facts that a call stage sends after a saved-record replay (restricted runs) | Each result goes on when the statement store has no cover for it at its arrival; arrival = record index order (identity hash) | A result goes on when no result of the same replay and lane that is earlier in the general-first order covers it (store law); then the statement store as before | Theorem 1 (`h2_eq_cover_first`): NEW = CURRENT with the normal form first. Theorem 2 (`h2_sub`): no new result |
| CHANGED: order of the resumes | Native and pending-demotion results alternate per record | All native results, then all pending-demotion results | Theorem 3 holds for every order |
| UNCHANGED: what the sent facts cover after the replay | – | Mutual coverage with CURRENT, in every store order | Theorem 3 (`h2_equiv_current`), theorem 4 (`h2_perm_equiv`) |
| NEW property: launch independence of the replay output | Depends on the store order | Equal for every store order of the same results, if the order key has no ties | Theorem 5 (`h2_sorted_perm_eq`); vector `current_order_dependent` |
| UNCHANGED | Run 1, live summaries, SA3 cover replay, block replay, hand-off, start admission (C2), field transfer, premise matching, layers, sources and sinks | the same | – |

Hidden-change check (proof-guide.md):
- No field transfer, premise matching, layer or mark changes: the batch only removes whole results, and the store
  law of the scratch store is the law of the statement store (`ConclusionGroup`).
- New data class `ReplayLane(premise, identity)`: a grouping key in one call, never stored. `PlanFact` and the store
  keys do not change, so deduplication and report counts cannot change through equality.
- Identity lanes: a result with `identityCandidate = true` is never compared with a result with `false`, so the
  ALIASES stage keeps its input.
- Pending-demotion results are normalized apart from native results, so no demoted result covers a native one.

## F1.8 Proof scope and model/production differences

File: `spec/lean/ApSpec/ReplayBatch.lean` (branch `proto/f1-proto-20261201`). Theorems 1-4 and the vectors are from
26 November (H2); theorem 5 and `Vec.current_order_dependent` are new. `lake env lean ApSpec/ReplayBatch.lean`: no
error; axioms `propext` and `Quot.sound` only (no `Classical.choice`), log `f1/lean-check.log`. PROVED:

| Theorem | Statement |
| --- | --- |
| `h2_sub` (2) | The batch sends only results of the replay. |
| `h2_eq_cover_first` (1) | The batch sends exactly what CURRENT sends when the normal form arrives first. |
| `h2_equiv_current` (3) | After the replay, the sent coordinates of the batch and of CURRENT cover each other, in every store order. |
| `h2_perm_equiv` (4) | Two replays with the same results end with sent coordinates that cover each other. |
| `h2_sorted_perm_eq`, `batch_sorted_perm_eq`, `sorted_perm_eq` (5, NEW) | If the order is a total preorder without ties between different results, two store orders of the same results give exactly the same sent coordinates. |
| `Vec.*` | The Stirling-PDF lane: CURRENT sends the deep results in store order (R_d, R_s) and not in (R_s, R_d); the batch sends only the cover in both; `current_order_dependent` (NEW). |

Model differences (each is a place where production can differ from the proof):
- D1. A coordinate and a reflexive, transitive cover relation model the leaves of a fact and the store law. ASSUMED:
  "no fresh part at `ConclusionGroup.addAll`" means "each leaf covered by a stored leaf". This is the store law of every
  statement; the prototype uses the same class.
- D2. The model compares at the call-stage input; production stores after the remaining call stages (cleaner,
  return-value write). NOT CLAIMED: that these stages keep coverage. The removed results are covered at the stage
  input, so a stage that maps a covered fact to an uncovered one would make a difference.
- D3. Theorem 5 needs a key without ties. The production key (§F1.4 RB3) omits `TaintTree.nonSubsumable`,
  `FlowTree.markExclusion` and the tree shape behind the leaf set. Two different results with equal keys keep their
  arrival order (stable sort). Ties are NOT MEASURED.
- D4. Theorem 5 needs the same result set in both launches. The set of saved records at an offer and the live
  summaries can differ between launches (worker schedule); the theorem says nothing then.
- D5. One lane per model; production has many lanes and two lists. Lanes are disjoint (separate scratch stores), so the
  per-lane theorems compose.

## F1.9 Trivial alternatives and reviewer attack

| Alternative | Repeatable form? | Which form | Cost | Verdict |
| --- | --- | --- | --- | --- |
| T1. Canonical record index order: `rebuildIndexes` enters the records of a store in the text order of (premise, conclusion) (`ablateIndexOrder=canonical`, `f5de1c8bb`, branch `proto/f1-20261201`) | Yes on Stirling-PDF: 3 of 3 launches fast, forward hand-offs b5-b11 equal. OWASP: state 53 in 2 of 2 (native: 3 of 7 in state 53, so not shown) | Fast (842/892), because the text `*` sorts before `MUST`, so R_s enters the trie before R_d | +5-7 s IFDS phase per Stirling-PDF launch in this form (string keys of every record at every rebuild; a cached key would cost less); engine time equal | Gives the same Stirling-PDF result. Not a normal form: the cover goes first only when its premise text sorts first. It also changes the order for every index user (block replay, reversed records), which is wider than F1 |
| T2. Insertion order (`LinkedHashMap` for the premise groups) | Yes (26 Nov: 5 of 5 equal) | **Slow** (5 of 5) | – | Repeatable but in the slow form: the order key, not coverage, selects the form (§6.10 of the 26 Nov design) |
| T3. `mustLast` (records with a MUST premise last, the ablation) | Yes on Stirling-PDF (2 of 2 launches; forward hand-offs equal to RB1-RB5 and T1) | Fast | One sort per replay | A heuristic: it works because the cover has a STAR premise here. A cover can have any premise tail; ties inside a tail class keep the identity order |
| T4. Accept the variance; gate with N launches per form | – | Both | N launches per gate | Today's state; each gate is a sample |
| RB1-RB5 (H2 v3) | Yes on Stirling-PDF: 4 of 4 launches fast, forward hand-offs b5-b11 equal. No on OWASP: states 53, 79, 108 in 3 launches | Fast; the forward hand-offs are equal to T1 and `mustLast` | 547 ms per Stirling-PDF launch (§F1.5) | A normal form: proved coverage-equivalent to CURRENT in every order (theorem 3) and exactly order-independent for a tie-free key (theorem 5) |

**Comparison with T1 (rule 10).** On Stirling-PDF, T1 and RB1-RB5 give the same form (b5, b7, b9, b11 equal; b6,
b8, b10 have the same small residue in both). T1 is smaller code (one sort), but in this implementation it costs 10x
more time (5-7 s against 0.5 s per Stirling-PDF launch, because it sorts every store at every rebuild). RB1-RB5 is the rule that selects the cover by coverage; T1 selects by an
accident of the alphabet, and T2 shows that another fixed key gives the slow form. Neither T1 nor RB1-RB5 fixes the
OWASP state split: RB1-RB5 gave three states in three launches (§F1.6), and T1 is not shown to fix it.

**Reviewer attack (self).**
- *RB4 removes a result that a later statement needs with a deeper path.* The cover is in the same lane, at the same
  statement, and covers the removed result (theorem 3). With the denotation reading of the cover, every location of the
  removed result is a location of the cover, so each sink that the removed result reaches, the cover reaches. SARIF
  is byte-identical in each prototype launch (§F1.6).
- *RB4 keeps a result whole when only a part of it is fresh, so it removes less than the statement store would.* Yes.
  This is on purpose: the batch never cuts a result; the statement store cuts as before.
- *The general-first order can put a covered result before its cover.* Only when the covered result has a shorter or
  equal leaf depth and a wider or equal tail. Then theorem 3 still holds; the removal is smaller. Theorem 5 does not
  need the cover first.
- *The batch delays the resume of the first record until the last record replays.* Inside one call of
  `enterCallees`, so the worklist order of other facts does not change.

## F1.10 Withdrawal condition

Withdraw RB1-RB5 when one of these is true in the landing gate:
1. A confirmed or provisional result changes on any reference project (SARIF multiset with code flows against the
   pinned baseline), or a rule test or a dataflow module test fails.
2. The Stirling-PDF hand-offs from b5 on differ between launches of the landed build (census digest, 3 launches):
   then the rule does not do its job.
3. Wall time or peak memory is worse than the fast form of the baseline on any reference project, beyond the launch
   spread.
4. A counterexample to D2 (a call stage that maps a covered result to an uncovered one) is found.

## F1.11 WI classification

**RB1-RB5: WI, as a user decision** (the user postponed H2 on 28 November "for simplicity").

Rule 12 (improvement without negative consequences), on the prototype measurements:

| Check | Result |
| --- | --- |
| Improvement | Stirling-PDF: fast form in 4 of 4 launches (native: 1 of 6); engine time 54.0-58.0 s against 79.2-81.3 s in the slow form (−30%); runs 8/10 3.8-4.5 / 4.5-5.3 s against 11.8-12.3 / 14.8-15.2 s. Gate repeatability: the Stirling-PDF forward hand-offs b5-b11 are equal in each launch. Acyclic `rootMayRenewal` converges 2 runs earlier with the same report |
| Findings | SARIF byte-identical on Stirling-PDF (4) and Conductor (1); equal multiset on OWASP (3); rule suite 786/0/0 = landing gate |
| Module tests | 2,836 of 2,837 pass; the one failure is the pinned run number of `rootMayRenewal` (9 → 7, same report) |
| Memory | Peak RSS equal (Stirling-PDF 9.3-9.5 GB, OWASP 9.5 GB, Conductor 10.0 GB) |
| Time cost | Stirling-PDF 0.5-0.6 s, OWASP 0.2-0.4 s, Conductor 12.3 s of 1,080 s (1.1%) |
| Not fixed | OWASP state split; Conductor b5 variance; backward residue (1-2 rows) on Stirling-PDF |
| Not attributed | Conductor run 7: 79.4 s against 26.3-30.0 s native (one launch) |

T1 is the trivial alternative. It gives the same Stirling-PDF form, but it is not a normal form (the alphabet selects
the cover, and T2 shows that another fixed key selects the slow form) and it costs more in this implementation.
**Not WI**, kept as the comparison of rule 10.

User decision (open question U1): (a) land RB1-RB5 (H2 v3 port, a normal form of one replay; it fixes the
Stirling-PDF form, not OWASP); (b) land T1 (a canonical index order; it fixes the same Stirling-PDF form by the
alphabet, wider effect, simpler); (c) keep CURRENT and gate Stirling-PDF with N launches per form (T4).
Recommendation: (a). It is the only option that selects the cover by coverage, it has the constructive proofs of
§F1.8, and its cost is small. In each option the OWASP split stays open (§F1.12).

## F1.12 Blind spots

- OWASP: the order source of the state split is not pinned (§F1.2.3). RB1-RB5 and T1 do not address it by design.
- Block replay (`MethodBlockRuntime.replaySaved`, `selectSavedRecords`): it reads the same record index, so the same
  identity order reaches it. VERIFIED (code). Its effect on the forms is NOT MEASURED apart; in the OWASP traces the
  per-offer block order was cover-first in both states.
- Live summaries (`applySummary`) and the b2/b3 differences (worker schedule) are not ordered by RB1-RB5.
- Order-key ties (D3) are not counted.
- The native fast form of `census-st-2` (852/902 at b5) is not the forced fast form (842/892): a second pair (the
  `getHtmlBody` lane of the 26 Nov design) can also go either way. With RB1-RB5 each launch has 842/892.
- ThingsBoard is not measured: it runs out of memory in run 1, and RB1-RB5 does not run in run 1 (no replay of saved
  records there; VERIFIED in code: `enterCallees` subscribes and returns in run 1).
- Conductor is measured with one launch per arm (it times out at run 8 in every build). Its b5 hand-off also changes
  between native launches (18,722-19,999 rows); the order source of that variance is NOT MEASURED. The run-7 time of
  the prototype launch (79.4 s) is not attributed.
- The backward hand-offs b6, b8, b10 of Stirling-PDF still differ by 1-2 block rows between launches with RB1-RB5 and
  with T1. The order source is the block replay or the live loop body; NOT MEASURED.

## F1.13 Open questions for the user

- U1. RB1-RB5 (recommended), T1, or CURRENT with N launches per form (§F1.11). H2 was postponed on 28 November; the
  new evidence is the identity-hash order source (§F1.2), the forced-order ablation with SA2 in the build (§F1.3) and
  4 of 4 fast prototype launches (§F1.6).
- U2. The OWASP state split stays open with each option. Next step to pin its order source: a trace of the arrivals at
  the `getParameterNames` loop head of `doPost` (offers across paths: saved replay against the live loop body) in
  states 53 and 108. Do you want it as a separate item of the next iteration?
- U3. If RB1-RB5 lands, the pinned run of `AcyclicTerminationBaselineTest.rootMayRenewal` changes from 9 to 7 (the
  same report). Accept the new pin?

# Part 2 (1 December, after the coordinator's follow-up)

Part 2 answers three questions: (1) the OWASP order source, (2) the interaction with SA-P of O1, (3) the Conductor
run-7 time of the RB1-RB5 launch. Build of the traces and arms: branch `proto/f1-owasp-20261201` (`afffff5ed` =
`4c2601cbe` + ADMIT/LIVE traces, caller-side REPLAY trace, substring match of `LoopPipelineTrace`, and the SA-P port
of O1: `O1Proto` + the two SA conditions, flag `-Dorg.opentaint.bidi.o1Sa=all`). The block-batch prototype is on
branch `proto/f1-blockbatch-20261201`.

## F1.14 OWASP: the order source (pinned)

Launches `otr-ow-1..3` (owner traces of the `doPost` of `BenchmarkTest01117`, `01446`, `01474`, `01985`, `01988`, and
`LoopPipelineTrace` of `01474` in run 5) and the part-1 launches `btrace-ow-1..2`. Raw lines:
`f1/evidence-owasp-order.txt`; script `f1/pairs.py`.

**The chain** (VERIFIED, `BenchmarkTest01474#doPost`, run 5, mark `sqli`):

1. **Index.** Block 1 of `doPost` is the region before the `getParameterNames` loop
   (`var(5) = (ServletRequest) arg(0)`, `var(9) = var(5).getParameterNames()`). It has two saved records with the
   same entry node in the record index:
   - R_s: `arg(0).ServletRequest#<get-default>.*/FLOW → var(9).*/FLOW` (the cover);
   - R_d: `arg(0).ServletRequest#<get-default>.MUST/FLOW → var(9).{[], CharSequence#content, String#<string-bytes>,
     String#bytes, Enumeration#elements, Enumeration#Element}.MUST/FLOW` (deep MUST leaves).
   `RecordStore.rebuildIndexes` enters them in the iteration order of the premise groups (`IdentityHashMap`), as on
   Stirling-PDF (`RECORD_INDEX` lines: the same order at each rebuild of a launch).
2. **Block replay.** The offer `arg(0).ServletRequest#<get-default>.MUST` at the block-1 entry replays the records in
   this order (`MethodBlockRuntime.replaySaved` → `selectSavedRecords`, `BLOCK_REPLAY` lines). The results go to
   `onData` → `onApplied` → `parent.addCompletion(...)`, a monotone store: it gives only the fresh part and never takes
   back a sent part.
3. **R_s first** (states 53, and 82 for this test): `var(9).MUST` enters the completion store first; the deep results
   of R_d have no fresh part. The loop entry gets `var(9).MUST` only.
4. **R_d first** (state 108, and 79 for this test): the six deep `var(9).X.MUST` results enter first and go on; then
   `var(9).MUST`. The loop entry (block 2, entry 10) gets the offers `var(9).[].MUST`, …, `var(9).Enumeration#Element.MUST`
   right after `var(5).ServletRequest#<get-default>.MUST` (`btrace-ow-2`; in `btrace-ow-1` these offers are absent).
5. **Downstream.** The deep loop actuals give the deep `var(7)` results of the loop, the block-6 starts
   `var(7).String#bytes.*`, … and the `doSomething` start `arg(1).String#bytes.*`: the extra rows of the bigger state
   (§F1.1). Part 1 saw only this downstream part and looked for the source at the loop.

**Prediction test** (VERIFIED). Four tests change between states: `01117` and `01985` (premise prefix
`HttpServletRequest#<get-default>`), `01446` and `01474` (`ServletRequest#<get-default>`). A test has the deep b5 rows
if and only if its block-1 R_d enters the index before its R_s:

| Launch | State | R_d first (pairs.py) | Tests with deep rows at b5 | Agree |
| --- | --- | --- | --- | --- |
| `btrace-ow-1` | 82 | 01985 (01474: R_s first) | 01117, 01985 | 2 of 2 traced |
| `btrace-ow-2` | 108 | 01474, 01985 | 01117, 01446, 01474, 01985 | 2 of 2 traced |
| `otr-ow-1` | 53 | none | none | 4 of 4 |
| `otr-ow-2` | 79 | 01446, 01474 | 01446, 01474 | 4 of 4 |
| `otr-ow-3` | 82 | 01117, 01985 | 01117, 01985 | 4 of 4 |

16 of 16 traced test-launch pairs agree. (`01033`, `01572` and `01988` have a `<get-default>.MUST` row in every launch;
it does not come from this pair.)

**Why four states and not 16.** The premise objects are interned: in one launch, the four premises have one identity
hash each, shared by all methods (`RECORD_INDEX`, one `ihc` per premise text). So the two `ServletRequest` tests flip
together and the two `HttpServletRequest` tests flip together: 2 × 2 = 4 states (53, 79, 82, 108). The slot order of
an `IdentityHashMap` with a 64-entry table, `((h << 1) - (h << 8)) & 63`, predicts 9 of the 10 pair orders; the tenth
pair has the same slot in that launch (`otr-ow-3`, `ServletRequest`), where the probe order decides. INFERENCE: the
map of these block-1 groups has a 64-entry table (default capacity).

**Same class as Stirling-PDF, other site.** Stirling-PDF: a **call** replay (`replayPersistedSummaries`) of a method
record pair. OWASP: a **block** replay (`MethodBlockRuntime.replaySaved`) of a block record pair. Both read the same
record index; both send the deep MUST result when it arrives first at a monotone store. RB1-RB5 batches only the call
replay, so it cannot fix OWASP. T1 (canonical index order) changes the index itself, so it reaches both sites: OWASP
state 53 in 2 of 2 `idx-ow` launches, as the chain predicts (the text `*` sorts before `MUST`).

## F1.15 Rules, part 2: one normal form at both replay sites

The OWASP cause is the RB0 cause at the second reader of the record index. The rule extends RB1-RB5 to the block
replay; there is no new mechanism. Together, RB1-RB8 are **one rule: every replay of saved records for one offer
(call or block) is one batch in the general-first normal form.**

| Id | Label | Rule |
| --- | --- | --- |
| RB6 | CURRENT | In a restricted run, an offer at a child block replays the saved block records of the child (`MethodBlockRuntime.replaySaved`, `selectSavedRecords`) in the record index order (identity order). Each record and record view gives its results at once to `onData` / `onApplied`: field bound, loop restriction (at a loop exit), then the completion store of (child, exit, original premise) (`addCompletion`). That store sends only the fresh part and never takes back a sent part. |
| RB7 | NEW | **One block replay is one batch.** In a restricted run, the data results of all records and views of one block replay are collected. Targets and mark requests go on at once, as in CURRENT. |
| RB8 | NEW | **Block lanes, order, scratch store.** Lane = (exit, original premise, loop gate). The loop gate is part of the lane only at a loop exit, where `onApplied` uses it. In a lane, the results arrive in the order of RB3 at one scratch `ConclusionGroup`. A result with no fresh part there is removed; the others go on **whole**, in this order, to `onData` / `onApplied` (CURRENT from there on). REACH results and lanes with one result pass unchanged. |
| RB0'' | CURRENT, unchanged | Run 1, live block summaries (`BlockSummaryLinks`), the SA2 cover set and the completion store do not change. |

Prototype: branch `proto/f1-blockbatch-20261201`, `MethodBlockRuntime.flushBlockBatch`, flag
`-Dorg.opentaint.bidi.protoBlockBatch=true` (with `protoReplayBatch=true` for RB1-RB5).

## F1.16 Ablation and prototype measurements, part 2

**Ablation on the real case.** The natural index orders of the traced launches act as the ablation of the OWASP pair
(§F1.14: R_d first ⟺ deep rows, 16 of 16). The forced order of T1 (canonical index, the text `*` before `MUST`) puts
R_s first for every pair: state 53 in 2 of 2 `idx-ow` launches, as predicted.

**Prototype RB1-RB8** (call and block batch; build `proto/f1-blockbatch-20261201`, flags `protoReplayBatch=true`,
`protoBlockBatch=true`). Raw rows: `f1/evidence-launches.txt` ("Part 2 launches").

OWASP (native: RUN_LIMIT at run 11 in each of 12 launches, states 53 / 79 / 82 / 108):

| Launch | Block-1 pair order (pairs.py) | Native state for this order | End | b5 kept | b6 kept | Report |
| --- | --- | --- | --- | --- | --- | --- |
| `rbb-ow-1` | R_d first in all four tests | 108 | NO_DEMAND_EDGE, run 7 | 18 | 25 | 2,633 confirmed, 0 provisional; SARIF equal |
| `rbb-ow-2` | R_d first: 01446, 01474 | 79 | NO_DEMAND_EDGE, run 7 | 18 | 25 | same |
| `rbb-ow-3` | R_d first: 01117, 01985 | 82 | NO_DEMAND_EDGE, run 7 | 18 | 25 | same |

Attribution: the block batch alone (`protoBlockBatch=true` only, `bbonly-ow-1..2`) gives the same result on OWASP
(NO_DEMAND_EDGE at run 7, b5 18, SARIF equal) in 2 of 2 launches. So OWASP needs RB6-RB8; Stirling-PDF needs RB1-RB5.

VERIFIED: with RB1-RB8, the OWASP hand-off is the same in three launches with three different index orders (census:
b5 and b6 equal), and **OWASP ends by empty demand at run 7** (native: run limit 11). The prototype counters are
equal in the three launches (135,026 block batches, 509,528 block results, 96,071 removed; 26,229 call batches,
6,525 removed); time 0.5-0.6 s per launch. The b5 hand-off (18) is smaller than the smallest native state (53): the
batch also removes covered deep results of other block pairs (`BenchmarkTest00996`, `01000`, `01009`, … block 3/4,
`var(27)` deep rows) that are in every native state.

Stirling-PDF (2 launches): fast form in each; b5 842/892, b7 645/662, b9 560, b11 599/613. The two launches are
equal at **every** barrier from b4 on (census), also at the backward barriers b6, b8, b10, where RB1-RB5 alone left a
1-2 row residue. SARIF byte-identical (34). Engine 52.8-53.4 s. Block batch: 60,585 batches, 71,635 results removed,
1.1 s per launch; call batch 0.5 s.

Conductor (one launch, `rbb-cond-1`, with OwnerTime; times out in run 8 as every build):

| Launch | Runs 1-8 s | b5 kept / rows | b7 kept / rows | SARIF |
| --- | --- | --- | --- | --- |
| `base-cond-1` (native) | 23.4, 48.1, 9.4, 92.8, 7.7, 328.8, 30.0, 478.7* | 7,171 / 18,882 | 10,034 / 43,159 | reference |
| `proto-cond-2` (RB1-RB5) | 19.2, 39.6, 7.8, 88.8, 7.9, 287.0, 26.9, 555.0* | 7,204 / 18,918 | 10,034 / 43,151 | byte-identical |
| `rbb-cond-1` (RB1-RB8) | 18.6, 39.2, 7.7, 92.4, 7.5, **247.6**, **17.4**, 601.6* | 7,130 / 18,735 | **8,790 / 33,167** | byte-identical (7) |

OBSERVED (one launch): with RB1-RB8, run 6 is 247.6 s (native and O1 launches 279-361 s), run 7 is 17.4 s (native
23.6-33.9 s), and the b7 hand-off is 23% smaller in rows (33,167 against 43,141-43,159 in three native and RB1-RB5 launches). Run 8 still times out on
`ParametersUtils#replace` (325 s and 274 s of OwnerTime, as in `proto-cond-2`). **Cost:** the block batch takes
120 s in this launch, 102 s of it in run 8 (22.9 million results in lanes of 2+, 4.6 million removed; 4.5 µs per
result). On Stirling-PDF and OWASP it takes 0.5-1.1 s. INFERENCE: the per-result cost is the scratch `ConclusionGroup`
and the sort; a landing implementation needs a cheaper path for large lanes (§F1.20, U5).

Rule suite (prepared project of the landing gate, both flags through `JAVA_TOOL_OPTIONS`): 786 success, 0 false
negatives, 0 false positives, 22 disabled — equal to the landing gate. `f1/rule-suite-rbb/`.

Dataflow module suite (both flags): 2,837 tests, 1 failure, the same as with RB1-RB5 alone:
`AcyclicTerminationBaselineTest.rootMayRenewal` ends at run 7 instead of the pinned run 9, with the same report.

## F1.17 Interaction with SA-P of O1 (question 2)

SA-P = rules SA1 and SA2 under every caller or link premise (O1 fork, `proto/o1-20261201` `b7b8576d2`). The arms use
the functional part of SA-P ported to the F1 build (`O1Proto` and the two SA conditions;
`-Dorg.opentaint.bidi.o1Sa=all`), so that RB and SA-P run in one build.

| Arm | Project | Launches | Result |
| --- | --- | --- | --- |
| SA-P | OWASP | 2 (`sap-ow-1..2`) | NO_DEMAND_EDGE at run 7; b5 18, b6 25 in each; SARIF equal (2,633) |
| SA-P + RB1-RB5 | OWASP | 2 (`saprb-ow-1..2`) | the same |
| RB1-RB8 (no SA-P) | OWASP | 3 (`rbb-ow-1..3`) | the same |
| SA-P | Stirling-PDF | 2 (`sap-st-1..2`) + 1 O1 launch (`saall`) | fast form in 3 of 3 (runs 8/10 3.7-4.3 / 4.4-5.1 s); SARIF byte-identical |

Census: the seven OWASP launches of the three arms have **the same** b5 and b6 hand-offs (0 differing owners). They
differ at b3 and b4 (SA-P: 294 / 428 kept origins; RB1-RB8: 302 / 438, as native).

Answers (VERIFIED unless labelled):
- **Does the OWASP split exist at b5 under SA-P?** No: b5 is equal in 4 of 4 SA-P launches. The order source is still
  in the code (SA-P does not change the record index or the block replay); SA-P removes its consequences before the
  hand-off. INFERENCE (no owner trace in the SA-P launches): the deep NORMAL results of R_d still pass at the block-1
  completion in an R_d-first launch, and the SA-P cover replies remove the DEMAND rows that they would make.
- **Does it still matter?** On OWASP, no: SA-P alone ends OWASP at run 7 with the same hand-offs as RB1-RB8. On
  Stirling-PDF, the slow form did not occur in 3 SA-P launches (probability below 0.005 at the native rate), but the
  backward hand-offs still differ between launches (`sap-st-1` / `sap-st-2`: b6 643 / 641, b8 489 / 487, b10 459 /
  457), and the forward ones differ from RB1-RB8 (b5 850 against 842). With RB1-RB8, every barrier from b4 on is
  equal between launches.
- **Together.** SA-P and RB1-RB8 do not conflict (SA-P + RB1-RB5: the same OWASP hand-offs). If SA-P lands, the F1
  symptom does not show on the reference projects; RB1-RB8 then adds launch-identical backward hand-offs and removes
  the order source itself, so a gate is not a sample on other code. That is a smaller gain, and the user decides (U4).

## F1.18 Conductor run 7 (question 3)


| Launch | Build | Runs 1-8 s | b5 kept / rows | SARIF |
| --- | --- | --- | --- | --- |
| `base-cond-1` | prototype off | 23.4, 48.1, 9.4, 92.8, 7.7, 328.8, 30.0, 478.7* | 7,171 / 18,882 | reference |
| `proto-cond-1` | RB1-RB5 | 19.7, 42.4, 8.3, 102.5, 7.6, 361.3, **79.4**, 407.3* | 7,320 / 20,048 | byte-identical |
| `proto-cond-2` | RB1-RB5 (rule 6: one launch was not representative) | 19.2, 39.6, 7.8, 88.8, 7.9, 287.0, **26.9**, 555.0* | 7,204 / 18,918 | byte-identical |
| O1 launches, native and SA-P (`landed`, `saall`, `methods`, `pair-*`) | — | run 7: 23.6-33.9 | 18,9xx-19,999 | identical (O1) |

VERIFIED: the replicate gives run 7 = 26.9 s and b5 = 18,918 rows, inside the native spread. RB1-RB5 does not cause
the 79.4 s of `proto-cond-1`; that launch was an outlier (its run 6 was also the slowest, 361 s). The launch
`base-cond-2` (planned only if run 7 > 50 s) was not run.

## F1.19 Semantic scope, proofs, withdrawal and WI, part 2

**Semantic scope** (proof-guide.md), in addition to §F1.7:

| | CURRENT | NEW | Invariant / proof |
| --- | --- | --- | --- |
| CHANGED: data results of a block replay (restricted runs) | Each result goes to the completion store at its arrival, in record index order (identity hash) | A result goes on when no earlier result of the same replay and lane, in the general-first order, covers it; then the completion store as before | Theorems 1-3 per lane (the model lane is a list of results and a store law; it does not depend on the site) |
| CHANGED: order of the block results | Record order | Lanes of 2+ results in the general-first order, at the place of their first member | Theorem 3 holds for every order |
| NEW property: launch independence of the block replay output | Depends on the index order | Equal for every index order of the same results, if the key has no ties | Theorem 5 per lane |
| UNCHANGED | Targets, mark requests, prepared exits, live block summaries, SA2 cover set, completion store, loop restriction, field bound | the same | — |

Hidden-change check: the block batch only removes whole results and changes their order inside one call of
`replaySaved`. It does not touch field transfer, premise matching, layers or marks. `BlockLane` and
`BlockReplayItem` are local to one call and never stored.

**Proof status.** No new Lean theorem is needed: theorems 1-5 of `ReplayBatch.lean` are about one lane (a list of
results, a reflexive and transitive cover relation, one store); the block lane is such a lane. PROVED per lane.
Two more model differences:
- D6. After the block batch, a kept result goes through the field bound (`ops.limit`) and, at a loop exit, the loop
  restriction. The removal is decided before them (the same class as D2). NOT CLAIMED: that these steps keep coverage.
- D7. At a loop exit, the lane includes the loop gate: a gated and an ungated result are never compared. So a gated
  deep result can still pass when its cover is ungated; then the completion store decides as in CURRENT (order
  dependent). NOT MEASURED how often this occurs.

**Withdrawal condition** (in addition to §F1.10): withdraw RB6-RB8 when the OWASP b5 hand-off differs between three
launches of the landed build (census digest), or OWASP does not end by empty demand, or any report changes.

## F1.20 WI classification, part 2

**RB1-RB8 (one rule: call and block replay batch): WI, as a user decision**, with one condition: a cheaper
implementation of the block batch before landing (U5).

| Check | Result |
| --- | --- |
| Improvement | Stirling-PDF fast form, every barrier from b4 on equal (2 of 2). OWASP: one hand-off for every index order (3 of 3), end by empty demand at run 7 (native run limit 11). Conductor: runs 6 and 7 faster, b7 hand-off −23% rows (one launch) |
| Findings | SARIF byte-identical on Stirling-PDF and Conductor; equal on OWASP (2,633 confirmed, 0 provisional); rule suite 786/0/0 |
| Module tests | 2,836 of 2,837; `rootMayRenewal` ends at run 7 instead of the pinned 9 (same report) |
| Memory | Peak RSS equal (9.4-9.7 GB) |
| Cost | Stirling-PDF 1.6 s, OWASP 0.7-0.9 s, **Conductor 130 s** (block batch 120 s, run 8: 102 s) |
| Attribution | OWASP: the block batch alone gives the same result (2 of 2); Stirling-PDF: the call batch |

Comparison with the trivial alternative T1 (canonical index order, rule 10): T1 fixes the order at both sites, but it
keeps the covered deep results of the pairs whose canonical order puts the deep record first, and it removes nothing:
OWASP stays at state 53 (RUN_LIMIT at run 11, 53 origins at b5) against 18 origins and the run-7 end with RB1-RB8.
RB1-RB8 is the only option that removes covered results by coverage. T1 stays **not WI**.

Interaction with SA-P: no conflict (SA-P + RB1-RB5 gives the SA-P hand-offs on OWASP). If SA-P lands first, RB1-RB8
still removes the order source (a gate is not a sample), and makes the backward hand-offs equal on Stirling-PDF; the
measured gain on the reference projects is then small (U4).

## F1.21 Blind spots, part 2

- The SA-P arms use the functional part of SA-P ported to the F1 build, not the O1 branch itself (its census and
  traces are not ported).
- No owner trace in the SA-P launches: that the deep NORMAL results still pass at the block-1 completion under SA-P
  is INFERENCE.
- Conductor: one RB1-RB8 launch. Its faster runs 6/7 and smaller b7 are one sample. Its b5 variance between native
  launches (18,722-19,999 rows) has an order source that is not traced; with RB1-RB8, one launch gives 18,735.
- D6/D7 (§F1.19) are not measured.
- Block-batch cost on Conductor: the split between sort, scratch store and canonical key is not profiled.

## F1.22 Open questions for the user, part 2

- U1 (updated). Land RB1-RB8 as one rule (recommended), RB1-RB5 only (Stirling-PDF), T1, or CURRENT with N launches
  per form.
- U4. If SA-P of O1 lands, do you still want RB1-RB8 (order source removed, equal backward hand-offs), or is SA-P
  enough for F1?
- U5. The block batch costs 120 s on Conductor (run 8, `ParametersUtils#replace`). Before landing, a cheaper
  implementation is needed: for example, a cheap pre-check per lane (no result of the lane can cover another one
  when all have the same leaf set size and tail) or an incremental store. Accept this as a landing condition?

## F1.23 Branches and data, part 2

| Branch | Commit | Content |
| --- | --- | --- |
| `proto/f1-owasp-20261201` | `afffff5ed` | DIAG: ADMIT / LIVE owner traces, caller-side REPLAY trace, LoopPipelineTrace substring match; SA-P port (`-Dorg.opentaint.bidi.o1Sa=all`) for the interaction arms. Not for landing |
| `proto/f1-blockbatch-20261201` | `699f07f60` | Prototype RB6-RB8 (`-Dorg.opentaint.bidi.protoBlockBatch=true`, default off), on top of the above; RB1-RB5 by `protoReplayBatch=true` |

Launches: `f1/runs/{otr-ow-1..3, sap-ow-1..2, saprb-ow-1..2, rbb-ow-1..3, bbonly-ow-1..2, sap-st-1..2, rbb-st-1..2,
proto-cond-2, rbb-cond-1}`; suites `f1/rule-suite-rbb`, `f1/unit-suite-rbb`. Tables: `f1/evidence-launches.txt`
("Part 2 launches"), `f1/evidence-owasp-order.txt`. Scripts: `pairs.py`, `forms.py`, `census.py`. JFR files deleted
after analysis. Worktrees `wt-f1d`, `wt-f1e` removed.

# Part 3 (1 December, after the adversarial review of RB1-RB8)

An independent reviewer attacked RB1-RB8 against the code. Part 3 checks each finding, replaces the removal batch by
a **sort-only** batch (rule SO), adds the attribution diagnostic, measures SO, and withdraws the claims that the
review refuted. Prototype: branch `proto/f1-sortonly-20261201` (flags `org.opentaint.bidi.protoSortOnly`,
diagnostic `org.opentaint.bidi.protoLostDemand`). Lean: `spec/lean/ApSpec/SortOnly.lean`.

## F1.24 The review findings, checked

| # | Finding (reviewer) | Check | Verdict |
| --- | --- | --- | --- |
| 1 | RB4/RB8 decide the removal BEFORE the field bound (call: `flow` → `core.cut` → `BlockRunState.cut` → `ops.limit`; block: `onApplied` → `ops.limit` → loop restriction). `limitFacts` sends the overflow part as a DEMAND tree (`ap/Limit.kt` 13-17); stores keep layers apart. A NORMAL result R covered by a NORMAL K but deeper than the limit has a DEMAND image that CURRENT sends in every order and RB never sends | Code read; Lean vector `Vec.rb_loses_demand_image` (CURRENT, both orders, sends the image; the removal batch does not; SO does). Measured volume: §F1.26 | **CONFIRMED.** RB1-RB8 is NOT "CURRENT with one fixed order": it removes demand with no rule (withdrawal condition 4 of §F1.10) |
| 2 | At a loop exit, K (ANY) removes R (EXACT) in the scratch store; the restriction then drops K (empty observation, `LoopOutputRestriction.restrictScalar`) and would admit R | Code read: the restriction runs per result after the removal (`onApplied`), and drops a result with an empty baseline observation. Not evaluated by the diagnostic (the observers keep state); removed results at loop exits are counted (§F1.26) | **PLAUSIBLE** (not measured) |
| 3 | The call batch resumes the kept results in arrival order (`list.filterNotNull()`), not in the sorted order; Lean theorem 5 sorts rows before the batch, so it does not describe the prototype | Code read (`normalizeReplay`) | **CONFIRMED.** Theorem 5 does not apply to the RB prototype |
| 4 | Order leaks between lanes (identity / non-identity results of one caller premise; gated / ungated lanes, D7) | Code read: lanes are compared only inside; their relative order is the arrival order | **CONFIRMED** for RB. SO has one global order (§F1.25) |
| 5 | The RB key is not general-first: more leaves first puts R = {ret.a, ret.b.c, ret.b.d}.MUST before its cover K = {ret.a, ret.b}.MUST; a TaintTree with only EXACT leaves has `anyTail = ANY_TAINT` (`ApManager.kt` 158: `if (root.hasAny) anyTail else Tail.ANY_TAINT`); exclusions compared as text | Code read | **CONFIRMED.** Replaced by the SO key (per-leaf tails, exclusion size, sorted leaf lists with the longer list first; Lean `key_monotone`) |
| 6 | Ties through TAINT protection masks (`nonSubsumable`) | Code read: the RB key ignores the mask | **CONFIRMED.** The SO key orders by protection class, then by the canonical mask leaves |
| 7 | Other order sources inside one replay: accessor ids are first-come (`AccessorTable.Storage.index`: `ConcurrentHashMap` + a counter), so the offer leaf order (`ops.leaves`) and the order of descendant trie nodes (`PathTrie` children: `Int2ObjectOpenHashMap` keyed by accessor id) change between launches | Code read | **CONFIRMED.** Inside one batch, SO sorts them away; between batches (the order of offers) they stay |
| 8 | `PathTrie.around` returns the records at prefix nodes first (`lookupPrefixes`, then `collect`), so when the deep record's premise is an ancestor of the cover's premise, the deep result comes first in EVERY launch (CURRENT and T1); e.g. `rootMayRenewal`. The RB gains (OWASP 53 → 18 origins, `rootMayRenewal` 9 → 7, Conductor b7 −23%) are not attributed between the order and the dropped DEMAND images | Code read; attribution measured with SO (no removal) and the diagnostic (§F1.26) | **CONFIRMED** (code). Attribution: OWASP and `rootMayRenewal` = the order (SO gives the same result; on OWASP the removal loses no field-bound image) |
| 9 | Cheaper and safe: sort-only | Implemented (§F1.25) | Taken |

## F1.25 Rule SO (replaces RB1-RB8)

| Id | Label | Rule |
| --- | --- | --- |
| SO0 | CURRENT, unchanged | Run 1, live summaries, `BlockSummaryLinks`, the SA2 cover set, targets, mark requests, the field bound, the pending demotion, the loop restriction, the statement stores and the completion stores do not change. |
| SO1 | NEW | **One replay is one batch.** In a restricted run, the data results of ALL saved records and record views read for one offer are collected: the call replay (`replayPersistedSummaries`: every offer leaf, entry and exit records, views) and the block replay (`MethodBlockRuntime.replaySaved`: every selected record, prefix and descendant trie nodes, views). |
| SO2 | NEW | **One general-first order.** The batch is sorted by `GeneralFirstOrder`. Leaf key: path length; tail rank (ANY 0, ANY_TAINT and STAR 1, EXACT 2); exclusion size (0 for EXACT); mark kind (Star first) and Star exclusion size; then the canonical text (base, accessor NAMES, tail, mark names, exclusion names). Result key: kind, layer, base, protection class; the leaf lists, sorted, compared element by element, and at a common prefix the LONGER list first; the canonical protection mask. Ties between equal results: call side caller premise (canonical), identity candidate; block side exit, loop gate, original premise (canonical). No identity hash and no first-come id decides the order. |
| SO3 | NEW | **The whole batch goes on.** Every result goes, in this order, to the existing path (call side: native results, then pending results, as two resumes; block side: `onData` / `onApplied`). The batch removes and merges nothing. |
| RB4, RB8 (scratch store), lanes | WITHDRAWN | The removal before the field bound and the loop restriction (finding 1, 2), the lane split (finding 4), the RB key (finding 5). |

Why SO is safe: the downstream path is CURRENT for every arrival order; SO changes only the arrival order inside one
batch. So every property of CURRENT that holds for all arrival orders holds for SO, at every downstream step
(field bound, demotion, restriction, stores): Lean theorems 1-2 (`so_post_perm`, `so_post_equiv_current`). The
order is a function of the result multiset when the key has no ties between different results (theorem 3,
`so_post_perm_eq`), so the batch output is the same in every launch.

Why general-first: the stores use the leaf law `subsumes` (`ap/Reference.kt`): a leaf covers only leaves at or below
its path, in its layer, with a covering tail, a smaller exclusion and a smaller mark exclusion. The numeric leaf key
is monotone for this law (Lean theorem 4, `key_monotone`). For whole results: if K covers R leaf by leaf and no leaf
of a result covers another leaf of the same result (ASSUMED normal form), then at the first position where the
sorted leaf lists differ, the leaf of K is at most the leaf of R (the R leaf has a K cover that is not in the common
prefix), and when R's list ends first, R has fewer leaves at the same places; so K sorts first. INFERENCE (argued,
not proved in Lean).

## F1.26 Measurements, part 3

Build `proto/f1-sortonly-20261201`. SO = `-Dorg.opentaint.bidi.protoSortOnly=true` (no other prototype flag). LD =
the removal batch RB1-RB8 with the lost-image diagnostic (`protoReplayBatch`, `protoBlockBatch`, `protoLostDemand`).
Raw rows: `f1/evidence-launches.txt` ("Part 3 launches").

**Attribution diagnostic (finding 8).** Per removed result, the field-bound images (after the pending demotion on
the call side) that the images of the kept results of its lane do not cover:

| Case | Removed results (call / block) | Lost NORMAL images | Lost DEMAND images | Removed at a loop exit (restriction not evaluated) |
| --- | --- | --- | --- | --- |
| OWASP (`lost-ow-1`, runs 2-7) | 6,525 / 96,325 | 0 | 0 | 26,841 |
| `rootMayRenewal` | 2 / 0 | 0 | 0 | 0 |
| other 5 acyclic baselines | 723 / 0 | 0 | 0 | 0 |

VERIFIED: on OWASP and on the acyclic baselines, the removal of RB loses no field-bound image; the effect of finding 1
does not occur there. The restriction part (finding 2) is not measured.

**SO on the reference projects** (reports: SARIF equal or byte-identical in every launch):

| Launch | Block-1 pair order (natural) | End | b5 | b6 | Note |
| --- | --- | --- | --- | --- | --- |
| `so-ow-1` | R_s first in all four tests (native state 53) | NO_DEMAND_EDGE, run 7 | 18 | 25 | 2,633 confirmed |
| `so-ow-2` | R_d first in 01446, 01474 (native 79) | NO_DEMAND_EDGE, run 7 | 18 | 25 | same |
| `so-ow-3` | R_d first in 01117, 01985 (native 82) | NO_DEMAND_EDGE, run 7 | 18 | 25 | same |
| `so-st-1`, `so-st-2` | — | run 11, fast form (runs 8/10: 3.7-3.8 / 4.5-5.4 s; engine 54-57 s) | 842/892 | 623 | SARIF byte-identical (34) |
| `so-cond-1` | — | timeout in run 8 (as every build) | 7,445 / 20,169 rows | — | runs 6/7: 250.0 / 18.3 s; b7 9,142 / 34,622 rows; SARIF byte-identical (7) |

Census (launch independence): OWASP `so-ow-1..3` are equal at **every** barrier b2-b6, and equal to RB1-RB8 at b5 and
b6. Stirling-PDF `so-st-1/2` are equal at b5, b7, b8, b9, b10, b11 and equal to RB1-RB8 at b5, b7-b10; they differ at
b4 (12 owners) and b6 (4 owners): the ZERO-premise backward MAY rows of
`ProcessExecutor#runCommandWithOutputHandling` keep `arg(0).Collection#elements.Iterable#Element.MAY` in one launch
and `arg(0).Iterable#elements.Iterable#Element.MAY` in the other. The two rows do not cover each other, so this is a
choice between two non-comparable rows at another site, not a replay order. INFERENCE: the two RB1-RB8 launches
showed one choice by chance (`rbb-st-1` equals `so-st-2` there). This order source is outside F1 (open, §F1.29).

Conductor (one launch each, run 8 times out in every build):

| Build | Run 6 s | Run 7 s | b5 rows | b7 kept / rows | Batch cost |
| --- | --- | --- | --- | --- | --- |
| native (3 launches: `base-cond-1`, `proto-cond-1/2` with RB1-RB5) | 287-361 | 26.9-79.4 | 18,882-20,048 | 10,034-10,057 / 43,141-43,159 | — |
| RB1-RB8 (`rbb-cond-1`) | 247.6 | 17.4 | 18,735 | 8,790 / 33,167 | 130 s (block 120 s) |
| SO (`so-cond-1`) | 250.0 | 18.3 | 20,169 | 9,142 / 34,622 | **24.8 s** (call 3.7 s, block 21.1 s; run 8: 19.8 s for 25.3 million block results) |

OBSERVED (one launch each): SO keeps most of the Conductor gain of RB1-RB8 (b7 rows −20% against −23%; run 7 18.3 s
against 17.4 s); the rest (1,455 b7 rows) is the effect of the removal. SO costs a fifth of RB1-RB8.

Suites with SO: rule suite 786 success, 0 false negatives, 0 false positives (equal to the landing gate). Dataflow
module: 2,837 tests, 1 failure — `rootMayRenewal` ends at run 7 instead of the pinned run 9, with the same report (as
with RB1-RB8). Acyclic baselines with SO: `global cut` run 5 and `root MAY` run 7 end by empty demand; the other
four stop at the run limit 101, as in CURRENT and with RB1-RB8 (`exact-origin nested write`, `overwrite saved
replay`, `nested saved replay`, `protected global cut`). SO does not make them converge.

**Attribution (finding 8), VERIFIED:** SO removes nothing and gives the same OWASP hand-offs (b5 18, b6 25), the
same OWASP end (run 7) and the same `rootMayRenewal` end (run 7) as RB1-RB8. So these gains come from the
general-first order, not from the dropped results. On Conductor, about 85% of the b7 reduction of RB1-RB8 comes from
the order (one launch each).

## F1.27 Proofs, part 3

`spec/lean/ApSpec/SortOnly.lean` (builds; every theorem uses only `propext` and `Quot.sound`, or no axiom):

| Theorem | Statement | Status |
| --- | --- | --- |
| 1 `so_eq_current_one_row`, `so_post_perm` | SO is CURRENT in which the replay is one record with the sorted results; for EVERY per-result downstream step (field bound, demotion, a restriction that reads one result), the arrival list at the store is a permutation of CURRENT's. Holds by construction | PROVED |
| 2 `so_post_equiv_current` | For every per-result step and every store order, the sent facts of SO and of CURRENT cover each other | PROVED |
| 3 `so_post_perm_eq` | Two launches (two permutations of the same results) send exactly the same facts in the same order, for every per-result step, when the order is total without ties between different results | PROVED |
| 4 `key_monotone` | On a model of the store law `subsumes` (with the deeper-`admits` test left out, so a larger relation), the numeric leaf key of `GeneralFirstOrder` is monotone | PROVED |
| Vectors | `Vec.rb_loses_demand_image`: CURRENT (both orders) sends the DEMAND image of a covered deep result after the field bound, RB does not, SO does; Stirling-PDF lane: SO sends only the cover in both orders | PROVED (`decide`) |
| Result key for whole trees | general-first for trees in which no leaf subsumes another leaf of the same tree | ARGUED (§F1.25), ASSUMED normal form |

Model differences: a loop restriction whose observers keep state between results is not a per-result step (it is
CURRENT in both arms, so it does not change theorem 1 in production: SO gives it the same results in another order).
The vectors use an insertion sort; for a total order without ties it gives the mergeSort list.

## F1.28 WI, withdrawn claims and the O1 cycle

**Withdrawn (refuted by the review, checked here):**
- "RB1-RB8 is CURRENT with one fixed arrival order" (§F1.15, the ProtoReplayBatch comment): false; the removal
  precedes the field bound and the restriction (finding 1, CONFIRMED; finding 2, PLAUSIBLE).
- "Theorem 5 gives launch independence of the RB prototype": the prototype resumes kept results in arrival order
  (finding 3) and compares only inside lanes (finding 4).
- "The RB key is general-first" (finding 5).
- "RB1-RB8 is WI" (§F1.20): replaced by SO. RB6-RB8 and RB4 are withdrawn; RB1-RB3 survive in SO1.
- The reading of the OWASP gain as "removal by coverage": it is the order (§F1.26).

**SO (SO0-SO3): WI, as a user decision.**

| Check | Result |
| --- | --- |
| Semantics | CURRENT with one arrival order inside a replay, at every downstream step (theorem 1); no removal, no merge |
| OWASP | Ends by empty demand at run 7 in 3 of 3 launches with three different index orders; hand-offs equal at b2-b6 |
| Stirling-PDF | Fast form 2 of 2; SARIF byte-identical; one non-comparable row choice remains at b4/b6 (another site) |
| Conductor | Runs 6/7 faster, b7 rows −20% (one launch); SARIF byte-identical |
| Findings | Equal on all three projects; rule suite 786/0/0 |
| Module tests | 2,836 of 2,837; `rootMayRenewal` ends at run 7 instead of 9 (same report): pin update |
| Cost | OWASP 0.2 s, Stirling-PDF 0.4 s, Conductor 24.8 s (block replay in run 8: 0.7 µs per result) |

Comparison with T1 (canonical index order, rule 10): T1 fixes the index order but keeps the trie order (prefix nodes
first, finding 8), so the deep record of an ancestor premise still replays first in every launch: OWASP state 53
(run limit 11). SO sorts across trie nodes and leaves. T1 stays not WI.

**Does the OWASP cycle (O1) still close?** YES, with SO: OWASP ends by empty demand at run 7 in 3 of 3 SO launches,
with three different natural index orders, and with SARIF equal to the reference. So the O1 conclusion (o1/design.md
§6-§16: O1 closes with the F1 rule) holds with SO; the removal of RB is not needed for it.

## F1.29 Blind spots and open questions, part 3

Blind spots:
- Conductor: one SO launch; its b5 (20,169 rows) is above the native range seen (18,882-20,048).
- Finding 2 (loop restriction after removal) is not measured; it does not apply to SO.
- The general-first property for whole trees is argued, not proved; trees that are not in normal form are not
  checked.
- Order sources outside one replay stay: the order of offers (scheduler), and the non-comparable row choice at
  Stirling-PDF b4/b6.

Open questions for the user:
- U1 (updated). Land SO (recommended) or CURRENT.
- U4 (updated). If SA-P of O1 lands, do you still want SO? (SA-P alone also ends OWASP at run 7; SO removes the order
  source inside a replay and makes O1 independent of the identity order.)
- U5 (closed). SO costs 24.8 s on Conductor against 130 s for RB1-RB8; no other implementation is needed for the
  prototype stage.
- U6 (new). Accept the `rootMayRenewal` pin change (run 9 → 7, same report)?

## F1.30 Branches and data, part 3

| Branch | Commit | Content |
| --- | --- | --- |
| `proto/f1-sortonly-20261201` | `110a6e119` | Prototype SO (`-Dorg.opentaint.bidi.protoSortOnly=true`, default off; `GeneralFirstOrder.kt`, `RunMethodCallServices.sortReplay`, `MethodBlockRuntime.sortBlockBatch`); lost-image diagnostic (`-Dorg.opentaint.bidi.protoLostDemand=true`, with the RB flags); Lean `spec/lean/ApSpec/SortOnly.lean`. On top of `proto/f1-blockbatch-20261201` |

Launches: `f1/runs/{so-ow-1..3, lost-ow-1, so-st-1..2, so-cond-1}`; suites `f1/rule-suite-so`, `f1/unit-suite-so`,
`f1/unit-acyclic-so`, `f1/unit-acyclic-lost`, `f1/unit-acyclic-lost2` (printed counters). Queue scripts
`queueL-inner.sh`, `queueM-inner.sh`. JFR files deleted after analysis. Worktree `wt-f1g` removed.

# Part 4 (1 December, after the adversarial review of SO)

A second independent reviewer attacked SO (traces: `/drive-testcomp/opentaint-go-rules/tmp/adv-so-20261201/out/`).
Verdict: no soundness bug, but SO is not "CURRENT with one order". Part 4 checks the findings, fixes the key, builds
**SO-min** (sort only the launch-dependent parts), adds a route census, and measures both forms. Prototype: branch
`proto/f1-somin-20261201` (flags `org.opentaint.bidi.protoSortOnly` = SO, `org.opentaint.bidi.protoSortMin` =
SO-min, diagnostic `org.opentaint.bidi.sinkRouteCensus`).

## F1.31 The review findings, checked

| # | Finding (reviewer) | Check | Verdict |
| --- | --- | --- | --- |
| 1 | `rootMayRenewal` run 5: CURRENT always sends the deep `var(1).f.f.MUST` before its cover `var(1).MUST`, because `replayPersistedSummaries` applies, per offer leaf, all entry records before the exit views (`PersistedSummaryReplay.kt` 22-42): a launch-INDEPENDENT order. SO sends the cover first, so it drops the offer `{arg(0).f.f.MUST}` at call 2, its D reply, the DEMAND route to the confirmed sink and the later refinement. Report and reached sinks equal | Reviewer traces diffed (`r5off` / `r5so`: CURRENT offers `arg(0).Box#f.Box#f.MUST/T` at `entry:2`, SO does not); route census of the dataflow module (§F1.33): SO loses the route `observe@entry:3 N var(2).Box#f.MUST` in `rootMayRenewal`, reached sinks equal; Lean vector `Vec.so_drops_structural_route` | **CONFIRMED.** SO is not an execution of CURRENT: it drops routes that CURRENT serves in every launch (the serve-every-route class) |
| 2 | Ties: the canonical text used `FieldAccessor.toString()` = `SimpleClass#field` (`Accessors.kt` 119) | Code read | **CONFIRMED. FIXED:** a field is `declaring class # name : type`; other accessors class name + text |
| 3 | The general-first order is decided before the field bound, the demotion and the caller-side stages (native before pending; the stage order): fixed, but not cover-first after the transformation | Code read | **CONFIRMED.** Claim corrected: the order is general-first on the replay results, not on the facts at the store |
| 4 | FlowGroup EXACT rule (`Groups.kt` `subtractSubsumed`): EXACT covers EXACT with a subset exclusion; the key counted 0 for EXACT | Code read | **CONFIRMED. FIXED:** the exclusion size counts for every tail; Lean `key_monotone` now models the FlowGroup EXACT rule |
| 5 | Mutually covering results and results that are not in normal form have no good order | — | Documented (blind spot) |
| 6 | Cost: batches hold all results; the key lists all leaves; strings per comparison; `MarkTable.name` is synchronized; cold name caches per owner and run | Code read | **Partly FIXED:** one `GeneralFirstOrder` per thread (warm caches), cached mark and exclusion texts; batch size measured (max per batch). Leaf listing per result stays |
| — | The hand-off origin diagnostic of the F1 branches (`HandOff.kt`, from `proto/mustcover-diag-20261130`) runs without a flag from barrier 2 | Code read | **CONFIRMED.** It is in EVERY F1 arm, also in the "native" F1 launches (`base-cond-*`, `cur-ow-*`, `otr-*`), so F1 arms compare fairly with each other; compare F1 times with other branches only with this cost in mind |

## F1.32 Rule SO-min

| Id | Label | Rule |
| --- | --- | --- |
| M0 | CURRENT, unchanged | No batch: every record and view resumes at once, as in CURRENT. The launch-independent structure of the replay stays: one offer leaf at a time; per leaf, entry records before exit records (views); in a trie walk, prefix nodes (shallow first) before descendants. |
| M1 | NEW | The offer leaves go in the canonical leaf order (CURRENT: trie child order = first-come accessor ids). Call replay (`replayPersistedSummaries`) and block replay (`selectSavedRecords`, `SavedRecordSelection`). |
| M2 | NEW | Inside one structure class (one trie node; all descendants), the records go general-first by their conclusion (`GeneralFirstOrder`), then by premise (CURRENT: index insertion order = identity-hash order of the premise groups; hash-map child order). |
| M3 | NEW | The views of one record and the loop scalars of one record conclusion go in a canonical order. |

SO-min is one execution of CURRENT: it changes only orders that CURRENT itself changes between launches. Lean:
`somin_keeps_structure` (the structure class never decreases in the SO-min order), theorem 3 for rows (exact launch
independence when the key has no ties).

Implementation (prototype): `SortMin.kt`; hooks in `replayPersistedSummaries` (leaves, entry records, exit records,
views), `selectSavedRecords` (leaves, entry records, exit records after their positions are grouped),
`SavedRecordSelection.forEachReversedAt` (views) and `MethodBlockRuntime.replaySaved` (loop scalars). Class of an
entry record: the depth of its premise path when that path is a prefix of the offer leaf path (one trie node per
depth), else "descendant". Class of an exit record: the depth of its shallowest conclusion leaf on the offer leaf
path, else "descendant". Inside a class: `GeneralFirstOrder` on the record conclusion, then the premise leaf, then
the direction.

Claim corrections (findings 3, 5):
- CHANGED. "General-first" is an order of the replay results as they leave the replay, before the field bound, the
  pending demotion and the caller-side stages. The order of the facts at the store is the order of these steps on
  that list. It is the same in every launch (the steps are fixed), but a result that is general-first at the
  replay can become a fact that a later fact covers (finding 3).
- NEW blind spot. Two results that cover each other (for example two EXACT leaves at one path under `subsumes`,
  which ignores the EXACT exclusion), and results that are not in normal form, have no general-first order; the key
  then only gives one fixed order (finding 5).

## F1.33 Measurements, part 4

Build `proto/f1-somin-20261201` (from `110a6e119`; the key fixes of §F1.31 apply to SO and SO-min). Arms: CURRENT
(no flag), SO (`protoSortOnly`), SO-min (`protoSortMin`). Route census: `-Dorg.opentaint.bidi.sinkRouteCensus=true`
(§F1.35). All F1 arms contain the hand-off origin diagnostic (§F1.31). Raw rows: `f1/evidence-launches.txt` ("Part 4
launches"); route lists: `f1/routes/<launch>/sink-routes-*.txt`; compare script `f1/routes_p4.py`.

**OWASP** (each launch: SARIF equal to the reference, 2,633 confirmed):

| Launch | Arm | Block-1 index order (natural) | End | b5 | b7 kept / rows | b8 kept / rows | IFDS s |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `cur-ow-1` | CURRENT | not traced; state 82 = R_d first in 01117, 01985 (part 3 mapping; INFERENCE) | run limit 11 | 82 | 105 / 117 | 71 / 176 | 164.2 |
| `cur-ow-2` | CURRENT | R_d first in all four | run limit 11 | 108 | 141 / 157 | 96 / 240 | 166.0 |
| `cur-ow-3` | CURRENT | R_s first in all four | run limit 11 | 53 | 57 / 63 | 30 / 90 | 156.7 |
| `min-ow-1` | SO-min | R_d first in all four | run limit 11 | 53 | 57 / 63 | 30 / 90 | 158.2 |
| `min-ow-2` | SO-min | R_d first in all four | run limit 11 | 53 | 57 / 63 | 30 / 90 | 156.8 |
| `min-ow-3` | SO-min | R_s first in 01446, 01474 | run limit 11 | 53 | 57 / 63 | 30 / 90 | 162.3 |
| `so2-ow-1` | SO | R_d first in all four | NO_DEMAND_EDGE, run 7 | 18 | 0 / 0 | — | 159.2 |
| `so2-ow-2` | SO | R_d first in all four | NO_DEMAND_EDGE, run 7 | 18 | 0 / 0 | — | 158.4 |

Census: `min-ow-1..3` and the native state-53 launch `otr-ow-1` are equal at every barrier b3-b11; `so2-ow-1/2` are
equal at b3-b5. SO and SO-min are equal at b3 and b4 and differ from b5 (§F1.34). At b2 every pair of launches
differs (SO: 10 owners; SO-min: 111 owners): the exclusion element order in the census text (`source_0,source_1`
against `source_1,source_0`, a diagnostic artifact) and the static-base origins `Utils#TESTFILES_DIR` of
`BenchmarkTest00072`; these differences do not reach b3. OBSERVED.

**Stirling-PDF** (SARIF byte-identical, 34 results): `min-st-1/2` 85.2 / 84.5 s IFDS, engine 53.7 / 52.9 s, runs 8/10
3.7 / 4.4-4.5 s (fast form); `so2-st-1/2` 85.6 / 89.2 s, engine 54.1 / 54.9 s, runs 8/10 3.6 / 4.4 s (fast form).
Census: the four launches are equal at every barrier b4-b11 (b5 842, b7 645, b11 601 kept); they differ at b2 (69
owners) and b3 (5 owners). The b4/b6 choice of §F1.26 did not occur in these four launches.

**Suites:** rule suite 786 / 0 / 0 for SO and for SO-min. Dataflow module (2,837 tests): CURRENT 0 failures, SO-min
0 failures, SO 1 failure (`rootMayRenewal`, run 9 → 7). Acyclic baselines: CURRENT and SO-min are equal (`global
cut` run 5, `root MAY` run 9, the other four at the run limit 101); SO: `root MAY` run 7, the rest equal.

**Conductor** (one launch per arm; run 8 times out in every build):

| Launch | Arm | Run 6 s | Run 7 s | b5 kept / rows | b7 kept / rows | Order cost |
| --- | --- | --- | --- | --- | --- | --- |
| native, part 1-3 (3 launches) | CURRENT | 287-361 | 26.9-79.4 | — / 18,882-20,048 | 10,034-10,057 / 43,141-43,159 | — |
| `so-cond-1` (part 3) | SO | 250.0 | 18.3 | 7,445 / 20,169 | 9,142 / 34,622 | 24.8 s |
| `so2-cond-1` | SO (fixed key) | 247.2 | 17.5 | 7,341 / 19,988 | 9,017 / 34,445 | 24.7 s (call 3.3, block 21.4) |
| `min-cond-1` | SO-min, no key cache | 354.1 | 30.1 | 7,378 / 20,462 | 10,185 / 45,369 | 281.6 s CPU (run 6 48.4 s, run 8 226.4 s) |
| `min2-cond-1` | SO-min, record-key cache | 306.9 | 28.6 | 7,368 / 20,441 | 10,226 / 45,527 | 53.1 s CPU (runs 2-7 7.7 s, run 8 45.4 s) |

Conductor, OBSERVED (two SO-min launches; SARIF byte-identical, 7 results): runs 6/7 stay in the native range; SO-min
does not give the SO gain (b7 rows +5% against native, where SO gives −20%). The two SO-min launches differ at b7
(10,185 / 10,226 kept), so Conductor has order sources outside one replay (native also varies: 10,034-10,057). The
record-key cache (`GeneralFirstOrder.entry`, by identity, bounded per thread; it changes no order: `min2-ow-1` has the
same OWASP hand-offs and the same 8,909 routes as `min-ow-1`) cuts the sort time by 5x. Order times are CPU sums over
the worker threads.

**Cost.** SO-min sorts only inside one structure class: OWASP 146,000 sorts of 665,258 records in 0.33 s (0.22 s
with the key cache); Stirling-PDF 246,699 sorts of 897,678 records in 0.96 s (no cache; sums over runs 1-11);
Conductor 53.1 s with the cache, 45.4 s of it in run 8 (17.4 million records), which times out in every build. SO batches: the largest call batch 32 (OWASP) /
122 (Stirling-PDF) results, the largest block batch 137 / 752 results; SO order time 46 ms / 130 ms per launch on
the call side. The memory of the SO batches is not measured; SO-min holds no batch (finding 6).

## F1.34 Why SO closes OWASP and SO-min does not

OWASP b5 of SO (18 origins) and of SO-min (53) differ at 10 owners, all in `BenchmarkTest00996`, `01000` and
`01009`: with SO-min (as with CURRENT in every launch) `$Test#doSomething` keeps the deep starts
`arg(1).String#bytes.*` and `arg(1).String#<string-bytes>.*` with the demand row `ret.MAY`, and the caller keeps
its `var(27)` sqli targets and its ZERO target. SO does not create these deep starts: its global general-first order
puts the cover `arg(1)` actual before the deep actuals at the call, across the structure classes that CURRENT keeps
(entry records before exit views; prefix nodes first). OBSERVED (census); INFERENCE for the exact structure class
(no owner trace for these tests; the `rootMayRenewal` trace of the reviewer shows the same class: an entry record
gives the deep result before the exit view that gives its cover).

The routes that SO loses are exactly these: SO lacks 10 NORMAL and 16 DEMAND routes of `BenchmarkTest01009`
(path-traversal / sqli sinks of `doPost`) that CURRENT sends in **every** launch (`cur-ow-1..3`) and SO-min sends
too. The sink stays reached. So the OWASP end by empty demand at run 7 and the loss of the second routes are one
effect: SO does not send the deep actuals that CURRENT's fixed structure sends.

## F1.35 Route census (serve every route)

Census = for each forward run, each leaf (NORMAL `N` and DEMAND `D`) of each fact at a sink witness, as
`rule@method:statement|layer|leaf` (canonical names). Reached sinks = the `rule@method:statement` parts of the `N`
routes. Compare = set difference per analysis (OWASP: union over the launch; module tests: per test, per analysis,
fixture identity hashes removed).

| Comparison | Analyses | Routes (cmp / ref) | NORMAL lost / gained | DEMAND lost / gained | Reached sinks lost |
| --- | --- | --- | --- | --- | --- |
| dataflow module, SO-min vs CURRENT | 321 / 321 | 1,083 / 1,083 | 0 / 0 | 0 / 0 | 0 |
| dataflow module, SO vs CURRENT | 321 / 321 | 1,082 / 1,083 | 1 / 0 (`rootMayRenewal`: `observe@entry:3 N var(2).Box#f.ANY_TAINT`) | 0 / 0 | 0 |
| OWASP, CURRENT `cur-ow-1` (state 82) vs `cur-ow-3` (53) | 1 / 1 | 8,954 / 8,909 | 0 / 42 | 1 / 4 | 0 |
| OWASP, CURRENT `cur-ow-2` (108) vs `cur-ow-3` (53) | 1 / 1 | 8,975 / 8,909 | 0 / 58 | 1 / 9 | 0 |
| **OWASP, SO-min `min-ow-1` vs CURRENT `cur-ow-3` (53)** | 1 / 1 | **8,909 / 8,909** | **0 / 0** | **0 / 0** | 0 |
| OWASP, SO `so2-ow-1` vs CURRENT `cur-ow-3` (53) | 1 / 1 | 8,883 / 8,909 | 10 / 0 | 16 / 0 | 0 |

VERIFIED:
- CURRENT itself serves a launch-dependent route set. The extra routes of the state-82 and state-108 launches are in
  the site-2 tests whose deep record R_d is in the index before its cover R_s in that launch (`cur-ow-1`: 01117,
  01985 by its state, INFERENCE; and 01988, not traced; `cur-ow-2`: also 01446, 01474). These are the F1 defect: deep results that CURRENT
  sends only when the deep record replays first.
- SO-min serves exactly the routes of the CURRENT launch with the general-first index order (`cur-ow-3`), route
  for route, and on the module fixtures exactly the routes of CURRENT.
- SO drops routes that CURRENT sends in every launch: 1 NORMAL route of `rootMayRenewal`, 26 routes of
  `BenchmarkTest01009`. Reached sinks stay equal everywhere.

Reading for the gate "serve every route": a reference "every route of CURRENT" is not one set, because CURRENT
changes its routes between launches. SO-min passes the gate against the CURRENT launches that apply the cover
first (one CURRENT execution); SO fails the gate in every launch (it drops launch-independent CURRENT routes).

## F1.36 Proofs, part 4

`spec/lean/ApSpec/SortOnly.lean` (builds; axioms: `propext` and `Quot.sound` at most, `decide` vectors none):

| Theorem | Statement | Status |
| --- | --- | --- |
| `key_monotone` (CHANGED) | The leaf key is monotone for the store laws, now with the FlowGroup EXACT rule (EXACT covers EXACT at the same path with a subset exclusion); the key counts the exclusion for every tail | PROVED |
| `leMin_trans`, `leMin_total`, `somin_keeps_structure` (NEW) | For any structure class `st` and any total preorder `le`, the SO-min order (class first, then `le`) is a total preorder, and the sorted rows never go to a lower class: the launch-independent structure of CURRENT stays | PROVED |
| theorem 3 for rows | Exact launch independence of SO-min when the order has no ties between different records | PROVED (theorem 3 `so_post_perm_eq` applies to the row lists) |
| `Vec.so_drops_structural_route` (NEW) | `rootMayRenewal` shape: CURRENT sends the deep result of the entry record and then the cover of the exit view; SO sends only the cover | PROVED (`decide`) |
| Header claim 1 (CHANGED) | "SO is CURRENT by construction" corrected: SO is a permutation of CURRENT's arrival list, not an order that CURRENT produces | text |

Not proved: that the class function of `SortMin` equals the structure of the production trie walk (`PathTrie.around`:
prefix nodes, then descendants) for every trie; it is read from the code. Ties inside a class: two records with
equal conclusion key, equal premise leaf and equal direction (possible only for multi-premise records whose premise
parts differ outside `toPattern`) keep their arrival order.

## F1.37 User decision and WI, part 4

**U7 (NEW, user decision): SO-min or SO.**

| | SO-min (M0-M3) | SO (SO0-SO3) |
| --- | --- | --- |
| Semantics | CURRENT with a canonical order only where CURRENT is launch-dependent; the structure stays | One global general-first order per replay; changes CURRENT's launch-independent structure |
| Routes | Equal to the CURRENT launch with the general-first index order (OWASP, 8,909 routes, 0 differences); equal to CURRENT on all module fixtures (321 analyses) | Drops second routes that CURRENT serves in every launch (`rootMayRenewal` 1, OWASP 26); reached sinks equal |
| Gate "serve every route" | Passes against one CURRENT execution | Fails; needs the relaxation "a reached sink stays reached" (as the user accepted for the MUST-cover rule on 29 November), now for SO |
| OWASP | Launch-independent from b3 (3 of 3, three index orders); run limit 11, state 53 (the smallest CURRENT state) | Ends by empty demand at run 7 (2 of 2 here, 3 of 3 in part 3) |
| Stirling-PDF | Fast form 2 of 2; equal to SO at b4-b11 | Fast form 2 of 2 |
| Conductor | Runs 6/7 307-354 / 28.6-30.1 s (native range); b7 rows +5% against native (2 launches) | Runs 6/7 247 / 17.5 s; b7 rows −20% |
| Module tests | 2,837 / 2,837 (no pin change) | 2,836 / 2,837 (`rootMayRenewal` 9 → 7) |
| Cost | No batch; OWASP 0.2 s, Stirling-PDF 1.0 s, Conductor 53.1 s (45.4 s in the timed-out run 8) | Batches; Conductor 24.7 s |

Recommendation: land **SO-min** as the F1 rule. It removes the launch dependence (F1's defect) and keeps every
route of a CURRENT execution, so it passes the gates without a new relaxation. The OWASP end then needs another
change: the deep actuals that CURRENT's fixed replay structure sends before their covers (§F1.34). That change is
SO's extra effect; with the route criterion relaxed, the user can take it as SO, or as an O1 rule (SA-P of O1 also
ends OWASP at run 7 with the SO hand-offs b5 18 / b6 25, §F1.17; so INFERENCE: it drops the same routes; not
measured).

**WI status.** SO-min: WI (all gates pass; two Conductor launches; the Conductor b7 +5% is an open point). SO: WI only if the user extends the route
relaxation to it (U7). T1 (rule 10, the fixed index order) stays the comparison only: SO-min gives the same OWASP
state as T1 and also fixes the trie child order and the views.

**Effect on O1.** The part-3 statement "O1 closes with the F1 rule" holds for SO, not for SO-min. With SO-min, the
OWASP loop demand stays to run 11 (state 53); O1 must close it on its own (or by U7 = SO).

## F1.38 Blind spots and open questions, part 4

Blind spots:
- Conductor: two SO-min launches, one SO launch; the b7 rise of SO-min (+5%) is not explained.
- The route census sees routes only at sink witnesses of forward runs; a route that changes before the sink but
  ends in the same leaf is not seen. Trace-phase routes are not counted.
- The exact structure class that gives the deep starts in `BenchmarkTest00996/01000/01009` is inferred (§F1.34).
- Launch-dependent orders outside a replay stay (b2 static-base origins on OWASP; b2/b3 owners on Stirling-PDF;
  the b4/b6 non-comparable row choice of part 3).
- The memory of SO batches is not measured.

Open questions for the user:
- U7 (new). SO-min (recommended: keeps routes; OWASP does not close) or SO (closes OWASP; drops second routes to
  reached sinks).
- U4 (updated). If U7 = SO-min: is the OWASP end an O1 goal (SA-P of O1, or the SO cross-class order as an O1 rule)?
- U6 (updated). The `rootMayRenewal` pin change (run 9 → 7) applies only to SO.

## F1.39 Branches and data, part 4

| Branch | Commit | Content |
| --- | --- | --- |
| `proto/f1-somin-20261201` | `ada5b7bb0` | SO key fixes (`GeneralFirstOrder.kt`: full accessor identity, EXACT exclusion, cached texts, one instance per thread), SO-min (`SortMin.kt`, `-Dorg.opentaint.bidi.protoSortMin=true`), route census (`SinkRouteCensus.kt`, `-Dorg.opentaint.bidi.sinkRouteCensus=true`), batch counters; Lean `SortOnly.lean` part 4 |

Launches: `f1/runs/{min-ow-1..3, min2-ow-1, so2-ow-1..2, cur-ow-1..3, min-st-1..2, so2-st-1..2, so2-cond-1,
min-cond-1, min2-cond-1}` (`min2-*`: with the record-key cache);
suites `f1/unit-suite-p4-{cur,so,min}`, `f1/rule-suite-p4-{so,min}`; routes `f1/routes/`; queue scripts
`queueN-inner.sh`, `queueO-inner.sh`, `queueP-inner.sh`; scripts `routes_p4.py`. JFR files deleted after analysis. Worktree `wt-f1h`
removed.
