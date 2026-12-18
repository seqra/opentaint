# Next iteration: proposals after the summary application landing

Status: PROPOSAL, 18 December 2026. Input: the measurement of the
summary application landing (PJ, PR, K8, RR1) and of Part V
([report](../reports/bidirectional-summary-application-landing-20261217.md)).
Parent proposal:
[bidirectional-next-iteration-anykinds-20261208.md](bidirectional-next-iteration-anykinds-20261208.md).

> The landing changed no confirmed result. OWASP ends by empty demand
> in forward run 7, as before. Conductor became faster in runs 2-5 and
> now reaches backward run 6, but it still ends at the time limit.
> Stirling-PDF became worse: in most launches, forward run 7 stalls in
> the regex loop of `EmlProcessingUtils#decodeMimeHeader` (KI1) until
> the time limit. ThingsBoard runs out of memory in run 1, as before (15
> false negatives). This document ranks the next changes by expected
> impact. It prefers algorithmic changes.

Data: `C` = `/drive-testcomp/opentaint-go-rules/sapp-landing-20261217`
(`C/ki1/README.md`, `C/analysis/perf/hotspots.md`,
`C/analysis/heap/heap-thingsboard.md`).

The gate for every item:

- The confirmed and provisional results are identical to the final
  commit `e0d20fe02` on OWASP, Conductor and Stirling-PDF (Stirling-PDF:
  36 when the launch ends at the run limit). An item that changes a
  result stops and goes to the user.
- All suites are green: the dataflow and jvm modules, the root analysis
  tests (the 18 known failures only), the rule suite in bidirectional
  mode, and Lean.
- Paired launches against `e0d20fe02` under one machine state.
  Stirling-PDF needs at least 3 launches per build, because the KI1 stall
  depends on the arrival order.
- No flag, switch or counter in the landed code. Diagnostics stay on
  proto branches.

## 0. Ranking

| Rank | Item | What | Kind | Target | Evidence | Expected effect |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Q1 | The loop must not observe its own repeat port (KI1) | algorithmic; spec round + Lean | Stirling-PDF F7 stall (5 of 6 launches); INFERENCE: Conductor B6 | each word that the restriction keeps differs from its cut only in the repeat starts of the same loop; the enclosing results never differ (unit counters, F5-F11) | ends KI1 in every order; Stirling-PDF back to the run limit (36 results); can stop the Conductor B6 growth |
| 2 | Q2 | Focused lane canonicalization in `TaintGroup.addAll` | algorithmic; built on a proto branch | Stirling-PDF B6 (455-510 s in both builds); KI1 step cost; Conductor B4 | 0 differences in 7.4 M shadow checks; Stirling-PDF B6 564 → 77 s, the same SARIF | Stirling-PDF B6 about 7 times faster; Conductor B4 −10 %; each KI1 step 2-3 times cheaper |
| 3 | Q3 | A run-wide memo of the loop restriction probe and of the cut observations | algorithmic | Conductor B4 and B6 | 98-99 % of the probes and cut observations repeat a context in the run | most of the 21-33 % probe share of Conductor B4/B6 (INFERENCE) |
| 4 | Q4 | The same focus for `FlowGroup.addAll` | algorithmic | Stirling-PDF B8, B10 (the late-run slowdown of the final commit) | 56-61 % of B8 and B10 is the `FlowGroup.addAll` chain; B8 / B10 take 47.7 / 92.2 s (parent 34.1 / 64.9 s); the chain is about 27 s of the extra 51 s | B10 about 40-60 s, B8 about 30 s (INFERENCE) |
| 5 | Q5 | ThingsBoard run-1 memory: one store set per loop method; release complete subgoals; one copy of each published summary; representation changes | algorithmic + representation | ThingsBoard OOM in run 1 (15 false negatives) | the wall is 4.3 M events; run 1 needs 7.9-9.9 M; 1,450 engine bytes per event | together 3.5-4.4 GB (INFERENCE): enough to end run 1; no one part is enough |
| 6 | Q6 | Count the path length once: `fitsBudget` and the order of the guards | technical | Conductor all restricted runs | `fitsBudget` 6-12 % of Conductor B4-B6, 92.6 % self time, up to 5 counts per admission; 95 % of `pjApplies` | 5-10 % of Conductor B4-B6 |
| 7 | Q7 | Run 1 and barrier 1: `IntDisjointSets.allElements`, the roots scan, `mayInputs` | technical | OWASP run 1 (CI), all barriers | `allElements` 6.5 % of OWASP run 1 (about 8 s), 12.3 % of Stirling-PDF run 1; roots scan 50-64 % of barrier 1 (2-3 s) | OWASP about −10 s of 188 s |
| 8 | Q8 | G1 concurrent marking in Conductor | tuning | Conductor B4-B6 | about 50 % of the process CPU is G1 marking; 104 cycles in B6 | CPU for the other launches on the shared machine; no change of the single-worker stall |
| 9 | Q9 | Cleanup after Part V | cleanup | tests and code | 148 disabled tests; 64 tests that JUnit does not see; 5 leftover items | test coverage of the production mode |

Q1 is first because it is the only item that removes the growth that
stalls Stirling-PDF, and the user planned KI1 as the next core issue
(spec §8.1). Q2 does not need a spec rule change (it keeps every lane),
is built, and is exact in 7.4 M checks. Thus Q2 can land while Q1 is in
its spec round. Q1 then has a cheaper base to measure on.

Status of the items of the parent proposal:

| Parent item | Status |
| --- | --- |
| K7 (the EA1 start in F7) | done: PJ replaces EA1 (this landing); Conductor barriers 3-4 are 28-50 % smaller |
| K6 (the cleaner-kind lane, Stirling-PDF B6) | open: B6 is equal in both builds; Q2 removes its cost |
| K1 (TAINT admission without the whole lane) | Q2 is its part 2, now built and measured |
| K3 (Conductor run 6) | partly: the landing reaches B6; B6 is now the loop restriction (Q1, Q3) |
| L1 (loop observation memo) | Q3, with counts |
| A1 (IA4-meet) | void: EA1 and IA are gone |
| T1-T3 (ThingsBoard) | Q5, with a new census |
| K4 (guard costs) | Q6: the `ea1`/`aboveImage` guards are gone; `fitsBudget` stays |
| K5 (OWASP run-1 demand edges) | open, unchanged: run 1 did not change |
| R1, E1, C1, N10, G1 | Q6, Q7, Q8 |

## Q1. The loop must not observe its own repeat port (KI1)

**Current behavior.** The loop output restriction
(`LoopOutputRestriction.restrictScalar`) gets a raw word at the loop
boundary. It computes a baseline observation, then tries the prefix
cuts of the word from the shortest. A cut is good when its observation
is equal to the baseline. The observation has three families: the
enclosing results (the data and the targets at the loop exit), the
adjacent starts, and the repeat starts (the starts that the loop admits
at its own repeat port for the next iteration). If each cut changes the
observation, the restriction keeps the raw word.

In `decodeMimeHeader` (and in the unit model `StallRegexLoopTest.jAnyReal`)
each kept word differs from its cut only in the repeat family: the cut
admits the same repeat starts minus one N start. The enclosing results
and the adjacent starts never differ (9,212 N cases at unit F11, all in
the repeat family). The kept word gives that N start, the start gives a
longer word in the next iteration, and only the field limit stops it.
The kept words grow ×3.4 per forward run; Stirling-PDF F7 reaches more
than 133,000 leaves and stops at the time limit.

**New behavior (K1-a, first choice).** The repeat starts are an internal
state of the loop, not an observation. A cut is good when the loop,
started from the cut and run to its fixpoint, gives the same enclosing
results and the same adjacent starts as the loop started from the raw
word. The restriction compares the two at the loop fixpoint, not at the
next iteration.

**Why it helps.** The words that the restriction keeps today differ
only in the repeat family. With K1-a they are cut. Then the loop stops
at the depth of its demand, not at the field limit. The growth source of
KI1 goes in every arrival order.

**What it must keep.** Every source/sink pair. The risk is in N: a cut
turns an N word into a D value, so a later iteration must still confirm
each report that the raw word confirms. K1-a keeps this by its
definition (the same enclosing results at the fixpoint). Its cost is a
loop fixpoint per trial; Q3 makes the trials cheaper.

**Alternative (K1-b, second choice).** At the repeat port, admit the N
start of a cut word as one STAR start at the cut position. It covers the
longer words. It changes the start form in N and can change confirmed
results, so it needs a proof that the STAR start confirms only what the
EXACT words confirm. The LB1 review (17 Dec) showed that a start-form
change at the boundary can hide the trigger and not fix the growth.

**Plan.**
1. Census (proto branch): a run-local trace of the first EXACT offer per
   lane in one stalling and one completing Stirling-PDF launch, to
   confirm the arrival-order cause. A scoped Conductor run (one entry
   point, one rule) with the reason counters of
   `proto/sapp-ki1-why-20261218`, to check if the B6 words of
   `ParametersUtils#replace` have the same repeat-family reason.
2. Spec round: K1-a as a rule of the restriction. Lean model: one loop,
   one repeat port, a word that grows by one field per iteration, a sink
   after the loop. Theorem: "cut accepted ⇒ the same reports".
3. Unit: `StallRegexLoopTest.jAnyReal` and `jBaseReal` reach the sink,
   and the kept counts per forward run stop growing.
4. Gate: Stirling-PDF ×3 per build, Conductor, OWASP, the suites.

**Expected effect.** INFERENCE: Stirling-PDF ends at the run limit in
every launch (about 650-700 s, or less with Q2), with 36 results. If the
Conductor B6 words have the same reason, B6 stops growing and the
launch can reach later runs.

## Q2. Focused lane canonicalization in `TaintGroup.addAll`

**Current behavior.** `TaintGroup.addAll` merges a packet into its lane.
Then `canonicalize` runs on the whole lane until nothing changes: the
self-compaction `subtract(T, T)` of each `[any]` and `[any-taint]` tree,
and the subsumption of each tree against every other tree. Each
`subtract` makes a new memo map, and the memo keys share hashes. So one
packet costs time in proportion to the whole lane, and a lane that grows
by small packets costs O(n²). Stirling-PDF B6: 6.13 M calls on lanes of
up to 25,210 nodes; a packet has 5.9 nodes on average.

**New behavior.** Use the invariant of the lane: between two calls, the
stored lane is a fixpoint of `canonicalize`. After the merge, only the
coordinates of the packet can be new. So the compaction and the
subsumption visit only the nodes on the paths of the packet (the
focus). Below a packet node with an `[any]` or `[any-taint]` leaf, the
focus is the full subtree. When a rule step changes the list
(`mergeEqualHeaders`, `kindJoin`, `mergeSpanExclusions`, `fillMustHole`),
the focus becomes the full lane for the rest of the call. Code:
`TrieOps.subtractFocused` and `canonicalize(list, focus)` on
`proto/sapp-ki1-l1-20261218` (`d8b5a48d4`).

**Why it helps.** A call costs O(packet nodes × trees), not O(lane
nodes). A better hash of the memo key alone is not enough: in the final
F7 stall the tree-bin lookups are only 2 % of the samples, and the cost
is the number of memo lookups of the whole-lane compaction.

**What it must keep.** The same lane after each call. It changes no rule
of the spec. Evidence: a shadow mode that runs both forms on each call
and compares the trees: 0 differences in 6,247,281 checks on Stirling-PDF
runs 1-6 and 1,165,908 checks in the dataflow suite (3,150 tests) and the
jvm suite (474 tests).

**Measured (proto branch).** Stirling-PDF B6 564.1 → 76.6 s (lane time
521.4 → 50.3 s for the same 6.13 M calls); the launch ends at the run
limit with 33 + 3 results, the SARIF of the parent. Conductor B4 280 →
251 s. Unit: `jAnyReal` run 6 lane time 11.5 → 2.9 s.

**Plan.** (1) Spec obligation: invariant F of `TaintGroup` (the stored
lane is a fixpoint between calls, also after `restoreCurrent`) and the
lemma "under F, a call without a rule step changes only the focus
coordinates" (Lean, the pattern of `final_pass_noop` / `addAllImpl_eq`
of `FlowGroup`). (2) Keep the shadow comparison as a test-only assertion
in the dataflow suite. (3) The gate.

**Expected effect.** Stirling-PDF B6 about 7 times faster in every
launch. It does not stop the KI1 growth: the stalled F7 becomes 2-3
times cheaper per step, but the growth is ×3.4 per forward run.

## Q3. A run-wide memo of the loop restriction probe and observations

**Current behavior.** For each trial cut, `restrictScalar` runs the
admission probe (C2 against the frozen adjacent and repeat demand) and a
full observation of the completed cut. The C2 cache of the probe
(`LoopQueryScratch`) keeps at most 32 entries and is cleared at the end
of each work quantum of the owner. In Conductor B4, the probe runs 9.68 M
times for 78,646 distinct contexts, and the cut observation 7.68 M
times for 73,777 contexts (98-99 % repeats; Stirling-PDF B6 98 %).

**New behavior.**
- OM-a: keep the C2 admission answers of the probe for the whole run,
  with the key that `LoopQueryScratch` uses now (the demand view, the
  policy, the packet). The probe compares the answer with the expected
  descriptors on each call, so the descriptors stay out of the key.
- OM-b: keep the observation of a cut, keyed by the context and by a
  version of the saved rows and targets of the loop owner. Each write to
  the saved rows and targets changes the version.

**Why it helps.** The same answer is computed again 50-130 times per
context today.

**What it must keep.** The same restriction answers. OM-a is exact only
if the demand view of the probe does not change in a run (it is the
hand-off of the last run); check this in the code first. OM-b is exact if
each write changes the version. Check: a shadow mode that computes both
and compares them, then the gate. Memory: the key count is small, but
the gate reads the heap after GC.

**Expected effect.** INFERENCE: most of the 21-33 % probe share of
Conductor B4 and B6; OM-b removes part of the 49-56 % observation share
only if the version changes less often than the contexts repeat. It does
not change the count of words (Q1 does that).

## Q4. The same focus for `FlowGroup.addAll`

**Current behavior.** `FlowGroup` already keeps invariant F and skips
clean rows. But a dirty row is the whole merged tree: `compactPacket`
walks every leaf position of it, `subtractSubsumed` walks all of it, and
`kindJoin` takes `minusNode` over the full trees of every pair of
`[any]` rows. Stirling-PDF B10 (final launch): `FlowGroup.addAll` 62.6 %
(`insert` 25.1 %, `canonicalize` 31.8 %, `kindJoin` 13.4 %).

**New behavior.** Under F, a clean pair has no common leaf, so
`kindJoin` needs only the pairs with a dirty row and only the new part of
that row. The compaction and the subsumption need only the focus of the
new part, as in Q2.

**Why it helps / what it must keep.** As Q2: the cost per call follows
the packet, not the row; the same `FlowGroup` lists (shadow mode, then
the gate).

**Expected effect.** At most the 62.6 % share of B10. INFERENCE: B10
92 → 40-60 s, B8 a part of 48 s.

## Q5. ThingsBoard run-1 memory

**Current behavior.** Run 1 stores every result that it computes and
keeps it until the run-1 barrier. At the heap wall (12 GB): engine state
6.26 GB, 1,450 bytes per event, 4.3 M events. Owners: loop runtimes
1.59 GB (935 of 1,276 loop actors are still active), caller inputs
1.79 GB, point edges 1.00 GB (a duplicate gate only; no production read),
publication indexes 0.71 GB. The second and later actors of a method
(context sensitivity) hold 1.47 GB. Earlier 16 GB runs needed 7.9-9.9 M
events to end run 1, so run 1 needs a cut of 2.8-3.5 GB.

**New behavior** (each part is algorithmic or a representation change;
none changes a rule):
- Q5a. One store set per loop method, not one per loop block (or derive
  the block exports at the barrier). 1.0-1.25 GB.
- Q5b. At the completion of an actor, release its working state: point
  edges, point resumes, local services, queues, and the caller-input
  slots of complete pairs. Keep the summaries, the targets and the
  captures. 0.75-0.80 GB. The premise-level form (release the point rows
  of a premise that can get no new delta) also works in active actors.
- Q5c. Store each published summary once (the actor summaries and
  `PublicationIndex.backed`). Up to 0.34 GB.
- Q5d. Representation: compact caller families (0.74 GB), intern small
  keys (`GroupKey` 0.20 GB of 0.44 GB), store a target row once
  (0.43 GB), share tries and mark sets (0.35 GB), make the replacement
  indexes on first use (0.30 GB). 1.5-2.0 GB net.

**Why it helps.** Q5a removes the per-block copies of the loop state. Q5b
and Q5c remove state that production does not read again. Q5d makes
each stored row smaller.

**What it must keep.** The same rows at each barrier, so the same
hand-offs and results. Check: the heap census at the wall, the events at
the wall, and the gate on all four projects.

**Expected effect.** Q5a + Q5b: wall at about 5.9-6.4 M events; with Q5c
6.4-7.0 M. With Q5d: a cut of 3.5-4.4 GB, enough for 7.9-9.9 M events
(INFERENCE: if run 1 still needs the same number of events). Then
ThingsBoard reaches run 2 and the 15 baseline results can come back.
Q5e (share the context-free state of a method across its contexts, up to
1.47 GB) can change results: decision D-2.

## Q6. Count the path length once

**Current behavior.** `RestrictedInitialPolicy.fitsBudget` counts the
counted accessors of a boxed path on each call
(`ap/RestrictedInitialPolicy.kt:175`). One admission calls it up to 5
times for the same patterns (`emit`, `legalInitial`, `canEmitInitial`,
`pjApplies`). `pjApplies` calls `fitsBudget(d)` and `fitsBudget(actual)`
before its cheap tail, size and prefix tests.

**New behavior.** Keep the counted length with the interned pattern (or
the `PathFact`), so each check is a compare. In `pjApplies`, run the
tail, size and prefix tests first.

**Why it helps.** `fitsBudget` is 6-12 % of Conductor B4-B6 with 92.6 %
self time, and about 95 % of `pjApplies`.

**What it must keep.** The same budget answers (a pure function of the
pattern). **Expected effect:** 5-10 % of Conductor B4-B6.

## Q7. Run 1 and barrier 1

- `IntDisjointSets.allElements` copies all keys and values of the parent
  map into a new set for each `equals`, `removeAll` and one-set
  iteration. New: compare and iterate the parent map directly; keep the
  element set as a field. Effect: 6.5 % of OWASP run 1 (about 8 s of
  125 s; OWASP is the CI project) and 12.3 % of Stirling-PDF run 1.
- `ReportBuilder.prepare` tests `actor.key !in config.roots` on a list
  (`driver/Report.kt:38`). New: a hash set of the roots in `RunConfig`.
  Effect: 2-3 s per launch (50-64 % of barrier 1).
- `ApOps.mayInputs` walks all leaves below the premise and then drops
  most of them. New: walk only the spine above the premise; in
  `projectedParts`, check the `pjLinks` key before the MAY facts are
  built. Effect: about 1 % of a run.

All three keep the same values (pure functions).

## Q8. G1 concurrent marking in Conductor

**Current behavior.** In Conductor B4-B6, about 5 GB stays live, above
the start threshold of G1 marking. G1 runs a concurrent mark cycle every
5-6 s (104 cycles in B6); the mixed pauses free little. About 50 % of the
process CPU is outside Java (868 CPU s in B6).

**New behavior.** Set the marking threshold above the stable live set
(`-XX:InitiatingHeapOccupancyPercent`, or no adaptive IHOP) in the
harness configuration, or cut the 1.7-2.4 GB/s of short-lived allocation
in the loop restriction and the replay (Q3 does part of this).

**Expected effect.** CPU for the other work on the shared machine. It
does not change the single-worker stall. Measure the run time and the
CPU outside Java, paired.

## Q9. Cleanup after Part V

- Decision D-1 on the 148 disabled tests (report §1.4).
- 64 `@Test` functions in the dataflow tests that JUnit does not see (an
  expression body that returns a value). Give each the `Unit` type, run
  it, and treat a failure as a test to re-pin or delete (decision of the
  user per test).
- `EngineAlgebra.applyEdge`, `MethodServices.sourcePredicate` and
  `sourcePredicateAt` have no main caller: move them to `testFixtures`
  or delete them with their tests.
- `MarkMode` has one value: remove the type and the mode parameters of
  `runtimeAtom` and `runtimeFact`.
- `scripts/demand_experiments/run101/owasp.py` passes the removed
  property `opentaint.bidi.run1MarkMode`.

## Decisions for the user

- **D-1.** The 148 tests that Part V disables (133 GROUP pins, 2
  RUN_INDEX pins, 13 non-production paths): (a) re-pin them to the
  production values, (b) delete them, or (c) keep them disabled.
  Recommendation: (a) for the 133 GROUP tests whose FULL message shows a
  plain value change (for example DEMAND → NORMAL), after a review of the
  new values; (b) for the 15 others, which test paths that production
  never runs.
- **D-2.** Q5e (share the context-free state of a method across its
  contexts): it can lose precision. Only with an explicit go.
- **D-3.** Publish the reached entries of the latest committed run also
  at a TIMEOUT end? Today `ReportBuilder.build` adds them only at a
  RUN_LIMIT end, so a stalled Stirling-PDF launch loses the 3 provisional
  results of the parent. This changes the reported results, so it is
  not proposed here; Q1 removes the stall instead.
- **D-4.** Order: Q2 first (built and exact), with the Q1 spec round in
  parallel? Recommendation: yes.

## Not proposed

- LB1 (a D EXACT start at a loop boundary becomes STAR): it hides the
  KI1 trigger and does not bound the loop (spec §8.1).
- A scope switch for the loop restriction: rejected as a hack in earlier
  rounds; Q1 changes the rule instead.
- A larger heap for ThingsBoard: it does not change the cause (§Q5).
