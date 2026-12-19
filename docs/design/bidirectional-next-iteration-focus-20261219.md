# Next iteration: proposals after the focused canonicalization landing

Status: PROPOSAL, 19 December 2026. Input: the measurement of the focused canonicalization landing (Q2, Q4)
([report](../reports/bidirectional-focused-canonicalization-landing-20261219.md)). Parent proposal:
[bidirectional-next-iteration-sapp-20261218.md](bidirectional-next-iteration-sapp-20261218.md).

> The landing changed no result. It removed most of the lane and list canonicalization work: Stirling-PDF backward
> run 6 is 6.3 times faster, and backward runs 8 and 10 do 13-15 % less work. The four large problems stay, and the
> landing does not touch them: ThingsBoard runs out of memory in run 1 (15 false negatives); Conductor ends at the
> time limit in the loop output restriction; Stirling-PDF forward run 7 grows for minutes (KI1) in some arrival
> orders (2 of 3 landed launches);
> and OWASP run 1, the largest part of the CI analysis, runs on one core. This document ranks the next changes by
> expected impact. It prefers algorithmic changes (avoid the work) over technical changes (make the work cheaper).

Data: `C` = `/drive-testcomp/opentaint-go-rules/focus-landing-20261219` (`C/analysis/perf/hotspots.md`,
`C/analysis/heap/heap-thingsboard.md`, `C/g5`). Labels: MEASURED (this campaign), CODE (read in the code at
`d0f518c6e`), INFERENCE (not measured; the check is given).

The gate for every item:

- The confirmed and provisional results are identical to `d0f518c6e` on OWASP (2,633), Conductor (7) and
  Stirling-PDF (36 at a run-limit end). An item that changes a result stops and goes to the user.
- All suites are green: the dataflow and jvm modules, the root analysis tests (the 18 known failures only), the
  rule suite in bidirectional mode, and Lean where a spec changes.
- Paired launches against `d0f518c6e` under one machine state, and the work measure (allocated bytes per run,
  `C/analysis/perf/hotspots.md` §0) where the load differs. Stirling-PDF needs at least 3 launches per build (KI1
  depends on the arrival order).
- No flag, switch or counter in the landed code. Diagnostics stay on proto branches.

## 0. Ranking

The rank is by the expected impact on the four large problems. Results come first (false negatives, unstable
results), then the time of the CI project, then the time of the other projects. Where two items have about the
same impact, the algorithmic item comes first.

| Rank | Item | Kind | Problem | Expected effect | Ready? |
| --- | --- | --- | --- | --- | --- |
| 1 | P1. Run-1 memory: release and do not store rows that no one reads | algorithmic | ThingsBoard OOM in run 1, 15 false negatives | 1.65-3.0 GB of the 6.27 GB engine state; wall 4.4 M → 5.9-8.4 M events (INFERENCE) | Q5b, Q5c: yes; Q5f: census first; Q5a: design |
| 2 | P2. KI1: the F7 growth | algorithmic, design round | Stirling-PDF: in 2 of 3 landed launches F7 grows for minutes; 3 provisional results lost | F7 4.8-10.5 s in every order (target) | no: design round |
| 3 | P3. Run-wide memo of the loop restriction | algorithmic | Conductor: time limit in B6; 67-76 % of B4/B6 | B4 about −40 to −60 % (INFERENCE) | yes, after a code check (OM-a) |
| 4 | P4. Run-1 parallelism: class units and the rule-resolver lock | scheduling | OWASP run 1 on 0.9 of 10 cores; Stirling and Conductor on 2.3-2.5 | OWASP 287 → 130-170 s (INFERENCE) | yes, with an order check |
| 5 | P5. Group calls: no-change test and the new part from the deltas | algorithmic | the rest of the group work after Q2/Q4 | Stirling B8/B10 −20 to −25 %, B6 −14 % (INFERENCE) | yes |
| 6 | P6. Rule-form building: build each form once | algorithmic | 45-74 % of run 1 of every project | up to 45 % of OWASP run 1 (INFERENCE: census first) | census first |
| 7 | P7. Technical fixes | technical | small hot spots | 1-10 % per run | yes |
| 8 | P8. Cleanup and open decisions | — | — | — | — |

Suggested order of work: P1 (Q5b, Q5c, then the Q5f census) and P3 can start at once, in parallel, because they
touch different code (run-1 storage; the loop restriction). P2 is a design round with a census on a proto branch.
P4 is a small change, but its order risk needs paired launches; it can go with P6. P5 and P7 can follow.

## P1. Run-1 memory (ThingsBoard)

**Current behavior.** MEASURED (`C/analysis/heap/heap-thingsboard.md`): run 1 keeps every row until one release
point at the run-1 barrier (`RunManager.prepareJoined` calls `freeze` for each actor). At the heap wall (12 GB):
4.37 M events, engine state 6.27 GB, 1,436 B per event, 367 B per stored row. 91 % of the 17.08 M rows are DEMAND
rows (85 % TAINT DEMAND). Owners: actors 3.59 GB (loop runtimes 1.59 GB), caller inputs 1.82 GB, point edges
1.00 GB, publication indexes 0.75 GB. The landing did not change this (the same wall, the same owners). Earlier
16 GB runs needed 7.9-9.9 M events to end run 1 (INFERENCE that this still holds), so run 1 needs a cut of
2.8-3.5 GB.

**New behavior.** Four parts, ranked by the bytes that they target. None changes a rule.

| Part | Current | New | Bytes at the wall | Wall after the part |
| --- | --- | --- | --- | --- |
| Q5a. One store set per loop method | each loop block has its own full set of stores | one set per loop method, or the block exports are made at the barrier | 1.0-1.25 GB (INFERENCE from measured parts) | 5.2-5.5 M events |
| Q5b. Release complete actors | a complete actor keeps its point edges, resumes, local services, queues and caller-input slots until the barrier | drop them at completion; keep the summaries, the targets, the captures and the inputs that the static binding at the barrier reads | 0.69-0.74 GB, or 0.47-0.49 GB if each static reader counts as open (MEASURED) | about 4.9 M |
| Q5f (new). Duplicate gate only at join statements | a stored point row for the output of each statement and premise (14.75 M rows); production calls only `addAll` and `addDiagonal` on them and reads no row: they are a duplicate gate only | keep gate rows only at join statements (each loop head is one) and at exits | volume 0.997 GB (0.71 GB outside Q5b); the saving is not measured | at most 5.2 M |
| Q5c. Store each published summary once | `PublicationIndex.backed` repeats rows that the actor summaries hold | read them from the actor summaries | at most 0.34 GB | at most 4.6 M |

Q5d (representation) stays as in the parent proposal: compact caller families, intern small keys, store a target
row once, share tries and mark sets, make replacement indexes on first use: 1.5-2.0 GB net (INFERENCE).

**Why it helps.** Q5b and Q5c remove state that production does not read again. Q5a removes the per-block copies of
the loop state. Q5f stores a gate row only where a duplicate can come from two paths. A statement with one
predecessor gets its rows from that predecessor, and every cycle still passes a join statement (the loop head),
so the gate still stops each cycle.

**What it must keep.** The same rows at each barrier, so the same hand-offs and results. Q5f can repeat work: a
statement can map two different input rows to the same output row, and without a gate the successor processes that
output twice. The census of Q5f must count (1) the share of point rows at statements with one predecessor and (2)
the duplicate rate at those statements (how often `addAll` finds the row already present). Q5f is useful only if
(1) is large and (2) is small.

**Expected effect.** INFERENCE: Q5a + Q5b give 1.65-1.95 GB and a wall at 5.9-6.3 M events. All four parts at their
upper ends give about 3.0 GB and 8.4 M events. To reach 9.9 M events, Q5d is also necessary. Then ThingsBoard can
reach run 2, and the 15 baseline results can come back. Time is the next limit: at the speed of this campaign
(4.37 M events in 441.6 s, 9.9 k events/s at load 24) run 1 needs 800-1,000 s for 7.9-9.9 M events, near the
1,080 s limit; at the speed of 18 Dec (17.1 k events/s) 460-580 s. Thus P4 and
P6 also matter for ThingsBoard (its run 1 uses 2.5 of 10 worker cores; form building is 49 % of run 1).

**Check.** The heap census at the wall (the same MAT method); the events at the wall; the gate on all four
projects. Memory gates run solo.

## P2. KI1: the F7 growth (Stirling-PDF)

**Current behavior.** MEASURED: in some arrival orders, forward run 7 (F7) of Stirling-PDF grows for minutes. Normal
F7: 4.8-10.5 s, 8-9 GB. Landed launches (3):

- Launch 1: normal F7; the launch reaches the run limit with 36 results.
- Launch 2: F7 makes 5,705 events in the first 10 s, then +0 events for 15 min (1,454 GB); the time limit stops it.
- Launch 3: F7 completes after 526 s (869 GB). Its extra rows make B8 2.4 times larger (167.7 against 70.8 GB) and
  B9 36 times larger (456.8 GB); the time limit stops B9.

Thus the growth is finite in some orders and larger than 1,454 GB in others. Launches 2 and 3 report 33 results,
not 36: the 3 provisional results are published only at a run-limit end.

- Frequency: landed 2 of 3 (5 of 7 with the four G5 launches that run the plain landed code to run 8); the parent
  2 of 3 on 18 Dec and 0 of 1 on 19 Dec; the G5 full-shadow launches 3 of 3 (the shadow changes the timing).
- MEASURED (25 launches of both builds): every F7 that ends in seconds has 4.2-4.4 GB of work in F5; every launch
  with 7.1-8.5 GB in F5 has a slow F7 (5 of them complete it after 7-9 min). A low F5 does not guarantee a fast F7
  (2 launches with 4.26-4.27 GB stalled). So the F5 order is one cause, not the only one. B4 does not show it.
- Q2 and Q4 do not change it (spec §2.9: Q2 makes each KI1 step 2-3 times cheaper but does not stop the growth).
- MEASURED (async profiles of launch 3): in F7 and in B9, `replaySaved` is 64-67 % of the samples and the loop
  output restriction 57-62 % (`LoopConsumerObservation.observe` 49-53 %).

The facts of the spec round (`spec/next-iteration-q1-q2-q4.md` §2.7-§2.9):

- K1-a ("the loop must not observe its own repeat port") is REFUTED (CEX-1, CEX-2). Its best form V2 needs a new
  condition (S1); the engine form V2R is not proved and keeps the jBaseReal words. No Q1 rule was selected.
- The order split shows first in F5. In the completing order the loop offers no EXACT leaf in F5 (fresh premises
  `arg(0).ANY_TAINT(*)`). In the stalling order F5 has 1,365 distinct EXACT N leaves (premises
  `arg(0).EXACT(T91)`). INFERENCE: a covering value arrives under another premise, so it does not cover the EXACT
  words.
- The trigger cell is C2: an `[any]` entry exactly one field above an EXACT N word gives a word-specific EXACT N
  start (`RestrictedInitialPolicy.kt:44-48`).

**New behavior.** A design round, not a rule. Its parts:

1. The census of D-Q1 (b) on a proto branch: for the kept N words of the jAnyReal and jBaseReal fixtures and of
   Stirling-PDF F5/F7, log the exits of each extra N start, the AL image tail of each, and whether
   `ExtObs(x, N) = ExtObs(x, D)`.
2. Make both orders reproducible on a proto branch (a fixed arrival order at the loop lanes of the F5 method), so
   the census and each candidate can be run in the stalling order on purpose. Today the order comes by chance. A
   high F5 work (7.1-8.5 GB, against 4.2-4.4 GB) shows the stalling order at the F5 barrier, 2-3 min after the
   start, so a proto launch can be classified there. Also find the second cause: 2 launches with a low F5 stalled.
3. The F5 order split (D-Q1 (c)): find why the covering `ANY_TAINT` value and the EXACT words arrive under
   different premises, and whether the cover can be order-independent inside SA. A cover outside SA can lose a
   pair (feedback of 7 Dec), so the candidate must be an SA rule or a change of the start form at C2.
4. A Lean model at the start level for the selected candidate, then the soundness proof, then the engine.

**Why it helps.** A run that stops making progress loses results and time. A rule that makes F5 the same in both
orders removes the cause, not the symptom (LB1 was rejected because it hid the trigger).

**What it must keep.** Every source/sink pair; no confirmed result becomes provisional (spec §2.8 items 1-4).

**Expected effect.** Target: F7 at 4.8-10.5 s in every order, and 36 results in every launch. Until then, P3 makes
each KI1 step cheaper (most of the KI1 work is in the loop output restriction), so a finite growth as in launch 3
ends sooner (INFERENCE), and the decision D-3 below can keep the 3 provisional results of a stalled launch.

## P3. Run-wide memo of the loop restriction (Conductor)

**Current behavior.** MEASURED: the loop output restriction is 67.2 % of Conductor B4 (about 340 worker CPU s) and
75.8 % of B6 (the run that ends at the time limit). In it, the observation is 43-64 % and the trial cut 41-43 %;
`FrozenDemandTrie` and `DemandStore.initials` are 14-20 %. CODE: the C2 cache of the admission probe
(`LoopQueryScratch`) keeps at most 32 entries and is cleared at the end of each work quantum of the owner
(`engine/LoopQueryScratch.kt:36,47,51`). MEASURED on 18 Dec: in Conductor B4 the probe runs 9.68 M times for 78,646
distinct contexts and the cut observation 7.68 M times for 73,777 contexts (98-99 % repeats; Stirling-PDF B6 98 %).
The landing did not change this: Conductor runs 1-4 do the same work as the paired parent (B4 +2-4 %) and take the
same time (B4 295.3 s against 297.0 s).

**New behavior.**

- OM-a: keep the C2 admission answers of the probe for the whole run, with the key that `LoopQueryScratch` uses
  now (the demand view, the policy, the packet). The probe compares the answer with the expected descriptors on
  each call, so the descriptors stay out of the key.
- OM-b: keep the observation of a cut for the whole run, keyed by the context. The spec round showed (VERIFIED)
  that the observation reads only frozen inputs, so no version key is necessary.

**Why it helps.** The same answer is computed again 50-130 times per context today.

**What it must keep.** The same restriction answers. OM-a is exact only if the demand view of the probe does not
change in a run (it is the hand-off of the last run): check this in the code first. Check: a shadow mode on a
proto branch that computes both forms and compares them (as G5), then the gate. Memory: about 80 k keys per run
(small), but each OM-b value holds the observation result; read the heap after GC (solo launch).

**Expected effect.** INFERENCE: most of the probe share and a large part of the observation share of B4 and B6:
Conductor B4 about −40 to −60 % (295-512 s in this campaign, 256.9 s on 17 Dec → about 100-180 s on a
quiet machine). Then B6 can complete in the time limit, and Conductor can reach later runs. Stirling-PDF B6/B8/B10 gain a little
(restriction 3-11 %). In the KI1 runs of Stirling-PDF (F7, and B9 after a long F7) the restriction is 57-62 % of
the samples, so P3 also makes each KI1 step cheaper. It does not change the count of words (P2 does that).

## P4. Run-1 parallelism: class units and the rule-resolver lock

**Current behavior.** CODE: production builds `JIRTaintAnalyzer` with no `analysisUnit` argument
(`JirProjectAnalyzer.kt:58`), so the unit is a Java package (`PackageUnitResolver`, `JIRTaintAnalyzer.kt:43,125`).
`RunManager.route` makes one `UnitRunner` per unit with one coroutine (`RunManager.kt:82-91`). A unit runs on at
most one thread at a time. MEASURED: OWASP puts 2,740 of its 2,766 classes in one package; that unit holds 7,944 of
the queued methods. In OWASP run 1, 98.3 % of the 20-ms windows with worker samples have exactly one worker
(0.89 worker cores of 10). There is no lock, delay or dependency chain behind it: 7,877 events are in flight at
10 s. Runs 2 and 3 are serial too (264.6 s of the 287 s analysis are runs 1-3). Stirling-PDF and Conductor run 1 use
2.3-2.5 worker cores; there a second limit shows: the workers wait on the `synchronized(cache)` lock of
`TaintConfiguration$ResolverView.cached` (`TaintConfiguration.kt:85`; `resolveItems` is `@Synchronized`, :285),
119 s of 384 worker-s in Stirling-PDF and 93 s of 503 worker-s in Conductor.

**New behavior.**

1. Give the bidi engine a class-level unit (`ClassUnit` exists, `JIRUnitResolver.kt:15`), or a fixed number of
   class buckets per package chosen by a class hash (deterministic, bounded runners). Keep the same `UnknownUnit`
   rule and `locationIsUnknown`; `JIRCallResolver` tests only `== UnknownUnit`, so call resolution stays the same.
   Same-class calls stay synchronous; cross-class calls use the cross-unit protocol that Stirling-PDF and Conductor
   already run.
2. Resolve each rule key once under its own key, not under the lock of the whole rule kind (an eager `storage()`
   build; check that `PatternManager` and the hierarchy information are thread-safe).

**Why it helps.** The run-1 work is already independent per method actor; only the partition puts it on one
coroutine.

**What it must keep.** The same results. The engine is a fixpoint, but it has known order effects (the Stirling-PDF
H1 split, KI1). With class units the global order depends on thread timing, while OWASP today is nearly
deterministic. Check: compare the OWASP reports (2,633) over 3 launches, and the total work (allocation) as well as
the time. Memory: the allocation rate goes from 0.66 GB/s to about 3-4 GB/s and more forms stay alive at once
(OWASP heap after GC 6.5-6.7 of 8 GB): a solo memory gate. The known interner race
(`ConcurrentReadSafeObject2IntMap`) gets more exposure.

**Expected effect.** INFERENCE: with a 4-6 times speed-up of the run-1 worker CPU (173.5 s now, 116.5 s on 18 Dec):
OWASP run 1 about 25-40 s on a quiet machine (now 122 s) or 50-80 s at today's load (now 195.7 s); runs 2-3 shrink
in the same way; the whole OWASP analysis about 130-170 s instead of 287 s. The serial floor of the rule locks is
about 3-9 s. Step 2 helps Stirling-PDF (the entry-point lock holds about 17 s of the 38.4 s run 1), Conductor and
ThingsBoard.

## P5. Group calls: the no-change test and the new part from the deltas

**Current behavior.** MEASURED (shadow launch 2 of G5): only 25-82 % of the `FlowGroup.addAll` calls and 40-73 % of
the `TaintGroup.addAll` calls per run change a stored list. CODE: a `FlowGroup` call first runs `insert`; when a
row with the same header exists, `insert` does a FULL `subtractSubsumed(pending, list)` of the whole packet against
each stored row and then `mergeAddDelta` (`ap/Groups.kt:54-56`). Only after that does `addAll` see that the rows did
not change (`sameRows`, :97). MEASURED: `insert > subtractSubsumed > subtract` is 14.2 / 16.4 % of Stirling-PDF
B8/B10, the largest single operation of these runs. After the insert, `newPart`
walks each row against the old rows again (7.4 / 8.3 % of B8/B10); `TaintGroup.addAll` does the same for each
retained row (14.3 % of B6).

**New behavior.**

- U1: in `insert` (`ap/Groups.kt:44-60`), when a row with the same header exists, first take the delta of the
  packet against that row (`mergeAddDelta` without the store). If the delta is empty, return at once: the call
  changes nothing. This is exact, because the subtract result is a part of the packet, so its delta against the
  same row is also empty. Else subtract only the delta positions against the list, not the whole packet. This second
  step is exact only if `subtractSubsumed` acts on each position alone (its answer for a position depends on the
  stored rows and the path above, not on the other positions of the packet): prove it in Lean first.
- U2: get the new part from the insert deltas. For `FlowGroup`, `Focus.fresh` already holds their union; one focus
  walk gives the new part, not a pair walk of each row against each old row. For `TaintGroup`, keep the deltas of
  the lane the same way.

**Why it helps.** The cost of a call then follows the packet and the change, not the stored rows (the same idea as
Q2/Q4, applied to `insert` and `newPart`).

**What it must keep.** The same stored lists and the same returned parts (values and order). Check: the T1/T2
reference copies and random tests as in the landing (T3/T4), the G5 shadow, then the gate.

**Expected effect.** INFERENCE: Stirling-PDF B8/B10 −20 to −25 % of the run (U1 up to 14-16 %, U2 7-8 %), B6 about
−14 % (U2). Small in Conductor (the group chains are 4-22 % per run).

## P6. Rule-form building: build each form once

**Current behavior.** MEASURED: `FormsCache.payload` is 45.7 % of OWASP run 1, 74 % of Stirling-PDF run 1, 53 % of
Conductor run 1 and 49 % of ThingsBoard run 1. In OWASP, 88 % of it is `JIRCallPlanBuilder.build`: the alias
queries (`LocalAliasAnalysis.findAlias`, 43 %) and the sink-rule compilation (21 %). Each form slot is built once
(no cache reset in OWASP). In ThingsBoard, 25 memory events clear all form caches from 153.8 s, and form building
rises again to 19-36 % near the OOM. INFERENCE: the work repeats across slots, because a call plan is built for
each (entry point, call site) and the rule conditions are compiled again for each call site.

**New behavior.** First a census on a proto branch: the number of built forms against the distinct (rule, callee)
pairs and the distinct alias queries per statement. If the repeat share is large: cache the compiled rule
predicates per (rule, callee) across call sites and entry points, and the alias answers per statement. In
ThingsBoard, keep the cache of compiled predicates through the memory events (it is small against the 6.27 GB
engine state; the census measures its size).

**Why it helps.** The same compilation and the same alias query run once, not once per slot.

**What it must keep.** The same forms (a pure function of the rule, the callee and the statement). Check: compare
the built forms in a shadow mode, then the gate.

**Expected effect.** INFERENCE: up to the 45.7 % share of OWASP run 1 and the 74 % share of Stirling-PDF run 1,
only as far as the census shows repeats. Together with P4 the forms also run in parallel.

## P7. Technical fixes

All keep the same values (pure functions or the same walk with less overhead).

| Fix | Current | New | Effect (MEASURED share) |
| --- | --- | --- | --- |
| `compactOn` and `subtractOn` walks (U3) | `compactOn` copies the path for each pushed child, makes one frame per child and one `ArrayDeque` per call, and looks up the focus also for children off the focus | one path buffer with a depth (as `forEachLeaf`); visit the children of the focus node by a merge of two sorted accessor arrays; no frame and no deque when nothing is visible | `compactOn` 5.2 % of Conductor F5 (4.9 GB); `subtractOn` 7-16 % of Stirling-PDF B4/B6 and Conductor F5 |
| Count the path length once (parent Q6) | `RestrictedInitialPolicy.fitsBudget` counts the counted accessors on each call (`ap/RestrictedInitialPolicy.kt:175`), up to 5 times per admission | keep the count with the interned pattern; in `pjApplies`, run the tail, size and prefix tests first | `fitsBudget` 2.9 % self in Conductor B4 this campaign (6-12 % on 18 Dec) |
| `IntDisjointSets.allElements` (parent Q7) | copies all keys and values into a new set for each `equals`, `removeAll` and iteration | compare and iterate the parent map directly | 5.3 % of OWASP run 1 (26.5 % of the alias part of the forms) |
| Roots test (parent Q7) | `actor.key !in config.roots` on a list (`driver/Report.kt:34`) | a hash set of the roots in `RunConfig` | 58-70 % of barrier 1 (3.4-4.2 s per launch) |
| `NodePair` hash (U4) | `HashMap$TreeNode.getTreeNode` 2.9 % of Stirling-PDF B10 (0.9 % in the parent), 58 % in `mergeNodeLoop` | a stronger hash mix of the two node hashes | about 2-3 % of B10 |
| `ApOps.mayInputs` (parent Q7) | walks all leaves below the premise, then drops most | walk only the spine above the premise; check the `pjLinks` key before the MAY facts are built | about 1 % of a run |

## P8. Cleanup and open decisions

- Parent Q9 (not done): the 64 `@Test` functions that JUnit does not see (an expression body); the main functions
  with no main caller (`EngineAlgebra.applyEdge`, `MethodServices.sourcePredicate`, `sourcePredicateAt`); the
  one-value `MarkMode`; the removed property in `scripts/demand_experiments/run101/owasp.py`.
- G5 (landing report §1.4) is closed: 0 differences, also in B8-B11 (18.2 M FLOW calls, shadow from run 8). The
  proto option `opentaint.g5ShadowFromRun` (branch `proto/focus-landing-g5-20261219`) is useful for P5: a late
  shadow avoids the F7 timing change of a full shadow.

## Decisions for the user

- **D-1** (open from the parent proposal). The 148 tests that Part V disables: (a) re-pin, (b) delete, (c) keep
  disabled. Recommendation: (a) for the 133 GROUP tests with a plain value change, (b) for the 15 others.
- **D-2** (open). Share the context-free state of a method across its type contexts (up to 1.45 GB in ThingsBoard
  run 1). It can change results. Only with an explicit go.
- **D-3** (open). Publish the reached entries of the latest committed run also at a TIMEOUT end. This keeps the 3
  provisional results of a stalled Stirling-PDF launch. It changes the reported results, so it is not proposed
  here.
- **D-4** (new). Order of the work: P1 (Q5b, Q5c, the Q5f census) and P3 in parallel, then P4 + P6, with the P2
  design round on its own track? Recommendation: yes.
- **D-5** (new). P4 changes the arrival order of OWASP. Accept a new order if the reports are identical over 3
  launches and the work is equal? Recommendation: yes; any report difference stops P4.

## Not proposed

- A larger heap for ThingsBoard or a G1 marking threshold: these change the test configuration, which the task
  fixes, and they do not change the cause (P1 does).
- LB1 and other changes that hide the KI1 trigger without a bound on the loop (spec §8.1).
- A scope switch for the loop restriction (rejected in earlier rounds as a hack).
- Any cover outside SA for P2 (it can lose a pair).
