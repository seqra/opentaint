# Next iteration: proposals after the MUST cover landing

Status: PROPOSAL, 30 November 2026. Input: the landing measurement of the
rules SA, SA7, HZ and H1S
([report](../reports/bidirectional-mustcover-landing-20261130.md)).
Parent proposal:
[bidirectional-next-iteration-backcond-20261126.md](bidirectional-next-iteration-backcond-20261126.md).

> This landing changed no result. HZ and H1S removed the Stirling-PDF
> stall (0 of 18 launches against 3 of 7 for the parent) and made the
> late Conductor runs shorter (runs 4, 6 and 7: −14%, −14%, −59% in
> paired launches). SA on method calls ends 2 more acyclic baselines;
> its block form SA2 gave no measured gain, and stays by the user
> decision (the implementation follows the plan). The four projects still
> stop for the same reasons. ThingsBoard runs out of memory in run 1 (15
> false negatives). Conductor times out in backward run 8. OWASP and
> Stirling-PDF stop at the run limit. This document ranks the next
> changes by their expected effect on these stops.

Design rules: [design-guide.md](../../spec/design-guide.md). The gate for
every item:

- The confirmed and provisional results are identical to the parent
  build.
- All suites are green: module, jvm, the rule suite in bidirectional
  mode, and Lean.
- Time, heap after GC (Young and Full pauses only) and GC pause time are
  not worse than the parent. Compare them in **paired, interleaved
  launches on the same machine state** (report §4.2). The machine is
  shared: in the parent campaign the same code ran 13-25% slower at a
  load of 10-22 than at a load of 3-5.
- OWASP and Stirling-PDF hand-off sizes change from launch to launch in
  every build (report §5). A gate that reads hand-off rows uses at least
  3 launches per arm.

No item relaxes the FL+1 caps. No item stops on reports, cuts work by a
number, or switches a rule off in a scope. A census runs only on a proto
branch; the landed code has no switch, no census and no counter.

Data paths are relative to the campaign directory
`/drive-testcomp/opentaint-go-rules/mustcover-landing-20261130/`. Code
paths are relative to
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`.

## 0. Ranking

Rank = the expected effect on the four measured projects. A false
negative (ThingsBoard) ranks before a timeout (Conductor), a timeout
before a run-limit stop, and a run-limit stop before a cost item. If two
items have a similar effect, the algorithmic item (it removes work or
stored state) ranks before the technical item (it does the same work at
a lower cost).

| Rank | # | Proposal | Kind | Target | Evidence (this landing) | Expected effect |
| ---: | --- | --- | --- | --- | --- | --- |
| 1 | T1 | One store set per loop method, not per loop block | algorithmic | ThingsBoard run-1 OOM: 15 false negatives | Loop runtimes 1.59 GB at the guard; 964 of the 1,276 loop actors are active and hold 1.45 GB, so a release at completion cannot reach them (report §9) | 1.0-1.3 GB at the guard (estimate) |
| 2 | T2 | Release complete subgoals in run 1, and store each published summary once | algorithmic | ThingsBoard | New completion census: complete actors hold 0.49-0.77 GB of working state and caller inputs; the publication index holds a second copy of the summary deltas (up to 0.32 GB) | 0.8-1.1 GB at the guard |
| 3 | T3 | Compact engine representations | technical | ThingsBoard | Engine-owned collection structures 3.97 GB (63% of the engine state) | 2.1-2.4 GB at the guard |
| 4 | L1 | Run-level memo of loop observations and admission answers | algorithmic | Conductor run-8 timeout (all builds); Conductor runs 4 and 6 | The loop output restriction is 66%, 58% and 71% of runs 4, 6 and 8; in run 8 the frozen-demand queries of the observations are 28.6%; the only cache lives for one work quantum and holds 32 answers (report §8.3) | Most of the restriction time (59 s, 167 s, 406 s) if the hit rate is high; the census gives the hit rate first |
| 5 | F1 | One normal form for FLOW hand-off rows | algorithmic | Launch-dependent hand-offs: OWASP (4 states in every build), Stirling-PDF (two forms: 63-67 s and 87-92 s) | The OWASP rows that change between launches and that cycle are FLOW rows; H1S normalizes TAINT lanes only (report §5, §6) | The same hand-off in every launch; repeatable gates; Stirling-PDF 63-67 s in every launch if the normal form is the fast split (hypothesis) |
| 6 | O1 | The OWASP demand cycle: three cover gaps | design | OWASP stops at the run limit | From run 7 on, the hand-off repeats with period 2 in 5 servlets with the same code (a parameter loop and a Base64 helper); the diagnostic shows the rows (report §6.4) | OWASP ends by empty demand, if the gaps are sound to close; runs 8-11 cost only about 1 s |
| 7 | C1 | Form building: a census of rebuilds, and `IntDisjointSets` without a full copy | algorithmic + technical | OWASP runs 1-3 (CI project), Stirling-PDF run 1 | Form building is 49%, 56% and 48% of OWASP runs 1-3 and 79-80% of Stirling-PDF run 1; `IntDisjointSets.allElements` is 6.9% of OWASP run 1 and 13.9% of Stirling-PDF run 1 | `allElements`: about 5 s of OWASP run 1 and 3 s of Stirling-PDF run 1; the rest depends on the census |
| 8 | R1 | Index only the changed records at a barrier | algorithmic | OWASP, Stirling-PDF | `rebuildIndexes` is 69-100% of each barrier from barrier 3 on: 5.1 s per OWASP launch (4.2%), 5.7-5.9 s per Stirling-PDF launch (6.4-9.2%) | 4-9% of the analysis time of these two projects |
| 9 | E1 | Two small exact fixes: the root test as a set lookup; a budget state for `fitsBudget` | technical | all projects | Root list scan: about 1.1 s of barrier 1 (Conductor, OWASP). `RestrictedInitialPolicy.fitsBudget`: top deepest engine frame of each Conductor backward run (5.4-9.1%) | 1-2 s per launch; up to 5-9% of the Conductor backward runs |
| 10 | N10 | An annotation index for rule resolution (carried over) | technical | Run 1 of each project | `configForMethod` 7-32% of run 1 | Run-1 time only |
| 11 | G1 | G1 marking threshold for the single-thread runs | tuning | Conductor runs 4, 6, 8 | GC and VM threads use 50-58% of the process CPU; 112 marking cycles in run 8 free almost nothing | Not known; low priority |

T1, T2 and T3 are one programme. Run 1 of ThingsBoard needs about
7.9-9.9 M events; the guard comes at 4.3 M events. The engine bytes per
stored membership must fall by about 45-56% (2.8-3.5 GB at the guard).
No single item gives this. T1 + T2 give about 1.8-2.4 GB; T3 gives the
rest.

Design decisions of this landing (no performance target):

| # | Item | Evidence | Outcome |
| --- | --- | --- | --- |
| D-SA2 | Gate verdict on SA2 (the block form of SA) | No gain over step 1; Stirling-PDF slow form in 6 of 8 launches with SA2, 2 of 10 without (report §4.2, §4.3, §6; p = 0.03) | **Kept** (user decision, 1 Dec): withdrawn in `bec5416eb`, returned in `e3f1d7d59`. The slow form is part of F1. |
| B1 | Why R2 gives no progress (carried over) | Parent report §6.2 | unchanged |
| B2 | The cause of the 2 provisional Stirling-PDF findings (carried over) | They stay provisional in each complete launch of this build | unchanged |

Order of work: the census of T2 (premise level), the hit-rate census of
L1 and the rebuild census of C1 first; they are independent and decide
the designs. O1 starts at once: it is a design question with a small,
fixed trace (5 owners). F1 needs the row census of §F1 first. R1 and E1
are exact and can land at any time.

## T1. One store set per loop method, not per loop block

**Current.** Each loop block has its own full store set: edge store,
local inputs, completions, link publications and targets. At the
ThingsBoard guard, the 1,276 loop actors (1.8% of the actors) hold
1.59 GB. 964 of them are active and hold 1.45 GB (report §9). So a
release at completion (T2) cannot free this memory: the owners are not
complete.

**New.** One store set per loop method, with the block scope in the row
key, or block exports derived at the barrier (parent proposal N5). The
run-2 hand-off needs the scoped exports, so the barrier must still give
one row set per (scope, exit).

**Why it improves.** The per-block copies go away while the loop actor
is open. Estimate: 1.0-1.3 GB at the guard (parent census; this landing
did not measure the copy share).

**Census first.** For the loop actors at the guard: the bytes of the
rows that two or more blocks of the same method store with the same
(point, premise, fact). This is the saving.

## T2. Release complete subgoals in run 1, and store each published summary once

**Current.**

- Run 1 keeps the working state of each actor until the run-1 barrier:
  point edges, point resumes, local services, queues and caller inputs.
  The barrier reads only the exports.
- New measurement (report §9): with the tabled-completion rule (a caller
  stays open while a callee is open), 69% of the actors are complete at
  the guard, but they hold only 25% of the actor bytes. A release of
  complete actors frees 0.72-0.77 GB (0.49-0.51 GB if static readers stay
  open). The parent upper bound was 3.5 GB.
- `BlockRunState.kt:962-966` adds each new summary delta to the actor's
  summary store and queues the same delta as a publication;
  `SummaryStorage.publish` adds it again to `PublicationIndex.backed`
  (`SummaryStorage.kt:60-62`). The two stores hold 366,341 and 732,538
  memberships, so the overlap is not measured.

**New.**

1. At completion of a subgoal (an actor or a block scope with one
   premise), drop its point edges, point resumes and local evidence.
   Keep summaries, Targets and capture trees.
2. Drop the caller-input slots of a complete caller premise whose
   matched callee subgoals are complete, except on static-writer chains.
3. One store for a published summary: the publication index refers to
   the actor's summary rows and does not copy them.
4. Measure a release per premise inside active actors (census on a proto
   branch). The actor-level census cannot see it.

**Why it improves.** The dropped state is the state that the barrier
does not read. Items 1-2: 0.49-0.77 GB, measured. Item 3: up to
0.32 GB. Item 4: not known.

**Proof obligation.** A complete premise gets no new delta later (request
answers and static effects included). Without this proof, item 1 can
lose a summary.

## T3. Compact engine representations

**Current.** Engine-owned collection structures are 3.97 GB, 63% of the
engine state at the guard (report §9).

**New.** Exact representation changes, largest first: caller families
as int arrays or one family bit (about 0.7 GB); interned small keys
(`GroupKey`, `Member`, `TargetSummary`, `BlockScope`, `LocalLink`, boxed
`TaintMark`: 0.43 GB); one Target row without a one-element set and
without the `outgoing` copy (0.48 GB); shared tries, headers and mark
sets (0.34 GB); replacement indexes created on first use (0.30 GB);
compact `PathTrie` posting sets (part of 0.47 GB).

**Why it improves.** The same data at a lower cost per membership. About
2.1-2.4 GB together. Not enough alone (it moves the guard to about
6.5-7.0 M events).

## L1. Run-level memo of loop observations and admission answers

**Current.**

- `LoopOutputRestriction.restrictScalar` (`engine/LoopOutputRestriction.kt:153-196`)
  observes each scalar output once as a baseline, and then once for each
  budget from 1. `LoopRestrictionSession.certifiedFirstBudget` returns
  null, so each output starts at budget 1.
- Each observation queries the frozen demand of the adjacent and repeat
  scopes (`FrozenDemandTrie`, `RestrictedInitialPolicy.emitAdmissions`,
  `LoopAdmissionBundle.repeat`) and applies the saved records of the
  scope again.
- The only cache is `LoopQueryScratch` (`engine/LoopQueryScratch.kt:38-48`).
  It lives for one work quantum, holds 32 admission answers, clears all
  of them when it is full, and does not keep an answer with more than
  128 rows. Its key holds the identity of the view and of the policy.
- All inputs of an observation are frozen during a run: the saved
  records, the frozen demand trie and the saved targets.
- In this landing: the restriction is 66.1%, 58.1% and 71.4% of
  Conductor runs 4, 6 and 8 (about 59 s, 167 s and 406 s). Run 8 times
  out in each build. Inside run 8: baseline observation 30.2%, trials
  33.6%, frozen-demand queries 28.6%, saved-record application only 6.9%.
  The restriction time of run 6 did not change with this landing (167 s
  against 170 s).

**New.**

1. Census on a proto branch, Conductor run 4 (89 s): the hit rate of a
   run-level key (scope, loop, exit, original premise, packet with its
   protection) for observations, and of (view content, policy content,
   packet) for admission answers. Log the existing `LoopQueryCounts`
   (`c2Queries`, `c2Hits`, `c2Native`) per run.
2. If the hit rate is high: a run-level memo of `LoopObservation` and of
   the admission answers, with a budget in trie nodes, two generations
   and a key digest (parent proposals N4 and N8). The key must use the
   content of the view and the policy, not their identity, if these
   objects are made again in each quantum.
3. Before the memo: check that `intersect`, `keepLocalConclusion` and
   `adjustObservedMethodExit` read only frozen state.

**Why it improves.** An observation is a function of frozen inputs
inside one run. A hit removes the work. The budget keeps the heap inside
the gate that P2' failed (+0.8-1.4 GB): the Conductor run-8 heap after
GC is about 5.2 GB of 8 GB.

## F1. One normal form for FLOW hand-off rows

**Current.**

- H1S (this landing) normalizes the TAINT lanes of the hand-off. FLOW
  rows, REACH rows and one-row lanes do not change.
- OWASP: from barrier 5 on, the hand-off size depends on the launch, in
  each build. Four states occur (rows at barriers 5 / 7 / 8): 53 / 63 /
  90, 79 / 103 / 154, 82 / 117 / 176 and 108 / 157 / 240. Parent: 2
  states in 5 launches; landed build: 3 states in 5 launches (2 of them
  diagnostic launches); arm HZ + H1S: 3 states in 3 launches (report §5).
- The OWASP summary rows that cycle in the forward runs are all FLOW
  DEMAND rows (20 origins, 30 rows; the other 73 origins are Target rows)
  (report §6.4).
- Stirling-PDF: each launch of each arm is in one of two forms. The fast
  form takes 63-67 s, the slow form 87-92 s (runs 8 and 10: 3.7-5.3 s
  against 11.8-15.3 s). In the diagnostic launches (`diag/stirling-{a,b}`,
  `scripts/diag_diff.py`) the forms differ first in
  `EmlProcessingUtils#decodeMimeHeader`, the owner of the parent stall:
  at barrier 5 the slow form has 49 more kept origins there (43 of them
  FLOW DEMAND rows of its loop blocks), and the fast form has no origin
  of its own. The origin count already differs at barrier 3 (1,404
  against 1,352), before the diagnostic starts (run 5).

**New.**

1. Census first: dump the kept hand-off rows from barrier 2 on (the
   diagnostic of this landing starts at run 5) of two OWASP launches in
   different states and of one slow and one fast Stirling-PDF launch.
   Find the first barrier and the rows where the sets differ, and the
   arrival order that makes them.
2. If the differing rows are FLOW rows of one lane: the FLOW form of
   H1S. Sort the FLOW rows of a lane (premise, base, layer, mark
   exclusion) by a launch-independent key, and remove from each row the
   coordinates that the other rows cover by the in-layer FLOW law
   (`FlowGroup`). Prove that the FLOW law is a preorder (as P.11 for
   TAINT).
3. If they are not: find the maker of the order-dependent rows.

**Why it improves.** The same facts give the same hand-off in each
launch. The gates become repeatable, and the Stirling-PDF slow form goes
away if it comes from these rows.

## O1. The OWASP demand cycle: three cover gaps

**Current.** OWASP ends at the run limit (run 11) in each build. From run
7 on, the hand-off repeats with period 2. In the diagnostic launch
`diag/owasp2` (`scripts/diag_classes.py`), the forward runs hand off 93
origins (103 rows) and the backward runs 55 origins (154 rows). All of
them belong to 5 servlets with the same code (`BenchmarkTest00996`,
`01000`, `01009`, `01446`, `01474`):

```java
public void doPost(HttpServletRequest request, HttpServletResponse response) {
    String param = ""; boolean flag = true;
    Enumeration<String> names = request.getParameterNames();
    while (names.hasMoreElements() && flag) {              // loop (block scope of the Target rows)
        String name = names.nextElement();
        String[] values = request.getParameterValues(name);
        if (values != null)
            for (int i = 0; i < values.length && flag; i++)
                if (values[i].equals("BenchmarkTest01446")) { param = name; flag = false; }
    }
    String bar = new Test().doSomething(request, param);
    ...                                                     // sink: Runtime.exec, SQL, ...
}
private class Test {
    public String doSomething(HttpServletRequest request, String param) {
        String bar = "";
        if (param != null)
            bar = new String(Base64.decodeBase64(Base64.encodeBase64(param.getBytes())));
        return bar;
    }
}
```

| Run | Origins (rows) | Classes |
| --- | --- | --- |
| forward 9, 11 | 93 (103) | 59 Target rows of the `doPost` loop scope under `var(7)` premises; 20 FLOW DEMAND summary origins of `Test#doSomething` (30 rows); 14 method Target rows of `doPost` |
| backward 8, 10 | 55 (154) | 19 FLOW DEMAND summary origins of `Test#doSomething`; 9 + 9 ZERO block rows of `doPost` (DEMAND and NORMAL); 7 + 7 + 4 ZERO method rows and Targets |

The rows show three gaps of the cover relation:

| Gap | Run | Store | Premise | DEMAND row | NORMAL row of the same premise | Why no rule removes it |
| --- | --- | --- | --- | --- | --- | --- |
| G-a | forward | `Test#doSomething` | `arg(1).String#bytes.*/FLOW` (4 variants) | `ret.[any]/FLOW` | `ret.*/FLOW`, `ret.String#bytes.*/FLOW`, … | The FLOW law of N.6 lets `p.*` cover only a STAR tail. HZ keeps the DEMAND `[any]` row. |
| G-b | backward | `Test#doSomething` | `ret.*/FLOW` (3 variants) | `arg(1).String#bytes.[any]/FLOW` | `arg(1).*/FLOW`, `arg(1).String#bytes.*/FLOW`, … | The same law; and HZ acts only in forward runs. |
| G-c | backward | block ports of `doPost` | ZERO | `var(7).[any]/<mark>` | `var(7).$`, `var(7).[].$`, `var(7).String#bytes.$`, … (exact leaves) | Exact leaves do not cover `[any]`; HZ skips ZERO and acts only forward; SA acts only forward. |

The cycle passes through the parameter loop of `doPost` (the Target
rows are in its block scope), so this is not a case of the main
acceptance criterion (acyclic code converges). The gaps G-a and G-b are
in the acyclic helper `Test#doSomething`: `Base64.encodeBase64` and
`decodeBase64` have copy models (`commons-codec` 1.21.0 configuration;
OWASP uses 1.22.0, so check that the model applies).

**New.**

1. Reduce the trace to a test program: the parameter loop, the Base64
   helper and one sink. Check that the test cycles as OWASP does.
2. G-a and G-b: decide in the formal model of N.6 whether a NORMAL
   `p.*` (FLOW) covers a DEMAND `p.[any]` (FLOW) of the same mark
   exclusion. If it is sound, add the row to the FLOW law (N.6) and to
   `crossLayerRemainingFlow`. If it is not sound, find the maker of the
   `[any]` DEMAND row next to a STAR NORMAL row.
3. G-b: decide whether HZ can act at the backward hand-off (the meaning
   of NORMAL and DEMAND rows in a backward store).
4. G-c: a ZERO cover at the hand-off was not in the last proposal
   (design record decision D3). This trace is a concrete case for it.
   Write it as a design question with this trace; do not add an
   exception.

**Why it improves.** If the gaps close soundly, OWASP ends by empty
demand. The time effect is small: runs 8-11 take about 1 s in total.
The value is the convergence rule for a loop whose body calls an
acyclic helper, a common shape.

## C1. Form building: a census of rebuilds, and `IntDisjointSets` without a full copy

**Current.**

- Form building (`FormsCache.payload` → `JIRCallPlanBuilder.build`) is
  49.1%, 56.0% and 47.6% of OWASP runs 1-3, 61.5% of Conductor run 1,
  78.7-80.2% of Stirling-PDF run 1 and 35.3% of ThingsBoard run 1.
- OWASP run 1 runs on one or two workers for most of its 81 s. The busy
  worker builds forms (66-70% of its samples).
- OWASP run 2 is 56% form building. The method entries live for the
  whole analysis and OWASP has no soft-reference cleanup, so run 2 builds
  the forms of call sites that run 1 did not reach (INFERENCE).
- `IntDisjointSets.allElements` (`ap/ifds/analysis/alias/IntDisjointSets.kt:157-162`)
  copies all keys and values into a new `IntOpenHashSet` on each call.
  `equals`, `removeAll`, `prepareRemoveAll`, `restoreHeapInvariant` and
  `State.allSetElements` call it in each transfer step. It is the top
  deepest engine frame of Stirling-PDF run 1 (13.9%), OWASP run 1 (6.9%)
  and Conductor run 1 (4.8%).

**New.**

1. `IntDisjointSets`: compare and iterate the parent map directly; do not
   build `allElements()` for `equals`, `removeAll` and
   `prepareRemoveAll`. This is an exact change.
2. Census (parent proposal P5): log `FormCacheStatistics` per run (first
   builds, rebuilds after a cleanup, reversals). If run 2 builds mostly
   new forms, find why run 1 did not need them; if it rebuilds, keep the
   forms of methods with open work strongly reachable.
3. If a few large methods set the OWASP run-1 wall time: build the
   forms of one method in parts that several workers can share
   (carried-over P7).

**Why it improves.** Item 1 removes a copy per alias operation: up to
about 5 s of OWASP run 1 and 3 s of Stirling-PDF run 1. OWASP is the CI
project, and runs 1-2 are 84% of its engine time.

## R1. Index only the changed records at a barrier

**Current.** `PersistentRecordStore.persist` and `persistScoped`
(`store/RecordStore.kt:239-248`) each call `rebuildIndexes()`
(`:149-162`). It clears all indexes and indexes each record of `merged`
again, with a new `RecordKey` (which holds the facts) for each record.
This is 69-100% of every barrier from barrier 3 on, about 0.5 s also
when the hand-off has 53 rows.

**New.** Index only the records that the barrier adds or replaces.
Remove the index entries of replaced records. Call it once per barrier.

**Why it improves.** The work follows the changed records. 5.1 s per
OWASP launch (4.2% of the analysis) and 5.7-5.9 s per Stirling-PDF
launch (6.4-9.2%).

## E1. Two small exact fixes

1. **Root test.** `ReportBuilder.prepare` (`driver/Report.kt:38`) tests
   `actor.key !in config.roots`; `roots` is an `ArrayList`
   (`engine/RunConfig.kt:41`). Use a `HashSet`. Evidence: 67 of 109
   samples of Conductor barrier 1 and 65 of 134 of OWASP barrier 1
   (about 1.1 s each); also in barrier 3.
2. **Budget state.** `RestrictedInitialPolicy.fitsBudget` runs for each
   emitted or tested initial (callers in Conductor run 8: `emit` 835
   samples, `legalInitial` 391). Keep the budget state per method and
   scope during a run and update it on admission. Evidence: top deepest
   engine frame of each Conductor backward run (5.4-9.1%), unchanged
   since the parent.

## N10. An annotation index for rule resolution (carried over)

As in the parent proposal. `TaintRulesStorage.configForMethod` is
29.9%, 7.3%, 31.6% and 17.9% of run 1 of Conductor, OWASP, Stirling-PDF
and ThingsBoard (inclusive). It shortens run 1 only; it does not change
the ThingsBoard memory wall.

## G1. G1 marking threshold for the single-thread runs (tuning)

**Current.** In Conductor runs 4, 6 and 8 one worker runs. G1 starts a
concurrent marking cycle every few seconds (112 cycles in run 8); the
old generation stays at about 5.0 GB and each cycle frees almost
nothing. GC and VM threads use 50-58% of the process CPU. Allocation is
about 2.3 GB/s.

**New.** A fixed marking threshold above the live old data (for example
`-XX:-G1UseAdaptiveIHOP -XX:InitiatingHeapOccupancyPercent=75`), checked
against the memory guard. L1 also lowers the allocation.

**Why it improves.** Less GC CPU on a shared machine. The wall-time
effect is not known; low priority.

## D-SA2. Gate verdict on SA2 (decided: kept)

The gate of the proposal keeps a step only with a gain over the step
before. Step 1 (SA1, SA7) ends 2 of the 6 acyclic baselines; step 2
(SA2, SA4) ends the same 2, equals the arm without SA on Conductor and
OWASP, and makes the Stirling-PDF slow form more frequent (6 of 8
launches against 2 of 10). SA2 and SA4 were withdrawn in `bec5416eb`.
User decision (1 Dec 2026): they return (`e3f1d7d59`), so that the
implementation stays consistent with the plan. The Stirling-PDF slow
form is a case for F1: SA2 changes which form the hand-off takes, so F1
must explain the form with SA2 in the build.

## Selection for the next iteration (user decision, 1 Dec 2026)

The next iteration works on **L1, F1 and O1**: they show the most
important issues. The designs are in
[spec/next-iteration-l1-f1-o1.md](../../spec/next-iteration-l1-f1-o1.md).

## Carried over

| # | Proposal | Status after this landing |
| --- | --- | --- |
| N2 | Incremental TAINT canonicalization | Lower: `TaintGroup.addAll` is 0.2-0.8% of the slow Stirling-PDF runs now (it was 21-41% of the stall). Keep for the slow launches if F1 does not remove them. |
| N7 | Recompact only the changed rows | Lower: Conductor run 7 `recompact` is about 6.6 s (parent 35 s). |
| N9 | A Work priority that counts block work | Open; the Stirling-PDF single-thread stall does not occur in this build. |
| P4 | Do not repeat prescan work in run 1 | Open. |
| P6 | Joined-exit report location | The 8 Stirling-PDF location twins remain (report §3.1). |
| P7 | Smaller work units for a single-package project | OWASP run 1 runs on one or two workers (C1 item 3). |
| P8 | No lock around a rule-cache miss | Open. |
| M1 | Open measurement: the Conductor run-2 heap | **Closed.** The 8,1xx MB "heap after GC" of run 2 is a failed evacuation during the barrier-2 compaction; the Full GC after it gives 5,385 MB of live data (report §7). |

## Not proposed

- **A run-1 form of the cross-layer cover (SA, HZ).** NORMAL TAINT rows
  are 0.52% of the run-1 point and completion memberships at the
  ThingsBoard guard, so there is almost nothing to cover with (report
  §9).
- **A stop on a repeated hand-off.** The OWASP hand-off repeats with
  period 2, but the field limit grows in each run, so the runs are not
  the same runs. A stop must prove that the next runs repeat; O1 removes
  the demand instead.
- **Removal of HZ or H1S.** They give the Conductor gain of this landing
  (paired control: the arm HZ + H1S equals the landed build).
