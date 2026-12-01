<!-- Detailed design record of item L1 (next iteration, 1 Dec 2026). Integrated design: spec/next-iteration-l1-f1-o1.md. Relative evidence paths (`l1/...`, `tools/`, `runs/`, ...) are under /drive-testcomp/opentaint-go-rules/next-l1f1o1-20261201/l1/ (not in the repository). -->

# L1. Cost of the loop output restriction on Conductor

Status: design, 1 Dec 2026. Prototype branch `proto/l1-20261201` (base
`e3f1d7d59`). Raw evidence: the files beside this one (§14).

## Notation

| Term | Meaning |
| --- | --- |
| run N | Run N of the analysis. Odd runs are forward, even runs are backward. Barrier N hands off the results of run N. |
| field limit | The field limit of a run. The schedule `REPEAT_RUN1` gives 1, 1, 2, 3, 4, 5, 6, 7 for runs 1-8. |
| owner | One method runtime (`MethodBlockRuntime`) of one method and one context, in one run. |
| `replace` | `ParametersUtils#replace(Map, DocumentContext, String)` of Conductor. Two owners: A1 = context `arg(0) == HashMap`, A2 = no context. It is mutually recursive with `replaceList`; it loops over map entries and list items. |
| loop output | A value that a loop block gives to its enclosing scope (`onApplied`). |
| scalar | One leaf of a loop output (`annotatedLoopScalars`). The restriction works on one scalar at a time. |
| restriction | `LoopOutputRestriction.restrictScalar`: one baseline observation of the raw scalar; an empty baseline drops the scalar; else, for budget b = 1 .. depth − 1, a trial of the cut at b; the first cut whose observation equals the baseline replaces the scalar; else the raw scalar stays. |
| observation | `LoopConsumerObservation.observe(original, value)`: adjacent initials, enclosing results, repeat initials and labelled admissions of a value. |
| trial | `LoopRestrictionSession.trial`: an early admission probe, then (if the probe does not reject) an observation of the cut. |
| quantum | One call of `MethodBlockRuntime.work(quantum)`. `LoopQueryScratch` lives for one quantum. |
| observation key | (enclosing scope, loop, original premise, value). |
| restriction key | (enclosing scope, loop, exit, original premise, bounded value, gate). |
| hit | A memo lookup that finds its key. |
| shadow mode | The memo is filled and read; each hit also runs the native code and compares; the native value is used. |
| arm | One prototype configuration (§3). |

Evidence labels: VERIFIED (code read), OBSERVED (measured), PROVED (Lean),
INFERENCE, ASSUMED. Rule labels: CURRENT (the code today), NEW.

## 1. Failure class and real trace

Failure class: the run time of the backward runs on a recursive method over
`Object`-typed maps and lists. Conductor run 8 times out in every build.

Real trace (OBSERVED; launch `census-conductor`, commit `1bd2509b1`,
standard configuration 8 GiB and 1,080 s; flag `l1Census` only counts):

| Run | Engine s | Work s (all owners) | Restriction s | Scalars | Observations | Distinct observation keys |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 39.3 | 219.5 | 2.3 | 43k | 43k | 3.6k |
| 4 | 99.7 | 106.8 | 72.6 | 3.10M | 7.50M | 437k |
| 6 | 320.0 | 329.7 | 188.8 | 7.56M | 17.7M | 1.47M |
| 8 | 521.1 (timeout) | 557.2 | 417.2 | 15.2M | 40.3M | 3.05M |

`replace` (A1 + A2) is 85%, 91% and 93% of the work of runs 4, 6 and 8, and
92%, 92% and 97% of their restriction time. Owner A1:

| Run | Limit | Work s | Restriction s | Scalars | Distinct scalar keys | Distinct scalar values | Observations | Distinct observation keys | Demand rows | Max depth |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 2.2 | 0.15 | 15,182 | 2,764 | 202 | 15k | 1,382 | 216 | 1 |
| 4 | 3 | 60.2 | 44.5 | 1.87M | 459k | 59k | 4.56M | 242k | 519 | 3 |
| 6 | 5 | 205.9 | 121.5 | 4.79M | 1.22M | 593k | 11.3M | 876k | 4,918 | 5 |
| 8 (partial) | 7 | 304.8 | 235.0 | 8.61M | 2.94M | 1.25M | 22.8M | 1.73M | 17,169 | 7 |

Run 8, owner A1, at the timeout: 22.4M probes, 7.91M cuts, 670k raw values,
31k drops; depth 5 = 3.19M, 6 = 2.78M, 7 = 1.54M scalars.

## 2. Root cause

### 2.1 The cost per scalar does not grow

OBSERVED: the restriction time per scalar is 23 µs (run 4), 25 µs (run 6)
and 27 µs (run 8). One observation costs about 4.5 µs (run 8, A1: 102 s for
22.8M). The restriction makes about 2.6 trials per scalar.

So the growth from run 4 to run 8 is not in the cost per row. It is in the
number of scalars: 3.10M → 7.56M → 15.2M+.

### 2.2 The number of scalars follows the hand-off demand of `replace`, not the field limit

OBSERVED:

- The hand-off rows of `replace` A1 that a backward run receives are 216,
  519, 5,461 and 17,159 (barriers 1, 3, 5, 7; census lines
  `BIDI_L1_HANDOFF` of launch `memoq-conductor`). The run-6 → run-8 step is
  ×3.1; the scalars of A1 grow ×1.8+ (partial).
- Ablation A1 (§3, `l1LimitCap=5`): runs 7 and 8 have limit 5 instead of 6
  and 7. The hand-off for run 8 is still 17,171 rows. Run 8 still times out;
  at the timeout A1 has 8.21M scalars and 2.84M distinct scalar keys (native:
  8.61M and 2.94M), with maximum depth 5. Runs 1-6 are equal to the native
  launch (the cap does not act there); reports are equal.
- In the native build of 28 Nov (`cycle-stall-20261126/mcdiag/
  conductor-native-d/handoff-run{3,5,7}.txt`) the hand-off rows of `replace`
  A1 grow 631 → 7,678 → 38,258, and the rows use a large field alphabet of
  `Object`-typed library models: `Map$Entry#Value`, `Iterator#Element`,
  `Map#MapValue`, `Iterable#Element`, `Map$Entry#entryData`,
  `HeaderElementIterator#headerElements`, `StrTokenizer#inputContent`,
  `HeaderIterator#headers`, `ImmutablePair#right`, `MutablePair#right`,
  `Map#MapKey`, and the `WorkflowModel` and `TaskModel` fields.

INFERENCE: the run-8 cost is set by the number of demand rows that the
hand-off gives to `replace`; each round trip of the recursion adds rows; the
deeper field limit of run 8 itself adds almost nothing (A1). The growth is in
the hand-off demand. It is not in the restriction and not in the field limit
of the run.

### 2.3 The restriction holds the growth back

OBSERVED (ablation A3, §3): without the trials (the raw scalar stays after a
non-empty baseline), run 4 takes 145.0 s (native 99.7 s); run 6 had 805 s of
work and 35.5M scalars when it was stopped (native: 329.7 s and 7.56M for the
full run). The raw values feed more demand at barrier 4 and more work after
it. So the restriction is necessary; its cost is the price of a smaller
demand.

### 2.4 Work repeats inside a run, not across runs

OBSERVED (census digests, A1, native launch):

| Run | Restrictions per distinct scalar key | Observations per distinct observation key |
| ---: | ---: | ---: |
| 4 | 4.1 | 18.8 |
| 6 | 3.9 | 12.9 |
| 8 | 2.9 | 13.2 |

Across runs the keys are different: of the run-8 scalar keys, 21.7% occur in
run 6 and 1.3% in run 4 (observation keys: 24.1% and 2.5%). A memo that lives
longer than one run has almost no value.

Locality (OBSERVED, stamps on the memo entries): no hit comes from the same
`onApplied` call. With a memo for the whole run (arm A2c), 31% of the
observation hits of A1 in run 4 come from the same quantum and 69% from an
earlier quantum (380,892 of 1,214,408). With a memo per quantum (arm A2b), run
4 of A1 has 893k observation misses; with a memo per run, 407k.

### 2.5 Memory

OBSERVED: the native heap after a young or full GC is at most 5.9 GB in runs
4-8 (8.1 GB in run 2, the same in every arm). Each memo entry keeps its key
value, a tree that only the memo keeps. A memo for the whole run without a cap
ends run 6 with OOM (heap after GC 7.5 GB). With a cap of 131,072 entries per
generation it adds 1.0 GB in run 6 and makes 32 s of GC pauses in run 8
(native 4.3 s). A memo per quantum adds 48 MB in run 6.

### 2.6 Root cause statement

1. The run-8 timeout comes from the size of the hand-off demand of the
   recursive `replace` (216, 519, 5,461, 17,159 rows for runs 2, 4, 6, 8).
   The number of restricted scalars follows it (0.04M, 3.1M, 7.6M, 15.2M+).
   A smaller field limit in runs 7-8 does not change it (A1).
2. The cost per scalar is constant (23-27 µs): one baseline observation and
   about 2.6 trials.
3. Inside one run the same restriction repeats 3-4 times and the same
   observation 13-19 times. These repeats are a constant factor; most of them
   cross quantum boundaries; they do not cross runs.
4. The restriction is necessary: without it the growth is much faster (A3).

L1 (a memo) removes part of item 3. It cannot remove item 1, and item 1 is
the cause of the run-8 timeout. The design for item 1 belongs to the
hand-off layer (§13, open question Q1); this section designs item 3 only.

## 3. Ablations and arms on the real case (Conductor, single launches)

| Arm | Flags | Change | Runs 4 / 6 / 7 / 8 engine s | Heap after GC, run 6 / 8 (MB) | Reports |
| --- | --- | --- | --- | --- | --- |
| native | `l1Census` | none | 99.7 / 320.0 / 26.3 / 521.1 timeout | 5,807 / 5,357 | 7 results |
| A1 | `l1LimitCap=5` | field limit ≤ 5 (runs 7, 8) | 105.3 / 332.4 / 25.6 / 501.8 timeout | 5,887 / 5,195 | equal |
| A2a | `l1ObsMemo`, `l1RestrictMemo` | L1-O + L1-R, lifetime = run, no cap | 38.9 / OOM after 143.0 | 7,485 / — | — |
| A2a shadow | + `l1MemoShadow` | the same, native values used | 113.4 / OOM after 237.9 | — | — |
| A2b | + `l1MemoScope=quantum` | lifetime = one quantum | 46.9 / 231.4 / 24.3 / 666.8 timeout | 5,855 / 6,043 | equal (with code flows) |
| A2c | + `l1MemoCap=131072` | lifetime = run, cap per generation, two generations | 40.5 / 196.1 / 25.8 / 706.5 timeout | 6,814 / 7,399 | equal (with code flows) |
| A3 | `l1NoTrials` | no trials, raw scalar stays | 145.0 / stopped at 805 s of work | — | — |

Run 8 at the timeout, A1 owner: native 8.61M scalars restricted; A2b 12.07M
restricted + 3.09M restriction hits; A2c 11.96M + 3.65M. So A2b and A2c get
about 1.4-1.8 times further into run 8; run 8 does not end.

Conclusions (OBSERVED):

- The repeats are real; an exact memo removes most of their cost (run 4:
  −53% to −61%; run 6: −28% to −39%).
- A run-lifetime memo costs too much heap (A2a OOM; A2c +1.0 GB, 7.5× GC
  pause time in run 8). A quantum-lifetime memo costs no measurable heap.
- No arm ends run 8. Removing the restriction is much worse. Capping the field
  limit does not help.

## 4. Rules

### L1-O. Observation memo per quantum (NEW)

CURRENT: `MethodBlockRuntime.observe` calls `observer.observe(original,
value, bundle)` for each baseline and for each trial that the probe does not
reject. `LoopRestrictionSession.trial` probes, then observes.

NEW:

1. Each method runtime keeps a map from the observation key to the
   observation.
2. `observe` reads the map first. On a miss it computes the observation and
   stores it. Equal observations share one object.
3. `trial` reads the map first. On a hit it returns the stored observation and
   does not probe. On a miss it runs the native trial (probe, then observe).
4. The map is cleared at the end of each quantum (`work`, `finally`) and when
   the runtime is released.

### L1-R. Restriction memo per quantum (NEW; rule P2' with a quantum lifetime)

CURRENT: `onApplied` calls `restriction.restrict(...)` for each loop output.

NEW: each method runtime keeps a map from the restriction key to the list of
restricted values. Only for a loop exit with ordinal ≥ 0, not in run 1, and
only when the row gate is on (the other outputs bypass the restriction). A hit
returns the list. Same lifetime as L1-O.

Both rules change no result: a stored value is the value that the native
runtime computes for its key in this run (§8, §11).

## 5. Execution site and volume

| Operation | Site | Volume (Conductor, owner A1) |
| --- | --- | --- |
| L1-O lookup | each baseline observation and each trial | native run 6: 11.3M + 10.6M; run 8: 22.8M + 22.4M (partial) |
| L1-O store | each observation miss | A2b run 6: 4.36M (A1); at most 25k live entries per owner and quantum in runs 4-7, 167k at most in run 8 (`maxObsEntriesPerOwner`) |
| L1-R lookup | each gated loop output of a loop exit | run 6: 9.36M restriction calls |
| L1-R store | each L1-R miss | A2b run 6: 2.8M (calls − hits) |
| Clear | end of each quantum, release | A2b: 8,246 quanta of A1 in run 6 |

A lookup costs one structural hash of the key and one map probe. A hit saves
one observation (about 4.5 µs) or one restriction (23-27 µs). Measured saving
(A2b, A1): run 4 restriction 44.5 s → 10.7 s, run 6 121.5 s → 66.1 s; work
60.2 s → 26.2 s and 205.9 s → 150.3 s.

## 6. Prototype measurements (single launches, lock held, standard configurations)

| Project | Arm | Status | Wall / engine | Heap after GC (max per run) | Reports vs native |
| --- | --- | --- | --- | --- | --- |
| Conductor | native | timeout run 8 | 1,054.4 s | 8,113 (run 2); runs 4-8 ≤ 5,886 | 7 results |
| Conductor | L1 (A2b) | timeout run 8 | 1,054.2 s; runs 4 / 6: 46.9 / 231.4 s | 8,179 (run 2); run 6 5,855; run 8 6,043 (more progress) | equal, with code flows |
| OWASP | native | run limit, run 11 | 120.2 s (run 1: 77.1 s) | 6,110 (run 1) | 2,633 results |
| OWASP | L1 (A2b) | run limit, run 11 | 131.8 s (run 1: 85.8 s, where L1 does nothing; runs 6-11 0.80 s against 1.21 s) | 6,578 (run 2; see §13) | equal, with code flows |
| OWASP | shadow (run lifetime) | run limit, run 11 | 124.1 s; 0 mismatches | 6,538 (run 2) | equal, with code flows |
| Stirling-PDF | native | run limit, run 11 | 91.5 s; restriction runs 4-11 14.8 s | 5,800 (run 1) | 34 results |
| Stirling-PDF | L1 (A2b) | run limit, run 11 | 82.3 s (−10%); restriction runs 4-11 4.5 s | 5,497 (run 1) | equal, with code flows |
| Stirling-PDF | shadow (run lifetime) | run limit, run 11 | 90.1 s; 0 mismatches | — | equal, with code flows |

The three Stirling-PDF launches have the same run profile (runs 8 and 10 of
10-15 s), so they are the same hand-off form (F1).

Rule suite (module `opentaint-dataflow`, 2,837 tests): memo arm (run
lifetime) 0 failures; shadow arm with `l1MismatchFail` (a mismatch throws) 0
failures (`suite-memo/`, `suite-shadow/`). Shadow checks on the other
projects: OWASP 1,190 trial decisions and 862 restriction hits, Stirling-PDF
303k and 122k (top 15 owners per run), 0 mismatches.

Shadow checks on Conductor (A2a shadow, runs 2-6 until the OOM): 0
mismatches over 5.1M (run 4) and 8.6M (run 6) trial decisions, 2.0M and 1.5M
restriction hits, and every observation hit (observe path compares the stored
and the fresh observation).

ThingsBoard: not needed. Its failure is in run 1; in run 1 the restriction is
a bypass (`restrictWithCertificate` returns before any observation when
`run1`), so L1-O and L1-R do nothing there (VERIFIED).

## 7. Semantic scope

Changed: no result. Work is skipped when the same key was computed before in
the same quantum of the same runtime.

Unchanged (must hold): confirmed and provisional reports; the hand-off rows;
the loop output values; field transfer, premise matching, layers,
source/sink behavior.

Equality and hashing that the rules use (VERIFIED):

- `Facts` (TaintTree, FlowTree, Reach): structural equality over layer, base,
  any tail, exclusion, root and protection (`nonSubsumable`); FlowTree also
  over the mark exclusion and the tail.
- `InitialAp`: identity after interning. `PremiseSet`: identity (no
  `equals`). Identity keys can only miss; they cannot give a false hit.
- `BlockScope`, `BlockId`, `PortId`: structural.
- `LoopObservation`: structural equality over its four sets; this is also the
  native accept test, so sharing equal observations changes nothing.

The prototype counts fewer events in `LoopRestrictionStatistics` (scalars,
trials, observations). These counters are read only by the statistics log
(VERIFIED: `MethodBlockRuntime.kt` near the `observations=` log line).

## 8. Proof scope and model-vs-production differences

Model: `spec/lean/ApSpec/ObservationMemo.lean` (L1-O) and
`spec/lean/ApSpec/RestrictionMemo.lean` + `RestrictionMemoImpl.lean` (L1-R;
proved for P2'; a quantum clear is the `clear` operation).

| # | Production | Model | Status |
| --- | --- | --- | --- |
| D1 | The observation reads frozen run state only: demand views (`config.demand`, `parent.demand`), saved records (`savedRows`), NORMAL targets, `keepLocalConclusion` (static live-local masks and routes), `intersect` (prepared plans of the frozen demand; `LoopQueryScratch` is a pure cache), `adjustObservedMethodExit` (end rules, no state). | `o : C → O` is a function. | VERIFIED by code reading; OBSERVED: 0 mismatches in shadow mode. |
| D2 | `observeCompleted(c, bundle)` uses the admission bundle of the probe. | `CompletedAgrees`: `oc = o`. | ASSUMED; checked in shadow mode (stored vs fresh observation, both paths). `completed_agrees_needed`: a real obligation. |
| D3 | A rejected probe returns `null`. | `ProbeSound`: rejected ⇒ observation ≠ baseline. | ASSUMED (the native runtime already relies on it); checked in shadow mode (trial decisions). `probe_sound_needed`: a real obligation. |
| D4 | The L1-O key leaves out `link` and `exit`. | (scope, loop, original) fixed; `o` takes the value. | VERIFIED: the observer is selected by (scope, loop); `observe` reads only `original` and the value. |
| D5 | Clears at the end of each quantum and at release. | `Op.clear` in `run_eq`; `runImpl_eq` (cap, unavailable, clear) for L1-R. | PROVED. |
| D6 | Equal observations share one object. | Equality only. | VERIFIED: the accept test uses `==`. |
| D7 | The L1-R key uses the whole bounded value and the gate. | `KeyDetermines` of `RestrictionMemoImpl`. | VERIFIED for P2' (spec §3.6 of the P2' proposal); OBSERVED: 0 restriction mismatches in shadow mode. |

## 9. Withdrawal condition

Withdraw L1-O and L1-R together if one of these holds on a reference project
(single launch against the native launch of the same build):

- a confirmed or provisional report differs, or a shadow launch reports a
  mismatch, or a rule test fails;
- the heap after a young or full GC of a complete run grows by more than
  0.25 GB;
- Conductor runs 4 and 6 are not faster by at least 20% in total, or a
  complete project ends at an earlier run.

## 10. WI classification

| Rule | Verdict | Reason |
| --- | --- | --- |
| L1-O + L1-R, lifetime = one quantum | **WI** | Exact (Lean, shadow 0 mismatches on 3 projects and the rule suite); reports equal on 3 projects; Conductor runs 4 and 6 −53% and −28%, Stirling-PDF −10% wall; no measurable heap growth (the memo holds at most 25k observation entries per owner and quantum before run 8). It does not end Conductor run 8 (Q1). |
| L1-O + L1-R, lifetime = run, cap and two generations | not WI | +1.0 GB heap after GC in Conductor run 6; GC pause time 7.5× in run 8 (A2c). |
| L1-O + L1-R, lifetime = run, no cap | not WI | OOM in Conductor run 6 (A2a). |
| No trials; field-limit cap | not WI | Worse or no effect (A3, A1); A1 is also not legal. |

The two parts of the WI rule go together: L1-R alone was P2' (memory cost
with a run lifetime); L1-O alone was not measured. INFERENCE: L1-O gives most
of the gain (run 4, A1: 1.24M observation hits against 0.96M restriction
hits); a split measurement is optional.

Landing form (no flags, no census): one map per runtime for L1-O, one intern
map, one map for L1-R; all three cleared in `work`'s `finally` and in
`release`. The trial reads L1-O before the probe.

## 11. Proofs

`spec/lean/ApSpec/ObservationMemo.lean` (`lake build ApSpec.ObservationMemo`):
`observeM_eq`, `observeM_sound`, `trialM_sound`, `trial_decides`,
`firstM_eq`, `restrict_eq`, `run_eq`, `probe_sound_needed`,
`completed_agrees_needed`. Status: PROVED; the module builds (`lake build
ApSpec.ObservationMemo`, 1 Dec 2026); `#print axioms`: `run_eq` and
`restrict_eq` use `propext` only; the two counterexamples use no axioms.

L1-R: `ApSpec.RestrictionMemoImpl.runImpl_eq` (existing, built).

## 12. Comparison with the trivial alternatives

| Alternative | Result |
| --- | --- |
| Remove the step (no trials) | Worse: run 4 +45%; run 6 more than 2.4× (A3). |
| A constant: field limit at most 5 | No effect on run 8 (A1); it is also not legal (deep field chains). |
| A run-lifetime memo | OOM in run 6 (A2a); with a cap +1.0 GB and 7.5× GC time (A2c). |
| A larger `LoopQueryScratch` | Not measured; it caches admission answers only, not the observation; L1-O includes it. |
| L1-O + L1-R per quantum | Run 4 −53%, run 6 −28%, no measurable heap; run 8 still times out. |

## 13. Blind spots and open questions

- Q1 (open, outside L1): the run-8 timeout comes from the hand-off demand
  of `replace` (17,159 rows at barrier 7, ×3.1 over barrier 5). The fix must
  act at the hand-off: which of these rows a cover (O1, F1 or a hand-off
  subsumption) can remove without a result change. The HTP arm of 29-30 Nov
  (ZERO cover at hand-off) ended Conductor run 8 in 427 s, but it changed
  provisional reports. Suggested measurement for the O1/F1 designs: the
  `replace` A1 rows at barriers 5 and 7, and run-8 work.
- The Conductor hand-off varies a little between launches of one build:
  `replace` A1 rows at barrier 4 are 7,526, 7,527 and 7,529 in three launches
  (one of them the shadow launch, which uses native values). The native census
  launch (`1bd2509b1`) shows 7,380 (run 5) and 4,918 (run 6) demand rows against
  7,526-7,529 and 5,461 in the later launches. Per-owner counts of different
  launches are comparable only roughly; reports are equal in every launch.
- Census distinct counts in memo arms cover only the restrictions that ran (a
  hit skips them). Compare distinct counts only between native and shadow
  launches.
- OWASP heap after GC: the L1 and the shadow launches show 6.5 GB in run 2
  against 4.0 GB native. The memo holds at most 8 observation entries per
  owner and quantum in OWASP run 2 (988 entries in the whole run in the
  shadow arm). Part 3 check (R5): launches with no memo show the same run-2
  heap after GC (L1-B 6,665 MB, L1-K 6,610 MB; native 4,040 MB), so it is not
  memo data (OBSERVED; `gc_per_run.py` on `rcb-OWASP`, `rck-OWASP`).
- OWASP wall time +9.7% comes from run 1 (+8.7 s), where the restriction is a
  bypass and L1 does nothing; the machine load was 4.8-5.2 during that launch.
- The memo per quantum was measured on Conductor run 8 only to its timeout;
  the heap of run 8 (+0.7 GB) includes the extra progress and is not a
  like-for-like comparison.
- The prototype keeps the census code (counters, stamps, digests) in every
  memo arm; its cost is in all arms, including the native one.
- The memo-per-quantum arm on Conductor ran with the uncommitted `L1Memo`
  helper absent (commit `f447d4231`); the capped arm A2c ran with the working
  tree of `2f2b6f87b` while the launch log names `f447d4231`.
- Only single launches; the time differences on Conductor runs 4 and 6
  (−53%, −28%) are much larger than the launch-to-launch spread seen before
  (about 5%).

## 14. Evidence files

| File | Content |
| --- | --- |
| `evidence-census-native.txt` | census lines of the native launch (all runs, top 15 owners) |
| `evidence-notrials-run6-ticks.txt` | A3 run-6 census ticks at the stop |
| `census-conductor/` | native launch with census and digests (`l1keys/`) |
| `memo-conductor/`, `shadow-conductor/` | A2a and A2a shadow |
| `memoq-conductor/` | A2b |
| `memocap-conductor/` | A2c |
| `cap5-conductor/` | A1 |
| `notrials-conductor/` | A3 |
| `native-OWASP/`, `shadow-OWASP/`, `memoq-OWASP/` | OWASP launches |
| `native-Stirling-PDF/`, `memoq-Stirling-PDF/`, `shadow-Stirling-PDF/` | Stirling-PDF launches |
| `suite-memo/`, `suite-shadow/` | rule suite results |
| `tools/sarif_eq.py` | report comparison |
| `queue*.sh`, `suites-memo.sh` | launch scripts |

---

# Part 2 (L1b). Growth of the hand-off demand of `replace`

Status: design, 1 Dec 2026. Prototype branches: `proto/l1-20261201` (dump,
L1-C, L1-W ablation), `proto/l1b-backed-20261201` (L1-B, L1-K). Arm branches:
`proto/l1b-f1arm-20261201` (F1 replay batch + dump), `proto/l1b-o1arm-20261201`
(frozen snapshot of the O1 SA-P working tree + dump). Part 1 (§1-§14) stays
valid: it removes repeated restriction work per row. Part 2 is about the
number of rows.

Summary.

- Root cause. The `replace*` hand-off rows grow because the refinement of MAY
  demand (one field per round trip, the FL+1 caps) runs over a loop and a
  recursion on `Object`-typed containers. Each level can be any of up to 42
  model fields. The forward NORMAL facts of the loop head grow in the same way
  (398 → 1,942 → 3,041 prefix points at b3 → b5 → b7). So this is a fact
  explosion of one owner, bounded only by the field limit K, which grows every
  run. 95-97 % of the rows are dominated by a more general row of the same
  owner.
- L1-C (drop every dominated row) bounds the growth and keeps the project
  reports, but it drops the one-step refinements that the acyclic fixtures
  need (§L1b-6).
- Backing does not separate the two classes. The fixture rows and more than
  99 % of the `replace*` rows have a forward NORMAL fact at or below them
  (§L1b-7, §L1b-8). Rule L1-B (keep the backed rows) keeps every result, but
  Conductor still times out at run 8.
- [WITHDRAWN in part 3, §L1b-15: the width does not separate; L1-K changes
  results for any fixed W.] The separating property is the WIDTH of the refinement below a dominating
  row: 1 at every node of the fixtures, up to 42 in `replace*` (§L1b-9).
- Rule L1-K (breadth cap W at the hand-off) drops dominated rows only below
  nodes wider than W. With W = 4, Conductor ends at the run limit (run 11,
  236 s; native times out at run 8, 1,054 s), and the `replace*` rows reach a
  fixed point of about 5,000. Every measured result stays equal: the fixtures,
  the dataflow suite (0 failures), the rule suite, and the OWASP, Stirling-PDF
  and Conductor reports with code flows.
- L1-K adds a policy constant W, like the FL+1 caps. The user decides whether
  to accept a breadth cap, and its value (D-L1b-1, D-L1b-2).
- L1-W (L1-C on call-cycle owners) is a scope switch. It stays a measured
  ablation (§L1b-9.2).

## L1b-0. Notation (additions)

| Term | Meaning |
| --- | --- |
| row | One hand-off row `(entry ⇒ exit)` of one owner. Forward barrier: entry = forward conclusion leaf, exit = forward premise member. Backward barrier: entry = backward conclusion (forward-premise side), exit = backward premise (`projectSummaryGuidance`, driver/HandoffCompactor.kt:111). |
| owner (hand-off) | (method, context, block scope, exit port) = `HandoffOwner`, plus the protection flag. All `replace` rows are rows of its loop block (BlockId 2, entry ports 40 and 7). |
| `replace*` | The methods that match `ParametersUtils#replace`: `replace` (all overloads), `replaceList`, `replaceVariables`. A1 = `replace(Map, …)` with context `arg(0) == HashMap`. |
| C2 first-field emitter | CURRENT. A MAY entry at path q admits an actual fact below q as the initial `q.f.*`: one counted field below q, DEMAND layer (`RestrictedInitialPolicy.canEmitInitial`, ap/RestrictedInitialPolicy.kt:106-109). |
| C5 relative cut | CURRENT. A row with an exit of depth d cuts its results at d + 1 fields (`DemandStore.offerDataPair`, store/DemandStore.kt:282-310). |
| refinement | The deepening of a demand by these two steps, one field per round trip. Native uses it to reach exact points: exact C2 admission of NORMAL facts, and MUST covers (rule SA). |
| alphabet | The set of field names in the rows of one owner. |
| more general entry | e' ⊒ e: e' = e, or e' is MAY at a prefix of e's path (the whole path only if e is not MAY). Same base, same mark slot, empty field exclusions. The request language of R3 (spec/in-handoff-edge-compaction.md §2.1). |
| more general exit | p' ⊒ p: p' = p, or p' is STAR or MAY at a strict prefix of p's path, or STAR or MAY at p's path when p is EXACT. Same base, same mark slot, empty field exclusions. The C5 output selector. |
| dominated row | X = (e ⇒ p) when its owner has Y = (e' ⇒ p') ≠ X with e' ⊒ e and p' ⊒ p. Class SAME_ENTRY: e' = e (C2 does not change). Class BOTH: e' ≠ e. MUST tails, ZERO, Target, static bases and non-empty exclusions are only equal to themselves. |
| kept row | A row that is not dominated (a maximal row). |
| call cycle | A strongly connected component with an edge inside it, in the graph of subscribed calls (caller method → callee method, contexts ignored). |
| forward-premise side | The side of a row that C2 admits in the next forward run: the exit of a forward row, the entry of a backward row. |
| B(o), M(o) | Backing record of owner o = (method, block) (prototype `store/L1Backing.kt`). B: every prefix of every leaf path of the forward NORMAL actual facts that C2 offered to o. M: the leaf paths of those facts with a MUST tail. Cumulative over the forward runs. |
| backed | A pattern p is backed at o when p's path is in B(o) (a NORMAL leaf at p or below p), or a prefix of p's path is in M(o) (a NORMAL MUST leaf above p). |
| width(side, node) | In one group: the number of distinct next fields below `node` among the entry (or exit) patterns of the rows. |
| L1-C / L1-B / L1-K / L1-W | Hand-off covers of this part: drop dominated rows (C); keep the backed ones (B); drop only below nodes wider than W (K); C on call-cycle owners only (W, ablation). |

## L1b-1. Shape of the rows (question a)

Data: native Conductor launch with the hand-off dump (`l1/dump-conductor`,
head `16feb845f`; runs 4/6/7/8 = 105.0/326.3/25.3/509.9 s, run 8 time-out as
before). The dump has every row of `replace*` at barriers 2-7.

Forward barriers, owner A1, unique rows (OBSERVED, `tools/rowshape.py`):

| Barrier | Rows | Distinct exits (premises) | Distinct entries (conclusions) | Max rows per premise | Alphabet | Exit depth 0/1/2/3/4 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| b3 | 394 | 35 | 89 | 36 | 17 | 41/265/88/0/0 |
| b5 | 4,839 | 144 | 569 | 390 | 40 | 47/289/2,585/1,918/0 |
| b7 | 16,771 | 462 | 1,050 | 760 | 41 | 51/364/10,020/6,334/2 |

Backward b6 (A1): 37,913 rows, 227 entries, 5,165 exits (b4: 7,233 rows, 143
entries, 713 exits). `replace*` gives 90 % of all hand-off rows at b6 (74,579
of 83,077) and 80 % at b7 (34,511 of 43,062).

Which dimension grows (OBSERVED):

1. Premises grow most: ×3.2 from b5 to b7 (144 → 462). The rows of the 318
   new premises are 11,633 of 16,771 (69 %). Conclusions grow ×1.8.
2. Not depth: the rows at depth 2 and 3 grow (2,585 → 10,020; 1,918 → 6,334);
   depth 4 has 2 rows. The field limit of run 5 (4) already allowed depth 3.
   The cap-5 ablation of part 1 (A1) did not bind at b7.
3. Not new fields: the alphabet is complete at b5 (40 → 41).
4. New combinations of known fields: distinct 2-field premise prefixes
   68 → 174 (41² = 1,681 are possible).

The alphabet is the model fields of every Iterator / Map / Map.Entry / Pair /
headers class that call resolution gives for an `Object`-typed value:
`Iterator#Element` (10,642 rows at b7), `Map$Entry#Value` (8,038),
`Map$Entry#entryData` (5,562), `Map#MapValue` (4,729), `Map#MapKey` (3,818),
`MutablePair#right`, `ImmutablePair#right`, `Iterable#Element`,
`HeaderIterator#headers`, `HeaderElementIterator#headerElements`,
`StrTokenizer#inputContent`, … The type filter cannot remove type-impossible
pairs such as `HeaderElementIterator#headerElements.Bindings#entries`, because
the map values are `Object`.

Answer (a): the growth is a product of field choices. Each new premise is an
old premise plus one alphabet field (317 of 318, §L1b-2). The recursion adds one
field per level (map value, list element, iterator element), and each level can
be any alphabet field (INFERENCE from the lineage and the field names).

There are no ZERO entries, ZERO exits or Target rows in `replace*` at any
barrier b3-b7 (OBSERVED). All rows are DATA rows of DEMAND summaries.

## L1b-2. The maker of the new rows (question b)

Lineage b5 → b7, A1 (OBSERVED, `tools/rowlineage.py`, `tools/maker.py`):

| Quantity | Value |
| --- | ---: |
| New premises at b7 | 318 |
| … one field longer than a b5 premise (same base and mark) | 317 |
| … tail STAR / EXACT / MAY | 269 / 41 / 7 |
| … equal to a b6 entry (a backward conclusion) | 24 |
| b6 entries: tail MAY / EXACT / STAR | 139 / 109 / 2 |

The step (VERIFIED in code; the lineage agrees):

1. Backward run 6 cuts the result of each b5 row at depth(exit) + 1 (C5
   relative cut). The cut results are MAY backward conclusions.
2. Barrier 6 hands them off as MAY entries.
3. Forward run 7 admits each actual fact at the loop head below a MAY entry q
   as `q.f.*` (C2 first-field emitter). The actual facts at the loop head come
   from the summaries of `replace`/`replaceList` that the loop body applies (the
   recursion), so f ranges over the alphabet.
4. Each new premise gives 37 conclusions (rows) on average at barrier 7.

The new premises are first-field emissions below the b6 MAY entries (only 24 of
318 are the entries themselves). Not the maker: the loop output restriction (it
follows the rows, part 1 §2.2); MAY → exact refinement (41 of 318 new premises
are EXACT); the backward answer of a target (there are no Target rows).

Steps 1 and 3 are the FL+1 caps (C5 FL(Dp)+1, C2 FL(Dc)+1). They work as
designed: depth grows by at most one field per round trip. They do not limit
the breadth of one level.

The owner trace (`OwnerTrace`, F1 branch) was not used. The dump records every
row of the owner at every barrier; this names the step. It does not show the
order of events inside a run (blind spot B1).

## L1b-3. Cover (question c)

Static census on the native rows (OBSERVED, `tools/rowdomfast.py`, the same rule
as `driver/L1RowCover.kt` mode `all`), `replace*`, all contexts:

| Barrier | Rows | Dominated | Kept | Dominated, class SAME_ENTRY |
| --- | ---: | ---: | ---: | ---: |
| b2 | 9,906 | 4,712 (47.6 %) | 5,194 | 2,977 |
| b3 | 1,607 | 1,078 (67.1 %) | 529 | 750 |
| b4 | 20,087 | 17,841 (88.8 %) | 2,246 | 5,867 |
| b5 | 11,860 | 11,235 (94.7 %) | 625 | 1,923 |
| b6 | 74,579 | 72,351 (97.0 %) | 2,228 | 45,464 |
| b7 | 34,511 | 33,311 (96.5 %) | 1,200 | 4,864 |

Classes of the question:

- Same lane, in-layer: all rows are DEMAND DATA rows, so the cover above is
  in-layer. Same premise only (R3, conclusion cover): b7 A1 keeps 14,285 of
  16,771 rows (−15 %). The premise cover gives the rest.
- Cross-layer N covers D: inside `demandEdges` this is rule HZ, which acts only
  on ZERO premises (HZ2). `replace*` has no ZERO rows, so HZ cannot act.
- ZERO vs non-ZERO: there are no ZERO rows. SA (ZERO only), HZ and HTP cannot
  remove them.
- Variants (static census, all methods of the dump, kept rows b5/b6/b7 of
  11,860/74,579/34,511): `all` 625/2,228/1,200; entry only at the same path
  (`pointEntry`) 9,548/29,015/28,829; exit only at the same path
  (`samePathExit`) 11,314/54,853/32,264; `sameEntry` 9,937/29,115/29,647.
  Only a cover that makes BOTH the entry and the exit shallower removes the
  growth.

Arms of the sibling proposals (single launches, Conductor, OBSERVED):

| Arm | `replace*` rows b3/b5/b6/b7 | All rows b5/b6/b7 | Runs 4/6/8 (s) | Reports |
| --- | --- | --- | --- | --- |
| native (`dump-conductor`) | 1,607 / 11,860 / 74,579 / 34,511 | 18,989 / 83,077 / 43,062 | 105.0 / 326.3 / 509.9 t/o | 7 |
| F1 replay batch (`f1arm-conductor`) | b3 equal, b5 +6.7 %, b7 +0.1 % (A1 view) | 19,875 / 83,207 / 42,908 | 90.9 / 279.9 / 558.1 t/o | equal |
| O1 SA-P (`o1arm-conductor`, o1Sa=all) | 1,606 / 11,699 / 74,602 / 34,620 | 18,897 / 83,169 / 43,679 | 87.7 / 282.8 / 563.7 t/o | equal |

Neither sibling proposal changes the `replace*` rows. Both make runs 4 and 6
faster (13-17 %); run 8 still times out. SA-P covers replies under MUST results;
the `replace*` rows have no MUST tails.

## L1b-4. Is it a fact explosion that the core must stop? (question d)

Yes (INFERENCE from §L1b-1/§L1b-2 and the code):

- The rows of one owner are bounded only by the field limit K: at most
  (rows per premise) · Σ_{d ≤ K} |A|^d for an alphabet A.
- K grows by one per run (`REPEAT_RUN1`) and each round trip fills one more
  level. The shallow MAY rows of a recursive owner never leave (the recursion
  keeps them open), so native has no end before the run limit.
- The input that makes the alphabet (resolution of `Iterator.next`,
  `Map.Entry.getValue` on `Object`) is an outer input. By the robustness
  requirement, the core must not depend on it.

From b5 on, 95-97 % of the rows are dominated, and the kept rows stay small.
The explosion is in questions that a more general question of the same owner
already asks.

Addition (OBSERVED, `rcb-conductor`, backing record of the forward C2 offers,
`tools/backcensus.py`): the actual facts below the MAY entries include forward
NORMAL facts, and these grow too. Forward NORMAL prefix points of the
`replace*` loop block (block 2):

| Barrier | Points | `replace(Map, …)` A1 | Depth 0/1/2/3/4/5/6 | Fields |
| --- | ---: | ---: | --- | ---: |
| b3 | 398 | 117 | 77/176/145/0/0/0/0 | 13 |
| b5 | 1,942 | 759 | 77/452/1,009/328/76/0/0 | 25 |
| b7 | 3,041 | 1,001 | 77/644/1,439/667/188/22/4 | 49 |

So the explosion is not only in the demand rows. The forward NORMAL facts of the
loop head grow in breadth and depth, run over run, through the same
`Object`-typed model fields. A restricted forward run admits NORMAL facts only
under the demand, so the NORMAL facts and the demand rows grow together.

## L1b-5. Ablation rule L1-C. Row cover at the hand-off (prototype, NOT WI)

```text
handoff(complete run):                     # driver/HandOff.toCompacted
    selection = compactor.select(origins)  # CURRENT exact-service compaction
    for each group G = (owner, protection flag):          # NEW (L1-C)
        drop every row of G that is dominated in G
    demand = builder(kept rows)            # CURRENT
```

- Domination uses only the rows of one group at one barrier. The kept set is
  the set of maximal rows; it does not depend on arrival order (PROVED
  `kept_same_members`).
- Each dropped row has a kept row that is at least as general (PROVED
  `exists_kept_above'`), so an owner has no rows iff it had none before
  (PROVED `kept_eq_nil_iff`): the NO_DEMAND_EDGE end test sees the same
  emptiness at the same barrier.
- If the C2 emissions and C5 outputs of a row are covered by those of each
  more general row, each answer of a dropped row is covered by an answer of a
  kept row (PROVED `service_covered`; the law is a hypothesis).
- The answers are not the same (PROVED counterexample `exact_service_changes`):
  a more general row gives a shallower C5 cut and a shallower C2 emission. This
  is the open R3 obligation "eventual native refinement"
  (spec/in-handoff-edge-compaction.md §2.4). L1-C contains R3 and extends it to
  premises.
- Cost: hash lookups of the candidate generalizations, at most
  (|e| + 2)(2|p| + 3) per row; 12-30 ms per Conductor barrier (OBSERVED).

## L1b-6. Measurements of L1-C (single launches, lock held, standard configurations)

| Project / arm | End | Total | Runs | Reports vs native |
| --- | --- | ---: | --- | --- |
| Conductor native (`dump-conductor`) | time-out run 8 | 1,053.8 s | 4/6/8 = 105.0/326.3/509.9* | 7 |
| Conductor L1-C `all` (`rc-conductor`) | RUN_LIMIT run 11 | 214.2 s | 4/6/8/10 = 19.9/21.7/27.6/32.6 | equal (7; with code flows) |
| Conductor L1-C `sameEntry` (`rcse-conductor`) | time-out run 8 | 1,048.7 s | 4/6/8 = 114.6/229.3/583.0* | equal (7) |
| OWASP native (`native-OWASP`, part 1) | RUN_LIMIT run 11 | 120.2 s | 1 = 77.1 | 2,633 |
| OWASP L1-C `all` (`rc-OWASP`) | NO_DEMAND_EDGE run 7 | 145.6 s | 1 = 97.5 | equal (2,633; with code flows) |
| Stirling-PDF L1-C | not run (L1-C fails the fixture gate) | | | |

- Conductor `all`: hand-off rows per barrier stay 4,170-10,297 (native
  17,252-83,077). The `replace*` rows (before the cover) reach a fixed point:
  b7 4,923, b9 4,982, b11 4,977; A1 1,749/1,793/1,791 unique rows; alphabet 19.
  GC pauses 15.2 s in 950 pauses (native 20.4 s in 2,399 pauses up to run 8).
- OWASP `all`: the analysis ends by empty demand at run 7 (native: run limit).
  The total is longer only in runs 1-2, where L1-C does nothing (load 2.7-5.3).
  This also touches O1 (the OWASP cycle); the O1 fork must check it.
- Conductor `sameEntry`: the b7 hand-off keeps 25,753 of 33,928 rows; no bound. C2 does not
  change in this variant, so it is the cover with the smallest semantic change; it is too weak.
- Dataflow suite with `all` (`suite-rc-dataflow`): 2,837 tests, 5 failures.
  - `FrontierPropertyTest` (stored demand counts 5 → 3) and
    `MustCoverApplyPairTest` T21 (row counts {2=2} → {2=1}; its report is
    equal): these pin intermediate counts. Expected by design.
  - `AcyclicTerminationBaselineTest`: RESULT CHANGES.
    `rootMayRenewal`: native ends by empty demand at run 9; L1-C runs to the
    limit (run 101, 2 pairs and 1 target stay). `nestedSavedReplay` and
    `overwriteSavedReplay`: the single finding is confirmed in native and
    provisional with L1-C.

So L1-C stops the growth and keeps the project reports, but it violates the
requirement that acyclic code converges and the result gate. The fixtures are
acyclic (`entry` calls `choose` twice); the dropped deeper rows are the
refinement that resolves the shallow MAY (rule SA's MUST cover and the exact
NORMAL admission need them).

Why these rows matter for the fixtures, and why the `replace*` rows do not
have the same role, is §L1b-7.

## L1b-7. Why the fixtures need the dominated rows, and the `replace*` rows do not

Data: fixture dumps with the forward backing record (`l1/fx-<case>-off/handoff`,
`tools/fxdom.py`). B(o) = the prefixes of the leaf paths of the forward NORMAL
actual facts that C2 offered to owner o (cumulative). M(o) = the NORMAL leaves
with a MUST tail.

The rows that L1-C drops (all of them, OBSERVED), with the exact point that
each one reaches in native:

| Case | Barrier | Dropped row (entry ⇒ exit) | Dominator | Forward-premise side | Forward NORMAL fact at the side | Exact point |
| --- | --- | --- | --- | --- | --- | --- |
| `rootMayRenewal` | b3 F | `ret.MAY ⇒ x.f.*` | `ret.MAY ⇒ x.*` | `x.f` | MUST leaf `x.f` (producer `l0.f`, call 1) | MUST cover of `x.f` (SA) |
| | b6 B | `x.f.g.MAY ⇒ ret.f.*` | `x.f.MAY ⇒ ret.*` | `x.f.g` | below MUST leaf `x.f` | MUST cover of the read `x.f.g` (SA) |
| | b7 F | `ret.f.MAY ⇒ x.f.f.*` | `ret.f.MAY ⇒ x.f.*` | `x.f.f` | MUST leaf `x.f.f` (`l1.f = l0`, call 2) | MUST cover of `x.f.f` (SA) |
| | b8 B | `x.f.g.MAY ⇒ ret.f.g.*` | `x.f.g.MAY ⇒ ret.f.*` | `x.f.g` | below MUST leaf `x.f` | MUST cover of `x.f.g` (SA) |
| `nestedSavedReplay`, `overwriteSavedReplay` (`choose` and `wrapper`) | each odd b | `ret.MAY ⇒ x.f.*` | `ret.MAY ⇒ x.*` | `x.f` | NORMAL leaf `x.f.g` (producer `l0.f.g`) | exact admission at `x.f` |
| | each even b | `x.MAY ⇒ ret.f.*` | `x.MAY ⇒ ret.*` | `x` | NORMAL leaves below `x` | exact admission at `x` |

(`x` = `arg(0)`, `ret` = return value; fields `Box#f`, `Box#g` shortened.)

So every row that the fixtures need is BACKED: its forward-premise side has a
forward NORMAL fact at it or below it, or a NORMAL MUST leaf above it. The
deeper row is the step that takes the refinement from the shallow MAY to that
exact point (the exact C2 admission or the MUST cover of rule SA). L1-C drops
it; then rootMayRenewal keeps a target and 2 pairs to run 101, and the nested
cases lose the exact point (confirmed → provisional).

The `replace*` rows are backed too (§L1b-8, OBSERVED): from b5 on, more than
99 % of the rows that L1-C drops have a forward NORMAL fact at or below their
forward-premise side, or a NORMAL MUST leaf above it. So "backed by a fact that
can reach an exact point" does not separate the two classes.

The backing over the runs (OBSERVED, B = forward NORMAL prefix record of the owner):

| Owner | B over the barriers | Rows over the barriers |
| --- | --- | --- |
| `rootMayRenewal`, `choose` | 3 points at b3, b5, b7, b9 (fixed) | 1-2 rows per barrier |
| `nestedSavedReplay`, `wrapper` | 3 → 6 → 9 points (b3 → b5 → b7), then fixed | 2 per barrier |
| `replace*` loop block | 398 → 1,942 → 3,041 points (b3 → b5 → b7), fields 13 → 25 → 49 | 1,607 → 11,860 → 34,511 (b3 → b5 → b7) |

In the fixtures the NORMAL facts of the owner reach a fixed point after a few
runs; the refinement then follows a fixed set of NORMAL paths to the exact
points, and it ends. In `replace*` the NORMAL facts themselves grow every run
(loop and recursion over `Object` fields), so the refinement has new NORMAL
paths to follow at each barrier (INFERENCE from the two tables).

Two properties separate the classes; backing is not one of them:

1. The growth of the owner's facts over the runs. A rule that tests it detects
   a recurrence of the owner's facts: in effect a cycle test, the same class as
   L1-W (§L1b-9.2). Not proposed.
2. The shape of the refinement at one barrier: in the fixtures each dominating
   row has ONE finer row (a path to the exact point); in `replace*` a
   dominating row has up to 42 sibling finer rows, one per alphabet field
   (§L1b-9, node width). This is a property of the rows of one group. Rule
   L1-K uses it.

## L1b-8. Rule L1-B. Row cover that keeps backed rows (prototype, NOT a bound)

L1-B is the rule of the question "keep a finer row only when a fact that can
reach an exact point backs it". It has no call-graph condition.

```text
forward run (C2: DemandStore.scanLocalInitials and DemandStore.initials):   # NEW (record)
    for each actual fact a that C2 offers to owner o = (method, block):
        if a.layer == NORMAL:
            B(o) += every prefix of every leaf path of a
            M(o) += the leaf paths of a with a MUST tail
backed(o, p) := p.path ∈ B(o)                  # a NORMAL leaf at p or below p
             or some prefix of p.path ∈ M(o)   # a NORMAL MUST leaf above p

handoff(barrier N):                            # driver/HandOff.toCompacted
    selection = compactor.select(origins)      # CURRENT exact-service compaction
    for each group G = (owner, protection flag):                     # NEW (L1-B)
        for each row X = (e ⇒ p) of G that is dominated in G (L1-C):
            side = p if barrier N is forward else e                  # the forward-premise side
            if backed(owner, side): keep X
            else: drop X
    demand = builder(kept rows)                # CURRENT
```

- The forward-premise side is the side that C2 admits in the next forward run:
  the exit of a forward row, the entry of a backward row.
- An exact point needs a forward NORMAL fact: the exact C2 admission is at the
  demand path with a NORMAL actual at it or below it, and the MUST cover (SA)
  needs a NORMAL MUST leaf at a prefix (C2 branch `p.startsWith(q)`). The field
  limit cut moves a NORMAL fact to the DEMAND layer with a MAY tail
  (`limitFacts`, ap/Limit.kt), so M holds only MUST leaves.
- B and M only grow. A dropped row stays covered by a kept row that is at least
  as general (PROVED `exists_keptB_above`). With all rows backed, L1-B changes
  nothing (PROVED `keptB_all_backed`).
- B is empty at barrier 2 (run 1 does not use C2), so at barrier 2 L1-B is
  L1-C (blind spot B6).

Measurements (single launches; prototype `l1RowCover=backed`, branch
`proto/l1b-backed-20261201`):

| Gate | Result |
| --- | --- |
| Fixtures (`fx-<case>-backed`) | `rootMayRenewal` NO_DEMAND_EDGE run 9, confirmed 1 (= native); `nestedSavedReplay`, `overwriteSavedReplay` RUN_LIMIT run 101, pairs 5, confirmed 1 (= native) |
| Dataflow suite (`suite-rcb-dataflow`) | 2,837 tests, 2 failures: `FrontierPropertyTest` and `MustCoverApplyPairTest` T21 (both pin the stored row counts of barrier 2; same as L1-C). All 6 acyclic baselines and the recursion tests pass |
| Rule suite (`rules-rcb` vs `rules-native-b`) | equal: 786 success, 0 FN, 0 FP, 22 disabled |
| Conductor (`rcb-conductor`) | time-out run 8 (753.2 s), total 1,053.9 s; runs 4/6 = 41.3/152.4 s (native 105.0/326.3); 7 results, equal with code flows |
| OWASP (`rcb-OWASP`) | NO_DEMAND_EDGE run 7, 120.4 s (native RUN_LIMIT run 11, 120.2 s); 2,633 results, equal with code flows. L1-B drops rows only at b2 (1,151; B is empty there), then 0 |
| Stirling-PDF (`rcb-Stirling-PDF`) | RUN_LIMIT run 11, 65.2 s (native 91.5 s); 34 results, equal with code flows; drops at b2 (405) and b4 (41) only |

Census of the `replace*` rows that L1-C would drop, and how many of them L1-B
keeps (OBSERVED; "side in B" counts only the prefix record, the run log adds the
MUST covers):

| Barrier | Rows | Dominated | Side in B | Run log, all owners: dropped / kept as backed |
| --- | ---: | ---: | ---: | --- |
| b2 B | 9,882 | 4,688 | 0 | 13,951 / 0 |
| b3 F | 1,436 | 577 | 443 | 280 / 10,228 |
| b4 B | 12,088 | 9,849 | 5,697 | 4,957 / 9,646 |
| b5 F | 6,498 | 5,891 | 5,811 | 28 / 10,025 |
| b6 B | 34,085 | 31,677 | 19,040 | 66 / 36,370 |
| b7 F | 22,006 | 20,894 | 8,078 | 10 / 26,826 |

From b5 on, more than 99 % of the dominated rows are backed (the depth-3 sides
at b6/b7 are under NORMAL MUST leaves). L1-B removes the unbacked backward rows
of b2 and b4 (runs 4 and 6 are 2.5× and 2.1× faster), but it does not bound the
growth.

The OWASP end by empty demand comes only from the barrier-2 drops, where L1-B
is L1-C because B is still empty (blind spot B6). It is the same end as L1-C on
OWASP (§L1b-6) and a datum for O1, not an effect of the backing.

## L1b-9. Bound options (for the user's decision)

No rule based on the backing of a row (a fact that can reach an exact point)
bounds `replace*` (§L1b-8). The property that separates the two classes inside
one barrier is the SHAPE of the refinement below a dominating row:

| Owner | Node width (distinct next fields below one node, per side, per barrier) |
| --- | --- |
| fixtures (all 3 cases, all barriers) | max 1 (each dominator has one finer row: a path to the exact point) |
| `replace*` native b2-b7 | max 17 → 40 → 42; nodes wider than 4: 138 / 41 / 216 / 120 / 651 / 173 |

(OBSERVED, `tools/widths.py`.) A fixture row is one step along a path to an exact
NORMAL point. A `replace*` row is one of up to 42 sibling refinements of one MAY
question, one per field of the alphabet. Rule L1-K uses this property. It is a
property of the rows of one group; it has no call-graph condition.

### L1b-9.1 Rule L1-K. Breadth cap at the hand-off (WITHDRAWN in part 3, §L1b-15.3)

The FL+1 caps bound the depth that one round trip adds. L1-K bounds the breadth
of one node of the refinement tree. It is a structural bound for all code, with
no call-graph condition and no report condition.

```text
handoff(barrier N):
    selection = compactor.select(origins)                 # CURRENT
    for each group G = (owner, protection flag):          # NEW (L1-K)
        width(side, node) = number of distinct next fields below `node`
                            among the `side` patterns (entry or exit) of G
        for each row X of G:
            if some row Y of G dominates X (L1-C) and, on a side s,
               Y.s is at a strictly shorter path n of X.s and width(s, n) > W:
                drop X                                     # the node is wider than W: Y answers for it
    demand = builder(kept rows)                            # CURRENT
```

- A node with at most W refined children keeps every child row, so the
  refinement through it is native. A node with more than W children keeps
  only its general row: the refinement below it stops at that node.
- The fixture refinement has width 1 at every node, so the fixtures are native
  for any W ≥ 1 (OBSERVED below for W = 4).
- With L1-C (W = 0) the `replace*` rows reach a fixed point (§L1b-6). With
  W ≥ 1 the bound is the number of rows of a group whose nodes all have at most
  W children: at most Σ_{d ≤ K} W^d per maximal row, still a function of K. A
  clear end needs the wide nodes near the root, as in `replace*` (alphabet
  13-49 at the first levels).
- Cost: precision. In code where one node has more than W refined NORMAL
  children, the refinement below that node stops at the general row. The
  answers are then coarser (shallower C5 cut, first-field C2 emission), as for
  L1-C. W is a policy constant like the FL+1 caps. The user decides W.
- Prototype: `l1RowCover=wide`, `l1Width=W` (default 4), driver/L1RowCover.kt.

Measurements (W = 4, single launches, branch `proto/l1b-backed-20261201`,
`l1RowCover=wide`):

| Gate | Result |
| --- | --- |
| Fixtures (`fx-<case>-wide`) | `rootMayRenewal` NO_DEMAND_EDGE run 9, confirmed 1; `nestedSavedReplay`, `overwriteSavedReplay` RUN_LIMIT run 101, pairs 5, confirmed 1 (all = native) |
| Dataflow suite (`suite-rck-dataflow`) | 2,837 tests, 0 failures (the 6 acyclic baselines, the recursion tests, and the two count tests that fail with L1-C and L1-B) |
| Rule suite (`rules-rck` vs `rules-native-b`) | equal: 786 success, 0 FN, 0 FP, 22 disabled |
| Conductor (`rck-conductor`) | COMPLETE/RUN_LIMIT run 11, 236.0 s (native: time-out run 8, 1,053.8 s); runs 4/6/8/10 = 23.2/25.1/35.3/36.7 s; 7 results, equal with code flows |
| OWASP (`rck-OWASP`) | RUN_LIMIT run 11, 132.3 s (native 120.2 s; run 1 80.9 vs 77.1 s under load 3.7-4.9); 2,633 results, equal with code flows |
| Stirling-PDF (`rck-Stirling-PDF`) | RUN_LIMIT run 11, 79.0 s (native 91.5 s); 34 results, equal with code flows |

The `replace*` rows before the cover reach a fixed point: b3/b5/b7/b9/b11 =
1,446 / 3,996 / 5,029 / 4,939 / 4,929 (native b5/b7: 11,860 / 34,511). All
hand-off rows per barrier stay 11,361-22,338 from b3 to b11. L1-K drops 12,560
rows at b2 and 5,128-13,130 per barrier after (Conductor); 0-31 per barrier on
OWASP; 0-159 per barrier on Stirling-PDF.

### L1b-9.2 Ablation L1-W. Row cover on call cycles (measured, NOT proposed)

L1-W applies L1-C only to owners whose method is on a call cycle of the
subscribed calls (`engine/L1CallCycles.kt`, iterative Tarjan per barrier). It is
a scope switch: it turns the cover off outside a call-graph scope
(feedback-scope-switch-is-a-hack). It is kept only as a measured ablation: it
shows what the cover gives when the scope is exactly the recursion.

Measurements (single launches, `l1RowCover=cyclic`):

| Gate | Result |
| --- | --- |
| Dataflow suite (`suite-rcw-dataflow`) | 2,837 tests, 0 failures (the fixtures have no call cycle) |
| Rule suite (`rules-rcw`) | equal: 786 success, 0 FN, 0 FP, 22 disabled |
| Conductor (`rcw-conductor`) | COMPLETE/RUN_LIMIT run 11, 221.6 s; runs 4/6/8/10 = 20.4/22.9/29.0/34.7 s; 7 results, equal with code flows; 1,373 methods on call cycles (contexts ignored) |
| OWASP, Stirling-PDF (part 3: `rcw-OWASP`, `rcw-Stirling-PDF`) | RUN_LIMIT run 11 both; 121.7 s (native 120.2) and 64.9 s (native 91.5); results equal with code flows |

L1-W and L1-K give the same bound on Conductor (221.6 s vs 236.0 s, n = 1).
L1-K gets it from a property of the rows; L1-W from the call graph.

## L1b-10. WI classification

| Rule | Bound on Conductor | Fixtures (3) | Result gate (OWASP, Stirling-PDF, Conductor, rule suite) | Condition class | Verdict |
| --- | --- | --- | --- | --- | --- |
| L1-C (all dominated rows) | yes: RUN_LIMIT run 11, 214 s | FAIL (2 confirmed → provisional, 1 no end) | equal (Stirling not run) | rows of one barrier | NOT WI |
| L1-C `sameEntry` | no (time-out run 8) | not run | equal (Conductor) | rows of one barrier | NOT WI |
| L1-B (keep backed rows) | no (time-out run 8; runs 4/6 2.5×/2.1× faster) | pass (= native) | equal | facts of the owner | NOT WI as the L1b bound; safe partial |
| L1-K (breadth cap W = 4) | yes: RUN_LIMIT run 11, 236 s | pass on the 3 baselines; FAILS the review fixtures (§L1b-15.2) | equal on the 4 projects/suites | rows of one barrier + constant W | NOT WI (refuted, part 3) |
| L1-W (L1-C on call cycles) | yes: RUN_LIMIT run 11, 222 s | pass | equal (Conductor, rule suite; OWASP and Stirling-PDF not run) | call graph (scope switch) | ablation only |

[Part 3: L1-K is refuted, §L1b-15.] WI = well-founded improvement: a bound with no result change. L1-K is the only
candidate that bounds Conductor and keeps every measured result. It is WI on
the measured gates, but it adds a policy constant W (like the FL+1 caps) whose
precision cost in code with wide NORMAL refinement is not measured by any gate
(the gates show no case). So it needs the user's decision (D-L1b-1, D-L1b-2).
L1-W is a scope switch.

## L1b-11. Proofs

`spec/lean/ApSpec/RowCover.lean` (core Lean 4, no Mathlib, registered in
`spec/lean/ApSpec.lean`):

- L1-C: `mem_kept`, `kept_same_members` (order and duplicate independence),
  `exists_kept_above'` (every row has a kept row at least as general),
  `kept_eq_nil_iff` (the empty-demand end test does not change),
  `service_covered` (answers of dropped rows are covered by answers of kept
  rows, under the monotone-service hypothesis), counterexample
  `exact_service_changes` (the answers are not equal).
- L1-B: `kept_sub_keptB`, `exists_keptB_above`, `keptB_all_backed`,
  `keptB_mono`, `dropped_unbacked`.
- L1-K is L1-B with `bk X := no dominator of X sits on a node wider than W`, so
  the L1-B theorems apply to it (with all nodes at most W wide, nothing
  changes: `keptB_all_backed`).
- L1-W: `keptW_acyclic`, `keptW_cyclic` (by definition).

Build: `lake build ApSpec.RowCover` succeeds with no warnings (1 Dec 2026,
under the projects lock). Axioms (`#print axioms`): `propext` and `Quot.sound`
only (`exact_service_changes` and `keptW_acyclic` use none); no `sorryAx`.

Not proved: the end of the refinement (no rule above proves an end on recursive
owners; L1-C and L1-K bound by measurement); equality of reports (measured).

## L1b-12. Open decisions

- D-L1b-1 (the main decision). Which bound for owners whose facts grow every
  run (loops and recursion over `Object` fields)?
  - (a) [WITHDRAWN in part 3] L1-K: breadth cap W at the hand-off, for all code (RECOMMENDED: the
    only measured bound with equal results on every gate). Cost: precision
    below nodes wider than W, not seen on any gate. Needs the value of W
    (D-L1b-2).
  - (b) L1-W: L1-C on call-cycle owners. A scope switch (the user rejected this
    class before). Misses loop-only growth and cycles that call resolution
    hides (B3, B4).
  - (c) No bound in L1b: keep native growth; L1-B can land as a safe partial
    (equal results everywhere measured; Conductor runs 4/6 2.5×/2.1× faster;
    Conductor still times out at run 8).
- D-L1b-2. The value of W for L1-K. Measured: W = 4 (fixtures need W ≥ 1;
  `replace*` nodes reach width 42). A larger W bounds later: the rows of a
  group grow up to the first level where all nodes are at most W wide.
- D-L1b-3. The alphabet (type-impossible field pairs on `Object`, e.g.
  `HeaderElementIterator#headerElements.Bindings#entries`) is an outer input.
  Make it a separate precision item, not part of the bound.
- D-L1b-4. L1-B at barrier 2: B is empty there, so L1-B is L1-C at barrier 2.
  The OWASP end by empty demand (run 7) comes from these drops. Record the
  NORMAL facts of run 1 too (then barrier 2 keeps them), or keep the current
  form. This touches O1.

## L1b-13. Blind spots

- B1. The in-run order of the maker steps is not traced (dump only).
- B2. The prototype records (call edges, backing) are global for one JVM; unit
  tests share one JVM. Landing: per analysis.
- B3. L1-W ignores contexts: a cycle through other contexts of the same
  methods counts.
- B4. Recursion through virtual dispatch on `Object` depends on call
  resolution (outer input) for the cycle itself.
- B5. One sample per launch (n = 1); per-run times vary ±15 % between launches.
- B6. B is empty at barrier 2 (run 1 does not use C2). The backing of the
  barrier-2 rows is not measured.
- B7. The census "side in B" does not see the MUST covers (M is not dumped);
  the run log counts both.
- B8. L1-K was measured with one W (4). The bound for other W is not measured.
- B9. L1-K keeps the field limit K growing per run; its bound on Conductor is
  measured to run 11 (the run limit), not proved.

## L1b-14. Evidence files (part 2)

| Path (under `l1/`) | Content |
| --- | --- |
| `dump-conductor/conductor/bidi/handoff/handoff-run{2..7}.txt` | native `replace*` rows (K/D, kind, protected, owner, row) |
| `f1arm-conductor-handoff/`, `o1arm-conductor/conductor/bidi/handoff/` | the same for the sibling arms |
| `rc-conductor/`, `rc-OWASP/`, `rcse-conductor/`, `suite-rc-dataflow/` | L1-C |
| `fx-<case>-{off,all,backed,wide}/` | fixture runs with the hand-off dump and the backing record |
| `rcb-conductor/` (with `handoff/backing-run*.txt`), `rcb-OWASP/`, `rcb-Stirling-PDF/`, `suite-rcb-dataflow/`, `rules-rcb/`, `rules-native-b/` | L1-B |
| `rck-*`, `suite-rck-dataflow/`, `rules-rck/` | L1-K (W = 4) |
| `rcw-conductor/`, `suite-rcw-dataflow/`, `rules-rcw/` | L1-W ablation |
| `tools/` | `rowshape.py`, `rowlineage.py`, `maker.py`, `rowcover.py`, `rowmin.py`, `rowdom.py`, `rowdomfast.py`, `fxdom.py`, `fxdom_lib.py`, `backcensus.py`, `sarif_eq.py` |
| `queue7.sh` … `queue18.sh`, `stepA.sh` … `stepD.sh` | launch scripts |

---

# Part 3 (L1b). Review of L1-K, recurrence as a row property, the decision

Status: 1 Dec 2026, after an independent adversarial review of parts 1-2.
Branch `proto/l1c-recurrence-20261201` (from `proto/l1b-backed-20261201`). Part 3
supersedes the L1-K proposal of part 2 (§L1b-9.1, §L1b-10, D-L1b-1 (a)).

Summary.

- L1-K is WITHDRAWN. It changes results for every fixed W (acyclic DTO shapes
  with W + 1 tainted sibling fields). It stays a measured, refuted arm.
- The counterexamples are now fixtures (`AcyclicWideSiblingTest`, 11 cases).
  Native, L1-B and L1-W keep all 11 native; L1-K (W = 4 and W = 8) and L1-C
  change results.
- No property of the rows separates the `replace*` growth from the acyclic
  refinement. The two recurrence candidates (a repeated field step; a finer
  premise made from the owner's own output) either miss the growth or hit
  acyclic rows. What remains is the call structure (L1-W) or growth that
  never stops over the runs, which a longer acyclic chain imitates.
- So the growth is the K-driven fact explosion of recursive `Object`-container
  code that the current design admits. The user decides (§L1b-15.5).

## L1b-15.1 Review findings, verified

| # | Review claim | My check | Verdict |
| --- | --- | --- | --- |
| R1 | L1-K changes results for any fixed W: `rootWide`/`nestedWide` (f + h1..h4, mark T) at W = 4, `rootWide9`/`nestedWide9` (f + h1..h8) at W = 8 | Re-run of the fixtures under every arm (§L1b-15.2) | CONFIRMED |
| R2 | L1-K drops through the entry OR the exit side; on Conductor 45-62 % of the drops at backward barriers come only from the C5 exit side (R3-style covers that the landed compactor refuses, driver/HandoffCompactor.kt:22-23) | Review tool `kside.py` on `rck-conductor`: only-exit-side drops b2 2,846/4,581, b4 5,399/9,672, b6 4,361/9,227, b8 4,275/10,338, b10 5,184/10,204 (41-62 %) | CONFIRMED |
| R3 | `widths()` (driver/L1RowCover.kt) counts the next fields of every row of the group, not the finer rows of each dominator | Code | CONFIRMED. The rule text of §L1b-9.1 says the same; its rationale ("the refinement below that dominator") does not match the code |
| R4 | The bound is not structural: L1-K removes only dominated rows; the maximal rows stay bounded only by the alphabet and K, as native. Most Conductor drops are outside `replace*` (452 of 9,101 at b3) | Code; `kside.py` gives 452 `replace*` drops at b3 against `dropped=9101` in the run log | CONFIRMED (part 2 B9 said "measured, not proved") |
| R5 | The OWASP run-2 heap (6.6 GB) also occurs without the memo | `gc_per_run.py`, max heap after a young or full GC in run 2: native 4,040 MB, L1-B 6,665 MB, L1-K 6,610 MB (no memo in either arm) | CONFIRMED. Part 1 (§13) updated: the run-2 heap is not memo data |
| R6 | L1-O exact (attack failed). Hardening: when the cached observation equals the baseline, still run the cheap probe; keep a shadow test | Not re-run | ACCEPTED as an implementation rule of L1-O |
| R7 | L1-R exact | Not re-run | Noted |

## L1b-15.2 The counterexamples as fixtures

`core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/AcyclicWideSiblingTest.kt`
(from the review test). The cases of `AcyclicTerminationBaselineTest` with extra
producers under the same root: `extra` = tainted siblings with the observed
mark T (a DTO with several tainted fields), `decoys` = siblings with a mark U
that no sink observes, `rootChain5` = five sequential calls of `choose`. All are
acyclic. Assertions: COMPLETE, one finding, confirmed; the `root*` cases end by
empty demand.

Results (OBSERVED, `l1/ws-<arm>`; "r9 E" = NO_DEMAND_EDGE at run 9, "L" =
RUN_LIMIT at run 101, c = confirmed, p = provisional, number = pairs left):

| Case | native | L1-K W=4 | L1-K W=8 | L1-C | L1-B | L1-W |
| --- | --- | --- | --- | --- | --- | --- |
| rootBase / rootDecoy | r9 E, c | r9 E, c | r9 E, c | **L 2, c** | r9 E, c | r9 E, c |
| rootWide (f+h1..h4) | r9 E, c | **L 2, c** | r9 E, c | **L 2, c** | r9 E, c | r9 E, c |
| rootWide9 (f+h1..h8) | r9 E, c | **L 2, c** | **L 2, c** | **L 2, c** | r9 E, c | r9 E, c |
| nestedBase / nestedDecoy / overwriteBase / overwriteDecoy | L 5, c | L 5, c | L 5, c | **L 3, p** | L 5, c | L 5, c |
| nestedWide | L 13, c | **L 3, p** | L 13, c | **L 3, p** | L 13, c | L 13, c |
| nestedWide9 | L 21, c | **L 3, p** | **L 3, p** | **L 3, p** | L 21, c | L 21, c |
| rootChain5 | L 4, c | L 4, c | L 4, c | L 2, c | L 4, c | L 4, c |

The dropped row is the same one as in the base fixtures: at b3 the dominator
`ret.MAY ⇒ x.*` of `rootWide` has five finer rows (`x.f.*`, `x.h1.*` …
`x.h4.*`); `x.f.*` is the step to the MUST cover of `x.f`. L1-K drops it at
every forward barrier, because the node `x` is wider than W.

Dataflow suite, native, with the new fixtures (`suite-native-c`): 2,848 tests,
0 failures.

## L1b-15.3 L1-K withdrawn

The node width is not a property of the refinement; it is the number of
tainted fields of one object. A DTO with W + 1 tainted fields is ordinary
acyclic code. So no fixed W keeps acyclic results, and L1-K is NOT WI for any W.
The code stays on the prototype branch as the arm `l1RowCover=wide`.

## L1b-15.4 Recurrence as a property of the rows

Two candidates, checked on the dumps (OBSERVED unless marked):

1. Lineage repeat: the new field step of a finer row repeats a field that is
   already on its forward-premise path. Census (`tools/repeatcensus.py`) of the
   dominated `replace*` rows with a repeated field: b2 0 of 4,712, b3 0 of
   1,078, b4 381 of 17,841, b5 327 of 11,235, b6 1,606 of 72,351, b7 489 of
   33,311 (at most 2.2 %). The growth is in combinations of DIFFERENT fields
   (`Map#MapValue.Iterator#Element.Map$Entry#Value` …), so this property
   cannot bound it. In the fixtures the only rows with a repeated step are the
   `x.f.f` rows of `rootMayRenewal`, `rootChain5` and `rootWide`
   (`ret.f.MAY ⇒ x.f.f.*`), made from `choose`'s own output of the previous
   call. The property misses the growth and hits acyclic rows.
2. Self provenance: the finer premise is made from facts that the same owner
   produced in the previous round trip. This is true for acyclic sequential
   composition: in `rootMayRenewal` the backing `x.f.f` of the b7 row is the
   output of `choose` in call 1 (`l1.f = l0`); in `nestedSavedReplay` the
   backing of `wrapper` grows 3 → 6 → 9 points over b3 → b7 from its own
   outputs of calls 1 and 2, and then stops. It is also true for the
   `replace*` loop and recursion. The rows of an owner merge all its call
   sites, so the rows do not show whether the owner's output came back through
   a caller's next call (finite) or through a cycle (recursion). To tell them
   apart, the rule must look at the call structure, which is L1-W.

Conclusion (INFERENCE from 1 and 2): no property of the rows at a barrier
separates the `replace*` growth from acyclic refinement. Two separators remain:

- the call structure (a cycle through the owner): L1-W, a scope switch;
- growth that never stops over the runs. A finite chain of N calls of one
  owner grows the same way for about N runs (`nestedSavedReplay`: 3 calls,
  growth for 3 forward runs), so any finite window is defeated by a longer
  chain. A window rule changes results for chains longer than the window.

So the `replace*` growth is the K-driven fact explosion of recursive
`Object`-container code that the current design admits: the field limit K
grows by one per run (`REPEAT_RUN1`), and each level can be any of up to 49
model fields (forward NORMAL facts of the loop head, §L1b-4). The FL+1 caps
bound the depth per round trip, not the run count.

## L1b-15.5 Decision for the user

| Option | What it does | Measured effect | Cost |
| --- | --- | --- | --- |
| (i) Accept | Land L1-O + L1-R (memo per quantum, part 1, WI); no bound in L1b | Conductor runs 4/6 −53 %/−28 %; still times out at run 8; results unaffected | Conductor (and any recursive `Object`-container code) runs to the time-out |
| (ii) L1-W, an explicit scope switch | L1-C on owners whose method is on a cycle of the subscribed calls | Conductor RUN_LIMIT run 11, 221.6 s, 7 results equal; OWASP RUN_LIMIT run 11, 121.7 s (native 120.2 s), 2,633 results equal; Stirling-PDF RUN_LIMIT run 11, 64.9 s (native 91.5 s), 34 results equal (all with code flows); dataflow suite 0 failures; the 11 new fixtures native; rule suite equal | The rejected class (scope switch). Inside a cycle it drops refinement rows, so a finding that needs deep refinement inside a recursion can change; no gate shows one. Misses loop-only growth; depends on call resolution for the cycle |
| (iii) L1-B as a safe partial, on top of (i) | Keep a dominated row when a forward NORMAL fact backs its forward-premise side | Conductor runs 4/6 2.5×/2.1× faster, still times out at run 8; results equal on Conductor, OWASP, Stirling-PDF, rule suite, the 3 baselines and the 11 new fixtures | No bound. At barrier 2 it acts as L1-C (B is empty there, B6); the dataflow suite has the 2 count-test failures of part 2 |

Recommendation: if the rule against scope switches stays, (i) + (iii); if the
user accepts a scope switch for recursion, (ii) (with (i)). Both are the
user's decision; none is WI by the gate rules as they stand.

## L1b-15.6 Evidence (part 3)

| Path (under `l1/`) | Content |
| --- | --- |
| `ws-{off,wide4,wide8,all,backed,cyclic}/` | `AcyclicWideSiblingTest` under each arm |
| `wsd-{rootChain5,rootWide,nestedWide}/handoff/` | native dumps with the backing record |
| `suite-native-c/` | dataflow suite with the new fixtures |
| `rcw-OWASP/`, `rcw-Stirling-PDF/` | L1-W on OWASP and Stirling-PDF |
| `tools/repeatcensus.py` | lineage-repeat census |
| `/drive-testcomp/opentaint-go-rules/tmp/adv-l1k-20261201/` | the review (test, dumps, `tools/kside.py`) |
