# Repeated fact emission in a single bidirectional run

21 December 2026. See the [failure trace](../reports/bidirectional-late-run-propagation-20261221.md),
the [19 December baseline](../reports/bidirectional-focused-canonicalization-landing-20261219.md)
and the [experiment log](status/design-loop-emission-progress.md).

**Keep the production engine unchanged.** With the loop observation
table, Conductor B4 finished 240.5 s earlier and Stirling completed a
slow F7. Conductor still timed out in B6. ThingsBoard exceeded both
clean peaks for resident set size (RSS). It made
zero lookups, so the measurements do not identify the cause of the
memory difference. The separate Stirling B6 call-output test saved
1.73 million emissions in one method. The evidence does not justify
paying for that check at every call.

The [design guide](../../spec/design-guide.md) marks a rule worth
implementing (WI) if it improves the measured cases without adverse effects.

| Candidate | Verdict |
| --- | --- |
| Skip live completion on a repeated packet | Reject. A native test loses a fresh delta. |
| Reuse a complete loop observation | Not WI. The measured process peak fails rule 6 on ThingsBoard. |
| Skip a terminal output on exact current TAINT membership | Not WI. Local ablation only. |

No rule qualified for a production proof. No Lean model, semantic
change or production switch was added.

## What can we skip?

There are two different operations. One computes a prediction. The other
updates the live store. Both can take the same input many times.

1. For a growing loop output, the analyzer predicts which starts and
   enclosing results the raw scalar and each shorter candidate can cause.
   The prediction reads frozen inputs. The analyzer can reuse a complete
   answer. This prevents a second emission of hypothetical facts to the
   local observer and a second propagation through saved records.
2. A live insertion reads the current store. Another packet can change
   the store between two equal offers. A previous zero delta gives no
   general permission to drop the next offer.

The [edge census](../reports/bidirectional-late-run-propagation-20261221.md)
counted historical novelty at the demand and summary barriers. That is the
measure of useful output across runs. A local duplicate count cannot tell
which future edge depends on an intermediate step. For example, Stirling
B6 still added 1,628 first-seen handoff edges and 2,344 first-seen summary
edges. The [deep relay](../reports/bidirectional-demand-row-campaign-20261112.md)
loses a confirmed finding when the driver drops a repeated FLOW row. The
field limit can increase on a later run. Keep the driver and the handoff.

### A native counterexample to a seen set

In the slow Conductor B6 trace, the two hot contexts of
`ParametersUtils.replace` had 5,463,971 zero deltas in 5,590,184 attempts.
The slow Stirling F7 trace had 1,943,294 in 2,551,187 at
`EmlProcessingUtils.decodeMimeHeader`. Two independent reviewers tested
whether a repeated packet can bypass completion. The following reduction
uses the native restriction and the restricted-run `ScopedEdgeStore`.
All offers use the same point, base and premise. They are DEMAND FLOW
packets with tail ANY and kind RW.

| Offer | Path | Mark exclusions | Effect |
| --- | --- | --- | --- |
| A | p | x, y | Insert A |
| A | p | x, y | No change |
| B | parent of p | x | Remove A by coverage |
| C | p | z | C survives |
| A | p | x, y | Emit p with no mark exclusions |

[`FlowGroup.insert`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt)
joins equal-root headers before it tests coverage. The intersection of
the exclusions of A and C is empty. The repeat therefore adds a fresh
packet. Run `LoopReplayCounterexampleTest` on commit `aa69b0741` or later
on the prototype branch. The nonempty consumer in this test is a fixture.
The trace did not record this exact five-offer order.

## One rule for the loop observer

Use the point where
[`MethodBlockRuntime.observe`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/MethodBlockRuntime.kt)
has the complete consumer query. This is after the ordinary probe for
trials. A rejected probe does no lookup. Every remaining scalar observation
in a work quantum does one table lookup. Each miss executes the native
observer. A hit returns its four frozen sets. The raw empty check and the
comparison of a cut with the current baseline still run. No entry records
the outcome of that comparison.

- Use the observer object, original premise object, full scalar `Facts`
  and whether a probe completed. One observer belongs to a parent scope
  and loop in a method runtime. The input exit selects live routing.
  The observer uses all frozen consumer routes for that scope and loop.
  Its output retains the saved row's actual enclosing exit.
- The key uses ordinary FLOW and TAINT equality. It includes the layer,
  base, tail, kind, exclusions, root and TAINT protection. The owner fixes
  the AP manager and mark catalog. Hash equality alone cannot give a hit.
- In a completed probe, an extra descriptor can cause early rejection.
  Every completed scan has exhausted the same frozen consumers. The
  expected set can affect rejection. It cannot change the contents of
  a completed bundle. Both materialized and scanning admission paths use
  the same emitter. A plain query uses a separate key.
- The [observer](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LoopConsumerObservation.kt)
  writes its own local result sets. It cannot publish a summary, subscribe,
  deliver a mark request or queue a successor. It reads the saved records,
  target view, demand, layout, liveness and method metadata for this run.
  The first full evaluation interns the initial values. Hits still check
  cancellation.
- Keep all live saved replay, admission, cover subtraction, completion
  insertion and routing, in their original order. Keep the current
  field transfer, premise matching, layers, sources, sinks and report
  policy. The selected semantic scope is unchanged.

The table belongs to `LoopQueryScratch`. A miss can insert one entry.
Skip insertion above 128 total result memberships or 2,048 original
premise members. Clear a full table before insertion at 4,096 entries.
Release it at the end of the synchronous owner quantum, also on failure.
These limits bound entry and membership counts. They do not bound bytes.
No table is allocated in run 1.

### Simpler alternatives

- Removing all trials raised Conductor B4 time from 99.7 s to 145.0 s in
  [experiment A3](next-iteration-l1-loop-restriction-20261201.md). That
  experiment also reports OOM with unbounded run lifetime, and about
  1 GB of extra heap with two capped generations. It combined observation
  and restriction tables. This trial uses one observation table.
- A larger admission table alone cannot skip propagation through saved
  records. A cache of admission decisions would depend on the current
  expected descriptors. The prototype keeps this comparison live.
- The previous `KI1_FOCUS` records count 7,679,607 completed trial queries
  for 73,777 fingerprints in Conductor B4. They omit the order within each
  work quantum. The native shadow supplied that missing comparison.

### Conductor ablation through B4

| Diagnostic | Full query sites | Exact hits | Completed probe hits | Engine s | GC freed GiB | Peak after GC in B4, MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Shadow | 13,592,119 | 11,112,150 | 7,307,671 | 629.74 | 467.0 | 5,460 |
| Hand bypass | 13,593,325 | 11,148,168 | 7,299,844 | 389.65 | 279.7 | 5,418 |

The shadow checked adjacent starts, repeat starts, labelled admissions and
enclosing results. All 11,112,150 comparisons in B4 agreed. The two
diagnostics returned byte-identical five-result SARIF files at the forced
B4 stop. They used a shared key for plain and completed observations and
the 4,096-entry limit. The isolated rule separates those keys and adds
the membership limits. Both diagnostics include timers. The shadow also
executes the comparison on each hit. Use the full project runs for the gate.

## Stirling B6 has a separate cause

The hot method is `SettingsController.updateConnectionsSettings(Map)`.
The 21 December B6 flight recording had 2,469 of 5,014 engine samples in
point admission and 10 in summary insertion. Of 2,118 TAINT group samples,
1,726 followed direct call processing to the point. Earlier loop
observations cannot remove most of this cost.

The independent ablation looks up a terminal call result in the current
point cell before the call cut. It requires the complete premise, a plain
bounded TAINT DEMAND ANY packet, one header and literal inclusion of
each offered mark on its path. It excludes boundaries, pending demotion,
protected packets and cut observers. The first hit was
`saml2.get("provider")`. The native shadow checked 5,986,721 terminal
offers. Of 3,859,822 eligible offers, 2,499,452 had an empty native
delta. All 1,730,123 proposed skips had an empty delta. The guard
identified 69.2% of those local no-ops.

| Diagnostic | B6 wall s | GC freed GiB | Process CPU s | B6 peak RSS GiB | Handoff rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| Off | 166.42 | 155.56 | 228.24 | 9.456 | 2,559 |
| Shadow | 131.39 | 146.03 | 204.47 | 9.429 | 2,618 |
| Bypass before cut | 149.30 | 141.60 | 217.69 | 9.149 | 2,499 |

The bypass suppressed 28.9% of terminal offers in this method. The CPU
difference from off was 4.6%. The work difference from shadow was 3.0%.
All three B6 barriers had 102 method keys and 33 confirmed results. The
artificial run-limit reports shared all 36 fingerprints. Host load and
arrival order differed. The test only covered this method. A general
version must pay for a second point lookup on misses at other sites.
This is a local ablation only. Do not select it as WI. The inside-store
placement was compiled but did not run under the host memory pressure.
The first active launch failed in the prescan catalog check in run 1,
before the hook was enabled. The retry reached B6.

## What the isolated rule removed

The project runs use `8957e0789` with `-Dloop.emission=on`. The counters
cover all owners. The B6 call-output bypass is absent. A hit removes
one full prediction. It does not remove a live demand or summary edge.

| Phase | Lookups | Hits | Hit rate | Of which after a completed probe | Full evaluations left | Clears at capacity |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Conductor B4 | 13,859,316 | 11,280,430 | 81.39% | 7,364,632 | 2,578,886 | 268 |
| Conductor B6 to timeout | 10,250,842 | 7,681,190 | 74.93% | 5,677,110 | 2,569,652 | 532 |
| Stirling B6 | 184,481 | 145,121 | 78.66% | 95,338 | 39,360 | 0 |
| Stirling F7 | 6,798,726 | 3,634,018 | 53.45% | 2,585,908 | 3,164,708 | 435 |
| Stirling B8 to timeout | 178,098 | 153,430 | 86.15% | 103,230 | 24,668 | 2 |

Across each launch, Conductor had 26,137,450 lookups and 20,423,379
hits. Stirling had 7,346,771 and 4,065,442. OWASP had 3,890 and 2,634.
Every completed miss fit the membership limits. An interrupted query at
timeout can count as a miss without completing. There is one size check
per completed miss. Clears at quantum end release the table reference.

### Same engine phases

The work column sums before minus after for young and full GC pauses
between `BIDI_RUN_START` and `BIDI_RUN_END`. Units are GiB as in the
landing's calculation. The landing table labels this quantity GB.
This estimate can miss allocation in a short phase or a growing live set.

| Phase | 19 Dec work | Prototype work | 19 Dec engine s | Prototype engine s |
| --- | ---: | ---: | ---: | ---: |
| Conductor B4 | 476.5–480.2 | 285.9 | 295.3–511.6 | 365.5 |
| Stirling B6 | 146.9–152.1 | 137.7 | 75.9–113.2 | 137.0 |
| Stirling F7, slow and complete | 869.3 | 441.5 | 526.1 | 662.5 |

Conductor B4 used about 40% less work. The native ablation gave the
same direction. In B6 the clock stopped the engine after 315.4 s.
Do not compare the work of two different prefixes of B6 as a speedup.
The benchmark spent its remaining time on real work. It did not finish B6.

Stirling F5 used 7.6 GiB. This agrees with the slow F7 class of the
landing. F7 finished here. It had 3.16 million misses and a long interval
with a flat event count. The engine timed out in B8. The 19 December
launch that finished a slow F7 reached F9. A different 19 December launch
timed out in F7. The amount of work and even the last run depend on order
and host load. These measurements do not show that the F7 growth is fixed.

### Remaining work

Each percentage is an inclusive share of JFR `jdk.ExecutionSample` stacks
with a bidirectional frame. The interval is the available part of the
named run. The clean controls use the pinned engine. The 21 December edge
census used the same engine with extra counters and shorter budgets.
Use the profiles to locate costs. The launches did not process identical
inputs in order.

| Run and build | Samples | Restriction | Full observer | Admissions probe | Table path outside full observer |
| --- | ---: | ---: | ---: | ---: | ---: |
| Conductor B6 census | 15,151 | 74.7% | 58.3% | 10.9% | — |
| Conductor B6 clean control | 7,272 | 86.4% | 73.1% | 9.1% | — |
| Conductor B6 prototype | 20,105 | 63.6% | 25.0% | 23.3% | 3.8% |
| Stirling F7 census | 16,200 | 84.9% | 67.5% | 11.9% | — |
| Stirling F7 clean control | 40,617 | 85.5% | 74.6% | 6.3% | — |
| Stirling F7 prototype | 37,152 | 76.5% | 55.9% | 9.5% | 2.4% |

In the 30 s late Conductor CPU profile, the admission probe had 35.3%
of the 2,798 engine samples. The full observer had 20.8%. There is a
specific remaining question for Conductor. Can the analyzer reuse the
complete frozen admissions before the probe re-emits them, and still
test each candidate against the current expected descriptors? In
Stirling F7 the full observer still dominates. Separate first-seen
scalars from misses caused by a quantum change or a capacity clear
before increasing the lifetime. The hit counters cannot make this split.

## Full project comparisons

The clean control is `550bd4dd9`. Its engine is the 19 December landing.
The prototype is `8957e0789`. All model checksums and analysis limits
matched in the launch manifests. The raw landing bundles were absent.
The clean launches supply process peaks. For each project use the wall
time from start to finish of IFDS analysis, including prescan, and
peak process RSS. Also check the peak after young or full GC. A timeout
uses the whole budget in both builds. It cannot show a reduction in total
time.

| Project | End, clean → prototype | Confirmed in both | IFDS wall s, clean → prototype | Peak RSS MiB, clean → prototype | Peak after GC MiB, clean → prototype |
| --- | --- | ---: | ---: | ---: | ---: |
| OWASP | F7 empty demand → same | 2,633 | 559.3 → 449.2 | 9,231 → 9,094 | 6,547 → 6,721 |
| Conductor | B6 timeout → same | 7 | 1,080 → 1,080 | 9,780 → 9,736 | 6,628 → 6,579 |
| Stirling-PDF | F7 timeout → B8 timeout | 33 | 1,080 → 1,080 | 9,733 → 9,638 | 5,927 → 4,939 |
| ThingsBoard | F1 OOM → same | 0 | 725.2 → 735.0 | 13,652 → 14,274 | 11,079 → 11,078 |

The result comparison preserves multiplicity. It checks rule, location,
level, message, fingerprints and code flows. It separates the
`opentaint:provisional` tag. Each project returned the same confirmed
results as its clean control. The three projects that found results also
match the saved confirmed results from the 17 December campaign. The
19 December report found the same results. Each pair of Stirling,
Conductor and ThingsBoard SARIF files was byte identical.
The three provisional findings of the earlier
run-limit launch are absent from both timeout reports.

- Conductor B4 took 606.04 s clean and 365.53 s with reuse, a 39.7%
  reduction. GC freed 452.7 and 285.9 GiB, a 36.8% reduction. The engine
  started B6 with 76.42 and 315.36 s left. The clean and prototype
  launches took 1,213.4 and 1,224.4 s from the Gradle invocation. Project
  loading before IFDS took 127.0 and 132.1 s from the harness start.
  The prototype did not reduce overall command time. Its B4 saving
  allowed more B6 work before timeout.
- Stirling B6 took 148.96 s clean and 137.04 s with reuse. GC freed
  157.0 and 137.7 GiB. The clean F7 used 537.9 GiB before timeout at
  762.5 s. The prototype finished F7 in 662.5 s. The command took
  1,183.6 and 1,177.1 s. The mean host loads were 52 and 75.
- OWASP had few lookups. Run 1 alone took 286.1 s clean and 220.9 s
  with reuse, with zero lookups. Do not attribute this gain to the
  rule. Peak heap after GC rose by 174 MiB. The host exhausted swap
  during the clean run. The wrapper stopped and the JVM continued.
  The sampler gap was 90 s. The recovered JVM high-water mark supplied
  the clean RSS peak. The remaining project launches ran in sequence.
- ThingsBoard first reached the 324 s prescan limit. The JVM had made
  no query. This gave no measurement in the bidirectional engine. The
  unchanged retry reached run 1 and made zero queries. Both engines ran
  out of memory there. The last event counts were 4,406,209 clean and
  4,157,891 with the switch. Engine time was 431.62 and 414.73 s. The
  prescan took 286.05 and 310.97 s. The clean RSS peak occurred before
  run 1. The clean process recorded 134,041 major page faults and the
  prototype recorded 16,230. The clean resident set decreased while the
  live heap grew. This is a poor control for the process peak.
  A second clean launch measured the peak near the end of the run with
  88,406 major faults. It took 744.0 s of IFDS wall time, peaked at
  13,752 MiB RSS and 11,088 MiB after GC, and last logged 4,409,882
  events. The prototype was 522 MiB above even this higher RSS peak.
  The two clean launches reached about 6% more events before OOM.
  The prototype had no table in this run. Neither a memory regression
  caused by reuse nor a clean memory pass follows from these data.

All 89 loop tests passed. The bidirectional rule suite had 585 Java
and 201 Go successes, 22 disabled and zero skipped, false positive or
false negative cases. All five result lists matched the saved lists as
multisets. All 585 Java analyses completed. Their 847 engine runs used
the table 4,517 times with 3,233 hits.

## Reproduction

The loop prototype starts at `550bd4dd9`, with engine `d0f518c6e`.
Its commits are on `proto/loop-emission-20261221`. The separate point
ablation starts at `d0f518c6e` on `proto/stirling-b6-point-emission-20261221`.

| Commit | How to run the experiment |
| --- | --- |
| `ccddb206c` | Run Conductor. The shadow checks all queries to the B4 stop. |
| `a05b01c5e` | Run Conductor. The manual bypass stops at the same barrier. |
| `aa69b0741` | Run the dataflow test `LoopReplayCounterexampleTest`. |
| `8957e0789` | Use `-Dloop.emission=on` on the analyzer JVM. Select `shadow` for native comparison. This commit restores the usual stop policy. |
| `f47d8d881` | Run Stirling with `-Dstirling.b6.pointEmission=off`, `shadow` or `outer` through the B6 barrier. |

Use [the project harness](../../scripts/benchmark_bidi_projects.py) on
the bidirectional side with JDK 17. Pass the switch as an extra element
of `analyzer_jvm_args`. Keep the model, severity and rule selections of
the harness. Use 8 GiB and 1,000 s for OWASP, 8 GiB and 1,080 s for
Stirling and Conductor, 12 GiB and 1,080 s for ThingsBoard. For the
project gate the wrapper allowed 1,500 s from JVM startup to include
project loading on this shared host. The analysis budgets did not change.
Use the [bidirectional rule command](../rule-testing.md) with
`JAVA_TOOL_OPTIONS=-Dloop.emission=on`. The rule input is the prepared
project from the 17 December campaign. Its checksum matched, and
`rules/` had no changes since that campaign.

The experiment directory is `../loop-emission-20261221` relative to the
repository. It contains `shadow`, `bypass`, `baseline` and `on` project
directories. Use `on-retry` and `baseline-recheck` for the extra
ThingsBoard launches. Each has a project name and a `bidi` subdirectory.
Use `analyzer.log` for `BIDI_RUN_START`, `BIDI_RUN_END`, `EMISSION`
and `BIDI_REPORT_STATISTICS`. Use `gc.log` for the engine work window.
Use `resources.jsonl` for process and host samples. The separate ablation
is in `../stirling-b6-emission-20261221`. Both paths are local artifacts.

## Blind spots and limits

- One launch per arm gives no distribution of arrival orders. The
  ThingsBoard prescan failure and the early peak of the first control
  prompted the two exceptions above. The other retry was the failed
  Stirling B6 diagnostic. The controls and prototype ran under different
  host loads. The Conductor means were 41 and 80. The Stirling means
  were 52 and 75. A flat time limit can hide either a gain or a loss.
- The shadow compared outputs through Conductor B4. The isolated project
  measurements used the active switch. They check reports. They do
  not establish equality of all intermediate facts. The answer-size guard never fired
  on these projects. It was tested on a fixture.
- The profile and hit counts cannot classify each propagation by later
  demand or summary novelty. They count repeated predictions and
  currently redundant point offers. The remaining live completion store
  must still see all offers. No test establishes a safe wider drop rule.
- The strongest result is less work in Conductor B4. The slow Stirling
  F7 completion and the small Stirling B6 CPU change are weaker evidence.
  The next measurement should count repeated complete admission scans
  in Conductor B6 and classify Stirling F7 misses by lifetime before
  testing another table.
