# What drives Stirling B6, Stirling F7, and Conductor B6

The slow phases have three different workload profiles. The saved December 18 censuses show that none starts with a large increase
in the explicit incoming demand count. Stirling B6 concentrates millions of updates in one TAINT lane.
Stirling F7 can generate a much larger set of loop-local facts in some arrival orders.
Conductor B6 combines local growth with repeated loop restriction and completion work. [December 19 landing report](bidirectional-focused-canonicalization-landing-20261219.md)

| Phase | Explicit input demand | Measured work concentration |
| --- | --- | --- |
| Stirling B6 | 1,627 rows project-wide in the fast-order census, including 2 for the hot method | One method makes 6,129,259 TAINT lane calls. 4,256,814 calls (69.45%) emit no fresh packet. |
| Stirling F7 | 2,502 rows in the stalled order and 2,612 in the fast order, both across 102 method keys | The stalled loop reaches 133,327 distinct local leaves by minute six. At least 77.36% of its kept completion attempts emit no fresh packet. |
| Conductor B6 | 40,429 rows, down from 46,014 on entry to B4 | Two contexts of one method make 15,553,440 kept completion attempts in ten minutes. At least 97.73% emit no fresh packet. |

The table uses December 18 instrumentation for exact counters. The December 19 report supplies the landed timings and
profiles. Its raw bundles were unavailable in this workspace. The earlier raw artifacts are under
`../sapp-landing-20261217/ki1`, relative to the repository root. The launches are `s-on`, `s-shadow`, and `c-on`.
A kept completion can emit several packets. Subtracting fresh packets from attempts therefore gives a lower
bound on the number of attempts with no local delta.

## Reading the counters

The engine has separate levels of work. A packet can be offered to a lane or a loop completion store. A
nonempty local delta can then schedule another propagation. Some of those paths reach the admitted method or
scoped summary stores, whose final contents supply the records and the next demand snapshot at the barrier.
An empty local delta leaves no downstream work via that offer. A nonempty local delta can still converge on a
summary or demand edge already seen in an earlier run.

The saved counters cover the first two levels and aggregate barrier sizes. The standard frontier keeps a
count of successful insertions into each run's new demand builder. The builder starts empty each run. Timed-out runs skip the barrier. A run-wide hit rate for restriction queries, a local no-op
rate, and the historical novelty of an edge have different denominators.

## Stirling B6

`SettingsController#updateConnectionsSettings(Map)` accounts for 98.34% of TAINT lane calls and 99.39% of timed
TAINT group work in the focused December 18 census. The largest lane had 25,210 nodes, and only 1,872,445 of
6,129,259 calls emitted fresh local data. The method had two explicit incoming demand rows and contributed four
outgoing rows. Across the project, record crossings increased from 73,659 in B4 to 472,628 in B6, while
the outgoing demand count fell from 6,119 to 2,612. The expansion occurs inside B6 through call-site flows
and repeated updates of a large lane holding modeled container access paths.

The December 7 ablation isolated two ingredients of this workload on the earlier build. Reverting cleaner kind preservation alone took B6 from 446–465 s to 7.8 s.
Reverting the opposite-direction saved-record view change alone took it to 19.9 s. The exact lane contents
under those reverts were unmeasured. Q2 reduced estimated B6 allocation from 940–963 GB to 147–152 GB in the December 19 landing. In the landed B6 profile, call-site flow still accounts
for 69.3% of samples and `TaintGroup.addAll` accounts for 42.5%, including 14.3% of all samples in fresh-part
calculation. [December 7 ablation](bidirectional-anykinds-landing-20261207.md#73-the-slow-restricted-runs)

The source is `launches/s-on/Stirling-PDF/bidi/analyzer.log` at lines 14574, 15059–15060, 15490–15491 and 15502–15503.
See also [landing work and profiles](bidirectional-focused-canonicalization-landing-20261219.md#42-work-per-run).

## Stirling F7

The slow order is visible in F5 inside `EmlProcessingUtils#decodeMimeHeader`. It offered 1,365 distinct EXACT
NORMAL leaves, versus zero in the fast order, even though its whole-project F5 handoff was 1,631 demand
rows versus 1,627. The next B6 handoff was slightly smaller in the slow order. The evidence points to the
shape and premise of the facts offered to the loop. Prior traces showed different premises for sampled fresh
completions in the two orders. The full arrival sequence and the trigger in the remaining slow launches are unresolved.

Saved loop-body replay can add fields to an exact path. The loop output restriction compares that path with a
shorter candidate. In the traced KI1 mechanism, the full path enables a word-specific NORMAL start at the repeat
port. The shorter DEMAND candidate loses that start, so the restriction keeps the full path. Replaying a kept
path can generate a longer one. The loop can thus amplify distinct local facts as well as duplicate work.

By minute six in the slow December 18 census, `decodeMimeHeader` recorded 2.47 million saved record/view
applications, 1,736,961 kept completion attempts and 393,288 fresh packets. Its block start count
remained at 177 as its offered leaves grew. The fast arm had 12,959 kept attempts and 1,084 fresh packets. The slow arm made about 134 times as many
attempts and emitted about 363 times as many fresh packets. In December 19, one F7 completed after 526 s and 869 GB of
allocation proxy, with the extra rows also making B8 larger. Loop output restriction accounted for 57–62% of
samples in that F7 and the subsequent B9. A flat engine event counter can coexist with loop progress because a
requeued work event retains its reservation across quanta.

The source data is in `data/s-shadow-summary.txt:217`, `data/s-on-summary.txt:282` and the B6 handoffs in the Stirling
launch logs at lines 15774 and 15502. See [the repeat-port mechanism](../../spec/next-iteration-q1-q2-q4.md#22-ki1-in-the-code)
and [the December 19 F7 analysis](bidirectional-focused-canonicalization-landing-20261219.md#42-work-per-run).

## Conductor B6

The dominant methods are `ParametersUtils#replace` in the empty and HashMap type contexts, with recursion
through `replaceList`. Saved STAR records prepend modeled collection fields to the access paths they receive.
Longer paths trigger loop output restriction, including a baseline observation and trial cuts. Restriction runs
before the completion store checks for fresh data. Only a fresh completion queues downstream work.

In the December 18 census, the two `replace` contexts used 75.1% of recorded B6 restriction time and
made 15.55 million kept completion attempts by minute ten, emitting 352,341 fresh packets. The B6 local
census still grew from 77,585 to 146,263 distinct offered leaves between minutes three and ten, with
admitted starts increasing from 8,888 to 17,234. The December 19 landing attributed 75.8% of its sampled
B6 work to loop output restriction. In the earlier B4 census, 99.19% of admission probes and 99.04% of
cut observations repeated a context. These are counts of repeated restriction queries, separate from the
local completion counts.

The source data is in `launches/c-on/conductor/bidi/analyzer.log` at lines 16326, 18206 and 19399–19401 and the census notes
under `ki1/README.md`. See [landing hot spots](bidirectional-focused-canonicalization-landing-20261219.md#6-hot-spots).

## Exact identities in an instrumented replay

A detached worktree at the measured engine commit `d0f518c6e` compared data-summary and explicit handoff
identities with the union of earlier completed runs in each launch. Each summary key contains method and
type context, direction, scope and exit, complete premise, scalar conclusion, layer, kind and protection.
Demand keys contain direction, scoped owner and normalized typed endpoints. The comparison treats changes
to demand entry annotations as changes to payload on the same edge. It excludes terminal summary rows
and virtual static-completion families. Novelty here means exact identity within a direction. A broader
earlier edge can still cover an exact edge counted as new.

The diagnostic kept the benchmark inputs and 8 GiB heaps and used analysis budgets of 780 s for Stirling
and 900 s for Conductor. The two launches overlapped, and instrumentation can change the arrival order.
Use these launches for edge counts and the original campaign for timing comparisons.

Each live summary attempt is counted after demand admission, once per scalar conclusion. The breakdown is
an attempt matching a summary in an earlier completed snapshot, the first appearance of another exact
candidate, or another offer of that same candidate within the current run. An attempt can match an exact
candidate and still be subsumed inside the current store. The completed snapshot measures the resulting
edges separately. The probe does not carry causal provenance from arbitrary internal work items through
later batching or replay, so the two denominators cannot be used to calculate a global redundant
propagation percentage.

| Completed phase | Explicit handoff edges | First seen in this launch | Data-summary edges | First seen in this launch |
| --- | ---: | ---: | ---: | ---: |
| Stirling B4 | 6,120 | 5,740 | 7,183 | 6,588 |
| Stirling F5 | 1,635 | 1,268 | 3,178 | 2,536 |
| Stirling B6 | 2,507 | 1,628 | 3,990 | 2,344 |
| Conductor F3 | 45,905 | 44,655 | 53,272 | 51,711 |
| Conductor B4 | 47,180 | 40,909 | 57,697 | 49,769 |
| Conductor F5 | 34,218 | 29,223 | 83,046 | 75,518 |

| Observed phase | Summary insertion calls | Calls with zero fresh packets | Scalar candidate offers | Match an earlier snapshot | First exact candidate | Repeat the candidate within the run |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Stirling B6 | 110,433 | 102,798 (93.09%) | 110,602 | 2,514 (2.27%) | 11,072 (10.01%) | 97,016 (87.72%) |
| Stirling F7, 540 s until timeout | 12,158 | 8,924 (73.40%) | 12,560 | 1,684 (13.41%) | 5,056 (40.25%) | 5,820 (46.34%) |
| Conductor B6, 265 s until timeout | 346,968 | 265,085 (76.40%) | 379,177 | 17,149 (4.52%) | 138,132 (36.43%) | 223,896 (59.05%) |

**Stirling B6.** The 2,344 new exact data summaries retained at the barrier were 35.6% of B4's 6,588.
The handoff contained 1,628 new edges, versus 5,740 in B4. Repeated offers of candidates first seen
within B6 dominate the duplicate work at summary insertion.

**Stirling F7.** The `decodeMimeHeader` loop made 2,551,187 kept completion attempts. Of these,
1,943,294 (76.17%) returned zero fresh local packets. It emitted 607,893 fresh local packets. The
5,056 previously unseen summary candidates are across the whole project. F7 timed out before its
handoff. A 25 s sample found loop restriction on 88.7% of stacks containing a bidirectional engine frame.

**Conductor B6.** The two `replace` contexts made 5,590,184 kept completion attempts. Of these,
5,463,971 (97.74%) returned zero fresh local packets. The summary boundary also saw substantial growth.
Of the 138,132 distinct previously unseen candidates, 129,600 were DEMAND layer. B6 timed out before
forming its handoff. The explicit input to B6 had shrunk 25.5% since B4. At the same time, F5 contained
32,884 NORMAL scalar summary edges against 7,163 in F3, and 30,148 of the F5 NORMAL edges were first
seen in the launch. This counts admitted summary edges before persistent record eligibility and compaction.
The size of the saved records used by the hot B6 loop contexts was unmeasured.

The probe patch, launch manifests, logs, and a counter summarizer are in `../bidi-edge-census-swq07j`
relative to the repository root. The Stirling log is `stirling-1/Stirling-PDF/bidi/analyzer.log` and the
Conductor log is `conductor-1/conductor/bidi/analyzer.log`. Search for `EDGE_DEMAND`, `EDGE_SUMMARY`,
`EDGE_LIVE`, and `EDGE_LOOP`.

## Does PJ cause the repeated emissions?

**PJ is not necessary for the B6 duplicates.** Disabling it from the
first restricted run left all 1,730,123 measured Stirling point hits
and lost a confirmed finding. In Conductor, 97.52% of sampled loop
completions still gave an empty delta. The immediate causes differ.
Two stages of the same call return equal outputs in Stirling B6.
In the slow loops, replay applies saved rows to successive inputs
before the completion store tests for a fresh part. PJ can add work
upstream and affect which inputs reach a loop.

### Where projection can occur

[PJ](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt)
requires a STAR input strictly above the demand entry. With the other
guards satisfied, C2 projects that input to the entry and computes
starts. At a call, PR can use the link from that input to read a
current row. Both ordinary admission and PJ can make the same start
key. They can still differ in the order of arrival or in the PR links.
In the [late PJ census](../design/r1-keep-reset-20261216.md#22-s3-result-the-real-volume-of-late-pj-starts),
ordinary admission also made 885 of 927 Stirling PJ keys and 701–716
of 949–964 Conductor PJ keys. These are counts of start keys.

[Call processing](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt)
and [block processing](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/MethodBlockRuntime.kt)
both replay saved rows **before** C2 checks admission of that offer.
In a loop, `onApplied` applies the field limit and loop restriction
before `addCompletion` checks the store. A zero delta saves downstream
work. The replay and restriction have already run.

### Which producer spends the time?

I grouped the saved 21 December JFR samples by the caller of loop
restriction. The following counts are project-wide execution samples
that include `LoopOutputRestriction.restrict`. Each sample has one
caller class. Both builds have PJ enabled.

| Phase and launch | Same-direction saved record | Reversed saved view | Current row | Saved share |
| --- | ---: | ---: | ---: | ---: |
| Conductor B6, edge census | 6,195 | 4,707 | 415 | 96.33% |
| Conductor B6, clean | 2,171 | 3,958 | 156 | 97.52% |
| Stirling F7, edge census | 5,456 | 8,264 | 29 | 99.79% |
| Stirling F7, clean | 13,989 | 20,711 | 26 | 99.93% |

The [observation experiment](../design/loop-emission-20261221.md#what-the-isolated-rule-removed)
gives another check. Of the full observation hits, 5,677,110 of
7,681,190 in Conductor B6 (73.91%) and 2,585,908 of 3,634,018 in
Stirling F7 (71.16%) came after a completed trial probe.
[Each trial](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LoopOutputRestriction.kt)
cuts one scalar to a proper prefix. The [field limit](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Limit.kt)
produces a DEMAND ANY packet for that prefix. The trial input itself
cannot satisfy the STAR guard of PJ. A trial predicts the effect of
a shorter packet. A repeated prediction need not correspond to a
repeated live insertion. Both the raw packet and the saved rows can
still have earlier PJ ancestors.

### Evidence from earlier ablations

- **Stirling B6.** The [pre-PJ census](bidirectional-anykinds-landing-20261207.md#73-the-slow-restricted-runs)
  already measured 6.15 million TAINT group calls with 4.27 million
  empty deltas in `updateConnectionsSettings`. With PJ, the corresponding
  counts were 6.13 million and 4.26 million. In the [late ablation](summary-application-project-performance-20261211.md),
  B6 took 492.49 s with PJ and PR off from B4 and 490.28 s with both on.
- **Conductor B6.** The [pre-PJ loop census](../design/next-iteration-l1-loop-restriction-20261201.md#1-failure-class-and-real-trace)
  measured 17.7 million observations for 1.47 million distinct keys.
  The same two `replace` contexts used 92% of restriction time. The
  [paired late ablation](../design/r1-keep-reset-20261216.md#8-r0-result-the-projects-late-no-pj)
  reduced B4 from 327.61 to 217.77 s. Both launches timed out in B6.
  The later start census attributed 21.7–27.0% of B6 loop replay time
  to origins that depended on late PJ. This shows a material contribution.
- **Stirling F7.** The [trace](../../spec/summary-application.md#81-ki1-the-stirling-pdf-regex-loop)
  followed the three exact starts in `decodeMimeHeader` back to the
  ZERO start of `EmlToPdf.convertEmlToHtml` through ordinary C2.
  The earlier comparison found stalls in seven of eight launches with
  late PJ and zero of four without it. A [further experiment](../design/r1-keep-reset-20261216.md#23-kdx-tc-on-the-projects-the-call-graph-closure-keeps-too-much)
  disabled late PJ execution but kept transitive demand. One of two
  launches stalled. The [pre-PJ reduction](../design/pj-demand-and-stall-20261209.md#62-the-stall-cause-agent-s-measured)
  also grew exact paths. PJ can influence which demand and arrival
  order reach the loop. The exact upstream cause of the order split is open.

### Native test with PJ off from B2

The late ablations left PJ on in B2 and F3. On 21 December I repeated
the B6 diagnostics with `pjApplies` false from B2, the first restricted
run. This removes projection at calls and blocks and the PJ links that
enable PR. Ordinary C2, saved replay and its MAY reads remain active.
The switch also applies to the pure probes. A matching check can occur
several times for the same start or produce no start.

#### Stirling B6

The [point check](../design/loop-emission-20261221.md#stirling-b6-has-a-separate-cause)
compares a terminal call output with the current point store at
`SettingsController.updateConnectionsSettings`. A hit requires literal
membership under the same header and premise. Both launches also ran
the normal insertion and checked that every hit gave an empty delta.

| Counter | PJ on, original shadow | PJ off from B2 |
| --- | ---: | ---: |
| Terminal call offers | 5,986,721 | 5,986,721 |
| Eligible offers | 3,859,822 | 3,859,822 |
| Eligible offers with no delta | 2,499,452 | 2,499,452 |
| Hits | 1,730,123 | 1,730,123 |
| Project handoff rows | 2,618 | 1,088 |
| Confirmed findings at B6 | 33 | 32 |

The switch suppressed 10,324, 75, 236, 20 and 151 matching checks in
B2 through B6. It lost the confirmed finding at `InviteLinkController:285`.
All other confirmed findings and the three provisional findings matched,
including their code flows. Both launches stopped after the B6 barrier.
The first hit occurred at different call sites. Equal totals do not imply
equal order.

| Producer with PJ off | Hits | Of these, same output earlier in this invocation |
| --- | ---: | ---: |
| Direct call transfer at `get` | 1,064,106 | 377,149 |
| Direct call transfer at `containsKey` | 651,928 | 456,064 |
| Reversed saved views at other calls | 14,089 | 0 |

For 833,213 hits (48.16%), one call to `RunMethodCallServices.flow`
produced the same premise and result more than once. Another useful
test is equality with an input of that invocation. It held on
1,227,143 hits (70.93%). The two counts can overlap. In particular,
several call stages can return the unchanged input.

**The two unresolved-call stages overlap.** The original shadow
had no producer labels. The PJ-off trace used the same label for
both stages. A new control with PJ enabled separated them. It
reproduced the four local counts, the three producer counts and
the 833,213 repeats in one invocation. It gave 2,507 handoff rows
and the same 33 confirmed and three provisional results as the
original shadow. Of the 833,213 repeats, **833,195** came from
the pass stage after the identity stage gave the same output.

| First path to the output | Next path to that output | Hits in one invocation |
| --- | --- | ---: |
| Bind back, identity | Bind back, pass rule | 785,151 |
| Alias, identity | Alias, pass rule | 48,044 |
| Bind back, pass rule | Bind back, pass rule | 18 |

[The JVM call builder](../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRCallPlanBuilder.kt)
adds two stages between the same call points for an unresolved
call. The first retains every bound position. The second applies
the pass rules. [Each copy action](../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRRuleForms.kt)
adds `keepEdge(from.base)` as well as a transfer. For a bound
source this can repeat the [identity edge](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/interp/StatementSummary.kt)
in the first stage. Each builder removes equal edges within its own
summary. [The reversed plan](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/interp/CallPlan.kt)
still runs the two stages separately on the same input. Both paths
can send the same result through the remaining call stages to the point.
The counters identify equal terminal outputs by stage. They do not
label the individual micro edge that made each output.

For example, the bind-back path through the pass stage at
`containsKey` made 512,537 terminal offers. All gave an empty delta.
At `get`, 968,322 of 3,167,074 pass-stage offers on this path
were eligible and empty. The others include packets outside the
check. Dropping the whole stage would also discard its copy actions.
The overlap of identity edges is a specific place to
test a smaller change. Any such change must preserve the [call
semantics](../../spec/interpreter.md#37-unresolved-callees), including
the effects of filters, marks and aliases.

#### Conductor B6

The diagnostic counts completions in both `ParametersUtils.replace`
contexts. It marks the producing row before application. It runs the
native completion store first. It then checks a history of 4,096
distinct keys per method. The key is the parent scope, child block,
completion exit, original premise and full packet. The history clears
on a miss at capacity. The repeat count is a lower bound. It compares
the current attempt with the latest retained match.

| Producer in the first 150 s with PJ off | Completion attempts | Empty delta | Empty and exact repeat |
| --- | ---: | ---: | ---: |
| Same-direction saved record | 1,429,215 | 1,381,589 | 1,218,637 |
| Reversed saved view | 502,490 | 502,199 | 484,032 |
| Current row | 0 | 0 | 0 |
| Total | 1,931,705 | 1,883,788 | 1,702,669 |

The empty rate was 97.52%. With PJ on, the earlier 265 s edge census
gave 97.74% in these contexts. Both reports have the same seven
confirmed findings and code flows. The two samples cover different
parts of B6. Neither completed the run. The whole project also did
work outside these contexts. For example, current rows accounted for
1,248 of the 6,597 restriction samples in the PJ-off B6 profile.

At least 90.39% of the empty attempts repeated an exact completion
input. Of the 1,702,669 repeats, 1,364,099 (80.12%) crossed calls
to `replaySaved`. Comparing the **outputs of row application** gives
three disjoint groups, in this order.

| First equality found for the pair | Empty repeats | Share |
| --- | ---: | ---: |
| Equal output before the public field limit | 601,713 | 35.34% |
| Different raw outputs, equal after the field limit | 13,584 | 0.80% |
| Different after the field limit, equal completion input after loop restriction | 1,087,372 | 63.86% |

For repeats produced by same-direction records, 1,045,467 of 1,218,637
still had different packets after the field limit. Restriction can
split a packet into scalars and shorten paths. For repeats produced
by reversed views, 442,127 of 484,032 already had equal raw outputs.
The first group warrants checking shared prefix decisions. The second
warrants checking repeated applications before restriction. Comparing
only raw outputs leaves most of the first group's overlap in place.

### Reproduction and limits

The diagnostic commits are `ab5426117` on `proto/pj-emission-20261221`
and `67c99a671` on `proto/pj-emission-stages-20261221`. Both build on
the native point shadow `f47d8d881` with engine `d0f518c6e`. See
`../pj-emission-20261221/README.md` relative to the repository.
The directory holds the patches, launcher arguments, raw logs, JFR
and SARIF files. Use `summarize.py` for the counters and report
comparisons, and `stacks.py` for the PJ-enabled sample split. The
model checksums, test revisions and 8 GiB heaps match the controls.
The Conductor and second Stirling launches overlapped. These are
attribution measurements. They cannot establish a speedup.

- A zero delta gives no successor from that insertion. The counters
  do not trace each fresh internal fact to its final demand or summary
  edges. They cannot attribute a percentage of earlier-run edge
  matches to PJ. A repeated live input can still be useful after a
  store change, as the [native counterexample](../design/loop-emission-20261221.md#a-native-counterexample-to-a-seen-set)
  shows.
- The start census tracks normalized keys. A key can have several
  origins. Its classification of replay time is approximate. Neither
  it nor the ablation isolates PJ from its PR links.
- The new Stirling launches stopped at B6. The F7 conclusion uses
  earlier traces, profiles and ablations. The effect of PJ on the
  order of individual F5 and F7 offers remains unmeasured.
