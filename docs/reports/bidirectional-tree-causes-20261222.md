# Timing changes and lost demand after tree grouping

22 December 2026. Comparison of `98941c7f9` with `2dad60c8c`.
The changes cover admission (A), field cuts (C) and rows (R).
Both builds had grouping (G) off. I used a separate build to test G.

**The large OWASP slowdown did not repeat with the same process
priority.** The engines took 333.15 s before the fixes and 327.43 s
after them. The original measurements mixed two clocks. A reused
low-priority Gradle daemon and variable machine load also affected
the comparison. One field-cut operation used 41–52% more CPU
at budgets 1 and 2. Its share of the samples was too small to
explain the large time difference. Late runs can also do very
different amounts of work on the same build.

**The union preserved all three paths at the failing call.** The
point store removed a child before it could reach the next call.
With separate delivery the child had already left the point. I
isolated the loss of 42 email demand rows to one
[`String.getBytes` call](#the-first-different-effect) in Stirling-PDF.
The clean controls and the full replay reported the same 33 confirmed
locations. Only the complete post-fix F11 run added three provisional
results.

The [follow-up safety test](bidirectional-grouping-safety-20261222.md)
shows that one merge can remove a confirmed result in a two-method
program. A separate Stirling-PDF replay also found different starts
and outputs after removing only the missing rows.

Keep the three fixes and keep grouping off. The
[updated proposal](../design/bidirectional-next-iteration-tree-20261222.md)
gives priority to the memory failure, wrong return locations and
repeated loop work. It also describes how to test shared pass work
without changing delivery order.

## Time in each engine run

These are seconds from the matched launches. A dagger marks an
interrupted run. A dash means that the run did not start.

| Project | Build | F1 | B2 | F3 | B4 | F5 | B6 | F7 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| OWASP | Before | 232.69 | 63.72 | 28.65 | 4.18 | 3.28 | 0.35 | 0.26 |
| OWASP | After | 229.97 | 61.50 | 27.76 | 3.60 | 4.00 | 0.36 | 0.23 |
| Stirling-PDF | Before | 39.76 | 29.85 | 8.29 | 16.82 | 6.19 | 131.97 | 783.47† |
| Stirling-PDF | After | 31.90 | 21.65 | 5.97 | 10.71 | 4.13 | 97.56 | 3.74 |
| Conductor | Before | 41.12 | 54.84 | 37.42 | 401.61 | 46.52 | 419.93† | — |
| Conductor | After | 34.40 | 47.59 | 32.72 | 354.16 | 55.79 | 483.83† | — |

Only post-fix Stirling-PDF continued. B8 took 56.75 s, F9 took
6.29 s, B10 took 106.43 s and F11 took 16.93 s.

## Timing investigation

**Two comparisons in the earlier reports used different clocks and
different references.** The
[19 December report](bidirectional-focused-canonicalization-landing-20261219.md#41-launch-times)
gave 287.2 s for the sum of the pre-fix OWASP engine runs. The
[22 December report](bidirectional-tree-invariance-20261222.md#time-and-memory)
gave 582.92 s for the entire launch. Its engine sum was 336.12 s.
The 246.80 s outside the engine includes Gradle, startup, prescan,
binding, transitions and report work. The comparable historical
difference was 48.92 s (+17.0%). The +273% in the second report used
the older, different engine at `54ad708fe`. It cannot measure the
cost of these fixes. I did not rerun that baseline.

### One source of variation was the Gradle daemon

I used a low-priority build to compile a diagnostic. The same Gradle
daemon later ran the project benchmarks. I did not check that priority
before the original measurements. The daemon log for PID 2601627
contains the F1 start lines for all four published launches and the
Conductor repeat. During this investigation the same daemon ran another
post-fix OWASP launch. The client had nice 0. Both the daemon and the
analyzer JVM had nice +19. In this first comparison the pre-fix
analyzer had nice 0. A higher
nice value gives the process less CPU priority under contention.

I repeated the comparison with `GRADLE_OPTS=-Dorg.gradle.daemon=false`
to start a fresh Gradle process each time. I checked the client,
daemon and analyzer priorities. All were 0. This did not change any
analyzer option. The following table compares two runs of the **same
post-fix code**. The first is the new observation of daemon reuse.

| OWASP measurement | Reused daemon, +19 | Fresh process, 0 |
| --- | ---: | ---: |
| Prescan elapsed s | 174.45 | 105.58 |
| Prescan process CPU s | 162.31 | 163.36 |
| F1 engine s | 351.51 | 229.97 |
| F1 worker CPU s | 197.08 | 196.61 |
| F1 worker run-queue wait s | 194.62 | 145.88 |
| F1 GC thread CPU s | 228.20 | 167.11 |
| F1 GC pauses s | 14.65 | 7.89 |
| F1 heap reclaimed GiB | 119.93 | 119.86 |
| F1 major page faults, estimate | 37,073 | 140 |
| Sum of engine runs s | 458.53 | 327.43 |

The long F1 needed almost the same worker CPU time and freed almost
the same number of bytes. CPU contention, GC work and paging changed
substantially. Even the prescan, which precedes the changed code,
took 69 s longer. Host load also changed. These observations identify
a measurement problem. They cannot assign all 121.54 s to priority or
recover the precise cause of each second in the historical launches.
I did not sample the historical process priorities directly.

### Matched OWASP result

Both builds used the same portable model and rules. The two fresh
launches ran one after the other, post-fix first. The mean one-minute
load in the driver interval was 32.9 before and 32.7 after the fixes
on a host with 20 logical CPUs. Both prescans took 105.6 s.

| Metric | Before | After |
| --- | ---: | ---: |
| Whole launch s | 618.19 | 620.64 |
| Sum of engine runs s | 333.15 | 327.43 |
| Driver elapsed s including transitions | 357.58 | 351.14 |
| Worker CPU s in driver | 280.41 | 278.68 |
| Worker run-queue wait s in driver | 210.44 | 209.74 |
| GC thread CPU s in driver | 200.22 | 224.37 |
| Heap reclaimed in driver GiB | 182.89 | 181.05 |
| Peak process RSS MiB | 9,722 | 9,825 |
| F1 to B2 transition s | 10.30 | 9.60 |
| F1 to B2 process CPU s | 20.74 | 17.90 |

This pair shows no large slowdown. The launch took 0.4% longer and
the engine sum fell 1.7%. The extra GC CPU cost is visible, but
pauses fell from 13.87 to 12.43 s. Both runs completed F7. All
2,633 confirmed identities and trace comparison keys matched.
`JIRCallPlanBuilder` appeared in 43.2% and 44.4% of F1 Java samples
and 54.2% and 55.8% of B2 samples. The main work stayed in the
same code. One pair does not establish a small performance change.

### Stirling-PDF has two different late workloads

The fresh pre-fix run stopped at the F7 timeout. The post-fix run
completed F11 at the iteration limit. Both have 33 confirmed locations
with the same trace keys. F11 added three provisional results in
`AdminLicenseController` at line 337 and `UserController` at lines
753 and 768.
They are the three provisional locations of the earlier complete run.
The eight missing locations relative to the archived baseline were
already absent before the fixes.

| Metric | Before | After |
| --- | ---: | ---: |
| Whole launch s | 1,211.09 | 514.94 |
| Peak process RSS MiB | 9,834 | 9,838 |
| Sum of engine runs through B6, s | 232.88 | 171.91 |
| F1 to B2 elapsed / process CPU s | 2.89 / 5.42 | 2.01 / 8.49 |
| F5 heap reclaimed GiB | 8.24 | 4.27 |
| B6 heap reclaimed GiB | 147.25 | 142.18 |
| B6 worker CPU / run-queue wait s | 158.27 / 31.79 | 117.70 / 11.79 |
| F7 heap reclaimed GiB | 792.96 at timeout | 7.29 at completion |
| F7 worker CPU s | 719.79 | 8.45 |

B6 still spent 85.7% and 84.7% of Java samples in call services.
F7 was a different workload. Before the fixes, the event counter
stayed at 5,683 for minutes. Loop output restriction appeared in
20,171 of 23,751 Java samples (84.9%). The analyzer continued to
process local paths. A flat event count alone does not indicate
a deadlock.

The [pre-fix runs](bidirectional-focused-canonicalization-landing-20261219.md#42-work-per-run)
already included both a short F7 and a stalled F7. The
[previous post-fix run](bidirectional-tree-invariance-20261222.md#stirling-pdf)
timed out in F7 at 803.85 s and 874.60 GiB reclaimed. The same
production code now took 3.74 s there. The
[earlier loop investigation](bidirectional-late-run-propagation-20261221.md#stirling-f7)
traced the variation to the paths that reach the decoder loop and
the large number of repeated observations. The new F5 and F7 work
counts fit that pattern. The pair does not establish how often
either build reaches the slow case. G was off in both clean runs.

### Conductor still spends most of B4 and B6 on loop restriction

Both launches completed F5, timed out in B6 and reported all seven
reference locations. The two builds gave the same seven trace keys.

| Metric | Before | After |
| --- | ---: | ---: |
| Whole launch s | 1,205.78 | 1,206.53 |
| Peak process RSS MiB | 10,057 | 10,106 |
| F1 to B2 elapsed / process CPU s | 4.91 / 22.05 | 3.95 / 21.07 |
| Sum of engine runs through F5, s | 581.51 | 524.66 |
| B4 heap reclaimed GiB | 482.63 | 457.14 |
| B4 worker CPU / run-queue wait s | 407.17 / 35.91 | 368.13 / 21.12 |
| B4 loop restriction, Java samples | 67.8% | 68.0% |
| F5 heap reclaimed GiB | 113.63 | 121.97 |
| B6 loop restriction, Java samples | 77.9% | 78.4% |

The post-fix build took 47.45 s less in B4. It reclaimed less heap
and required less worker CPU time. F5 took 9.27 s more. The F5
worker time rose from 106.34 to 109.92 CPU s. The workers used an
average of 2.29 cores before and 1.97 after. The combination of
more work and lower parallel use explains the longer elapsed time
in this pair. Both F5 profiles put about 78% of Java samples in
`MethodBlockRuntime`. The two launches do not isolate which earlier
path or scheduling decision changed the F5 work.

The earlier entry into B6 left more time for it. The partial B6
reclaimed 814.16 GiB before and 978.29 GiB after. Comparing the
two B6 durations as costs for equal work would be misleading.
The two completed prefixes and the profiles give no evidence of
a new large cost in the fixed operations.

### ThingsBoard remains a memory limit

I used the [existing heap investigation](bidirectional-tree-invariance-20261222.md#live-heap-at-the-memory-guard).
I did not repeat the 12 GiB heap failure for this timing check.
The historical F1 times were 512.7 s before the fixes and 505.42 s
after them. Both stopped at the memory guard after about 4.4 million
events. The latter includes 64.95 s for heap capture. These times
do not establish a throughput change or successful completion.
There was no forward report before the guard.

## Direct cost of the fixes

I tested the changed operations separately from project scheduling.
The probe at `f92515a5f` runs the old, current and copy-of-current
implementations on the same inputs. Five JVMs each ran 54 cases with
10 warmup and 18 measured rounds. The median absolute difference
between the two current implementations was 0.72%. The largest was
2.28%. Percentages below use paired rounds. The nanoseconds are
separate medians.

| Operation | Old ns | Current ns | CPU change | Extra bytes per call |
| --- | ---: | ---: | ---: | ---: |
| WO cut at budget 1 | 1,087 | 1,544 | +41.5% | 864 |
| WO cut at budget 2 | 1,446 | 2,160 | +52.1% | 1,192 |
| RW cut at budget 1, same path | 916 | 931 | −2.0% | −24 |
| RO cut at budget 2, same path | 1,253 | 1,241 | −0.4% | −24 |
| Two-path STAR move | 896 | 910 | +1.2% | 0 |
| Two-path graft | 2,084 | 2,088 | +1.0% | 0 |
| Two FLOW positions with different kinds | 750 | 1,104 | +48.0% | 744 |
| Mixed protection mask | 2,822 | 4,759 | +68.6% | 3,944 |

**C has a measurable cost even when its output is unchanged.**
`limitTaint` can select two output kinds when it sees a non-exact
mark. It does this even when the exact slot is empty. The walker
keeps the slots separate. Two calls to `mapLeaves` then build two
sets of traversal data. A common kind skips both maps. The STAR
cases at budgets 1 and 2 also cost 42% and 52% more.

In the earlier instrumented Stirling-PDF run, 2,844,234 of 2,844,264
such walks had an empty slot. In the clean post-fix F7 recording,
the maps accounted for 112 of 21,554 Java execution samples (0.52%)
and an estimated 10.31 GiB of allocation (1.18%). Only one of
11,556 OWASP samples and five of 41,562 Conductor samples included
the maps. These counts measure the direct cost. They do not measure
the downstream effect of a different output.

**R can cost more where it restores output.** In both of the last
two cases the fixed code emits two packets and the old code emits
one. The common moves and grafts have similar costs. The F7 recording
had 20,339 samples with a summary or record application on the stack.
Only 3,575 were in that operation before a result or mark callback.
Of these, 3,276 came from `LocalRelationApplication.applyMatchedRecord`.
Only 12 samples included the new TAINT collapse itself. A caller on
the stack can include the entire cost of the following actions.

**A did not account for the OWASP gap.** The ordinary restricted
call path does not run in F1. The F1 gap was already present there.
The full `emitRestrictedInitials` operation appeared in 64 of 16,994
driver samples before the fixes and 66 of 16,949 after them. In
Stirling-PDF B6 it appeared in 0.62% in each build. The largest
share was in Conductor B2, 11.51% before and 11.23% after. That
includes the old query. Only one of 3,997 B2 samples showed the new
`selectOriginals` method. The separate
[admission audit](bidirectional-tree-invariance-20261222.md#project-checks-against-individual-paths)
found 28 mixed offers in 2,179,844 checks. An inclusive sample count
does not isolate all bookkeeping or rule out an indirect change to
later work.

## Stirling-PDF B6, from one call to 42 missing rows

I replayed B6 several times with the **same F5 handoff** in one
diagnostic JVM (`0a25bfb2a`). F1 to F5 used the prototype with grouping.
The B6 control kept grouping in the unrelated settings controller
to reduce the cost of each replay. All variants shared this choice.
The earlier control without any grouping also retained the decoder
rows. Each replay used a fresh engine. No side run committed records.
I compared the final demand keys and payloads, summaries, targets and
selected point stores. I also logged all entry tails and the individual
offers and fresh results in the email code.

I reduced the set of unresolved call sites from 54 outside the decoder
to 32 in the email code, then to 16, 8, 4, 2 and 1. Each subset still
lost the same five decoder rows. The last site was instruction 40 in
`ConvertEmlToPDF.convertEmlToPdf`, line 85 of `ConvertEmlToPDF.java`
at `d80e6278`. The source calls `htmlContent.getBytes(StandardCharsets.UTF_8)`.
The call to `EmlToPdf.convertEmlToHtml` is at line 82, instruction 36.
The backward run visits 40 first.

### The first different effect

The premise was zero. One input to the unresolved call produced
three unprotected DEMAND TAINT paths with the same mark, an RW ANY
tail and no exclusions. Here `b` means the model field
`String#bytes` (1372 in this JVM), `r` is the receiver root and
`s` means `String#<string-bytes>` (1376). The receiver was local 65.
The numbers are local to the recording. The three transfers correspond
to the [byte-array result rule](../../model/java/config/stdlib/java-lang.yaml#L1170),
the [receiver taint rule](../../model/java/config/stdlib/java-lang.yaml#L1593)
and the [charset overload](../../model/java/config/stdlib/java-lang.yaml#L1311).

| Observation | Control | One extra grouped instruction |
| --- | --- | --- |
| Unresolved results in order | b, r, s | b, r, s |
| Inputs to the point after binding | {b}, {r}, {s} | {r, b, s} |
| Fresh results at instruction 40 | {b}, {r} | {r} |
| Inputs to call 36, in visit order | {r}, {b} | {r} |
| DEMAND TAINT starts at the HTML method | `ret.*`, `ret.b.*` | `ret.*` |

Both paths through the code offered all three members. The first
observed lost member was a **fresh output** at 40. In
[`TaintGroup.addAll`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L365),
the store copies the old rows, merges the packet and calls
[`canonicalize`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L424). The RW ANY mark at the root covers
the same mark below it. Only then does the store compute the fresh
difference. With separate packets, `b` was already on the worklist
when `r` arrived. The later `s` was covered in both runs. With a
single packet, both children were covered before either could leave.
The live admission selector never received the missing offer.

Without the byte-field start, the loss continued through
`generateEnhancedEmailHtml`, `appendAttachmentsSection` and
`safeMimeDecode` to `decodeMimeHeader`. The decoder had 11 starts
in the control and nine in the grouped run. The two missing starts
were NORMAL FLOW and DEMAND TAINT at `ret.b.*`. All four EXACT
starts matched. The previous report checked only EXACT starts.
One lost decoder row was the RW demand `arg(0).ANY → ret.b.*`
with no exclusions.

The single-site comparison lost 1,248 tracked point cells, including
183 decoder cells, and 49 summary cells, including nine in the decoder.
The 42 missing demand rows came from `processInlineImages` (18),
`appendAttachmentsSection` (9), `generateEnhancedEmailHtml` (5),
`decodeMimeHeader` (5), `safeMimeDecode` (3),
`processEmailHtmlBody` (1) and `convertEmlToHtml` (1).

### Controls for order and scheduling

| B6 change from the settings control | Byte-field decoder starts | Lost email rows | Added email rows | Other rows lost / added |
| --- | ---: | ---: | ---: | ---: |
| Control, 2,628 demand rows | 2 | — | — | — |
| Unchanged repeat | 2 | 0 | 0 | 0 / 12 |
| Only instruction 40, three runs | 0 | 42 each | 0 | 0 / 0, 0 / 12, 0 / 6 |
| All unresolved sites except 40 | 2 | 0 | 0 | 0 / 10 |
| Full grouping | 0 | 42 | 0 | 0 / 10 |
| Reverse the results at 40, keep them separate | 0 | 42 | 105 | 0 / 6 |

The reverse control sent `s` first and opened the other byte field.
It changed demand without a merge. The other gains were in
`ApiDocService`. They varied even in the unchanged repeat. The
102 targets matched throughout. The tracked point maps were equal
in the unchanged repeat and when I excluded 40. The final maps
do not depend on the trace cap. The first difference occurred at
observation 2,200, within the captured part of the trace.

This isolates the email loss in this launch. It does not explain
every variation between JVMs. A lost demand row changes the input
available to F7. The side replays made no separate reports. The full
diagnostic run timed out in F7 and retained the 33 confirmed locations of the clean
control. A demand loss does not imply a matching loss of findings.
The [acceptance rule](../../spec/tree-invariance-and-pass-grouping-implementation.md#8-cost-and-acceptance-gates)
requires equal demand including payload. The earlier withdrawal of
G was necessary under that rule.

## Why the same set of paths can change demand

The tree union preserves the input paths in these examples. The next
operation can observe **when each path becomes new**. A stored row
summarizes the paths that remain after coverage checks. It does not
record the paths already sent to a consumer.

Inserting a packet produces a new store and a list of fresh outputs.
To check grouping, compare two executions from the same point state.

1. Insert `A`, send its fresh outputs, then insert `B` and send its
   fresh outputs.
2. Insert the exact union of `A` and `B` and send its fresh outputs.

Equal final stores cover only half of this check. Each following
consumer must produce equivalent effects from the two deliveries.
This is the condition on each step in
[IP6](../../spec/tree-invariance-and-pass-grouping-implementation.md#7-proofs-and-implementation-obligations).
The proof of exact union in IP5 still applies.

### A child can leave the point before a parent covers it

In the small B6 example, `h` is a field. Both outputs are RW FLOW
facts with an ANY tail and the same premise. The broad fact at
`ret` covers the one at `ret.h`. The point is empty at first.

| How the point gets its inputs | Final point | Fresh outputs available to the next call |
| --- | --- | --- |
| Child, then parent | Parent | Child and parent |
| Parent, then child | Parent | Parent |
| Both in one tree | Parent | Parent |

[`FlowGroup.addAll`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L92)
takes the old rows, inserts one packet, applies
coverage and returns the new parts. It does this once per packet.
[`BlockRunState.completeOutput`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockRunState.kt#L591)
forwards each new part immediately.
When the parent arrives later, no operation retracts the child's
earlier delivery. A single packet can remove the child before the
first delivery. Call admission (C2) can generate a distinct start
from the child. Testing only the final point misses that start.

### Even separate siblings can cause the same loss

The three-method test in `CutHandoffCauseTest` uses one worker and
a work quantum of one. A pass returns siblings `z.a` and `z.b`. Both
fit within the field limit. The next statement maps `z.a` to the
parent and `z.b` to the child.

* With separate results, [`DeltaWorklist.removeItem`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/DeltaWorklist.kt#L43)
  takes the last
  FLOW input first. For pass order `a, b`, it takes `b` first and
  the child leaves the point.
* With one tree, [`FormApplier.stage`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/interp/FormApplier.kt#L50)
  applies the matching edges in
  statement order. For edge order `a, b`, the parent arrives first
  and covers the child.

The table shows whether the compacted handoff contained the RW demand
row `arg(0).ANY → ret.h.*` with no exclusions. The asterisk denotes
a STAR tail. The root EXACT and root STAR starts were present in
every case.

| Pass order | Statement order | Separate | Grouped |
| --- | --- | --- | --- |
| a, b | a, b | Yes | No |
| a, b | b, a | Yes | Yes |
| b, a | a, b | No | No |
| b, a | b, a | No | Yes |

The missing input removes the NORMAL FLOW start `ret.h.*`, the
decoder's `ret.h.* → arg(0).h.*` result and the handoff row together.
Reversing both orders makes grouping add the same row. This result
needs no thread race, field overflow or change to the set of sibling
paths. It also shows why a rule that groups only siblings is insufficient.

### Whole-tree equality can change a stored header

The second three-method test keeps the order of the paths fixed.
Two branches write the same two siblings with different, disjoint
mark exclusions. A later branch offers an unexcluded child of the
first sibling. In [`FlowGroup.insert`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L44),
the same-header path runs
before the test for an equal root with a different header.

* With two complete sibling trees the roots match. The exclusion
  sets intersect to the empty set. The earlier parent now covers
  the later child.
* With single paths the first sibling does not match the stored
  two-path root. The second sibling extends the new header.
  The two exclusions stay separate. Neither parent alone covers the
  unexcluded child.

This time the stored rows also differ. Changing worklist order alone
cannot make the two partitions equivalent.

In `TreeHistoryAdmissionTest`, separate delivery gives three inner
starts and the WO handoff `arg(0).z.ANY → ret.f.h.*`. Grouping gives
one start and no inner handoff. The next forward admission of an
exact `arg(0).z` goes from one start to none. Changing sibling order
does not help. Sending the child first, using the same exclusions
twice or keeping the two stages separate prevents the loss.

A second version keeps **all** B6 starts equal. An older side path
keeps the roots unequal at the summary store. The middle method
loses one of four handoff rows and the F7 probe gets two starts
instead of four. Without the side path, summary compaction hides
the point difference. These tests use real admission against the
new handoff. They do not claim a lost project finding.

## How to verify the results

The pre-fix commit was `98941c7f9`. Its production sources, models,
rules and benchmark scripts match `d0f518c6e`. The current commit
was `2dad60c8c`. Its production code matches `0679dcccf` and
`f6099ee8d`. Only A (admission), C (field cuts) and R (rows) differ
between the two production builds. G is absent in both.

I used the [same project models and limits](bidirectional-tree-invariance-20261222.md#test-conditions),
Temurin 17 and the Gradle `:runProjectAnalyzer` task. The pairs used
identical model hashes, the same test checkout and 8 GiB each.
The analysis limits were 1,000 s for OWASP and 1,080 s for the
other two projects. The 1,200 s outer watchdog starts at analyzer
launch. Gradle can add time outside that limit. I ran one analyzer
at a time on a shared host.

* Engine seconds come from `BIDI_RUN_END`. The driver window extends
  from the start of F1 to `BIDI_ANALYSIS_END`. The F1 transition ends
  at the B2 start. Worker and GC thread times are sums from one-second
  Linux `schedstat` samples. They can overlap. Queue wait is time
  runnable without a CPU. It is not a term to add to elapsed time.
* Process CPU, RSS and major faults use one-second process samples.
  Reclaimed heap sums the before and after sizes in GC pause logs.
  It estimates work when live memory is stable. It cannot measure
  live data or total allocation exactly. JFR percentages are shares
  of Java execution samples in the specified window. Stacks can overlap.
* The [phase data](bidirectional-tree-causes-20261222.tsv) include
  elapsed time, CPU, queue waits, GC, faults and sample counts.
  The local launch records are under `../tree-cause-20261222/`.
  For OWASP use `paired` (before) and `normal` (after). The first
  OWASP pair in `before` and `after` exposed the priority mismatch.
  For Stirling-PDF and Conductor use `before` and `after`. The
  separate diagnostic replay is under `trace/Stirling-PDF/bidi`.
  Each directory contains a manifest and result logs. I kept
  the derived profiles and removed old raw profiles. The TSV uses
  `initial-before` and `initial-after` for the first OWASP pair.
  Empty RSS and load cells mean that no process sample fell within
  that short interval. Zero JFR counts mean no matching recorded
  stack. They do not prove that the method did no work.

The diagnostic code and test evidence are on separate local branches.
Use `git show` with these revisions to inspect them. No production
code changed in this investigation. I did not repeat the rule and
integration suites for this documentation change. See the
[existing test results](bidirectional-tree-invariance-20261222.md#final-test-results)
for the common integration failures and the passing rule suite.

| Commit | Evidence |
| --- | --- |
| `001d59124` | `scripts/tree-delivery/` contains the replay settings, per-site comparison, selected packets and Kotlin test output. `CutBytesCauseTest` passed against the direct and grouped jars, with split and reverse controls. |
| `8edf74615` | `CutGroupingCauseTest`, `CutHandoffCauseTest` and `CutOverlapCauseTest`. Four tests passed on each build. The direct JUnit run reused the test binaries after an incremental test compilation failure. An independent Kotlin compilation of the probes reproduced the same direct output. |
| `fc1af2536` | `TreeHistoryAdmissionTest` and the exclusion history report. Three tests passed on each build, including 12 B6 executions per build. |
| `f92515a5f` | `scripts/row-cost/` contains the fixed-input measurements, separate actor controls, stack filters and procedure. |
