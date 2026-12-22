# Tree invariance and conclusion grouping results

22 December 2026. Production commit `0679dcccfde6aaa81ef8aca694e865409ffd503a`.

**Keep the admission, cut and row fixes. Keep grouping off.** Grouping
reduced the time for a Stirling-PDF backward pass from 107.5 s to
29.2 s, but it changed the demand rows for the next run. I withdrew it
as required by the design. The [next iteration](../design/bidirectional-next-iteration-tree-20261222.md)
starts with the ThingsBoard memory failure.

The [follow-up investigation](bidirectional-tree-causes-20261222.md)
compares the builds immediately before and after the fixes. It also
identifies a low-priority Gradle daemon in these measurements and
traces the email demand loss to a single call to `String.getBytes`.

**The zero-missing-location goal failed.** OWASP matched all expected
locations. Stirling-PDF moved eight results to other return statements.
ThingsBoard lost all 15 locations when the memory guard stopped its
first run. All reported sinks in the final scans were confirmed.
There were no provisional results. All four projects took longer and
used more peak process memory than the archived baseline. Only OWASP
completed the last run it started.

| Project | Outcome | Baseline | Reported | Matched | Missing | Extra |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| OWASP | Completed F7 | 2,633 | 2,633 | 2,633 | 0 | 0 |
| Conductor | Timeout in B6, SARIF from repeat | 7 | 7 | 7 | 0 | 0 |
| Stirling-PDF | Timeout in F7 | 24 | 33 | 16 | 8 | 17 |
| ThingsBoard | Memory guard in F1 | 15 | 0 | 0 | 15 | 0 |
| **Total** | | **2,679** | **2,673** | **2,656** | **23** | **17** |

See the [run times](#time-in-each-engine-run), [profiles](#profile-windows),
[heap analysis](#live-heap-at-the-memory-guard) and [grouping decision](#why-grouping-is-off).

An extra location requires review. It does not by itself prove a false
positive. The fixed baseline also had two incomplete scans. The full
dataflow modules and both rule test commands passed. The wider
integration suites still fail on the same tests as the starting commit.

## Test conditions

I used the Gradle `:runProjectAnalyzer` task for each project and the
repository benchmark script to run one analyzer JVM at a time. The
launcher set the local paths of portable projects. It required a clean
tree and the specified revision before each launch. Each repeat used the
same project, rules, heap, timeout and analyzer options. The host was
shared. A difference of a few seconds or a few MiB can be noise.

The fixed reference is `54ad708fe1c4f551956d3d572866de1534415fa1`.
I did not run it again. I used the archived location records in
`work-reduction-20261112/baseline-findings.json` and only the baseline
fields in `bidirectional-main-migration-validation.json` for time and RSS.
The reference uses the legacy engine. Its OOM reports cover part of the
workload. An extra result against one of these reports does not establish
a false positive. A timeout does not establish full coverage.

| Project | Model source | Heap | IFDS limit |
| --- | --- | ---: | ---: |
| OWASP BenchmarkJava | CI checkout `86d670ff`, portable build with JDK 17 and Maven 3.9.11 | 8 GiB | 1,000 s |
| Conductor | checkout `c466eaf7`, supplied model `3457cf5a` and configured extension rules | 8 GiB | 1,080 s |
| Stirling-PDF | `d80e6278`, rebuilt portable model | 8 GiB | 1,080 s |
| ThingsBoard | `b3117643`, supplied model with its missing source directory restored from that commit | 12 GiB | 1,080 s |

The real-project configuration came from `opentaint-test` at
`bbdbcc5f`. I kept the existing local additions to the Conductor gRPC
source rule. The Stirling-PDF and ThingsBoard project YAML hashes match
the archive. OWASP follows the [workflow](../../.github/workflows/ci-analyzer-owasp.yaml)
with the bidirectional flag and SARIF fingerprints. The archive used `79b9bd61`. The current
checkout changes `SonarReport.java` and build files. There are 132
dependencies versus 131. This limits the timing comparison with the
archive. The ungrouped control uses the same new model as the candidate.

I compared the multiset of rule ID, sink fingerprint and method signature
from SARIF. Each duplicate counts. I also compared rule, path and line and
checked the method and instruction for missing entries. I compared trace
keys separately because trace generation can change independently. Confirmed
and provisional results are separate. A provisional result can come from
the last forward pass at the run limit. It does not confirm a baseline
location.

## Time and memory

Wall time includes Gradle, startup, prescan, analysis, recording and
reporting. The analyzer process has a 1,200 s outer limit. RSS is its
sampled resident memory, including memory outside the Java heap. The
fixed baseline has no bidirectional runs. Its time on Conductor and
ThingsBoard ends at an OOM, so the percentages there compare elapsed
time to interruption. They do not measure throughput for equal work.

| Project | Baseline outcome | Baseline wall s | Current wall s | Baseline RSS MiB | Current RSS MiB | Wall change | RSS change |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| OWASP | Complete | 156.36 | 582.92 | 8,781 | 9,883 | +273% | +12.6% |
| Conductor, first | OOM | 187.39 | 1,212.14 | 9,585 | 10,031 | +547% | +4.6% |
| Conductor, repeat | OOM | 187.39 | 1,217.46 | 9,585 | 10,107 | +550% | +5.4% |
| Stirling-PDF | Complete | 52.11 | 1,158.69 | 7,760 | 10,077 | +2,124% | +29.9% |
| ThingsBoard | OOM | 439.65 | 898.14 | 13,807 | 14,172 | +104% | +2.6% |

All four projects took longer and had higher peak RSS than the archived
runs. OWASP finished. Conductor ran past the previous memory failure
and reached its time limit. Stirling-PDF lost completion. ThingsBoard
still ran out of memory and lost all reported locations. There is no
measured overall speedup. The fixed baseline and this build use different
engines. These numbers do not isolate the cost of the three fixes.

### Time in each engine run

Run times below are seconds from `BIDI_RUN_END`. F is forward and B is
backward. The last number includes the interrupted part of a run.
The engine clock excludes joined static binding time. Transitions,
prescan and report generation are separate. A dash means the driver
did not start that run.

| Project | F1 | B2 | F3 | B4 | F5 | B6 | F7 | Last reached / complete | Last committed forward |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| OWASP | 237.53 | 67.09 | 24.63 | 3.16 | 3.12 | 0.24 | 0.34 | 7 / 7 | 7 |
| Conductor, first | 67.69 | 84.42 | 54.35 | 447.30 | 67.02 | 245.59 | — | 6 / 5 | 5 |
| Conductor, repeat | 54.58 | 59.74 | 41.27 | 421.58 | 74.57 | 321.16 | — | 6 / 5 | 5 |
| Stirling-PDF | 40.08 | 29.21 | 7.56 | 12.36 | 4.13 | 125.56 | 803.85 | 7 / 6 | 5 |
| ThingsBoard | 505.42 | — | — | — | — | — | — | 1 / none | none |

### F1 and transition to B2

The F1 window runs from the logged start to the logged end. The
transition runs from that end to the B2 start. It includes report
preparation, persistence, handoff and any overlapping observer work.
CPU is process CPU time across threads from one-second samples. RSS
is the highest sample in the window. Allocation is an estimate from
weighted JFR allocation samples. It counts objects that can be freed
many times during the run. GC time is the sum of logged pauses.

| Project and phase | Wall s | CPU s | Peak MiB | Allocated GiB | GC s |
| --- | ---: | ---: | ---: | ---: | ---: |
| OWASP F1 | 240.02 | 402.91 | 9,772 | 121.81 | 12.77 |
| OWASP transition | 9.38 | 18.65 | 9,800 | 2.37 | 0.41 |
| Conductor first F1 | 73.11 | 324.13 | 9,784 | 54.34 | 4.33 |
| Conductor first transition | 7.99 | 12.90 | 9,786 | 1.28 | 0.76 |
| Conductor repeat F1 | 58.31 | 319.82 | 9,558 | 54.53 | 3.36 |
| Conductor repeat transition | 5.19 | 16.21 | 9,573 | 1.31 | 0.52 |
| Stirling-PDF F1 | 41.80 | 225.93 | 8,460 | 51.12 | 2.67 |
| Stirling-PDF transition | 2.92 | 7.37 | 8,459 | 0.86 | 0.06 |
| ThingsBoard F1 | 505.42 | 2,935.86 | 14,172 | 888.46 | 110.79 |

ThingsBoard never entered the transition. On the other projects the
transition cost less wall time than F1. Root lookup is a specific
opportunity. Changing it alone will not solve the timeouts.

### Profile windows

I recorded continuous JFR, GC logs, one-second process samples and
30-second async-profiler CPU samples. I used JFR from 60 to 90 seconds
after F1 started and the last 30 seconds before stop or heap capture.
The first window crosses run boundaries if F1 is short. For the two
projects that reached the time limit, async-profiler also started about
one minute before that limit. The script took additional samples in
long runs. JFR execution samples cover Java stacks. Async-profiler CPU
samples also include native threads such as GC workers. Percentages
below count any stack containing the named frame. They can overlap.

| Project | JFR at +60 s | Last JFR window | Independent CPU sample |
| --- | --- | --- | --- |
| OWASP | Call plan build 51.3% | Barrier 41.5%, call services 41.1% | First window included 6,085 samples. The run ended before the time limit. |
| Conductor, first | Call services 26.5%, list lookup 26.5% | Loop restriction 80.8% | Near limit, loop restriction 48.8% and G1 41.3% of 4,571 samples. |
| Conductor, repeat | Call services 51.2% | Loop restriction 80.0% | Near limit, loop restriction 31.4% and G1 46.8% of 9,762 samples. |
| Stirling-PDF | Call services 58.2% | Loop restriction 86.1% | Near limit, loop restriction 59.0% and G1 33.0% of 3,975 samples. |
| ThingsBoard | Plan build 39.5%, rule resolution 33.9% | GC pauses took 28.27 s | First window included 11,411 samples, 36.7% in G1. The guard stopped the run early. |

## Results by project

### OWASP

The workflow checks for a SARIF file and a trace total of 2,633. Both
checks passed. All 2,633 traces were simple. The run stopped because
no demand edge remained. All sink identities, method instructions and
source lines matched the archive. Only 493 trace keys matched. A simple
trace does not provide the legacy path evidence.

The prescan took 106.70 s. Rule configuration resolution appeared in
39.5% and local alias analysis in 24.5% of its 5,452 Java execution
samples. In F1, `JIRCallPlanBuilder.build` appeared in 39.5% of 8,033
samples and 45.2% of weighted allocation. Alias construction alone
appeared in 19.5% of F1 samples. In B2 the plan builder reached 49.9%
of 1,634 samples. The main cost is in the first two runs.

In the first transition, 211 of 378 Java samples included
`ArrayList.contains` and 213 included `ReportBuilder.prepare`.
The [report builder](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/Report.kt)
checks each actor against a list of roots. Scoped record persistence
accounted for 65.9% of the estimated allocation during this transition.

### Conductor

The first attempt confirmed seven sinks before the IFDS timeout in
B6. Source indexing was still active when the outer limit stopped the
process. There was no SARIF file. I did not treat the absence of that
file as an empty result. I repeated the same command with the
same commit, model, heap and time limits. It also timed out in B6.
The outer limit stopped the process after it wrote a valid SARIF file.
All seven baseline locations matched. The comparison found no duplicate
count change. Neither attempt completed B6. The last committed forward
report came from F5.

B4 took 447.30 s on the first attempt. Loop restriction appeared in
68.3% of 12,752 Java samples there and in 77.4% of 14,104 samples in
B6. The estimated allocation was 443.56 GiB in B4 and 378.21 GiB in
the interrupted B6. Java GC pauses took 5.67 s and 4.44 s in those
runs. The CPU profile near the limit shows that GC workers also used
CPU outside the pauses. Loop restriction and replay are the main
late costs. The repeat gave the same result for the main cost. Loop
restriction appeared in 70.0% of B4 samples and 75.0% of B6 samples.

### Stirling-PDF

F7 took 803.85 s and timed out. The last completed forward result came
from F5. All 33 results matched the ungrouped control. The older fixed
baseline has eight XSS locations that are absent at the exact return
instruction. In each case the same rule and method appear at another
return. The table counts these as eight missing and eight extra locations.

| Method | Baseline line | Current line |
| --- | ---: | ---: |
| `ConvertEmlToPDF.convertEmlToPdf` | 133 | 148 |
| `PipelineController.handleData` | 90 | 130 |
| `AdminSettingsController.getSettingValue` | 381 | 388 |
| `InviteLinkController.generateInviteLink` | 242 | 246 |
| `InviteLinkController.acceptInvite` | 477 | 482 |
| `InviteLinkController.validateInviteToken` | 387 | 391 |
| `UserController.inviteUsers` | 518 | 521 |
| `JobController.getFileMetadata` | 278 | 291 |

The legacy records each have one or two code flows. The JVM
[exit rules](../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRBoundaryForms.kt)
use a synthetic normal exit for the method. The
[bidirectional report](../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/JIRBidiAnalysis.kt)
uses a simple trace. Without a return in the trace,
[tryResolveExitLocation](../../core/src/main/kotlin/org/opentaint/jvm/sast/sarif/TraceMessageBuilder.kt)
selects the last return instruction. The
[SARIF generator](../../core/src/main/kotlin/org/opentaint/jvm/sast/sarif/JirSarifGenerator.kt)
uses its instruction index in the fingerprint. For example, the
pipeline result moved from `return %104` to `return null`. A match by
method cannot prove that the original branch still reaches the sink.

The nine other XSS locations are in `WebResponseUtils` (42, 58),
`FilterController` (107, 146, 175, 210), `UserController` (130),
`AuthController` (135) and `InviteLinkController` (285). All four
filter locations select `return null`. They need return evidence
before a reviewer can classify the underlying findings.

Call plan construction accounted for 42.0% of F1 Java samples.
In B6, call services appeared in 82.0% of 4,083 samples and trie
operations in 41.4%. In F7, loop restriction appeared in 85.8% of
21,554 samples and 89.0% of 876.45 GiB of estimated allocation. The
consumer observation itself appeared in 79.8% of samples. The last
30 seconds still showed 86.1% in restriction. Even a free B6 would
leave this large F7 workload.

### ThingsBoard

Prescan took 291.62 s for 30,791 methods in 557 units. Rule resolution
appeared in 38.0% of its 30,297 Java samples. F1 had 37,205 samples.
`FormsCache.payload` appeared in 46.4% and `JIRCallPlanBuilder.build`
in 21.7%. The JVM allocated about 888 GiB during F1. The memory
manager cleared 804,325 soft references at the first warning. It
returned to normal at 6.91 GB. After later cleanup cycles it returned
at 9.67, 10.69 and 11.17 GB. The remaining live objects eventually
exceeded the 11,596,411,699 byte threshold.

At the guard, heap use was 11,628,889,456 bytes. The last progress
line before capture had 4,421,026 events and 20,696 in flight. GC
pauses used 28.27 of the last 30 seconds before capture. The live
snapshot took 64.95 s of F1 and wrote 18,587,320,715 bytes. The file
size includes the dump format and can exceed the live heap size.

The guard stopped F1 before the first report commit. The
[driver](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/IterationDriver.kt)
returns on an incomplete run before the barrier. No previous forward
report existed. This explains the empty SARIF. The following 15
baseline locations are missing. The run cannot tell us whether each
flow would reach the sink if F1 completed.

| Class | Baseline lines |
| --- | --- |
| `MigratorTool`, `TranslationPruner` | 55 and 100 respectively |
| `TbRabbitMqNodeConfiguration`, `ReflectionUtils` | 50 and 27 respectively |
| `ThingsboardErrorResponseHandler` | 113, 120 |
| `RestClient` | 334, 335, 336 |
| `WebConfig` | 30, 35, 37, 41 |
| `AdminController`, `CookieUtils` | 483 and 61 respectively |

#### Live heap at the memory guard

Eclipse MAT read 302,917,603 objects. Its reachable histogram contained
302,885,593 objects and 10,844.9 MiB. The table groups top-level
dominators by class. These rows do not overlap. The last column gives
a strong path or an immediate child checked on a large example of each
class. The root queries excluded soft, weak and phantom referents.

| Owner | MiB | Share | Evidence |
| --- | ---: | ---: | --- |
| 562 unit runners | 3,403.2 | 31.4% | Main thread → run manager → runners. Children include method actors. |
| 545 subscription managers at the top level | 1,753.4 | 16.2% | Worker → summary storage → subscribers. One manager held a 95.1 MiB caller directory. |
| IR relationship store | 1,552.0 | 14.3% | Main thread → project context → database → persistence → store. |
| Run manager | 800.1 | 7.4% | Main thread → run manager. Its summary storage map retained 764.0 MiB. |
| JVM rules provider | 761.4 | 7.0% | Main thread → analyzer → configured rule providers. |
| JVM method entries | 713.4 | 6.6% | Main thread → shared objects → interpreter → entries. |

The histogram contains 72,175 method actors, 2,030,832 caller references,
3,102,198 native caller slots and 2,041,799 publication index members.
Separate retained-set queries found 6,987.6 MiB for all bidirectional
objects, 3,404.8 MiB for method actors and edge work, 2,809.3 MiB for
publication, subscription and replay indexes, and 4.0 MiB for event
queues and channels. These sets can overlap. Do not add them.

The large owners are active F1 state and the IR and rule data it uses.
Clearing reclaimable forms did not free the caller directories or
method state. There is no completed run whose old state could explain
this snapshot.

## What changed

The [design](../../spec/tree-invariance-and-pass-grouping-implementation.md)
uses one annotated path at a time as the reference. A tree can hold many
paths. If two paths share a prefix, a mark, a key or a result, each path
must still get the decision that it would get alone.

| Change | Implementation commit | Behavior |
| --- | --- | --- |
| A | `3108f8ce6`, `c84560445` | Select original paths for live calls from successful bounded inputs. Keep all originals of a shared image. A fallback lookup cannot add a start or a link. Saved replies still run before admission. |
| C | `24e2d36e4` | At a field limit, assign a kind to each overflow slot before union. Keep protected and plain contributions separate. |
| R | `f6099ee8d` | For a row that maps several inputs to one output, keep each kind with its own marks. Restore the original kind for a member without a saved cover. |
| G, withdrawn | `85a03bf69`, test `c860d9948` | Compact consecutive results of one input with equal headers, premise and identity state. Separate native and pending replies. Keep full protection on all new members. |

The trial collector used completed lists in call stages, live and saved
summary reads, and cleaner phases. It skipped partial masks, control, joined
premises and B2 with inherited static completion. Statement and boundary
callbacks and shared source callbacks sent each result directly.
These sites do not supply a safe producer boundary for delayed output.
The final build sends results directly at all sites. The compiler,
scheduling policy, stored keys and run budgets did not change.

### Checks before project analysis

| Site | Failing tests before the change | Focused tests passed after the change | Independent check |
| --- | ---: | ---: | --- |
| A | 2 | 78 | 178 offers, including 45 mixed offers. The checks retained 120 of 223 original members. Two fallback reads added no links. |
| C | 8 | 115 | 2,054 completed overflow cuts against 3,879 leaves. The checks included 436 mask splits and 16 protected collisions. |
| R | 9 | 351 | 151 rows and views against 316 singleton pairs, 25 collisions and six mixed cover checks. Four inputs needed restoration. |
| G | 1 | 82 | Two invocations of two stages with seven sibling results each. Four dispatches replace 28. With B2 completion the count stays at 28. All seven paths remain. |

The focused selections overlap. The diagnostic commits were `a4999be21`,
`a6f2ed1c1` and `443cf080a` for A, C and R. Their singleton checks found
no mismatch. The full module also exposed a test that required repeated
alias dispatches. For width two the original build sent two equal results
and the collector sent one. Both stored two leaves. The revised test
checks widths 1, 2, 4, 16 and 64 with and without completion. It checks
the stored paths, marks and number of dispatches.

The Lean build completed 242 jobs. The specification audit checked 606
declarations. The implementation audit checked 725. These checks cover
the models. They do not prove that the Kotlin adapters or two different
publication orders have the same behavior.

### Final test results

I reran the full suites after the withdrawal. The two integration
commands selected `org.opentaint.jvm.sast.dataflow.*` in the root
`:test` task. I also ran those commands on the starting commit
`98941c7f9` in a separate clean worktree. This is a control for test
failures, separate from the fixed project baseline.

| Suite on `0679dcccf` | Passed | Failed | Skipped |
| --- | ---: | ---: | ---: |
| Dataflow module | 2,919 | 0 | 137 |
| JVM dataflow module | 460 | 0 | 0 |
| JVM integration, default | 794 | 18 | 22 |
| JVM integration, `OPENTAINT_TEST_BIDI=true` | 780 | 35 | 19 |

Both integration commands failed. Each set of failures matched the
starting commit by class, test name, exception type and assertion message.
There were no new failures. The 18 shared failures were in
`BidiTreeCleanerDslAnalysisTest` (11),
`BidiTreeCleanerDslControlFlowAnalysisTest` (3),
`JIRBidiSequenceAcceptanceTest` (2), `BidiSignedRuleResolverTest` (1)
and `JIRRun1LocalStaticWriterAcceptanceTest` (1). The explicit mode
also failed in `CleanerDslAnalysisTest` (11),
`CleanerDslControlFlowAnalysisTest` (3) and `IterationLimitAnalysisTest` (3).
I did not change these tests or their expected results.

### Rule tests

Both modes passed the [rule test procedure](../rule-testing.md).
The source build, coverage check, portable project build and Go server
task succeeded. The bidirectional command took 202 seconds. The default
command took 210 seconds. These times include Gradle and the result
check. The result lists had the same keys and classifications.

| Language | Positive passed | Negative passed | Disabled | Missing declarations |
| --- | ---: | ---: | ---: | ---: |
| Java | 320 | 265 | 22 | 2 |
| Go | 179 | 22 | 0 | 0 |

Neither mode had a false negative, false positive or skip in the result
lists. The two missing Java samples are interface methods in
`UnsafeDeserializationSamples`. They are `DangerousRemoteService#invoke`
and `SafeRemoteService#invokeById`. Neither entered the runner. The
22 disabled Java samples include 11 positives and 11 negatives.

I matched each of the 585 active Java declarations to its runtime log.
All 847 run starts had completed run ends. There were 585 analysis ends
and no unmatched events. The latest reached and completed run was the
same for each sample.

| Last run | 1 | 3 | 5 | 7 | 9 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Java samples | 468 | 110 | 3 | 2 | 1 | 1 |

Of the 585 Java samples, 584 stopped with no demand edge.
`UnsafeFileUploadServlet#doPost` reached the run limit with one
confirmed sink and no provisional sink. The Go engine stayed the same
in both commands.

## Why grouping is off

I withdrew G in `0679dcccf`. Its production sources match `f6099ee8d`.
The [acceptance rule](../../spec/tree-invariance-and-pass-grouping.md#project-gates)
requires the same semantic results. A faster run with a different input
to the next run fails this check. The implementation and its tests remain
in `85a03bf69` and `c860d9948`. No switch or diagnostic code remains in
the production analyzer.

### Stirling-PDF replay

The diagnostic build `52c0a7898` completed F5 once. It ran the following
B6 variants in the same process, in table order. Only the last one
committed a barrier. The checks include the owner, ports and entry
information for demand rows. A changed payload counts as one removal and
one addition. The controller is `SettingsController.updateConnectionsSettings`.
The decoder is `EmlProcessingUtils.decodeMimeHeader`.

| B6 choice | Seconds | Steps | Controller steps | Decoder steps | Summary cells | Demand rows | Lost / gained rows |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Off | 107.50 | 2,651,419 | 2,089,432 | 503,345 | 2,376 | 2,493 | 0 / 0 |
| Off again | 108.18 | 2,651,201 | 2,089,432 | 503,345 | 2,376 | 2,493 | 0 / 0 |
| Equal packets only | 108.04 | 2,651,696 | 2,089,432 | 503,345 | 2,376 | 2,493 | 0 / 0 |
| Unresolved passes only | 31.44 | 300,159 | 2,930 | 245,029 | 2,333 | 2,452 | 43 / 2 |
| All buffered sites | 29.20 | 283,079 | 2,604 | 228,159 | 2,339 | 2,458 | 37 / 2 |

All five runs had the same 102 targets and the same 491 controller point
cells. In the full variant, the controller had 3,751 TAINT offers and
2,179 fresh deltas. The first control had 6,093,636 offers and 1,836,809
fresh deltas. Both had two controller starts. Outside the controller,
39 summary cells disappeared or changed and two appeared or changed.
The two additions to demand were static rows in
`ApiDocService.isMultiInput`. Of the 37 removals, 18 were in
`PdfAttachmentHandler.processInlineImages`, four in the decoder and 15
in other email processing methods. One lost row connects the exact
argument field `[880]` with the return path `[1356].*` for mark 103
in `processInlineImages`. Field and mark numbers belong to this replay.

The following counts are direct dispatch changes in the full B6 replay.
They exclude repeats across inputs and stages. Time and allocation
measure the instrumented scan of lists with at least two results.

| Site | Inputs | Outputs before scan | Inputs with 2+ outputs | Equal merges | Distinct merges | Groups of 7+ | Scan ms | Scan MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Aliases | 244,649 | 269,085 | 64,757 | 26,284 | 59,431 | 130 | 110.6 | 104.4 |
| Unresolved | 586,586 | 565,591 | 34,581 | 1,545 | 40,390 | 204 | 116.2 | 108.4 |

Only these two sites saved dispatches in that B6 replay. The full
variant saved 127,650. Equal packets alone saved 29,121 in their own
replay and gave no clear time benefit. The unbuffered statement,
boundary and source callbacks had 286, 86 and 62 inputs with multiple
outputs. These counts do not establish that the callbacks can be grouped.
The replay timers include diagnostic work and share a warm JVM. They
cannot establish a project speedup or a peak memory improvement.

### Second replay and first difference

I used `e3b0446a7` for a new Stirling-PDF launch. Each B6 variant used
the same F5 state within this launch. It had a different initial state
from the first launch. I compared the complete final controller and
decoder point maps, all summary cells and demand payloads. The off
variant had 27,081 local cells, 2,404 summary cells and 2,502 demand
rows. All variants had the same 102 targets.

| Enabled site in B6 | Change in final decoder cells | Summary cells lost / gained | Demand rows lost / gained |
| --- | ---: | ---: | ---: |
| Controller unresolved only | 0 | 3 / 0 | 3 / 0 |
| Aliases only | 0 | 0 / 8 | 0 / 8 |
| Live summaries only | 0 | 3 / 0 | 3 / 0 |
| Decoder unresolved only | 0 | 0 / 8 | 0 / 8 |
| Decoder instruction 25 only | 0 | 0 / 8 | 0 / 8 |
| Unresolved outside the decoder | −183 | 52 / 0 | 45 / 0 |
| All unresolved passes | −183 | 52 / 0 | 45 / 0 |
| All buffered sites | −183 | 49 / 0 | 42 / 0 |

The live-only replay found 30 multi-result lists and made zero merges.
It still lost three `ApiDocService` rows. The controller-only replay
lost those same three rows. This shows that execution order can affect
the comparison. It does not account for the 42 email-related rows.

The most active decoder site was instruction 25, `matcher.group(2)`.
Grouping there alone did not remove the 183 local cells. Keeping the
decoder direct and grouping unresolved passes elsewhere did. The four
observed exact decoder starts were the same. In the first 300,000
distinct decoder observations per variant, the first absent raw root
row in the latter comparison was observation 5,713. It was NORMAL FLOW
from `ret.[1328].*` to `arg(0).[1328].*`. The off run admitted it at
5,714. The first absent delta at 5,719 was a DEMAND WO result at
`arg(0).[680].ANY` with mark exclusions 75 and 76. The final handoff
also lost the RW demand from `arg(0).ANY` to `ret.[1328].*`.
These numbers apply to this launch only.

The observation log has a cap. A missing early event alone can be a
later event. The final map difference is independent of that cap.
This replay did not identify the first upstream cause. A
[later replay](bidirectional-tree-causes-20261222.md#the-first-different-effect)
checked all tails and found the first missing fresh output at
instruction 40 in `convertEmlToPdf`. I stopped the grouping trial
before separate clean project timing. No end-to-end speedup claim
is justified for G.

### Project checks against individual paths

The diagnostic JVM accumulated these counts across the first five runs,
all five B6 executions and part of F7. It timed out during F7. It
returned the same 33 confirmed locations as the clean ungrouped control.
Work from the replays is included here only.

* **Admission** checked all 2,179,844 offers. There were 2,165,755
  singleton and 14,089 multi-path offers. Of these, 1,890,112 had no
  start and 28 were mixed. There were 290,811 positive images, 74
  restoration visits, no fallback reads, 291,307 retained originals
  and 241,356 fresh subscriptions. All visited links and starts passed.
* **Cuts** counted 65,442,797 operations. The checker compared
  12,759,652 completed TAINT overflows with 24,197,142 input leaves.
  It counted 60,580,154 memoized node visits, 328,382 reuses,
  2,844,234 empty slots and 30 extra packets. The measured walk time
  was 40.48 seconds. No mask split or protected collision occurred
  here. The native tests cover both.
* **Rows** counted 17,619,329 summaries and 7,526,025 views.
  The checker compared 10,046,467 rows and 9,771 views with 26,824,697
  singleton pairs. It counted 1,188,605 empty mark buckets, 1,522,214
  empty FLOW buckets and 2,197,837 extra packets. The wrapper measured
  82.51 seconds and the separate singleton check measured 178.07
  seconds. There were 361 SA1 checks, no mixed SA1 call and eight SA7
  resends. The native witness is necessary for the mixed case.

The completed comparisons found no discrepancy. One overflow and one
multi-input row or view had no completed check at cancellation. The
timers sum work in multiple workers and include instrumentation.

### Additional measurements in this iteration

These are fresh checks. They do not replace the fixed baseline. The
first three launches used `f6099ee8d`, which has the same production
sources as the final commit. The last two used diagnostic builds with
additional B6 executions. The table shows only the final B6 of each
diagnostic launch. The other B6 executions used part of the same
time limit. This left less time for F7.

| Project and build | Command s | Peak MiB | F1 through last run, engine s | Reached / complete | Confirmed |
| --- | ---: | ---: | --- | --- | ---: |
| OWASP control | 517.89 | 9,727 | 194.62, 54.72, 25.88, 3.22, 2.60, 0.41, 0.28 | 7 / 7 | 2,633 |
| Conductor control | 1,206.67 | 10,234 | 45.22, 62.26, 42.59, 432.87, 76.61, 327.95 | 6 / 5 | 7 |
| Stirling-PDF control | 1,205.96 | 9,990 | 30.17, 24.02, 7.15, 14.06, 7.12, 105.82, 841.84 | 7 / 6 | 33 |
| Stirling-PDF `52c0a7898` | 1,152.63 | 10,383 | 32.19, 23.30, 6.54, 12.07, 4.11, 29.20, 565.63 | 7 / 6 | 33 |
| Stirling-PDF `e3b0446a7` | 1,168.58 | 9,677 | 44.01, 30.97, 8.62, 14.70, 8.13, 27.01, 44.28 | 7 / 6 | 33 |

OWASP completed. The other four launches timed out. Both diagnostic
launches matched all 33 Stirling-PDF control identities with
multiplicity. The native tests and heap analysis used the same shared
host as some of the scans. In particular, heap analysis overlapped
the second diagnostic launch and the start of the Conductor repeat.
The difference between the two OWASP command times with the same
production sources was 65.03 s. Small timing differences are uncertain.

## Evidence and reproduction

* The production runs used the project arguments in
  [benchmark_bidi_projects.py](../../scripts/benchmark_bidi_projects.py)
  with the portable paths above, only the bidirectional side, heap
  snapshots enabled and profiles requested for runs 2 through 11 in
  addition to F1. The JVM used JDK 17. The project scans skipped the
  Go build task. The [rule procedure](../rule-testing.md) used the
  source-built Go server with Go 1.26.1 and the local dependency cache.
* I ran the Gradle module tests and the two root integration selections
  in clean worktrees. I ran `lake build ApSpec` and both
  `tree-invariance-*.lean` audits from `spec/lean`. I removed the
  temporary worktrees. The diagnostic commits are separate from the
  production source. I did not rerun the fixed baseline.
* Local evidence is in `../tree-landing-20261222/` relative to the
  repository. Each `landed/<project>/bidi/` directory has the command
  manifest, resource and GC logs, iteration times in `phase.csv`,
  JFR counts in `hot.tsv` and profiling outputs. The Conductor
  repeat is in `repeat/conductor/bidi/`.
  Use `baseline-diff.json` only when the corresponding SARIF exists.
  The rule sample log is `rules/bidi/run-audit.json`. Test XML is
  under `accepted` and `accepted-bidi`. The two heap reports are
  `guard-live_BidiMemory.zip` and `guard-live_roots.zip` in the
  ThingsBoard directory. The diagnostic logs are under `audit` and
  `replay`. Raw heap files and obsolete profiles were removed after
  extraction.
