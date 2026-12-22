# Grouping backward pass outputs on Stirling

Grouping cut B6 work in the settings controller from 2,172,916 to
17,472 steps in both paired comparisons. The [fixed-build repeat](#repeat-with-a-fixed-build-and-follow-f7)
took 35.62 s for B6 with grouping and 120.27 s without it. All 491
controller cells matched.

The existing runtime also uses a packet as the unit of subscription
to live summaries. Two paths can have the same header, depth and mark
and still require different subscriptions. A native test returned an
extra field after grouping. **Withdraw the rule as a general change.**

## The real case and the rule

The [getter experiment](bidirectional-stirling-get-boundary-20261221.md)
found 2,172,916 B6 steps in
`SettingsController.updateConnectionsSettings`. A reversed pass
can prepend seven fields to one suffix. Caller aliases connect the
getters. A read-only parent leaves its descendants available at the
next getter. The first experiment combined compatible DEMAND TAINT
packets in the same pass invocation. It visited 19,208 distinct
five-field sequences in 2,930 steps. It checked the path sets at
the merge point. It also compared two separate F5 handoffs.

This test uses the same incoming B6 configuration for two engines.
The first runs unchanged transfers. The second groups adjacent results
of [one unresolved stage](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L134)
in the backward direction. There is no method-name condition. The
group ends when the input changes. Both results must meet all these
conditions.

- The same nonzero initial premise with a concrete mark and the same
  output base.
  Both results are non-identity alternatives.
- Unprotected DEMAND TAINT trees with RO ANY leaves and empty
  exclusions. Every leaf has the concrete mark of the initial premise.
- All paths have the same positive length. Every accessor counts
  toward the field limit. A maximum-depth check alone is insufficient.

The helper checks the distinct tree nodes of each candidate pair.
It takes the union with `taintAlg.mergeAdd`. It keeps the original
stage order across incompatible results. It makes no new subsumption
decision and changes no kind. It uses no synthetic method, promotion,
new initial rule or new summary rule.

## Why an exact union can change a result

### One admitted field can subscribe a second field

The native test `PassGroupingSubscriptionTest` reduces the getter
to two reversed copies. The copies give `x.first.[ro](T)` and
`x.second.[ro](T)` from the same return input. They pass every
check above. The next ordinary call has two demand rows. One has a
root FLOW STAR entry. The other has a concrete entry for `first`.
The test uses the production projection and compactor for both rows.

1. In B6 the [initial rule](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L37)
   admits neither descendant at the root STAR entry. The specific
   entry admits `first`. The set of starts is identical either way.
2. A separate root offer can start the callee. The test takes its
   exact FLOW result through [normalization](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/FlowSummaryNormalization.kt#L6)
   and the demand filter to obtain a live `x.* → y.*` row.
3. [Call entry](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L335)
   skips a live subscription only when the complete offer produces
   no starts. When there is one start, it subscribes the **whole
   original packet**. The [live match](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/SubscriptionManager.kt#L10)
   can use both descendants of the root.

| Offer to ordinary call | Starts from the two fields | Stored caller output after the live reply |
| --- | --- | --- |
| Two packets | From `first` only | `y.first` |
| One grouped packet | From `first` only | `y.first`, `y.second` |

This is a difference in a native post-call store. The test supplies
the live publication through a fixture. It does not show a changed
Stirling finding. Saved replay runs before this admission test and
can answer an offer that produces no live starts.

### Two failures of the broader rule

- In `PassGroupingCutTest` the same input produces two STAR packets
  with equal headers. One has an overflowing exact leaf. The other
  has an overflowing STAR leaf. The [field cut](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Limit.kt#L42)
  computes one kind for all overflow leaves in a packet. The second
  path has WO when separate and RW when grouped.
- In `PassGroupingRowTest` a [summary application](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/EdgeApplication.kt#L216)
  reads an RO mark T at the row premise and an RO mark U below it.
  The row produces RO for T and RW for U separately. The grouped
  application gives RW to both. The union preserved every input leaf.

The narrower rule rejects both shapes. It still admits the two-field
subscription case. Any future batching design must retain the original
offer boundaries where an operation observes the complete packet.
Splitting every tree into single leaves would also change existing
multi-leaf offers.

## B6 from one F5 handoff

The reference engine completed first. The driver read its stores,
built its handoff and discarded the run without persisting its records
or committing a report. It ran the grouped engine with the same
`RunConfig`, field limit five and incoming records. Only the grouped
result went to the next iteration. Scheduling and cache state can
differ between engines.

The first comparison used 1,632 incoming explicit rows, two of them
for the controller. The table counts both identity and modeled
unresolved stages, unlike the earlier getter-only probe. An offer
is a TAINT packet sent to an interior point. A fresh packet adds
information at that point. Neither counts new inter-run edges.

| Metric | Separate | Grouped |
| --- | ---: | ---: |
| Controller starts | 2 | 2 |
| Controller steps | 2,172,916 | 17,472 |
| Local TAINT offers | 6,307,860 | 40,136 |
| Fresh local TAINT packets | 1,908,166 | 15,160 |
| Unresolved stage inputs in controller | 2,986,848 | 23,126 |
| Inputs with multiple outputs | 348,692 | 2,364 |
| Stage outputs before grouping | 5,078,482 | 36,846 |
| Stage outputs after grouping | 5,078,482 | 28,232 |
| Decoder steps | 521,479 | 521,479 |
| Project steps | 2,752,324 | 597,362 |
| Project B6 engine time | 124.16 s | 40.65 s |
| Explicit demand rows for F7 | 2,543 | 2,552 |

The controller combined outputs for 1,714 inputs and sent 8,614 fewer
packets at those sites. That reduction also removed work at the
earlier getters reached on the backward walk. There was one other
input with a successful merge in the project. It saved two packets.
The decoder had 81,496 multi-output inputs and no successful merges.
The B6 worker recordings included `TaintGroup` in 2,276 of 5,712
samples and 56 of 1,365 respectively.

Before releasing the controller, the probe read the final stores
at instructions reached by `completeOutput`. It compared each cell
by method, block, instruction, premise and fact header, including
layer, kind, exclusions and protection. It compared the actual
path trees and marks after union within each cell. The same check
covered the method and block summary stores for the whole project.
The comparison of outgoing explicit demand included the owner,
scope, exit port, both patterns and the entry payload. Ordinary
`PairedDemand` equality alone would omit the payload.

All 491 local cells and both controller summary cells matched. The
project had 2,418 summary cells in the control and 2,427 in the
grouped engine. All control cells were present and unchanged.
Nine extra demand rows appeared. Controller and decoder
demand stayed the same. The logged examples were in `ApiDocService`.

## Do the extra rows follow the change?

The first comparison could not distinguish the effect of grouping
from run-to-run variation. A second launch used one F5 handoff
with 1,627 rows. It ran B6 three times. The middle engine grouped
only in the settings controller. The first and last used the same
policy and inputs. Outside the controller only site 13 in
`UserService.updateUserSettings` grouped any results. That site
turned eight outputs into six in each project-wide test.

| Grouping scope | Controller steps | Project summary cells | Outgoing demand | Rows lost / gained against first |
| --- | ---: | ---: | ---: | ---: |
| All eligible sites, first | 17,472 | 2,417 | 2,540 | — |
| Controller only | 17,472 | 2,420 | 2,543 | 0 / 3 |
| All eligible sites, repeat | 17,472 | 2,419 | 2,542 | 1 / 3 |

Both later engines had three additional rows in
`ApiDocService.getExtensionTypes`. The last engine also lacked one
row in `ApiDocService.isMultiInput`. Four rows thus differed when
we repeated the **same policy on the same incoming state**. We
cannot assign the nine extra rows in the first launch to grouping.
These controls do not establish project-wide equality either.

All 491 local cells matched each time. The probe counted 6,406
TAINT offers to ordinary callees from the controller in each B6.
**None of them produced a C2 initial.** No such packet could
subscribe another field to a live result here. Existing records
could still apply. This explains why the subscription counterexample
can coexist with a stable controller result. The audit matched
the [earlier inline control](bidirectional-stirling-get-boundary-20261221.md)
on all 33 confirmed and three provisional SARIF identities, counting
multiplicity. F5 was the last completed forward run in this audit.

## Repeat with a fixed build and follow F7

The first pair completed B6. Its F7 engine reached the 120 s
diagnostic limit. I started a build for the audit before the first
process finished. Gradle replaced the dataflow JAR, and the first
JVM could not load `Next.End` or `EndReason` when finalizing the
report. The first pair's SARIF is invalid. The B6 measurements above
were logged before that build.

I repeated the pair with the audit build held fixed. The retry
launched the analyzer JVM directly with the same classpath and
arguments as the audit, changing the output paths and selecting
`-Dpass.group=pair`. It used a fresh F5 handoff with 1,631 explicit
rows. The two B6 engines shared that handoff.

| Metric | Separate | Grouped |
| --- | ---: | ---: |
| Controller steps | 2,172,916 | 17,472 |
| Local TAINT offers | 6,307,860 | 40,136 |
| Fresh local TAINT packets | 1,908,166 | 15,160 |
| Decoder steps | 523,857 | 523,857 |
| Project steps | 2,754,719 | 599,621 |
| Project B6 engine time | 120.27 s | 35.62 s |
| Explicit demand rows for F7 | 2,571 | 2,569 |

All 491 local cells matched again. The controller and decoder had
identical summary and demand results in the two engines at the
measured scopes. The project lost three rows in
`ApiDocService.getExtensionTypes` and gained one in
`ApiDocService.isMultiInput`. These are the same methods that
varied under identical policies in the audit. The direction of
change reversed.

### F7 still has its own bottleneck

The retry reproduced the [slow decoder start](bidirectional-stirling-amplification-20261221.md#how-an-exact-input-reaches-the-loop)
`arg(0).EXACT(T91)` in NORMAL. F7 reached the diagnostic timeout
after 120.00 s. Its recording included `LoopOutputRestriction` in
2,899 of 3,488 sampled worker stacks. B6 had 2,024 of 5,378 worker
samples in `TaintGroup` without grouping and 40 of 1,187 with it.
One grouped sample included the grouping helper. Counts are for
the whole project. Stack labels can overlap.

The analyzer wrote the report and exited with code 254 after the
timeout. Its 33 confirmed finding identities matched the baseline.
[ReportBuilder](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/Report.kt#L66)
adds provisional identities only for a run-limit stop. That accounts
for three provisional results in the B6 audit and zero at the F7
timeout. The fixed JAR hash matched before and after the retry.
The retry took 515.1 s with 9.82 GiB peak RSS. The B6 audit took
359.0 s with 9.80 GiB peak RSS. These totals include the extra
comparison engines.

## Reproduction

The prototype branch is `proto/stirling-pass-grouping-20261221` at
`043b88468`, based on `b2b6289bc`. The first pair used the
engine in `22ddc1c2a`. The later revision adds the audit and
comparison tools. Use a fresh checkout of the prototype. Set
`ROOT` to the directory that holds the benchmark and test checkouts.
Run the launches in sequence so that Gradle cannot replace a JAR
in use.

```sh
export JAVA_HOME=/usr/lib/jvm/temurin-17-jdk-amd64
MODEL="$ROOT/benchmarks/Stirling-PDF/.opentaint-project/project.yaml"
TEST="$ROOT/opentaint-test"
OUT="$ROOT/stirling-grouping-reproduction"
python3 scripts/stirling_pass_grouping.py pair "$TEST" "$MODEL" "$OUT/pair"
python3 scripts/stirling_pass_grouping.py audit "$TEST" "$MODEL" "$OUT/audit"
python3 scripts/compare_pass_grouping.py "$OUT/audit" "$OUT/pair"
SAMPLES="$PWD/scripts/PassGroupingSamples.java"
(cd "$OUT" && "$JAVA_HOME/bin/java" "$SAMPLES" pair audit)
(cd core && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test --tests '*PassGrouping*')
```

The test checkout was `bbdbcc5fd`. The model hash was
`cc5d15d01ac03fc82a36f6a3166e8c44296d6a83ebfdbebdeeedbdf532af1548`.
This is the [cached Stirling model](bidirectional-stirling-get-boundary-20261221.md#reproduction-and-limits)
with 734 class files. The December 19 input was unavailable. The
analyzer had an 8 GiB heap. The prototype launched one engine per
variant within a comparison. The `pair` policy bounds each run from
F7 at 120 seconds. The `audit` policy stops at B6. Neither is the
production stop policy.

Local evidence is under `../stirling-pass-grouping-20261221`.
The directories `pair`, `audit` and `retry` each contain
`Stirling-PDF/bidi` with the manifest, analyzer log, resource samples
and flight recording. `comparison.txt` compares reports against the
previous inline control. `live-results` contains the focused test
results. The new tests are in the prototype under
`core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi`.
All eight new cases passed. The focused run passed 72 tests, with
11 existing GROUP-specific tests disabled.

## Decision and limits

Keep the native tests and withdraw destructive packet union as a
general optimization. Its failure is observable in the caller's store
even when the set of starts is unchanged. The smaller scope removes
two other failures. It does not resolve the subscription failure.
The [design guide](../../spec/design-guide.md) gate is closed.
The rule is not WI. No production code, spec or proof changed.

- The next design question is whether several packets can share
  traversal of the common suffix while retaining their boundaries
  when a consumer tests a whole offer. A rule for that representation
  would need its own evidence. The present experiment changes no
  demand or callee handling.
- Final local stores exclude transient deltas and their order. The
  project comparison covers explicit demand and summary cells. It
  does not compare all saved views, seeds or all local stores.
- The controllers and the decoder share a process. Engine timings
  include probes. The reference ran first. Cache state, host load
  and scheduling varied. The audit and retry overlapped. Each
  launch combines several engines, so process peak RSS and command
  time cannot establish an isolated memory or wall-time gate.
- All launches reported the 10 s alias limit in
  `CompressController.createLineArtImages`. We tested Stirling only.
  No claim of full-project equivalence or convergence follows.
