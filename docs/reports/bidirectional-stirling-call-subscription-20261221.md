# Which part of an input tree needs a live subscription?

**The [set-of-paths investigation](bidirectional-stirling-tree-invariance-20261221.md)
supersedes the recommendation to preserve packet boundaries.**
The following experiment used the existing whole-offer behavior as
its reference. The later tests show that this behavior can add a
confirmed result when a sender combines paths.

A leaf that starts
no callee work can still use a live summary. Dropping every such leaf
lost a NORMAL result in a native test. In Stirling B6 the rule would
drop one leaf in `AuthController.login`. It would change none of the
573,152 ordinary offers from `updateConnectionsSettings`.

## Where to split

The [grouping experiment](bidirectional-stirling-pass-grouping-20261221.md)
reduced B6 steps in the settings controller from 2,172,916 to 17,472.
It also found a case where one field let another field read a live
summary. The same experiment counted 6,406 TAINT offers from the
grouped controller in each B6 audit engine. All had empty starts.
This investigation measures the decision on the existing runtime.
It leaves pass grouping off.

The [call service](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L311)
first reads both directions of saved records and, in a forward run,
saved targets. It then asks which initial keys this input can start
in this callee (C2). The [selected policy](../../spec/analyzer-core.md)
accepts or rejects each complete offer. If any key exists, it registers
the original tree for live replay and later notifications. It sends
the initial keys to the callee after registration.

The [single-leaf algorithm](../../spec/summary-application.md#31-the-algorithm)
suggests a different decision on a tree. We tested keeping only leaves
that emit at least one key. Saved reads, initial keys, PJ links, run 1,
explicit backward ZERO control and block calls stayed unchanged.
The prototype changes only the input to the live subscription.

### The same tree requires two different decisions

`SubscriptionScopeGroupingTest` uses the real reversed pass operations.
A FLOW STAR entry covers the root. A concrete entry admits the left
field. An independent root offer starts a normalized FLOW summary
`x.* → y.*`. Both paths below have the same mark and RO kind.

| Original input to the call | Starts come from | Current return paths | Return paths after splitting by leaf |
| --- | --- | --- | --- |
| Two separate offers, `x.left` and `x.right` | left | `y.left` | `y.left` |
| The same offers batched into one tree | left | `y.left`, `y.right` | `y.left` |
| One copy of a two-field input | left | `y.left`, `y.right` | `y.left` |

The test checks equality of the last two trees. To preserve the
separate execution in row two, the right field must stay out. To
preserve the single copy in row three, it must stay in. The final tree,
the demand and the emitted keys are identical. They cannot tell these
histories apart.

A reference check in the test keeps a separate eligibility decision
for each original offer. It gets both results right. This gives a
design constraint for grouping. Keep the original groups available
through a shared traversal. At a call, replay saved inputs with their
original group boundaries and send each accepted group to the existing
subscription store. Preserve the order and separate fresh deltas.
There is no need to change the callee or to promote a summary for
this decision. How to carry these groups cheaply across the getter
chain remains open.

### An existing offer can lose a NORMAL result

`SubscriptionScopeLossTest` needs no grouping. It runs a forward F3
callee with the statement `ret = x`, then delivers its live publication
to a caller after registration.

1. The input is one NORMAL tree with `x.$(T)` and `x.f.$(T)`. The demand
   is a root FLOW STAR pair. The root starts an exact FLOW input.
   The descendant supplies no start.
2. The callee executes the copy. Normalization and the demand check
   publish the NORMAL row `x.* → ret.*`.
3. [Matching](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/SubscriptionManager.kt#L10)
   uses the [summary premise](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Summary.kt#L32).
   This premise can read both leaves. The full subscription returns
   `ret.$(T)` and `ret.f.$(T)`. The filtered subscription returns only
   `ret.$(T)`.

This is a loss in the native caller store. It does not establish a
lost Stirling finding. The two questions at the call are different.
C2 asks which callee inputs the caller can start. Live matching asks
which of the caller's inputs a published row can use. The row can
also come from another caller.

## Stirling measurements

One offer is one ordinary restricted input for one resolved callee.
It can repeat. The counts precede subscription deduplication. A multi
offer has more than one bounded leaf visit, including different marks
at the same path. An accepted offer emitted at least one initial. A
mixed offer was accepted and would lose at least one original leaf.

| Reference run | Offers | Multi | Accepted | Accepted multi | Mixed | Leaves removed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B2 | 293,744 | 575 | 277,691 | 333 | 0 | 0 |
| F3 | 34,639 | 58 | 5,590 | 8 | 1 | 1 |
| B4 | 75,554 | 1,112 | 1,334 | 1 | 1 | 1 |
| F5 | 17,719 | 33 | 1,549 | 5 | 0 | 0 |
| B6 | 598,586 | 1,311 | 737 | 6 | 1 | 1 |

Through B6 the probe saw 1,020,242 offers, 286,901 accepted offers
and 353 accepted multi offers. Three offers would shrink. Each kept
one DEMAND TAINT leaf and lost one. None would remove a subscription
or prevent an initial. Empty offers already stop before registration.

- F3, `PipelineController.handleData` at instruction 49 called
  `WebResponseUtils.bytesToWebResponse`. At `arg(0).[any]` the filter
  kept mark 91 and dropped mark 106.
- B4 and B6, `AuthController.login` at instruction 80 called
  `buildUserResponse`. The filter kept `ret.520.[any]` and dropped
  `ret.440.[any]`, both with mark 91. These are accessor IDs in this
  launch. This is a real two-sibling input without pass grouping.
  The log does not give its RO, WO or RW kind.

### What the prototype charges

The probe counts bounded leaves on the existing C2 traversal of each
offer. It observes successful input leaves before the [emitter removes
duplicate keys](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/DemandResultCoverage.kt#L33).
It includes admissions outside PJ. Two different input leaves can
produce one initial. A set of initial keys cannot recover the leaves.

On acceptance it compares the number of bounded visits with the
number of distinct inputs that emitted. If they differ, it walks
the original leaves and removes rejected paths and marks from the
original tree. When the [field limit](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Limit.kt#L7)
combines suffixes, the filter keeps all original suffixes under an
accepted cut. Run 2 can finish its static query when it has all
keys. The probe can recheck missing leaves separately in that case.
This launch needed no such rechecks. The probe does not count all
slow path visits or allocate a separate timer to them.

The cheapest alternative is to leave the existing gate in place.
It skipped live registration for 597,849 B6 offers with no initial.
A finer test cannot remove earlier work such as saved replay,
the C2 query and the [local getter chain](bidirectional-stirling-amplification-20261221.md#which-parts-of-the-chain-matter).

### Removing the rejected inputs

The driver first measured the rule in shadow mode. For each completed
run with a mixed offer, it repeated that engine with the split active
from the same incoming configuration. The alternative had its own
live stores. Only the reference result advanced to the next run.
The table counts project steps, explicit handoff rows and accumulated
confirmed report IDs. A backward run inherits its confirmed IDs.

| Run | Reference steps | Split steps | Engine seconds, reference / split | Rows, reference / split | IDs, reference / split |
| --- | ---: | ---: | ---: | ---: | ---: |
| F3 | 139,397 | 139,414 | 6.11 / 3.85 | 1,990 / 1,990 | 29 / 29 |
| B4 | 435,538 | 435,570 | 14.92 / 13.49 | 6,107 / 6,107 | 29 / 29 |
| B6 | 2,773,383 | 2,772,749 | 105.75 / 103.97 | 2,637 / 2,630 | 33 / 33 |

Both B6 engines identified one leaf at the same site. Only the split
engine removed it. The two engines differed by 634 steps (0.023%). Each made 573,152 offers from
the settings controller. The split engine visited 598,595 offers
overall and accepted 739. It produced seven fewer demand rows. The
probe did not compare row identities. The [earlier audit](bidirectional-stirling-pass-grouping-20261221.md)
also found changes between runs of the same policy. We cannot assign
the step, time or row differences to the split. The site counts give
no evidence for an improvement in the settings controller.

### F7 and worker samples

F7 reached the 90 s diagnostic limit. It visited 22,024 offers, of
which 311 had multiple bounded leaves. It accepted 1,914 offers,
including 65 with multiple leaves. **No offer was mixed.** The
probe did not start a second F7 engine. The incomplete run released
its analyzer list. The zero step count in its log is unavailable data.

The flight recording counts worker execution samples with each frame
at least once. The labels can overlap. A frame can include time spent
in callees.

| Frame | B6 reference | B6 split | F7 reference, first 90 s |
| --- | ---: | ---: | ---: |
| All worker samples | 4,643 | 4,253 | 2,790 |
| `TaintGroup` | 1,833 | 1,723 | 115 |
| `enterCallees` | 528 | 482 | 33 |
| `PersistedSummaryReplayKt` | 473 | 430 | 23 |
| `RestrictedInitialEmissionKt` | 33 | 27 | 2 |
| `SubscriptionManager` | 4 | 3 | 13 |
| `LoopOutputRestriction` | 559 | 411 | 2,328 |

Saved replay appears much more often than live subscription management
in B6. It runs before the proposed split. F7 spent most of its sampled
work in [loop restriction](bidirectional-stirling-amplification-20261221.md#f7-multiplies-paths-in-a-regex-loop).
These samples cover the whole project. They do not identify a specific
input to the decoder in this launch.

The combined command took 565.1 s with 9.87 GiB peak RSS. The analyzer
wrote SARIF and exited with code 254 at the timeout. All 33 confirmed
identities matched the earlier inline control, counting multiplicity.
The control stopped at the B6 run limit with three provisional results.
The timeout produced zero. [ReportBuilder](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/Report.kt#L66)
adds provisional results only at a run-limit stop.

## Reproduction

The prototype is on `proto/stirling-call-subscription-20261221`
at `cb1dc43ab`, based on `b2b6289bc`. Use a fresh checkout of
the prototype. The test checkout was `bbdbcc5fd`. Set `ROOT` to the
parent of the test and benchmark checkouts. Set `CONTROL` to the
[inline run](bidirectional-stirling-get-boundary-20261221.md) directory
that contains `Stirling-PDF/bidi`.

```sh
export JAVA_HOME=/usr/lib/jvm/temurin-17-jdk-amd64
MODEL="$ROOT/benchmarks/Stirling-PDF/.opentaint-project/project.yaml"
OUT="$ROOT/stirling-subscription-reproduction"
python3 scripts/stirling_subscription.py pair "$ROOT/opentaint-test" "$MODEL" "$OUT"
python3 scripts/compare_stirling_subscription.py "$CONTROL" "$OUT"
"$JAVA_HOME/bin/java" scripts/SubscriptionSamples.java "$OUT"
(cd core && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests '*SubscriptionScope*' --tests '*RestrictedSubscriptionEligibilityTest' \
  --tests '*RestrictedInitialPolicyTest' --tests '*PjCellTest' --tests '*PrLawTest' \
  --tests '*CallPlanTest' --tests '*CallServiceLifetimeTest')
```

All six new tests passed. The focused run passed 50 tests. Five
existing GROUP tests were disabled. The four leaf tests cover
protected suffixes under a field cut, two leaves with the same
initial, EXACT and ANY at the same path, and a projected FLOW input.

The model SHA-256 was
`cc5d15d01ac03fc82a36f6a3166e8c44296d6a83ebfdbebdeeedbdf532af1548`.
The analysis used an 8 GiB heap and a 1,150 s analysis budget.
The diagnostic stops after F7 and caps the reference F7 engine
at 90 s. The local evidence is in
`../stirling-call-subscription-20261221`. It includes the measured
patch, `pair/Stirling-PDF/bidi`, `comparison.txt`, `samples.txt`
and `test-results`. Only tests and analysis scripts changed after
the measured build.

## Decision and limits

Withdraw the per-leaf C2 filter. It loses a NORMAL result and gives
no measured reduction in the B6 workload that prompted this test.
It is not WI under the [design guide](../../spec/design-guide.md).
No production code, policy, spec or proof changed.

- The original-group check is a native test oracle. It has no cost
  measurement on a grouped project. This experiment does not solve
  the other cases where grouped field cuts or row applications change
  an output.
- We did not record whether the three rejected leaves through B6
  actually matched a live row or a target on Stirling. A mixed offer
  alone does not establish a redundant application.
- Only the reference path produced SARIF. The alternate runs compared
  counts, with no identity check or propagation of their handoffs.
  Each engine ran once per policy. The reference ran first. Caches,
  scheduling, the probes and concurrent test work can affect timing.
  Combined process totals cannot establish an isolated wall-time or
  memory improvement.
- This test used only the cached Stirling model with 734 class files.
  The December 19 input was unavailable. The analyzer hit the usual
  10 s alias limit in `CompressController.createLineArtImages`.
