# Stirling-PDF and summary promotion

**Withdraw this rule.** The proposed split works at the publisher.
It reduces the number of packets. It leaves the B6 settings work
unchanged and F7 still reaches the diagnostic limit. It can also
remove a NORMAL start in a caller.

## Where the B6 work occurs

The [earlier ablation](bidirectional-stirling-amplification-20261221.md)
changed 26 results of reversed setter reads from RO to RW in
`SettingsController.updateConnectionsSettings`. Work fell from
2,089,432 to 1,684 steps. An RW parent can cover many map paths
before the next getter. That test changed facts inside the method.

A live summary can affect the caller only after the method or block
publishes a result. In the [earlier B6 call trace](bidirectional-late-run-propagation-20261221.md#stirling-b6-1),
5,542,685 terminal offers came from local transfers, 443,470 from
reversed reads of saved rows and 566 from other saved reads. These
account for all 5,986,721 offers. None came from the return of a
live summary. The same 1,730,123 duplicate hits remained with PJ off.

The new probe checked the final [instruction outputs](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/MethodEdges.kt)
of the same controller. It checked the admitted summaries separately
each time the controller sent a batch.

| Settings controller | B4 | B6 |
| --- | ---: | ---: |
| Instructions checked | 123 | 123 |
| Output offers including end points | 1,063 | 6,164,964 |
| Instruction and premise combinations with a pair | 0 | 20 |
| RO parents with an immediate RW child | 0 | 57,624 |
| Immediate pairs | 0 | 345,744 |
| Pairs with at least two more fields | 0 | 1,382,976 |
| Summary packets sent to the index | 1 | 2 |
| Eligible parents at publication, any distance | 0 | **0** |

For example, at `oauth2.containsKey("blockRegistration")` the RO
path on `var(3)` had four `Map#MapValue` fields. The RW paths
added a fifth field such as `Map#MapValue` or `HttpHeaders#headerValue`.
The same child can have several ancestors. The two pair counts
cannot be added to estimate savings. These are final local rows.
The count gives no order of arrival or count of avoidable emissions.

The previous count of 6,093,636 covers interior TAINT offers.
The new count includes all calls that reach the output store.
Neither count measures new edges relative to previous iterations.

## What the prototype changes

The [store rules ST6 and ST7](../../spec/any-kinds.md) keep both
`x.[ro]` and `x.f.[rw]` in either arrival order. The proposal adds
`x.[rw]` to the live batch. This widens coverage to other fields
such as `x.g`. It can change the result of a transfer.

At each method or block exit the probe checks the premises with a
new ANY in the batch. It reads the admitted rows under the same
premise, method context, entry scope and exit. It requires the
same base, mark including exclusions, DEMAND layer and protection.
One field must separate the parent and child. The probe counts
longer suffixes separately. It counts a parent once per premise
and exit in each group. A parent can occur in both groups.

The native [publication index](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/PublicationIndex.kt)
filters the batch and supplies later callers. The
[admitted store](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/RunSummaries.kt)
keeps the original rows for handoff. No change applies to local
instruction outputs or to reads of saved records.

The delivery test passes for both arrival orders. If the rows
arrive in one batch, subscribers see only the RW parent. With
separate batches they see the first row and then the RW parent.
Later subscribers see only the RW parent. Both original rows
remain available to the publisher's handoff in all four cases.

## What changed in one launch

The driver ran Stirling-PDF with the unchanged policy first at
each index. In each restricted run with a match, it ran a fresh
engine with the same input and enabled live promotion. Only the
first result advanced the driver. This isolates the work of the
current iteration. F1 ran with counters only.

The first three columns after the run give the cost and trigger
counts before promotion. The probe checks every packet. For each
batch it scans each premise with a new ANY once. The last
column counts RW parents added during replay. The number can
change because a live result can affect later work.

| Run | Packets | Premise scans | Eligible parents | Of which in decoder | Added in replay |
| --- | ---: | ---: | ---: | ---: | ---: |
| F1 | 127,963 | 8,571 | 55 | 4 | — |
| B2 | 255,604 | 3,531 | 2 | 0 | 2 |
| F3 | 4,577 | 634 | 14 | 4 | 7 |
| B4 | 7,873 | 2,007 | 29 | 6 | 17 |
| F5 | 4,101 | 848 | 44 | 37 | 41 |
| B6 | 7,633 | 1,019 | 46 | 7 | 43 |
| F7 | 2,887 | 798 | 39 | 0 | 37 |

Each pair of numbers below gives the unchanged result first.
Sent packets count the deltas after the index filters a batch,
before fanout. Starts count distinct accepted initial facts by
method context, scope and layer. Rows count successful explicit
demand insertions after handoff selection.

| Run | Sent packets | Start attempts | Starts | Outgoing rows | Steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| B2 | 253,379 / 253,369 | 369,443 / 369,459 | 167,137 / 167,140 | 27,116 / 27,117 | 1,368,408 / 1,369,208 |
| F3 | 3,828 / 3,780 | 11,342 / 11,414 | 4,887 / 4,888 | 1,990 / 1,986 | 139,498 / 139,377 |
| B4 | 6,441 / 6,282 | 11,821 / 11,803 | 2,069 / 2,069 | 6,107 / 6,076 | 416,022 / 415,492 |
| F5 | 3,355 / 3,058 | 6,929 / 6,911 | 1,431 / 1,431 | 1,631 / 1,625 | 76,633 / 76,499 |
| B6 | 4,252 / 4,035 | 11,338 / 11,339 | 877 / 877 | 2,496 / 2,474 | 2,647,122 / 2,646,653 |

The set comparison includes the entry information on each demand
row. B2 gained one row. F3 lost five and gained one. B4 lost 31
and F5 lost six. B2 and F3 gained three and one NORMAL starts
respectively. B4 and F5 kept identical start sets. In F5 the
decoder loop still received 678 NORMAL taint offers in each run.
This counts entries to the loop before admission, including repeats.

In B6 the engine sent 217 fewer packets. It made one more attempt
to start work and admitted the same starts. The 43 promotions
included seven at decoder block exits. Steps in methods named
`updateConnectionsSettings` stayed at **2,089,440** in both runs.
This counter includes the wrapper. The earlier trace isolated
2,089,432 steps in the controller itself. Total B6 steps changed
by 469 (0.018%). The replay lost 22 demand rows and gained none.
Both sets used 102 method keys.

Confirmed report IDs matched in all completed comparisons through
B6. The counts at B2, F3, B4, F5 and B6 were 7, 29, 29, 33 and 33.
Only forward runs can add confirmed reports.

## F7 still grows in the decoder

The F7 counts are partial. Both engines reached the 90-second
diagnostic limit. Both admitted 1,727 starts. The number of
packets sent fell from 2,338 to 2,142. All 37 promotions occurred
outside `EmlProcessingUtils.decodeMimeHeader`. The decoder had
yet to send a method or block summary packet in either run.

Its loop received 14,733 and 14,649 NORMAL taint offers in these
windows. The [earlier trace](bidirectional-stirling-amplification-20261221.md#f7-multiplies-paths-in-a-regex-loop)
shows how a NORMAL exact input gains fields on each pass through
the loop. The trigger checks DEMAND ANY results. It cannot merge
these exact inputs directly.

## What the workers did

The flight recording counts Java execution samples on `bidi-worker-`
threads between each pair of `BEGIN` and `END` markers. Each count
requires the named frame on the stack. The last row requires both
[saved replay](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/MethodBlockRuntime.kt)
and [loop output restriction](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LoopOutputRestriction.kt)
on the same stack. Rows can overlap.

| Worker samples | B6 | B6 promoted | F7 | F7 promoted |
| --- | ---: | ---: | ---: | ---: |
| Total | 5,823 | 5,382 | 3,879 | 4,275 |
| `PublicationIndex`, any method | 20 | 8 | 6 | 1 |
| `BlockRunState.admitOutputs` | 2,931 | 2,634 | 13 | 14 |
| `MethodBlockRuntime.replaySaved` | 276 | 289 | 3,663 | 4,031 |
| Replay with `LoopOutputRestriction.restrict` | 241 | 250 | 3,257 | 3,498 |

Local output admission appears in 50.3% and 48.9% of B6 samples.
Saved replay with loop output restriction appears in 84.0% and
81.8% of F7 samples. These shares cover all methods. They indicate
where to look for repeated work. They give no bound on the savings
from skipping a particular operation.

## Why the split can change caller starts

The [forward key rule K1](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/EdgeApplication.kt)
requires RO. A NORMAL `ANY_TAINT` input can read a FLOW `arg.*`
premise and get a NORMAL result through `ret.[ro]`. Replacing the
row with `ret.[rw]` removes that guarantee. Two native tests apply
the rows and run caller admission with the same demand on each side.
This reduces the shape seen in the F1 results of `SAML2.getPrivateKey`
and `SAML2.getSpCert` to one argument and a field. The tests supply
a restricted forward caller. F1 itself cannot fire K1.

| Demand for the result | Original live pair | Promoted live parent |
| --- | --- | --- |
| Exact, concrete mark | NORMAL exact | DEMAND exact |
| Root ANY, FLOW | NORMAL root ANY_TAINT, root EXACT, child STAR | NORMAL root STAR |

The caller can now publish different rows of its own. Keeping the
publisher's handoff input cannot guarantee the same next demand
for the whole program. K1 applies in a restricted forward run.
It does not explain the backward settings case.

## Reproduction

The local diagnostic branch is `proto/stirling-summary-promotion-20261221`,
commit `a98252bd5` on `b2b6289bc`. The test checkout was `bbdbcc5fd`. The model
manifest SHA-256 starts with `b62263d3134a`. Use a fresh worktree
of the diagnostic branch with JDK 17. The script sets the 8 GiB
heap and `-Dstirling.promote=true` on the analyzer.

```sh
python3 scripts/stirling_summary_promotion.py ../opentaint-test \
  ../e2e-root/model-Stirling-PDF/project.yaml /tmp/stirling-replay
java scripts/PromotionSamples.java /tmp/stirling-replay/Stirling-PDF/bidi
```

The local evidence is in `../stirling-promotion-20261221/`. See
`first/Stirling-PDF/bidi/analyzer.log` for the `PROMO` lines. Use
`POINTS` for the controller, `COUNTS` for publication volume,
`FINAL` for completed snapshots and `DIFF` for set differences.
The sample counts are in `samples.txt`. The recording is in
`continuous.jfr.gz` beside the log. Uncompress it to read it again.
The earlier call trace is in `../pj-emission-20261221/stages-counts.txt`.
The six focused suites passed all 73 tests. They cover promotion,
the key rule and its program case, ANY order and both summary stores.

## Limits

- This was one diagnostic launch on Stirling-PDF. Both runs at each
  index use the same demand, records and seeds. They share caches
  and can schedule work differently. The replay differences include
  that variation. No replay supplies input to the next iteration.
- The controller output scan ran only on the unchanged side. B6
  engine times were 119.1 and 115.5 seconds. Peak process RSS for
  the launch was 9.41 GiB. These measurements cannot establish a
  speedup or a separate peak memory cost.
- Both F7 attempts timed out. The analyzer returned 254. There
  is no final F7 step count, handoff or comparison of findings.
  The earlier alias analysis also logged a 10-second limit in
  `CompressController.createLineArtImages`, as in the earlier trace.
- The probe checks retained pairs at a flush. It misses transient
  pairs that disappear before that flush. It does not measure
  promotion at an instruction or across batches before delivery.
- The caller tests show a change of semantics. They do not establish
  a lost finding on Stirling. The rule fails the local workload
  test. It is not WI. There is no full project comparison, Lean
  proof or change to the production rules.
