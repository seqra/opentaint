# Can a parent replace a child in the next run?

22 December 2026. **Grouping can remove a confirmed result.** A
[two-method test](../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/PassGroupingReportTest.kt)
starts with an empty driver and follows the same marked value through
five runs. Separate delivery reports the result. The withdrawn collector
loses it. Both engines finish normally with no remaining demand.

The Stirling-PDF replay also shows that some missing rows do useful work.
Removing 37 rows from the same handoff removed eight starts, four summary
facts and one outgoing row. The 33 confirmed report entries stayed the
same through F7. The test establishes a risk in the engine. We have no
evidence of a lost confirmed result in that project.

## One merge changes the final report

The test supplies a finite program and a rule for a marked result.
It uses the production iteration driver, the configured field limits
and one worker. It supplies no handoff, seeds or saved records.

1. The source marks `input.value`.
2. The method `wrap` copies that field to `wrapped.outer.inner.value`.
3. One unresolved pass copies the child to `result`, then copies its
   parent to `result`. The latter also carries the field to `result.value`.
   Both edges exclude only an unrelated field.
4. The exit rule checks the result. The first copy alone gives a
   direct path to the checked value.

The table uses the same two edges in the same order. Putting each
edge in a separate stage prevents a merge. The second column counts
the rows that `wrap` sends from backward run 4 (B4) to forward run 5
(F5). Each row pairs an entry with an exit.

| Execution | B4 rows | F5 confirmed results |
| --- | ---: | ---: |
| Current build, two stages | 2 | 1 |
| Current build, one stage | 2 | 1 |
| Grouped build, two stages | 2 | 1 |
| Grouped build, one stage | 1 | 0 |
| Group only in B4, one stage | 1 | 0 |
| Group in all runs except B4, one stage | 2 | 1 |

**Why the result is valid.** The source path, the copy through
`wrap` and the child edge match exactly. None uses the excluded field.
The current driver produces an exact NORMAL result. It does not need
a provisional result at the run limit. The two builds have the same
source in F5 and the same earlier handoffs for `wrap`.

### Where delivery changes

Let `p` be `outer.inner` and `v` be `value`. F1 and F3 have field
limits one and two. Both cut the three-field return. They leave no
saved NORMAL result for this path. B4 has a limit of three.

B4 reverses the two copies. It produces `wrapped.p.v.ANY` and
`wrapped.p.ANY` in that order. The collector retains both members.
[`TaintGroup.addAll`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L365)
removes covered children before it computes the new facts to send.

* With separate delivery, the child is on the worklist when the parent
  arrives. It creates a separate return start in `wrap`.
* With one packet, the parent covers the child immediately. Only the
  parent leaves the point.

Both executions retain the entry and exit pair
`arg.* → ret.p.*` with the unrelated field excluded at entry.
Only separate delivery retains `arg.v.* → ret.p.v.*`.
Here `*` means STAR. The path at a point and a STAR entry have
different uses.

### Why the remaining entry cannot do the same work

In F5 the actual input is the exact field `arg.v`. The
[entry rule C2](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L39)
accepts an exact input at a STAR entry's own path. It rejects an input
strictly below that entry after run 2. Thus the parent STAR cannot
start `wrap` for this input. The child STAR admits it. This produces
`ret.p.v` and then the checked value.

Reversing the edges loses the result even with grouping off.
The current engine already depends on delivery order. Grouping
exposes that dependence in a program that used to work. A tree can
represent all the paths. The current store and its callers do not
preserve all the effects of sending them one by one.

## Which rows still have a provider in Stirling-PDF?

The [earlier replay](bidirectional-tree-causes-20261222.md#the-first-different-effect)
lost 42 rows. In this launch F1 through F5 used separate delivery.
The earlier diagnostic enabled grouping in those runs. Arrival order
can also change the work. This launch lost 37 rows at the same
`String.getBytes` instruction. The counts apply to this launch only.

Each B6 used the same F5 state. Both enabled grouping for unresolved
results in the settings controller. Only the side replay also enabled
it at instruction 40 in `convertEmlToPdf`. Demand fell from 2,543
to 2,506 rows with no additions. All 942 distinct source seeds matched.

For each missing row I looked for a retained entry with the same
method, context, block entry, pattern and joined payload. The last
column also requires the same exit port, base and mark and an
admitting STAR or ANY exit prefix. Each count refers to missing rows
with at least one such candidate.

| Method | Missing | Same entry | Same entry and covering exit |
| --- | ---: | ---: | ---: |
| processInlineImages | 18 | 15 | 12 |
| appendAttachmentsSection | 6 | 6 | 6 |
| generateEnhancedEmailHtml | 5 | 4 | 4 |
| decodeMimeHeader | 4 | 2 | 2 |
| safeMimeDecode | 2 | 2 | 2 |
| processEmailHtmlBody | 1 | 1 | 1 |
| convertEmlToHtml | 1 | 1 | 1 |
| **Total** | **37** | **31** | **28** |

A matching entry can still start the method. A covering exit does
not guarantee the same output. In particular, both decoder pairs
`arg(0).ANY → ret.*` and `arg(0).ANY → ret.bytes.*` can accept the
same start. The [exit rule C5](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/DemandStore.kt#L265)
allows one field beyond the exit path, up to the run limit. The
first pair permits one field and the second permits two.

For example, the decoder produced a NORMAL FLOW packet with a
`ret.bytes.content` member. With the child pair C5 retained that
two-field member on the NORMAL layer. Without it the root pair cut
the path at `bytes`. A later merge can absorb a local difference.
The next check measures what survived.

## What changed when only those rows were removed?

I ran four fresh F7 engines in one JVM. They used the same saved
records, previous targets, roots and source seeds. The reduced input
omitted exactly the 37 rows from the full B6 handoff. It retained
the order and payloads of all other rows. The order of the four runs
was reduced, full, reduced, full. All finished. Only the last one
committed its records and report.

| Observation | Full, both runs | Reduced, both runs |
| --- | ---: | ---: |
| Distinct C2 inputs checked | 2,888 | 2,878 |
| C2 inputs with different answers | 5 | 5 |
| Distinct C5 queries checked | 5,444 | 5,432 |
| C5 queries with different answers | 188 | 187 |
| Starts in the seven methods, including blocks and layers | 247 | 239 |
| Summary facts in the seven methods | 1,580 | 1,576 |
| Demand rows for B8 in the seven methods | 933 | 932 |
| Target rows across the project | 627 | 627 |
| Rule contributor rows across the project | 503 | 503 |
| Report IDs reached in F7 | 18 | 18 |
| Confirmed report IDs through F7 | 33 | 33 |

For each captured input the probe asked both demand stores the
same question. The first four counts cover the affected owners
at the instrumented entry and exit calls. The probe compared sets
of starts or result packets. It used the ordinary C5 query even
when the engine used a prepared plan. The 50,000-query cap did not
apply to any run. The later rows compare the actual engine outputs.
All target, contributor, reached and confirmed sets matched by key.

For example, the full handoff allowed an exact NORMAL start in
`generateEnhancedEmailHtml` at
`arg(0).attachments.Element.contentType.bytes`. The reduced handoff
lost that start. It also lost a NORMAL exact return at
`ret.content.bytes`. The missing B8 pair linked `ret.content.ANY`
to the exact argument field above.

The two reduced runs had identical starts, summaries and outgoing
rows in those seven methods. Both full runs added eight starts and
the same four summary facts and outgoing row. Outside those methods,
20 outgoing rows varied even between reduced runs. The comparison
does not assign that variation to grouping.
Only the full handoff continued through F11. The check cannot establish
that the two inputs would have the same final report in every later run.

## Decision and verification

Keep grouping off. Exact tree union satisfies the local membership
check. The [composition condition](../../spec/tree-invariance-and-pass-grouping-implementation.md#7-proofs-and-implementation-obligations)
also requires each later step to preserve observable effects. A
[local coverage proof](../../spec/subsumption-invariant.md#5-limits-of-the-model)
does not include later demand. The current analyzer fails the
composition condition in the five-run test. The
[next proposal](../design/bidirectional-next-iteration-tree-20261222.md#4-share-pure-pass-work-and-preserve-delivery-order)
keeps the existing delivery order and tests a separate change to
share pure computations.

The direct build was `7a94c6d4f`. The grouped test builds at
`8edf74615` and `fc1af2536` have the production code of `85a03bf69`.
Run the following command from `core` with the new test present.

```sh
./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests 'org.opentaint.dataflow.bidi.PassGroupingReportTest'
```

The test passed on the direct build. On the grouped build it passed
the separate-stage check and failed the one-stage check with an
empty report. On the direct build 39 tests passed. They cover
grouping, entry admission, exit restriction, prepared plans,
calls and driver integration. Gradle skipped one
[previously disabled driver test](../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/DriverIntegrationTest.kt#L15)
that expects the older GROUP mark mode.

I also varied the prefix lengths, field exclusions and presence of
a third edge. In 20 of the 240 constructed cases the grouped driver
lost a confirmed result. These are related test cases. The fraction
does not estimate the frequency in applications. A separate sibling
test with two different exclusions added a provisional result under
grouping. A change can go in either direction.

The local diagnostic branch `proto/tree-demand-safety-22` contains
the replay at `69d46c4c5` and the evidence at `e64dd1e72` under
`scripts/tree-delivery/safety/`. The README gives the inputs and
the procedure. The diagnostic used the same Stirling-PDF model,
8 GiB heap and 1,080 s analysis limit as the
[earlier comparison](bidirectional-tree-causes-20261222.md#how-to-verify-the-results).
Its timing includes multiple engine runs and query checks.
