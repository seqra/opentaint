# Can we group paths and keep subsumption?

23 December 2026. **One merge of two sibling paths can remove a
confirmed result.** The paths do not cover one another. The grouped
tree contains both fields. The callee ends with the same summary in
both runs, but a caller that already subscribed receives no update in
the grouped run. Both runs finish at F5 with no demand left.

This refutes report equivalence for the collector in `85a03bf69`.
Exact union still preserves the annotated members of this packet.
Keep grouping off and keep the current point subsumption rule.
The [earlier proposal](../../spec/order-independent-propagation.md)
to send covered children is deferred. This investigation changes no
production code.

The [subsumption proof](../../spec/subsumption-invariant.md#5-limits-of-the-model)
checks claims within one run. It excludes the demand handoff and
later restrictions. For grouping, we also need the caller to see
the claims that the final summary represents.

## A counterexample with two siblings

[PassGroupingSiblingTest](../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/PassGroupingSiblingTest.kt)
uses two finite methods, one worker, the production iteration driver
and the configured field limits. It starts with no saved state.

1. The root marks the exact field `arg.outer.inner.f` with V. It calls
   `middle` and checks the returned value for V.
2. The callee reads `arg.outer.inner` into `x`. A pass keeps `x` and
   copies `x.f` and `x.g` to the return value.
3. One branch clears T on that return value. The other two branches
   each copy one sibling to the return value and clear U. Neither
   cleaner removes V. The branch that copies `x.f` gives a direct
   witness for the expected result.

The control puts each move in its own stage. The one-stage test has
the same moves in the same order. **Compare down a column** to hold
the test input fixed. Each cell ended with `COMPLETE` and
`NO_DEMAND_EDGE` at F5.

| Engine | One stage | Separate stages |
| --- | --- | --- |
| Direct, `b4d364b9a` | Confirmed `output` | Confirmed `output` |
| Withdrawn collector, `85a03bf69` | Empty | Confirmed `output` |
| Collector enabled only in B4 | Empty | Confirmed `output` |
| B4 collector and experimental STAR changes below | Empty | Confirmed `output` |
| Withdrawn collector with only the notification control below | Confirmed `output` | Confirmed `output` |

The B4 trace contains exactly one merge. The moves have the same
premise, continuation, base, DEMAND layer, RW ANY kind, empty field
exclusion and mark exclusion T. The tree union preserves both paths.
No query in this test used the experimental STAR grant.

## Where the caller loses the update

Write `f/U` for the path ending in `f` with mark U excluded.
`fg/T` is one tree with two sibling leaves and mark T excluded.
`-` means no mark exclusion. The common prefix at the summary
boundary is `arg.outer.inner`. The premise is `ret.*`.

| B4 observation in execution order | Direct | Grouped |
| --- | --- | --- |
| Offers at the point | `f/U, f/T, g/T, g/U` | `f/U, fg/T, g/U` |
| Fresh point outputs | `f/U, f/-, g/T, g/-` | `f/U, fg/T, g/U` |
| Batch at the publication index | `f/U, g/T, f/-, g/-` | `f/U, fg/T, g/U` |
| Final summary for these fields | `fg/-` | `fg/-` |
| Sent to the subscribed caller | `f/-, g/-` | Empty |
| F5 permits the source for V | Yes | No |

The worklist visits the two middle direct outputs in reverse order.
The model uses the recorded arrival order at the publication index.
The decisive step is the last grouped insertion.

1. [FlowGroup.insert](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L43)
   checks for an equal header first. In the direct run, each pair of
   singletons with the same root can intersect its mark exclusions.
   In the grouped run, `g/U` extends the existing `f/U`. The store now
   has `fg/U` and `fg/T`. Both kinds are RW, so `kindJoin` skips them.
   The fresh part of this insertion is `g/U`.
2. [FlowBackedSummaries.addPacket](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/FlowBackedSummaries.kt#L80)
   computes that delta and then calls `recompact`. The rebuild inserts
   the two complete roots into an empty group. They are equal, so it
   intersects the exclusions. The retained row is now `fg/-`. The
   rebuild ignores the fresh part under this new header.
3. [PublicationIndex.addAll](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/PublicationIndex.kt#L35)
   filters the pending outputs by
   [exact final membership](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/AlignedFlowRelations.kt#L42).
   The mark exclusion is part of the key. All pending outputs exclude
   T or U. None matches the retained header. The filter can remove
   old rows but cannot create the missing `fg/-` delta.
4. [SummaryStorage.publish](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/SummaryStorage.kt#L50)
   returns on the empty delta. The existing subscriber misses both
   fields. A later lookup of the stored summary would see both.

**Causal control.** In an isolated build I changed only the return
value of the publication index. When a nonempty pending list became
empty, I sent the final DEMAND FLOW members absent before the batch,
by premise, header and path. The only added packet was `fg/-`. The
grouped driver confirmed `output`. The control kept the store, C2,
C5, scheduling policy and subsumption unchanged. It tests the cause.
A partial loss can also occur in a nonempty batch, so the empty-list
condition is insufficient as a general fix.

I also varied the assignment of fields to the two outside branches,
the move order, one or two sources, and the stage split. The direct
driver confirmed all 16 cases. The collector lost all eight one-stage
cases. Computing the fresh FLOW part after each rebuild restored all
16 in both modes. A two-branch control with only the T and U cleaners
also showed the reverse effect. Grouping can expose a result that
separate delivery misses.

## Can the parent alone serve the original example?

Yes, under an experimental change to two consumers. In the
[earlier example](bidirectional-grouping-safety-20261222.md#one-merge-changes-the-final-report)
the parent covers the child at the point. The B4 parent row represents
the same move on the needed path. In F5 the current C2 rule rejects
the exact descendant `arg.value` of `arg.*`. The current
[emission proof](../../spec/lean/ApSpec/AnyKindsEmission.lean#L346)
explicitly exempts strict descendants of STAR after B2.
C5 also checks which starts that entry can produce before it accepts
the result. The two demand rows have different premises. Neither
supplies a saved NORMAL record for this move.

For the experiment I kept point admission unchanged. In restricted
forward runs after B2, a concrete STAR entry could admit a legal
exact strict descendant of the same ordinary base and mark. The path
had to fit the budget and the entry exclusions. I tested this in
[RestrictedInitialPolicy](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt)
at `emit` for C2 and `canEmitInitial` for C5.

| Experimental change | Child first, direct | Parent first, direct | One grouped packet |
| --- | --- | --- | --- |
| None, C2 alone, or C5 alone | Confirmed | Empty | Empty |
| C2 and C5 | Confirmed | Confirmed | Confirmed |

The last two cells recover the exact result at F5 with just the parent
pair. No covered path is sent. This experiment also invalidates a
[handoff optimization](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandoffServiceKeys.kt#L29).
Under the old rule a late concrete FULL STAR entry and the corresponding
EXACT entry can share a key. With the new grant only STAR admits the
strict descendant. In a third build I kept nonstatic STAR entries
distinct and disabled their point-based C5 alternatives.

| Earlier 240 synthetic variants | Direct confirmed | Grouped confirmed | Lost under grouping |
| --- | ---: | ---: | ---: |
| Current policy | 80 | 60 | 20 |
| Both grants | 96 | 84 | 12 |
| Both grants and distinct keys | 208 | 208 | 0 |

All 240 outcomes, stop reasons and run numbers agreed in the last
comparison. However, the change adds 128 confirmations in the direct
driver alone. It changes the analysis contract. The counts do not
establish that those additional results are correct. These are related
synthetic cases, with no estimate of frequency in applications.

## A field limit can still change the report

I kept both grants and the distinct keys for a second set of 240
cases. A read strips zero to five fields from the source path. The
remaining suffix has one to four fields. The callee adds a prefix of
one to four fields to that suffix. The child move reads the prefix
and the first `k` fields of the suffix, for each positive `k` up to
its length. The parent reads only the prefix.

The direct driver confirmed 72 results. Grouping confirmed 60, left
12 provisional and agreed on the other 168 empty reports. All 12
differences had four fields in each of the prefix and suffix and
zero to two stripped fields. Grouping only in B4 caused no difference
in this set.

For zero stripped fields and `k = 1`, grouping only in B6 suffices.
Both runs admit the exact four-field input at F7. The parent exit
has depth four. The extra child exit has depth five.
[C5](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/DemandStore.kt#L265)
limits each output to the smaller of the global limit and the paired
exit depth plus one.

| Deepest returned path | F7 | F9 | F11 | F13 with a higher test limit |
| --- | --- | --- | --- | --- |
| Direct | 6 ANY | 7 ANY | 8 EXACT | 8 EXACT |
| Grouped | 5 ANY | 6 ANY | 7 ANY | 8 EXACT |

At the configured F11 stop, both runs hit `RUN_LIMIT`. Only the
direct result is confirmed. With a higher limit both finish at F13
with a confirmation and no demand. This is a delay. The sibling
case above already ended with no demand and no result.

## Proof scope and next step

[GroupingPublication](../../spec/lean/ApSpec/GroupingPublication.lean)
executes the two point histories and the recorded publication batches.
It uses the existing FLOW coverage pass and header delta. It models
the equal-header and equal-root branches needed for the two siblings.
`rebuild_changes_header` checks the lost notification. `fresh` and
`pending` prove a sufficient rule for a batch. Compute fresh members
after each rebuild, then filter by final membership. Every member
absent at the start and present at the end survives. With an empty
initial store, `complete` and `equal_delivery` give equal delivered
membership for equal final stores. Order, multiplicity, other premises
and the driver are outside this theorem.

[StarGrouping](../../spec/lean/ApSpec/StarGrouping.lean) checks both
gates, the old rule as a control, the handoff key and the depth
example. The depth proof takes the observed pairs at each barrier
as inputs. The native tests establish the end-to-end outcomes.

**Next iteration.** Test the [publication rule](../../spec/flow-publication.md) for
every affected premise, including partial batches and existing
subscribers. Compare a live subscriber with a fresh lookup. Preserve
field cuts, layers, equality, hashes and source and exit rules. Measure
the cost of tracking changed headers. Separately require any parent
substitution to preserve C2 admission and C5 output precision through
the chosen stop. A safe rule for all grouping, or for TAINT alone
after changing the STAR policy, remains open.

## Reproduction

Run these commands from the repository root. The current build passed
all 17 grouping tests. The full Lean audit checked 55,702 declarations
with no unexpected axioms.

```sh
(cd core && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests 'org.opentaint.dataflow.bidi.PassGrouping*Test')
(cd spec/lean && lake build && lake env lean grouping-safety-audit.lean && lake env lean audit.lean)
```

To test the withdrawn collector, use a temporary copy and the same
test file. I verified this on a clean archive of `85a03bf69`. The
one-stage assertion received `[]` in place of `[(output, false)]`.
The separate-stage control passed.

```sh
dir=$(mktemp -d)
git archive 85a03bf69 core model | tar -x -C "$dir"
tests=core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi
cp "$tests/PassGroupingSiblingTest.kt" "$dir/$tests/"
(cd "$dir/core" && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests org.opentaint.dataflow.bidi.PassGroupingSiblingTest)
```
