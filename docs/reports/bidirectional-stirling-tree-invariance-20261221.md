# Tree inputs can change a confirmed result

**The current analyzer fails the set-of-paths invariant.** In a native
forward test, two NORMAL paths sent together caused one confirmed sink
entry. The same paths sent separately caused none. Reversing the
singletons made no difference. The callee received the same initial
keys. A second test changed a caller's stored access kind by changing
only when the row became available. Both inputs passed admission in
that test.

These are results from native fixtures. The Stirling measurements
below distinguish real inputs that reach these decisions from effects
that change a project finding.

## Which result is the reference?

The [previous investigation](bidirectional-stirling-call-subscription-20261221.md)
treated the whole offered packet as the reference. It recommended
preserving the boundaries between packets. That would preserve a
bug under the required set semantics. A sender can choose any
partition of its paths. The original boundary has no meaning.

Use the same call site, caller premise, layer, callee and fixed demand.
Each path keeps its base, accessors, tail, mark, exclusions, access
kind and protection. Hold other input events fixed. Compare the
canonical stores after all work finishes. Separate delivery in
either order, one tree and overlapping packets must agree. Compare
initial **sets**, since repeated starts can be deduplicated.
The number of callbacks and the order of work can differ.

The [selected implementation](../design/bidirectional-selected-call-policy-implementation-20261030.md#L106)
deliberately kept the whole accepted tree. The [core contract](../../spec/analyzer-core.md#L3)
still says that. But the [summary application algorithm](../../spec/summary-application.md#L189)
runs A4 for one leaf. It stops that leaf when the fixed demand query
(C2) gives no start. [The live read rule](../../spec/summary-application.md#L283)
and [Lean model](../../spec/lean/ApSpec/PjPrOps.lean#L381) use the
same condition. We use this single-path behavior as the reference.

## 1. One leaf admits another at an ordinary call

Let `S` be the set of input leaves. Let `E(c)` be the set of C2
initial keys that one leaf `c` emits. In the example the initial
set of the tree is exactly the union of the individual sets.

| Decision | Live input |
| --- | --- |
| [Current code](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L325) | All of `S` if any leaf emits a key. Otherwise empty. |
| Separate paths | Each `c` in `S` for which `E(c)` is nonempty. |

Take a leaf `a` with a start and a leaf `b` with no start.
The current code accepts `{a, b}` but accepts only `{a}` across
the two separate deliveries. The first difference is the argument
to `subscribe`. No merge in the subscription store can recover an
input that never reached it. Saved records are read before this
decision and must still see both paths.

### A result at the caller exit

`TreeInvariantCallTest` executes a forward F3 callee with the statement
`ret = x`. The two NORMAL inputs are `x.$(T)` and `x.f.$(T)`.
The root FLOW STAR demand admits the exact root start. The
descendant emits nothing. The callee publishes the normalized row
`x.* → ret.*`, which can read either leaf once it has subscribed.

| Delivery | Stored and published NORMAL returns | With leaf admission |
| --- | --- | --- |
| Root, then field | `ret.$` | `ret.$` |
| Field, then root | `ret.$` | `ret.$` |
| One tree | `ret.$`, `ret.f.$` | `ret.$` |
| Root, then the whole tree | `ret.$`, `ret.f.$` | `ret.$` |
| Field, then the whole tree | `ret.$`, `ret.f.$` | `ret.$` |

The fixture checks the actual input processing order, installed
subscriptions, start set, caller point store and exit publications.
It tries both publication times and both queue schedules for each
layout. All 20 baseline cases used the unmodified production code.
A test-only change then queried C2 per original leaf and restricted
the subscription to those with starts. All 20 cases agreed.

### A confirmed report

The same fixture puts the caller at a configured root, uses the ZERO
caller premise, and installs an exact sink on `ret.f.$(T)` at the
caller exit. It uses production local services, the subscription manager,
the callee's real publication and [ReportBuilder](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/Report.kt#L28).

Both separate orders yielded zero confirmed entries. One tree yielded
the confirmed entry `exact-return-field`. The per-leaf decision yielded
zero in all three layouts. The result held for replay and notification.
The fixture supplies the inputs and controls when the publication
becomes visible. It tests a reachable consequence of a boundary
decision. It does not show that the sink is a false positive with
respect to a source program.

### Which live rows should an admitted leaf read?

Keep the existing match test for every admitted leaf. A compatible
row can come from another start. [W5](../../spec/summary-application.md#L293)
gives counterexamples to using only the leaf's own keys. Opening
a rejected leaf when a row already exists would depend on publication
time. Opening it for all future rows would require retaining or
reconstructing rejected inputs. That is a different policy from
single-path C2.

## 2. Timing changes an access kind even when both leaves have starts

`TreeInvariantTimingTest` sends two unprotected RO inputs with the
same caller key, `x.[ro](T)` and `x.f.[ro](U)`. Both independently
emit starts. Their union emits the same set. The test supplies a
FLOW row `x.* → ret.[ro]` that passes the native demand intersection.
It uses the actual subscription store, replay and notification paths.

| Visibility of the row | Input | Stored kind for T | Stored kind for U |
| --- | --- | --- | --- |
| Before the offers | Two calls to the input API | RO | RW |
| After both offers | Two calls to the input API | RW | RW |
| Either time | One tree | RW | RW |

[Replay](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/SubscriptionManager.kt#L40)
uses a fresh delta. [Notification](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/CalleeSubscriptions.kt#L70)
uses the accumulated tree. Both are valid representations of the
same input history only if the transfer distributes over union.
The [cumulative subscription proof](../../spec/lean/ApSpec/CumulativeSubscriptions.lean#L1)
requires that property from the transfer.

The [row transfer](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/EdgeApplication.kt#L216)
joins the kinds from the premise position and its descendants.
The [RO rule](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/EdgeApplication.kt#L303)
gives RO for the mark at the premise and RW for the mark below it.
The implementation attaches their join, RW, to both output marks.
The first mark thus depends on the presence of the second.

Two independent checks isolate that operation.

- The test divides only the matched input before summary application.
  The store and scheduling stay unchanged. All eight combinations
  of packing, input order and publication time give RO for T and
  RW for U.
- A row that excludes U at its output produces nothing on the U
  input alone. Adding U to the tree still changes T from RO to RW.
  The [mark filter](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/MarkGate.kt#L23)
  removes U from the result. The kind computation still reads its
  original position.

## 3. A field cut can change another field

`TreeInvariantKindsTest` uses field limit two. Both paths have mark T.
A STAR start lets the overflow STAR input `x.g.g.g.*` keep WO at
`x.g.g`. An exact input `x.f.f.f.$` gives RW at `x.f.f`. The
[field cut](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Limit.kt#L40)
computes one kind across all overflow leaves. With both in one
tree, the disjoint `x.g.g` result becomes RW. An in-budget STAR
leaf allows the two packets to have the same header and maximum
depth. The difference survives ordinary point admission.

Compare canonical results at equal output coordinates. [K.4](../../spec/any-kinds.md#L222)
requires a conservative join at one position. In the row test with
one mark and one protection class, point storage absorbs the raw
difference. With separate protection memberships it can persist.
Equal-depth RO siblings with one mark agreed both at the cut and on
the tested row. These controls distinguish the failures from legal
deduplication.

## What happened on Stirling

### Actual call offers through B6

The first launch ran the current engine with shadow checks. It did
not turn on grouping. At each restricted ordinary call the probe
counted original paths, including distinct marks at one position.
For every multi-path offer it reran the native initial query on
each singleton. It compared the union of keys with the original
keys. A mixed offer emitted a key and contained a leaf that emitted
none on its own.

| Run | Offers | Multi-path offers | Paths queried separately | Mixed | Final summary members checked for the extra leaves | Matches |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B2 | 293,937 | 556 | 2,907 | 0 | 0 | 0 |
| F3 | 34,659 | 56 | 129 | 1 | 198 | 0 |
| B4 | 75,633 | 1,177 | 4,935 | 1 | 6 | 0 |
| F5 | 17,729 | 27 | 124 | 0 | 0 | 0 |
| B6 | 598,325 | 1,379 | 4,805 | 1 | 6 | 0 |

All 3,195 multi-path offers had the same initial sets under both
representations. Three of the 1,020,283 offers changed the live
input. Each extra leaf was DEMAND TAINT with kind RW. F3 had two
marks at one position in `PipelineController.handleData` at instruction
49. B4 and B6 had two fields with the same mark in `AuthController.login`
at instruction 80. The probe saw no actual current summary or target
select the extra leaf. The independent check against final callee
stores found no matching summary member or target either.

We also checked the reverse question. Could grouping previously
separate accepted and rejected offers expose a live match?
Ninety-five subscription keys had both. The key includes the callee,
full caller reference and input group header. The probe saved the
first eight rejected offers per key. It checked 131 of 133 rejected
offers against 8,704 final summary members, with zero matches.
No sampled rejected input matched a final target. This is a sample
of possible joins at ordinary calls. It does not simulate grouping
across a chain of earlier statements.

The complete B6 run had 2,748,241 steps. The command took 393.1 s
and used 9.57 GiB peak RSS. The SARIF comparison with the
[inline control](bidirectional-stirling-get-boundary-20261221.md)
matched all 33 confirmed and three provisional identities, counting
multiplicity. Both stopped after B6. Neither result tests an active
change to Stirling's admission policy.

### When a kind join actually changes a result

The first launch counted 99 F1 field cuts where unlike kinds met,
four TAINT comparisons of unlike kinds in B4 and 117 FLOW comparisons
of unlike kinds across the six runs. These are candidate operations.
A conservative join at the same output position can be correct.

A second diagnostic launch was necessary to distinguish those cases.
It stopped at B4, the last run with a TAINT conflict or mixed cut
in the first trace. At each detected conflict it ran the same raw
operation once on the tree and once per input leaf. On each side
it joined only equal output coordinates, including path, mark,
tail, exclusions and layer. It compared the two maps before store
admission. The comparison does not include subsequent protection
attachment. It leaves the original output unchanged.

| Follow-up run | Mixed cuts replayed | FLOW operations replayed | TAINT operations replayed | Different output maps |
| --- | ---: | ---: | ---: | ---: |
| F1 | 70 | 62 | 0 | 0 |
| B2 | 0 | 0 | 0 | 0 |
| F3 | 0 | 12 | 0 | 0 |
| B4 | 0 | 1 | 4 | 0 |

All 149 comparisons agreed. A positive control with the same probe
detected the disjoint field cut and the excluded-mark row in the
native tests. The 70 F1 cuts are from a fresh run. They are not a
replay of the 99 inputs recorded as counts in the first launch.
The follow-up took 202.5 s with 9.65 GiB peak RSS. The B4 stop had
29 confirmed and 14 provisional reports. It covers fewer runs than
the B6 control.

The Stirling traces show that the call decision can admit extra
leaves. We found no changed live read from them and no different
output map in the sampled operations. These results do not explain
the [B6 multiplication of field paths](bidirectional-stirling-amplification-20261221.md#b6-multiplies-paths-in-a-sequence-of-map-reads).

## What to fix first

1. Use the existing singleton C2 rule to define live enrollment.
   Keep the full set of initial keys. Retain the original paths of
   all emitting leaves, including those sharing a deduplicated key
   or a field cut. Keep saved replay independent of enrollment.
   Apply the existing match rules to each enrolled leaf. The test
   implementation repeats C2 on each leaf as an oracle. A production
   implementation can use [the emission callback](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/DemandResultCoverage.kt#L33)
   where it covers all witnesses.
2. Keep the cumulative subscription store. Make the row operation
   give each surviving output mark the kind of its own contributions.
   Carry protection through each membership. Check the law against
   both delivery times. The matched-leaf split in the fixture gives
   a reference for this operation.
3. At a cut, combine kinds only for contributions that collapse at
   the same output position. Preserve distinct overflow paths.

These are separate correctness issues. Grouping by original packet
would leave the first one in place. Changing admission alone would
leave the timing and cut cases in place. No new callee demand,
summary promotion or subsumption rule is needed to state the required
property.

## Reproduction

The diagnostic branch is `proto/stirling-tree-invariance-20261221`
at `2472cfea4`, based on `b2b6289bc`. The first engine is in
`431532524`. The later revision adds the coordinate probe and checks
the final report by rule ID. Use a fresh checkout. Set `ROOT` to
the parent of the test and benchmark checkouts. Set `CONTROL` to the
earlier inline control directory that contains `Stirling-PDF/bidi`.

```sh
export JAVA_HOME=/usr/lib/jvm/temurin-17-jdk-amd64
MODEL="$ROOT/benchmarks/Stirling-PDF/.opentaint-project/project.yaml"
TEST="$ROOT/opentaint-test"
OUT="$ROOT/stirling-tree-reproduction"
python3 scripts/stirling_invariance.py "$TEST" "$MODEL" "$OUT/shadow"
python3 scripts/compare_stirling_invariance.py "$CONTROL" "$OUT/shadow"
python3 scripts/stirling_invariance.py --coordinates 4 "$TEST" "$MODEL" "$OUT/coordinates"
grep -E 'INVARIANT|COORD site=' "$OUT/coordinates/Stirling-PDF/bidi/analyzer.log"
(cd core && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests '*TreeInvariant*' --tests '*RestrictedSubscriptionEligibilityTest' \
  --tests '*RestrictedInitialPolicyTest' --tests '*PjCellTest' --tests '*PrLawTest' \
  --tests '*CallPlanTest' --tests '*CallServiceLifetimeTest' --tests '*SelectedCallPolicyTest')
(cd core && JAVA_TOOL_OPTIONS='-Dstirling.invariance=true -Dstirling.coordinates=true' \
  ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test --tests '*TreeInvariantKindsTest' \
  --tests '*TreeInvariantTimingTest')
```

All 11 new tests passed. The focused run passed 60 tests. Five
existing GROUP tests were disabled. The test checkout was `bbdbcc5fd`.
The cached model SHA-256 was
`cc5d15d01ac03fc82a36f6a3166e8c44296d6a83ebfdbebdeeedbdf532af1548`.
The launches used an 8 GiB heap and a 1,150 s analysis budget.
Local evidence is in `../stirling-tree-invariance-20261221` under
`shadow`, `coordinates`, `comparison.txt`, `baseline-tests` and
`test-results`.

## Decision and limits

Treat packet-dependent admission, row application and cuts as
correctness defects under set semantics. Withdraw the earlier
recommendation to give original packet boundaries semantic meaning.
There is no production optimization classified as WI in this
investigation. The [design guide](../../spec/design-guide.md)
performance gate and proof work remain open for a proposed fix.
No production or specification change was made.

- The ordinary-call tests isolate a boundary. They do not prove
  invariance for the full program or all schedules. The scoped
  [block gate](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/MethodBlockRuntime.kt#L322)
  has a similar shape. Test it separately, including borrowed
  exceptional control. The [run-2 static completion exception](../../spec/summary-application-implementation.md#L1220)
  can leave PJ links incomplete even when initial keys agree.
- The scalar tests identify differences relative to independent
  path delivery. They do not establish concrete program reachability
  or the soundness of every singleton rule.
- The real-project measurements cover the cached Stirling model
  with 734 class files. The December 19 input was unavailable.
  The analyzer hit the 10 s alias limit in
  `CompressController.createLineArtImages`. No F7 or other project
  was included. Counts can vary between launches. The probes add
  work and retain diagnostic samples. Tests overlapped part of the
  runs. The measured JAR hashes stayed fixed within each launch.
