# Branch order changes the final report with grouping off

The current engine can lose a confirmed observation when two demands
arrive in the opposite order. The same parent covers the same child in
both cases. The order determines whether the child leaves the point
before the parent covers it.

## Two equivalent choices

Use the [same emitter, copy and observer](README.md#code-and-mark-rules).
Only the last choice changes.

```java
// A
Box result = right ? tmp.right : tmp.left;

// B
Box result = !right ? tmp.left : tmp.right;
```

For `right == false`, both select the marked object `input.value`.
For `right == true`, both select `input`, which contains that object.
[SiblingOrder.java](SiblingOrder.java) checks reference equality for
each input and calls the observer. With `javac 17.0.18`, A uses
`ifeq` and reads `right` in the first block. B uses `ifne` and reads
`left` in the first block.

The [driver test](PickOrderTest.kt) inlines the choice. The condition
is unknown, so the analyzer visits both arms. The graph is the same
in both tests. Only the field read at each of nodes 4 and 5 changes.

```text
0  markEmitter(input.value)
1  wrapped = wrap(input)
2  tmp.right = wrapped.outer.inner
3  tmp.left  = wrapped.outer.inner.value
   ├─ 4  result = tmp.right  (A)    result = tmp.left   (B)
   └─ 5  result = tmp.left   (A)    result = tmp.right  (B)
6  markObserver(result)
```

## What reaches the call

Write `P` for `wrapped.outer.inner`. At node 2, both demands are
`ZERO → DEMAND ANY-RW T`. The backward worklist visits node 5 first.
The [trace](pick-order.txt) shows the retained row for `wrapped` after
each offer as `stored`. A `sent` line records delivery to node 1.

| Event | [A, right arm first](pick-order.txt#L1-L39) | [B, left arm first](pick-order.txt#L40-L73) |
| --- | --- | --- |
| F1 | Observer reached by demand | Same |
| B2 | `arg.ANY-RW → ret.outer.*` | Same |
| F3 | `ret.outer.inner.ANY-WO → arg.value.EXACT` | Same |
| B4 offers at node 2 | `P.value`, then `P` | `P`, then `P.value` |
| B4 sends to node 1 | `P.value`, then `P` | Only `P` |
| B4 final row for `wrapped` | `P` | `P` |
| B4 entries for the next run of `wrap` | `arg.value.*` and `arg.*` | Only `arg.*` |
| F5 start for `arg.value.EXACT` | Accepted | Rejected |
| F5 final report | `result` confirmed once | Empty |

Both runs reach the emitter in B4 and receive the same exact mark
in F5. At that point a STAR entry accepts an exact input at its own
path. It rejects a strict descendant. Only the child supplies the
entry at `arg.value`. Both runs stop with `COMPLETE` and
`NO_DEMAND_EDGE`. The lost start changes the final observation.

## Scope and controls

The tests used the engine at `5e7a6b88e`, one worker, the configured
field limits and no pass collector. The outcomes repeated in three
more runs and with the [FLOW publication prototype](../../../spec/flow-publication-implementation.md).
The trace uses a separate run with logging. The driver fixes the
order of the branches explicitly. This test does not run the Java
front end, which can normalize the two expressions to the same order.

* The [original test](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/PassGroupingSiblingOrderTest.kt)
  also shows the split. In `siblingsInOneStageReachTheChild`, change
  only `listOf(right, left)` to `listOf(left, right)`. Both siblings
  leave the stage separately. The worklist takes the last one first.
  [TraceCheck.lean](TraceCheck.lean) checks both orders in this model.
* With a separate resolved `pick` and the original two moves at node 2,
  both reports were empty. The caller received both siblings in one
  tree in B4. Swapping the arms inside the callee did not change the
  order of the offers at node 2.
* The test keeps the exclusion of `unrelated` on the copy and four
  moves. It affects the ANY kind even though the marked path never
  uses that field. Keeping it only on the copy gave two read-only
  demands at node 2. Both left the point and both reports confirmed
  `result`. Removing all exclusions made both runs stop in F3.

## Reproduce the comparison

Run from the repository root. The [Gradle script](pick-order.gradle)
loads the two tests for this command only. Both tests require one
confirmed observation. On this revision, `rightThenLeft` passes and
`leftThenRight` fails the final assertion with an empty list.

```sh
example=docs/reports/bidirectional-sibling-order-trace-20261223
java "$example/SiblingOrder.java"
(cd core && ./gradlew -I "../$example/pick-order.gradle" \
  :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests org.opentaint.dataflow.bidi.PickOrderTest)
```
