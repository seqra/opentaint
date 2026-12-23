# Branch order changes the final report with grouping off

The current engine can lose a confirmed observation when two demands
arrive in the opposite order. The same parent covers the same child in
both cases. The order determines whether the child leaves the point
before the parent covers it. The [summary analysis](#can-the-parent-replace-the-child-summary)
and [annotated runs](#per-run-fact-trace) show why this changes F5.

The [one-call reduction](star-admission.md) shows the same failure
without a choice or a competing row. Both tests use a synthetic
subtree copy for T alone. The [all-mark and exact-field controls](star-admission.md#which-copies-show-the-loss)
confirm `result` in both orders.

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
| B4 entries for the next run of `wrap` | `arg.value.*` and `arg.*/{unrelated}` | Only `arg.*/{unrelated}` |
| F5 start for `arg.value.EXACT` | Accepted | Rejected |
| F5 final report | `result` confirmed once | Empty |

## Can the parent replace the child summary?

**Yes for the copy and the B4 caller in A. No for the demand that
starts F5.** The child is the extra row in the [original direct
run](README.md#b4--field-limit-3) and in A here. Write `R` for
`ret.outer.inner`. Both B4 rows are DEMAND with the concrete mark T.

```text
parent    R.*       → arg.*/{unrelated}
child     R.value.* → arg.value.*
```

For any suffix `s`, the parent copies `R.value.s` to `arg.value.s`.
Its exclusion tests the first field of the suffix, which is `value`.
This includes the empty `s` and even `s = unrelated`. The two sides
of the child extend the two sides of the parent by the same field.

There are three separate checks.

1. **B4 application.** In A, the caller has submitted both `R` and
   `R.value` as RW ANY facts. The engine [reads the two rows](pick-summary.txt#L65-L70)
   on that same tree. The parent gives `arg` and `arg.value`. The
   child gives only `arg.value`. After binding back, the caller
   sends `input` and suppresses `input.value`. The child adds no
   B4 caller fact.
2. **Summary storage.** The premises differ. Ordinary cover compares
   rows of one premise. The [rule for a common suffix](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/AlignedFlowRelations.kt#L7-L22)
   requires a NORMAL FLOW provider. Both observed rows are DEMAND
   TAINT. A retains both. In B, `main.2` suppresses the child **before**
   the call. The callee never produces that row.
3. **F5 admission.** The driver reverses each B4 row to form an
   entry and exit pair. Neither row becomes a saved NORMAL record.
   A pair selects starts and restricts publications. Applying a copy
   directly and asking for a start give different answers here.

| B4 row | F5 entry | F5 exit | C2 start for `arg.value.$` | C5 accepts that start |
| --- | --- | --- | --- | --- |
| Parent | `arg.*/{unrelated}` | `R.*` | None | No |
| Child | `arg.value.*` | `R.value.*` | `arg.value.$` | Yes |

The parent permits the field `value`. Applying its copy in the forward
direction would give `R.value.$`. But after B2, a concrete STAR
[entry rejects a strict descendant](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L30-L47)
at C2. Even if supplied, the exact row would fail the
[C5 premise check](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L131-L163)
with that pair alone. In B, C2 emits no start for `wrap`. The C5 comparison
is a separate check. This explains why [handoff compaction](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandoffCompactor.kt#L55-L78)
requires evidence for both operations.

### Isolating the two uses

I repeated A and the original direct test with one change at a time
in temporary copies of the engine. All four runs per test reached
the emitter in B4 and sent one source seed to F5.

| Change in B4 | Pairs for `wrap` in F5 | Final observation |
| --- | --- | --- |
| [None](pick-summary.txt#L54-L89) | Both | Confirmed |
| [Ignore the child's result at the caller](pick-summary.txt#L119-L135) | Both | Confirmed |
| [Omit only the child pair](pick-summary.txt#L137-L150) | Parent | Empty |
| [Omit only the parent pair](pick-summary.txt#L152-L167) | Child | Confirmed |

The first control skips resuming the caller for the child row in
`RunMethodCallServices.applySummary`. The other two skip one
`demand.add` for `wrap` in `HandOff.toCompacted`, after both B4
reads. [TraceCheck.lean](TraceCheck.lean) checks suffix inclusion,
the two reads, C2 and C5. This example does not justify deleting
the child from a store that supplies both uses.

## Per-run fact trace

The [driver](PickOrderTest.kt) has two methods and no loop. The
listings inline `pick`. Each listing shows A's expression. B uses the
equivalent expression with the two arms reversed and the condition
negated. Unlabelled lines apply to both.
Read forward listings from top to bottom and backward
listings from bottom to top. The numbered branch order is given
explicitly where it affects delivery.

- `Z` is ZERO. `N` is NORMAL and `D` is DEMAND. All data facts carry
  T unless marked FLOW. `$` means EXACT. `*` means STAR with an empty
  exclusion unless shown. `[ro]`, `[wo]` and `[rw]` are ANY kinds.
- `P = wrapped.outer.inner` and `R = ret.outer.inner`. The copy
  and four moves exclude `unrelated`. The copy in `wrap` requires T.
- Demand uses `entry → exit`. A published row uses `premise → conclusion`.
  The layer is on the conclusion. Records list the rows saved in that
  run. A backward row with premise Z goes to demand even in layer N.
  The N and D rows `Z → Z` then give one pair.
- The target rows identify hits. `TARGET` is a demand target.
  A normal target identifies the confirmed rule. The engine
  tracks targets separately from saved records.
- Added facts are the root input or the offers to the callee before
  admission. Emitted facts are the starts. The observer and emitter
  seeds are separate. The listings omit unchanged local facts unless
  they affect a call or the observation.

### F1 · Forward · Field limit 1

[Engine events](pick-summary.txt#L2-L19). This unrestricted run
starts the FLOW analysis. The copy requests T.

```java
// Demand in    none
// Added        N Z (root)
// Emitted      N Z
void main(boolean right) {
    markEmitter(input.value);              // Z → N input.value.$
    wrapped = wrap(input);                 // Z → D wrapped.outer.[rw]
    tmp.right = wrapped.outer.inner;       // Z → D tmp.right.[rw]
    tmp.left = wrapped.outer.inner.value;  // Z → D tmp.left.[rw]
    result = right ? tmp.right : tmp.left; // Both arms give Z → D result.[rw]
    markObserver(result);                  // D hit. One observer seed for B2.
}
// Published N  Z → Z
// Published D  no data row. Target Z → TARGET
// Records      Z → Z
// B2 demand    TARGET → Z

// Demand in    none
// Added        N Z, N arg.value.$
// Emitted      N Z, N arg.* (FLOW), D arg.* (T)
Box wrap(Box arg) {
    ret.outer.inner = arg;                 // FLOW requests T. The T start gives D ret.outer.[rw].
    return ret;
}
// Published N  Z → Z
// Published D  arg.* → ret.outer.[rw]
// Records      Z → Z
// B2 demand    ret.outer.[rw] → arg.*
```

### B2 · Backward · Field limit 1

[Engine events](pick-summary.txt#L20-L37). Both offered paths
reduce to `wrapped.outer.[rw]`. The second offer adds no fact.

```java
// Published N  Z → Z
// Published D  Z → Z and target Z → TARGET
// Records      none
// F3 demand    Z → Z, TARGET → Z
void main(boolean right) {
    markEmitter(input.value);              // D input.[rw] hits the emitter. One source seed for F3.
    wrapped = wrap(input);                 // D wrapped.outer.[rw] → D input.[rw]
    tmp.right = wrapped.outer.inner;       // D tmp.right.[rw] → D wrapped.outer.[rw]
    tmp.left = wrapped.outer.inner.value;  // D tmp.left.[rw] → D wrapped.outer.[rw]
    result = right ? tmp.right : tmp.left; // A sends left then right. B sends right then left.
    // Both arms map D result.[ro] to D tmp.right.[rw] or D tmp.left.[rw].
    markObserver(result);                  // Seed gives Z → D result.[ro]
}
// Demand in    TARGET → Z
// Added        N Z (root)
// Emitted      N Z

// Published N  none
// Published D  ret.outer.* → arg.[rw]
// Records      none
// F3 demand    arg.[rw] → ret.outer.*
Box wrap(Box arg) {
    ret.outer.inner = arg;                 // D ret.outer.* → D arg.[rw]
    return ret;
}
// Demand in    ret.outer.[rw] → arg.*
// Added        N Z, D ret.outer.[rw], D wrapped.outer.[rw]
// Emitted      D ret.outer.*
// The Z and wrapped offers give no start.
```

### F3 · Forward · Field limit 2

[Engine events](pick-summary.txt#L38-L51). The exact argument
starts `wrap`. The third return field exceeds the limit.

```java
// Demand in    Z → Z, TARGET → Z
// Added        N Z (root)
// Emitted      N Z
void main(boolean right) {
    markEmitter(input.value);              // Source seed enables Z → N input.value.$
    wrapped = wrap(input);                 // Call reads D R.[wo] and gives Z → D P.[rw]
    tmp.right = wrapped.outer.inner;       // Z → D tmp.right.[rw]
    tmp.left = wrapped.outer.inner.value;  // Z → D tmp.left.[rw]
    result = right ? tmp.right : tmp.left; // Both arms give Z → D result.[rw]
    markObserver(result);                  // D hit. One observer seed for B4.
}
// Published N  Z → Z
// Published D  no data row. Target Z → TARGET
// Records      Z → Z
// B4 demand    TARGET → Z

// Demand in    arg.[rw] → ret.outer.*
// Added        N Z, N arg.value.$
// Emitted      N arg.value.$
// The Z offer gives no start.
Box wrap(Box arg) {
    ret.outer.inner = arg;                 // R.value.$ is cut to D R.[wo]
    return ret;
}
// Published N  none
// Published D  arg.value.$ → R.[wo]
// Records      none
// B4 demand    R.[wo] → arg.value.$
```

### B4 · Backward · Field limit 3

[Events for A](pick-summary.txt#L54-L77) and
[events for B](pick-summary.txt#L92-L109). The paths now fit.
At the join the worklist takes arm 5 before arm 4. In A, arm 5
reads `left`. In B, it reads `right`.

```java
// Published N  Z → Z
// Published D  Z → Z and target Z → TARGET
// Records      none
// F5 demand    Z → Z, TARGET → Z
void main(boolean right) {
    markEmitter(input.value);              // D input.[rw] hits the emitter. One source seed for F5.
    wrapped = wrap(input);
    // A receives D input.[rw] and D input.value.[rw] from the parent row.
    // The child row repeats D input.value.[rw]. Only D input.[rw] leaves the call.
    // B receives and sends D input.[rw].
    tmp.right = wrapped.outer.inner;
    // Node 2 maps tmp.right to P and passes P.value from node 3.
    // A offers P.value then P, sends both and retains P.
    // B offers P then P.value, sends only P and retains P.
    // All four offers have premise Z, layer D and kind rw.
    tmp.left = wrapped.outer.inner.value;
    // Node 3 maps D tmp.left.[rw] to D P.value.[rw] and passes D tmp.right.[rw].
    result = right ? tmp.right : tmp.left;
    // A sends D tmp.left.[rw] then D tmp.right.[rw].
    // B sends D tmp.right.[rw] then D tmp.left.[rw].
    markObserver(result);                  // Seed gives Z → D result.[ro]
}
// Demand in    TARGET → Z
// Added        N Z (root)
// Emitted      N Z

// Published N  none
// Published D  both    R.* → arg.*/{unrelated}
//              A only  R.value.* → arg.value.*
// Records      none
// F5 demand    both    arg.*/{unrelated} → R.*
//              A only  arg.value.* → R.value.*
Box wrap(Box arg) {
    ret.outer.inner = arg;
    // Both     D R.* → D arg.*/{unrelated}
    // A only   D R.value.* → D arg.value.*
    return ret;
}
// Demand in    R.[wo] → arg.value.$
// Added A      N Z, D R.value.[rw], D P.value.[rw], D R.[rw], D P.[rw]
// Added B      N Z, D R.[rw], D P.[rw]
// Emitted A    D R.value.*, D R.*
// Emitted B    D R.*
// The Z and caller-local P offers give no start in either program.
```

The [point trace](pick-order.txt#L18-L32) records each offer, delivery
and stored value for A. In [B](pick-order.txt#L57-L68), the child
reaches node 2, but no child offer reaches the call. The extra B4
summary in A is a consequence of this earlier difference.

### F5 · Forward · Field limit 4

[Events for A](pick-summary.txt#L78-L89) and
[events for B](pick-summary.txt#L110-L117). Both runs admit the
source. Only A admits an argument at the call.

```java
// Demand in    Z → Z, TARGET → Z
// Added        N Z (root)
// Emitted      N Z
void main(boolean right) {
    markEmitter(input.value);              // Both have Z → N input.value.$
    wrapped = wrap(input);                 // A gets Z → N P.value.$. B gets no marked result.
    tmp.right = wrapped.outer.inner;       // A only  Z → N tmp.right.value.$
    tmp.left = wrapped.outer.inner.value;  // A only  Z → N tmp.left.$
    result = right ? tmp.right : tmp.left; // A only  Z → N result.value.$ and Z → N result.$
    markObserver(result);                  // A confirms result once. B has no hit.
}
// Published N  Z → Z in both. A also has normal target Z → rule "result".
// Published D  none
// Records      Z → Z
// Next demand  none

// Demand in    both    arg.*/{unrelated} → R.*
//              A only  arg.value.* → R.value.*
// Added        N Z, N arg.value.$
// Emitted A    N arg.value.$
// Emitted B    none
// The Z offer gives no start in either program.
Box wrap(Box arg) {
    ret.outer.inner = arg;                 // A only  N arg.value.$ → N R.value.$
    return ret;
}
// Published N  A only  arg.value.$ → R.value.$
// Published D  none
// Records      A only  arg.value.$ → R.value.$
// Next demand  none
```

Both stop with `COMPLETE` and `NO_DEMAND_EDGE`. In B there is no
saved data record to supply the result and no demand for another run.

## Scope and controls

The comparison used the engine at `5e7a6b88e`, one worker, the configured
field limits and no pass collector. The outcomes repeated in three more
runs and with the [FLOW publication prototype](../../../spec/flow-publication-implementation.md).
The summary checks used `c8a63ef3f` with the same engine and the same two tests.
The [summary log](pick-summary.txt) includes the method boundaries,
caller reads and selected events from the three controls. The logging
run reproduced all 520 original point events for the two programs.
The driver fixes the order of the branches explicitly. This test
does not run the Java front end, which can normalize the two
expressions to the same order.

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
loads the tests for this command only. Each test requires one
confirmed observation per run. On this revision, `rightThenLeft`
and the three controls pass. `leftThenRight` fails the final
assertion with an empty list.

```sh
example=docs/reports/bidirectional-sibling-order-trace-20261223
java "$example/SiblingOrder.java"
(cd spec/lean && lake build ApSpec.SubsumptionAcrossRuns &&
  lake env lean "../../$example/TraceCheck.lean")
(cd core && ./gradlew -I "../$example/pick-order.gradle" \
  :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests org.opentaint.dataflow.bidi.PickOrderTest)
```
