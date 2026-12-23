# One mark, two siblings and five iterations

**The mark reaches the observer by both paths.** The direct engine
confirms the rule `result` in F5. The grouped engine finishes F5 with
an empty report. Both runs receive the exact mark at the call in F5.
Only the direct run starts `wrap`.

**Grouping is optional for this loss.** With grouping off, reversing
the arms of `pick` and negating its condition gives the same values
and a different final report. See the [two branch orders](pick-order.md).

**Scope of the result.** The fixture copies a whole subtree for T
alone. The [one-call trace](star-admission.md) isolates the loss at
the next run's entry check. With an ordinary all-mark copy, both
the direct and grouped tests confirm the observation.

[Runnable Java example](SiblingOrder.java) · [Direct fact trace](direct.txt) ·
[Grouped fact trace](grouped.txt) · [Analyzer test](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/PassGroupingSiblingOrderTest.kt)

## Code and mark rules

```java
Box input = new Box();
input.value = new Box();
markEmitter(input.value);                 // Mark this exact object with T.

Box wrapped = wrap(input);                // wrapped.outer.inner == input
Box tmp = new Box();
tmp.right = wrapped.outer.inner;          // Parent move first
tmp.left  = wrapped.outer.inner.value;    // Child move second

Box result = pick(tmp, right);            // right ? tmp.right : tmp.left
boolean observed = markObserver(result);  // Look for T here or below.
```

The left choice returns the marked object itself. The right choice
returns `input`, whose `value` field holds the marked object.
Run `java SiblingOrder.java` in this directory to check the values.

```text
left  T at result  observed=true
right  T at result.value  observed=true
```

The Java program illustrates the values. The recorded analyzer runs
used `siblingsInOneStageReachTheChild` in the Kotlin test. The test
sets the statement boundaries and transfer order explicitly. A Java
front end can split them. Reproduce the analyzer behavior with this
model.

| Trace point | Rule or operation |
| --- | --- |
| `main.0` | Emitter creates `ZERO → input.value EXACT T` on entry. |
| `main.1` | Bind `input` to `arg`, call `wrap`, bind `ret` to `wrapped`. |
| `wrap.1` | Copy T alone from `arg` to `ret.outer.inner` with the same suffix. |
| `main.2` | One statement has two moves. Copy the parent to `tmp.right` first and the child to `tmp.left` second. |
| `main.3` | One unresolved call stage models both choices of `pick`. Copy `tmp.right` to `result`, then `tmp.left` to `result`. |
| `main.4` | Observer `result` requires `result ANY T` on exit. |

The fixture excludes only `unrelated` on the copy and the four moves.
Neither path uses that field. In the trace, `take` consumes a packet,
`offer` presents it to the output store, and `sent` records the part
that leaves the store. A vertical bar joins leaves of one packet.
`C2` records a start query and its answer. `summary` is a retained
row of this run. `pair` is guidance for the next run.

## Per-iteration facts

The following trace follows T. `$` means EXACT, `*` means STAR,
`N` means NORMAL and `D` means DEMAND. The suffix on ANY is its kind.
A DEMAND fact at the observer requires refinement. Only a NORMAL
match with the zero premise confirms this rule.

### F1 · Field limit 1

[Both runs](direct.txt#L1-L34) start with `N input.value.$`.
The first run also starts `wrap` for the general FLOW mark. The
concrete T start produces this summary and these caller facts.

```text
wrap       arg.* → D ret.outer.ANY-RW
main.1     D wrapped.outer.ANY-RW
main.2     D tmp.right.ANY-RW, D tmp.left.ANY-RW
main.3     D result.ANY-RW
main.4     reached, unconfirmed
B2 pair    ret.outer.ANY-RW → arg.*
```

### B2 · Field limit 1

[Both runs](direct.txt#L35-L94) work backward from the observer.
Both moves reduce to the same one-field path. The second offer adds
nothing. Demand reaches the emitter and enables it in F3.

```text
main.4     D result.ANY-RO
main.3     D tmp.right.ANY-RW, D tmp.left.ANY-RW
main.2     D wrapped.outer.ANY-RW
wrap       ret.outer.* → D arg.ANY-RW
main.0     D input.ANY-RW
F3 pair    arg.ANY-RW → ret.outer.*
```

### F3 · Field limit 2

[Both runs](direct.txt#L95-L125) admit the exact argument.
The full return path needs three fields. The callee keeps two.
The callee summary has kind WO. The caller receives RW.

```text
main.0     N input.value.$
C2         N arg.value.$ → N arg.value.$
wrap       arg.value.$ → D ret.outer.inner.ANY-WO
main.1     D wrapped.outer.inner.ANY-RW
main.2     D tmp.right.ANY-RW, D tmp.left.ANY-RW
main.3     D result.ANY-RW
main.4     reached, unconfirmed
B4 pair    ret.outer.inner.ANY-WO → arg.value.$
```

### B4 · Field limit 3

[Direct](direct.txt#L126-L204) and [grouped](grouped.txt#L126-L176)
both begin with `D result.ANY-RO`. Write `P` for `wrapped.outer.inner`.
All the leaves in this table are DEMAND ANY-RW with mark T.

| Event | Direct | Grouped |
| --- | --- | --- |
| `main.3` sends | `tmp.right`, then `tmp.left` | One tree with both leaves |
| `main.2` takes | `tmp.left`, then `tmp.right` | Both together |
| `main.2` offers | `P.value`, then `P` | `P`, then `P.value` |
| `main.2` sends | `P.value`, then `P` | Only `P` |
| `main.0` takes from the source path | `input` | `input` |

The worklist takes the last packet first. With one packet, the
statement applies both moves in their declared order. The grouped
trace shows the [child offer with no send](grouped.txt#L142-L146).
The parent already covers it. In the direct run the child left
the point before the parent arrived.

| `wrap` summary in B4 | F5 pair | Present in |
| --- | --- | --- |
| `ret.outer.inner.* → D arg.* /{unrelated}` | `arg.* /{unrelated} → ret.outer.inner.*` | Both |
| `ret.outer.inner.value.* → D arg.value.*` | `arg.value.* → ret.outer.inner.value.*` | Direct only |

Each run sends one source seed to F5. The missing pair is the
difference that matters at the call. The [summary checks](pick-order.md#can-the-parent-replace-the-child-summary)
show that the parent copies every suffix the child copies. The extra
row adds no result to this B4 caller. Its entry at `arg.value`
allows F5 to start `wrap`.

### F5 · Field limit 4

Both runs start at `N input.value.$` and query C2 with
`N arg.value.$`. After B2 a STAR entry accepts this exact input
at the entry path. It rejects a strict descendant. Thus `arg.value.*`
accepts the input and `arg.*` rejects it.

[Direct](direct.txt#L205-L236)

```text
C2         N arg.value.$ → N arg.value.$
wrap       arg.value.$ → N ret.outer.inner.value.$
main.1     N wrapped.outer.inner.value.$
main.2     N tmp.right.value.$, N tmp.left.$
main.4     N result.$, N result.value.$
report     result confirmed once
```

[Grouped](grouped.txt#L177-L184)

```text
C2         N arg.value.$ → []
wrap       no start
main.4     no result fact with T
report     empty
```

Both stop with `COMPLETE` and `NO_DEMAND_EDGE`. The grouped run
has no remaining demand to trigger another iteration.

## Evidence and scope

The trace uses revision `09c99fa7e`, one worker and the configured
field limits. Both runs loaded the
[publication prototype](../../../spec/flow-publication-implementation.md).
The grouped run also loaded the collector and call service from
`85a03bf69`. Repeating each run without the prototype gave the same
trace for that mode. The files record non-REACH worklist events,
point offers and sends, starts, restricted C2 calls, summaries,
outgoing pairs and iteration totals. They omit internal trie steps.
The output order of the final summary listing is independent of
the earlier worklist order.

The [earlier witness](../../../spec/lean/ApSpec/PointDeliveryWitness.lean)
uses an RW entry for B4. The captured F3 pair has WO.
[TraceCheck.lean](TraceCheck.lean) checks that the WO pair gives the
same B4 starts and summaries in both histories. It also checks the
two exact F5 result paths and the empty grouped result. This check
is specific to these inputs.

Run the checks from the repository root.

```sh
java docs/reports/bidirectional-sibling-order-trace-20261223/SiblingOrder.java
(cd core && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests org.opentaint.dataflow.bidi.PassGroupingSiblingOrderTest.siblingsInOneStageReachTheChild)
(cd spec/lean && lake build ApSpec.SubsumptionAcrossRuns && \
  lake env lean ../../docs/reports/bidirectional-sibling-order-trace-20261223/TraceCheck.lean)
```

The [collector control](../bidirectional-subsumption-across-runs-20261223.md#5-reproduction)
uses the same test. Its assertion of a confirmed result fails.
