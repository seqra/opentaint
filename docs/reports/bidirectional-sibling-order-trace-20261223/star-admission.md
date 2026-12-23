# Why the next run rejects the exact field

**The parent summary copies `.value` correctly.** The loss occurs when
the next run uses the summary to decide which inputs can start the
method. A concrete `arg.*` entry covers the location `arg.value.$`,
but after B2 it cannot start that input. There is no saved data
record to answer the call in the failing cases.

I reduced the [branch example](pick-order.md) to one call with
one data row. It fails with grouping off and no second fact to
subsume. The [trace](#one-copy-in-three-runs) shows the exact field
at both ends of a B2 caller read. The driver sends only the two STAR
patterns to F3. Sending the exact pair as well restores the result.

Both failures use a synthetic operation that copies a subtree
for the single mark T. The [JVM move and rule controls](#which-copies-show-the-loss)
give the same confirmed observation in both orders. The earlier Java
example checks the values. It cannot establish that the JVM interpreter
generates the failing graph.

## Where the suffix goes

In the [five-run case](pick-order.md#per-run-fact-trace), write
`R = ret.outer.inner`. All patterns here carry T. A pair has an
entry and an exit. A summary has a premise and a conclusion.
C2 selects the starting facts. C5 checks which results the method
can publish. `$` means EXACT and `*` means STAR.

| Step | What the engine knows |
| --- | --- |
| F3 asks B4 | `R.[wo] → arg.value.$`. The requested exit names the exact field. |
| B4 runs the parent | `R.* → arg.*/{unrelated}` D. The two stars copy the same suffix. |
| B4 checks the exit | `value` passes the exclusion. The whole correlated row survives. |
| B4 hands the row to F5 | `arg.*/{unrelated} → R.*`. Neither end names `value`. |
| F5 offers `arg.value.$` | C2 emits no start. If forced to start, C5 rejects the premise of `arg.value.$ → R.value.$`. |

1. [Exit restriction](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Reference.kt#L170-L190)
   tests the suffix and [keeps a STAR conclusion whole](../../../spec/demand-relative-summary-restriction.md#L242-L266).
   Changing just the conclusion to `arg.value.$` would change the
   copy. It would break the link between the two suffixes.
2. [Projection](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandoffCompactor.kt#L110-L131)
   uses the conclusion and premise of the published row. It has no
   argument for the exit that selected the row or the caller's read.
   Compaction retains the parent. There is no exact pair to discard.
3. [C2](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L30-L48)
   can start `arg.$` at this entry. Only run 2 can request the
   STAR start for a strict descendant. [C5](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L131-L163)
   checks that the entry could produce the premise of a proposed
   row. The [policy test](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/RestrictedInitialPolicyTest.kt#L32-L42)
   requires the later rejection. The [C2 coverage theorem](../../../spec/any-kinds.md#L659)
   exempts this case.
4. A [concrete STAR start](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Demand.kt#L16-L28)
   has layer DEMAND. [RecordStore](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/RecordStore.kt#L237-L259)
   skips DEMAND rows. Thus a later caller cannot replay this copy
   from a NORMAL record.

In order A the child leaves the point before the parent arrives.
Its row supplies the entry at `arg.value`. Order B and the
grouped sibling test have only the parent. The parent still gives
[all the B4 caller results](pick-order.md#can-the-parent-replace-the-child-summary).
The two uses of a row have different coverage requirements.

## Which end of the pair matters?

In temporary builds I kept the original pair and added one pair
after selection. I took the exact field from the incoming B4 exit.
I checked the mark, base, exclusions and matching premise. I copied
the suffix to the other end for the tests with an exact exit. The
point store, C2 and C5 were unchanged.

| Extra F5 pair for order B | Start for `arg.value.$` | Final observation |
| --- | --- | --- |
| [None](pick-summary.txt#L90-L118) | None | Empty |
| [`arg.value.$ → R.*`](star-admission.txt#L125-L133) | Exact | Confirmed |
| [`arg.*/{unrelated} → R.value.$`](star-admission.txt#L135-L142) | None | Empty |
| [`arg.value.$ → R.value.$`](star-admission.txt#L144-L152) | Exact | Confirmed |

The [grouped sibling test](star-admission.txt#L154-L162) also confirms
with the extra exact entry. The existing exit permits one more field,
which suffices here. A [longer suffix](../bidirectional-star-grouping-20261223.md#a-field-limit-can-still-change-the-report)
can require a larger exit budget.

I also changed each admission check separately, with the original
pairs. I allowed an exact strict descendant of a concrete STAR on the
same ordinary base and mark in later forward runs, subject to the
field limit and exclusions.

| Changed check | [Single copy, F3](star-admission.txt#L89-L105) | [Pick B, F5](star-admission.txt#L107-L123) |
| --- | --- | --- |
| C2 only | Exact result at method exit, no publication | Same |
| C5 only | No start | Same |
| Both | Confirmed | Confirmed |

These are diagnostic changes. A general change to both checks would
also affect the [handoff keys](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/HandoffServiceKeys.kt#L29-L48)
that treat late FULL concrete STAR and EXACT entries at the same path
as equivalent.

## One copy in three runs

[StarAdmissionTest.kt](StarAdmissionTest.kt) has one emitter, one
call and one observer. The following code uses the fixture operation
`copySubtreeForT`. It copies T at each suffix of `arg` to the same
suffix of `ret`. There is no branch, other mark, exclusion or cut.
The path `.value` fits every run.

`Z` means ZERO, `N` NORMAL, `D` DEMAND, `$` EXACT and `*` STAR.
Data facts carry T unless marked FLOW. Read B2 from bottom to top.
The observer accepts T at `wrapped` or below it. A demand hit supplies
a seed. A normal hit confirms the observation.

### F1 · Forward · Field limit 1

[Events](star-admission.txt#L2-L22). The caller gets the exact
field on the demand layer.

```java
// Demand in    none
// Added        N Z
// Emitted      N Z
void main() {
    markEmitter(input.value);      // Z → N input.value.$
    wrapped = wrap(input);         // Z → D wrapped.value.$
    markObserver(wrapped);         // D hit. One observer seed for B2.
}
// Published N  Z → Z
// Published D  target Z → TARGET
// Records      Z → Z
// B2 demand    TARGET → Z

// Demand in    none
// Added        N Z, N arg.value.$
// Emitted      N Z, N arg.* (FLOW), D arg.* (T)
Box wrap(Box arg) {
    ret = copySubtreeForT(arg);    // FLOW requests T. D arg.* gives D ret.*.
    return ret;
}
// Published N  Z → Z
// Published D  arg.* → ret.*
// Records      Z → Z
// B2 demand    ret.* → arg.*
```

### B2 · Backward · Field limit 1

[Events](star-admission.txt#L23-L42). The caller applies the one
published data row to `ret.value.$`. The read gives `arg.value.$`.
The engine reaches the emitter and sends a source seed to F3.

```java
// Published N  Z → Z
// Published D  Z → Z and target Z → TARGET
// Records      none
// F3 demand    Z → Z, TARGET → Z
void main() {
    markEmitter(input.value);      // D input.value.$ hits the emitter.
    wrapped = wrap(input);         // D wrapped.value.$ → D input.value.$
    markObserver(wrapped);         // Seed gives Z → D wrapped.value.$
}
// Demand in    TARGET → Z
// Added        N Z
// Emitted      N Z

// Published N  none
// Published D  ret.* → arg.*
// Records      none
// F3 demand    arg.* → ret.*
Box wrap(Box arg) {
    ret = copySubtreeForT(arg);    // D ret.* → D arg.*
    return ret;
}
// Demand in    ret.* → arg.*
// Added        N Z, D ret.value.$, D wrapped.value.$
// Emitted      D ret.* from ret.value.$ only
```

### F3 · Forward · Field limit 2

[Events](star-admission.txt#L43-L53). The caller supplies the same
exact field as in F1. The callee emits no initial fact. The driver
stops with `COMPLETE`, `NO_DEMAND_EDGE` and an empty report.

```java
// Demand in    Z → Z, TARGET → Z
// Added        N Z
// Emitted      N Z
void main() {
    markEmitter(input.value);      // Z → N input.value.$
    wrapped = wrap(input);         // No data result
    markObserver(wrapped);         // No hit
}
// Published N  Z → Z
// Published D  none
// Records      Z → Z
// Next demand  none

// Demand in    arg.* → ret.*
// Added        N Z, N arg.value.$
// Emitted      none
Box wrap(Box arg) {
    ret = copySubtreeForT(arg);    // No start
    return ret;
}
// Published N  none
// Published D  none
// Records      none
// Next demand  none
```

**Control.** I recorded the exact input and output of the one B2
caller read. At handoff I [added their reverse](star-admission.txt#L69-L87),
`arg.value.$ → ret.value.$`, alongside the existing pair. The unchanged
F3 policy starts `N arg.value.$`, publishes and saves
`arg.value.$ → N ret.value.$` and confirms `result`.

This case and order B make the field available at different steps.
Here B2 receives two STAR patterns and reads an exact field. In order B,
B4 receives an exact exit and reads an ANY fact. Keeping only exact
incoming exits misses this smaller example. Keeping only exact read
results misses order B.

## Which copies show the loss?

The [fixture helper](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/fixtures/FiniteProgramFixtures.kt#L346-L348)
defaults to mark T. Setting `tail = Tail.STAR` does not change the
mark. The JVM interpreter uses separate forms for these operations.

- An [ordinary move](../../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRStatementForms.kt#L85-L102)
  uses [starEdge](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/interp/MicroEdge.kt#L43-L55).
  The tail and mark are both STAR.
- [CopyAllMarks and CopyMark](../../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRRuleForms.kt#L440-L459)
  use [different forms](../../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRRuleForms.kt#L99-L104).
  With two named positions, the first copies all marks with their
  suffixes. The second copies T at the exact positions. The field
  control therefore names `.value` on both sides.
- The [interpreter contract I3](../../../spec/interpreter.md#L89)
  places a write exclusion on the identity of the written base.
  The original five-run test puts `unrelated` on five transfers.
  These explicit exclusions are another feature of the fixture.

[Driver results](star-admission.txt#L177-L210) for the existing sibling
graph and the two branch orders show that the copy matters. For
each `pick` order, switching the collector on preserved that order’s
result. A check means `result` confirmed in F5. All runs ended with
`COMPLETE` and `NO_DEMAND_EDGE`.

| Copy in wrap | Exclusions | Siblings direct | Siblings grouped | Pick A | Pick B |
| --- | --- | --- | --- | --- | --- |
| Subtree for T | Original | ✓ | Empty F5 | ✓ | Empty F5 |
| Subtree for T | None | Empty F3 | Empty F3 | Empty F3 | Empty F3 |
| Subtree for all marks | Original | ✓ | ✓ | ✓ | ✓ |
| Subtree for all marks | None | ✓ | ✓ | ✓ | ✓ |
| Exact `.value` for T | None | ✓ | ✓ | ✓ | ✓ |

Removing the exclusions alone makes the T subtree case stop earlier.
Its F3 entry is read-only ANY, so it never reaches the B4 comparison.
With all marks and the original exclusions, [order B saves FLOW
records](star-admission.txt#L164-L175) in F3 and B4. The F5 caller
gets the exact return even though C2 emits no new start. In the
[single-copy control](star-admission.txt#L55-L67), FLOW confirms
the result in F1.

**Implication for grouping.** The example disproves equivalence for
these core inputs. It leaves the JVM question open. The engine can
[derive a concrete STAR summary](../../../spec/any-kinds.md#L172). To extend this result
to JVM programs, we need to show that a graph built by the interpreter
can produce this pair *without* another usable pair or saved record.
For a safety proof, show that each lost start has such a replacement
within the same run and field limits. Copy coverage alone tells us
what the current caller can read.

## Checks and reproduction

I used the engine at `3b61ab4d0`, one worker, the configured field
limits and empty initial stores. The grouped comparison loads the
collector and call services from `85a03bf69`. All controls used
temporary builds. The [Lean checks](TraceCheck.lean) compute the
entry and exit controls, B2 read, handoff, F3 decisions and the F5
read of the saved F3 FLOW record.
They start from the measured inputs and cover the indicated
operations. They do not model JVM translation or the full driver.

Run from the repository root. The [init script](pick-order.gradle)
adds the driver tests to this invocation only. The tests require
confirmation. Five pass. `copyOnlyT` and `leftThenRight` fail with
an empty list on this revision.

```sh
example=docs/reports/bidirectional-sibling-order-trace-20261223
(cd spec/lean && lake build ApSpec.SubsumptionAcrossRuns &&
  lake env lean "../../$example/TraceCheck.lean")
(cd core && ./gradlew -I "../$example/pick-order.gradle" \
  :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests org.opentaint.dataflow.bidi.StarAdmissionTest \
  --tests org.opentaint.dataflow.bidi.PickOrderTest)
```
