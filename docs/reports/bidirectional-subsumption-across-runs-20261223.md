# Does point subsumption preserve the next run?

23 December 2026 · Engine `0fb2334a6` · Synthetic tests only

**The parent preserves all local claims in this case. It can still
lose a confirmed result.** The backward run uses the path of a demand
fact to select a callee start. Two facts with nested sets of locations
can select different starts. The next forward run can require the
start selected only by the child.

This violates the cross-run obligation P8 for a same-layer cover.
The [FLOW publication fix](../../spec/flow-publication-implementation.md)
does not prevent it. Even a collector that merges only disjoint
siblings can expose this failure. Keep grouping off. This investigation
changes no production rule.

## Notation

| Symbol | Meaning |
| --- | --- |
| `p`, `q` | Parent and child paths on the same base. The child extends the parent. |
| `p ⪯ q`, `p ≺ q` | Prefix, strict prefix |
| `ANY` | A demand for the value at a path or below it |
| `*` | STAR. A summary with matching STAR ends copies a suffix. A STAR demand entry also has a specific admission rule. |
| B4, F5 | Backward run 4 and forward run 5 |
| C2, C5 | Select callee starts, then restrict each candidate summary using a matching entry and exit pair |

## 1. Which invariant fails?

The [subsumption guide](../../spec/subsumption-invariant.md#31-the-proof-obligations)
separates local claims from the effect on later runs. The distinction
also matters when both facts have the same kind and layer.

| Observation | Result | Evidence |
| --- | --- | --- |
| Every location claim of the child is a claim of the parent | Holds for this cover | PROVED · `point_cover`, `claim_cover` |
| The point stores the same final row for either order | Holds on the example | PROVED · `Trace.disjoint`, `Trace.loss`, `Witness.same_store_different_sends` |
| Every child start is available from the parent | Fails for a specific class of C2 entries | PROVED · `Starts.classification`, `Starts.provider` |
| The remaining demand lets F5 confirm the same result | Fails in the driver | PROVED on the trace and MEASURED · `Trace.first_break`, `Trace.loss`, §3 |

The [Lean model](../../spec/lean/ApSpec/SubsumptionAcrossRuns.lean)
uses the same `SubsumptionDelay.leafCovers` as the one-run theorem T5.
For one concrete mark, fix the premise, base and DEMAND layer. Both
facts are unprotected RW ANY. For every path length, every source,
target and mark triple claimed at `q` is claimed at `p`. This is the
local reason the point can keep just the parent.

T5 ends at the claims of a call in one run. P8 asks whether omitting
an edge can remove work needed for a later source and exit match.
A strict difference in starts is a warning. A confirmed match that
disappears at completion is a counterexample. Both occur here.

## 2. When can the child add a start?

Fix an ordinary base, one matching concrete mark on both ANY facts,
counted fields within budget and a run after run 2. Use one fixed
entry with path `d` and its effective kind. The entry may have the
same concrete mark or the FLOW mark. Compare the sets of start
identities from each fact.

```text
child adds a start  ⇔  entry is RW ANY or WO ANY
                       and p ⪯ d ≺ q
```

This is an equivalence in the
[C2 position model](../../spec/lean/ApSpec/AnyKindsEmission.lean).
It covers arbitrary field paths. Both actuals have the ANY tail,
so projection of a STAR actual does not apply. This table shows a
concrete RW ANY entry with `p = a.b` and `q = a.b.c.d`.

| Entry path | Start from parent | Start from child | Child adds a start |
| --- | --- | --- | --- |
| `a` | `a.b.*` | `a.b.*` | No |
| `a.b` | `a.b.*` | `a.b.c.*` | Yes |
| `a.b.c` | `a.b.c.*` | `a.b.c.d.*` | Yes |
| `a.b.c.d` | `a.b.c.d.*` | `a.b.c.d.*` | No |

At or above the entry, the added ANY fact selects the entry path.
Below the entry, C2 takes one more field. If both facts are already
below it, the first extra field is the same. A disjoint child has
no start. RO, STAR and EXACT entries give no additional start from
the child in this comparison.

**Several entries.** Compare against all starts supplied by the
parent. For example, take `p = ε`, `q = f` and concrete RW ANY
entries at both paths. The root entry gives the child an extra
`f.*`. The second entry already gives the parent `f.*`.
`Starts.second_entry` checks this case. Even a missing start in
this union may have another provider in the driver.

**Native check.** I called
[`RestrictedInitialPolicy.emitAdmissions`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L95)
on 30,380 cells. All agreed. In 888 cells the child added a start.
The entry was at the parent in 392 cells and strictly between the
paths in 496. Half of the 888 had a concrete entry mark. I also
checked all 98 strict prefix pairs in F5. At an exact actual `q`,
only the STAR entry at `q` passed both `emitAdmissions` and
`canStoreInitial`. The entry at `p` failed both.

```text
paths = all 31 paths over {f, g} of length 0 through 4
for q in paths, p in strictPrefixes(q):
    for d in paths, mark in [T, FLOW]:
        for entry in [EXACT, STAR, RO ANY, WO ANY, RW ANY] at d:
            S(v) = B4.emitAdmissions(entry, v.ANY(T), DEMAND, entryInfo)
            check (S(q) \ S(p) is nonempty) == (entry is RW or WO ANY and p ⪯ d ≺ q)
    check F5 at actual q.EXACT(T) with STAR entries at p and q
```

Use field limit 4 in both isolated policy calls, argument 0,
`StoreFixtures`, empty exclusions and a FULL mark T. These calls
test the policy directly. Some cells need not occur in a live run.
The driver below uses its configured limits.

## 3. A merge of disjoint siblings can change a later cover

The [mark emitter and observer example](bidirectional-sibling-order-trace-20261223/README.md)
includes the recorded facts for every iteration in both modes.

The [driver test](../../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/PassGroupingSiblingOrderTest.kt)
uses two methods and one worker. It starts with no saved state.
The source marks `input.value`. The exit checks `result`. Write
`P` for `wrapped.outer.inner`. The following lines show the forward
moves in their declared order. Each pair of alternatives is a union.

```text
1. wrap copies input to P
2. P       → tmp.right
   P.value → tmp.left
3. tmp.right → result
   tmp.left  → result
```

The exact source reaches the checked value through `P.value` and
`tmp.left`. Only an unrelated field is excluded. F1 and F3 cut
the three-field path. Neither supplies a saved NORMAL result for it.

**Measured B4 order.** The collector performs one merge. At step 3
it groups two sibling leaves with the same mark. Both are present
when step 2 runs. The following trace omits unrelated bases.

| Observation | Direct | Grouped |
| --- | --- | --- |
| Step 3 sends | `right`, then `left` | One tree with both |
| Step 2 receives | `left`, then `right` | Both together |
| Step 2 offers | `P.value`, then `P` | `P`, then `P.value` |
| Step 2 sends | Child and parent | Parent only |
| Final row at step 2 for this mark | Parent | Parent |
| B4 starts in `wrap` | Two | One |
| F5 starts in `wrap` | One | Zero |
| Confirmed result | `result` | Empty |

The [worklist](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/DeltaWorklist.kt#L43)
takes the last queued packet first. With one tree both moves match
in one traversal, in statement order. The
[output store](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockRunState.kt#L591)
sees the parent first and suppresses the child. In the direct run,
the child has already left the point when the parent arrives.

### Why the parent cannot finish the work

The B4 entry is at `ret.outer.inner`. The child selects a STAR
start one field deeper. Reversing the copy in `wrap` produces the
following guidance for F5. The common mark and the unrelated
exclusion are omitted.

| B4 contribution | F5 entry | Paired exit | Admits exact `arg.value` |
| --- | --- | --- | --- |
| Parent | `arg.*` | `ret.outer.inner.*` | No |
| Child | `arg.value.*` | `ret.outer.inner.value.*` | Yes |

The parent describes the required copy. The exact actual lies
inside its region. But after B2, a STAR entry rejects a strict
descendant at C2. C5 also rejects the corresponding start under
that entry. These failures precede the output depth limit. The
[depth example](bidirectional-star-grouping-20261223.md#a-field-limit-can-still-change-the-report)
is a separate issue under experimental admission rules.

The child start is absent in B4 before handoff deduplication.
No later publication scan can find it. The parent and child demand
rows have different premises. Neither row supplies a saved NORMAL
record. The existing [STAR proof](../../spec/lean/ApSpec/StarGrouping.lean)
checks the copy, the entry exemption, both gates and the exit budget.

### Controls

I compared the production driver and the withdrawn collector from
`85a03bf69`. I repeated both with the proposed publication change in
an isolated build. The table was identical with and without that
change. Every cell finished at F5 with `COMPLETE` and `NO_DEMAND_EDGE`.

| Fixture | Direct | Collector |
| --- | --- | --- |
| One stage at step 3, parent move first at step 2 | Confirmed | Empty |
| Separate stages at step 3 | Confirmed | Confirmed |
| One stage, child move first at step 2 | Confirmed | Confirmed |

I also varied the assignment of the sibling fields and both move
orders. The publication prototype was active. Each row below ran
twice, once with the child mapped to the left field and once with
the child mapped to the right field. Both assignments gave the same
outcome. The columns refer to the order in the program.

| First move at step 2 | First field at step 3 | Direct | Grouped |
| --- | --- | --- | --- |
| Child | Field for child | Empty | Confirmed |
| Parent | Field for child | Empty | Empty |
| Child | Field for parent | Confirmed | Confirmed |
| Parent | Field for parent | Confirmed | Empty |

Of eight one-stage inputs, grouping lost two results, gained two
and agreed on four. Each mode confirmed four. Comparing counts alone
would hide every difference. All eight separate-stage controls
agreed. Grouping only in B4 gave the same outcomes as grouping in
all runs.

## 4. Decision and proof limits

A local test for disjoint siblings cannot certify grouping. A
subsequent transfer can map the siblings to nested paths. The
eligibility of that later cover depends on the continuation.

Keep the local claim proof. Require a separate argument for every
use of a cover to suppress propagation. For this class of inputs,
compare the starts available across all effective entries. For a
missing start, establish an alternative that preserves usable entry
and exit pairs, layers, saved records and output precision through
the configured stop. A matching location alone is insufficient.

The next investigation should test whether the retained parent can
serve the exact suffix through the current demand protocol. The
earlier [two-gate experiment](bidirectional-star-grouping-20261223.md#can-the-parent-alone-serve-the-original-example)
changed results even with grouping off. A change to STAR admission,
service keys, depth limits or propagation requires a separate decision.

**Proof limits.** The general classification covers one C2 comparison
for the stated positions. It does not include statics, group marks,
unbounded exclusions or other actual tails. The trace uses fixed
B4 inputs, the observed order and the F5 actual. Lean executes the
selected moves, point admission, C2, handoff and C5. The native driver
establishes reachability, scheduling and completion. No whole-engine
equivalence or frequency estimate follows.

## 5. Reproduction

The unchanged engine passed 94 tests in the
[control suites](../../spec/flow-publication.md#development-order),
including the three new tests. The focused Lean audit passed 54
declarations. The full audit passed 56,210. Both permit only
`propext` and `Quot.sound`.

```sh
(cd spec/lean && lake build && lake env lean subsumption-across-runs-audit.lean && lake env lean audit.lean)
(cd core && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests org.opentaint.dataflow.bidi.PassGroupingSiblingOrderTest)
```

For the negative control, use a temporary copy of the same revision.
Restore only the two collector files in that copy. Repeat the test.
Expect `siblingsInOneStageReachTheChild` to fail. The two controls
should pass. Repeat with the two
[publication edits](../../spec/flow-publication-implementation.md#2-changes-to-the-kotlin-code).

```sh
dir=$(mktemp -d)
git archive HEAD core model | tar -x -C "$dir"
engine=core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine
for file in ConclusionGrouping.kt RunMethodCallServices.kt; do
  git show "85a03bf69:$engine/$file" > "$dir/$engine/$file"
done
(cd "$dir/core" && ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests org.opentaint.dataflow.bidi.PassGroupingSiblingOrderTest)
```
