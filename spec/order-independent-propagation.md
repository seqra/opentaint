# Order-independent propagation of backward demand

**Deferred on 23 December 2026.** Keep the current subsumption rule.
The [follow-up investigation](../docs/reports/bidirectional-star-grouping-20261223.md)
recovers the five-run result using the parent alone in an experiment.
It also gives a counterexample with two siblings. Sending a covered
child cannot fix that case. No production change is selected here.

**Original proposal for `5370bc25d`, 22 December 2026.** Keep the compact
tree for storage. Send every explicitly
offered path and mark in §2 to the successors, even if an ancestor
already covers it. Remember which members the point has sent. Keep
each ordinary delta. Never expand a parent to possible descendants.

## 1. Why the order of delivery matters

The [five-run test](../docs/reports/bidirectional-grouping-safety-20261222.md#one-merge-changes-the-final-report)
uses `p = outer.inner` and `v = value`. F1 and F3 cut a three-field
return at limits one and two. B4 has limit three. Two reversed moves
offer `wrapped.p.v.ANY` (child) and `wrapped.p.ANY` (parent) for the
same mark. They have the same ZERO premise and DEMAND layer.

[TaintGroup.addAll](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L365)
compacts the tree before it computes the fresh part. The final tree
contains the parent in all three cases. A child already on the
worklist remains there. A child that first arrives with or after the
parent never reaches the worklist.

| B4 input | Current sends | Proposed sends | Current F5 exact result | Proposed F5 exact result |
| --- | --- | --- | --- | --- |
| Child, then parent | Child, parent | Child, parent | Yes | Yes |
| Parent, then child | Parent | Parent, child | No | Yes |
| Both in one packet | Parent | Parent, child | No | Yes |
| Parent alone | Parent | Parent | No | No |

The [Lean model](lean/ApSpec/PointDeliveryWitness.lean)
computes the proposed results from the B4 input pair and F5 actual.
Section 7 specifies the native driver test.
The order in the table is the order of sends. The worklist can
consume them in a different order.

The two B4 return starts give two different pairs for F5. Here `*`
means STAR. Only the parent entry excludes `unrelated`.

| B4 return start | F5 entry | F5 exit | Admits exact `arg.v` |
| --- | --- | --- | --- |
| `ret.p.v.*` | `arg.v.*` | `ret.p.v.*` | Yes |
| `ret.p.*` | `arg.* /{unrelated}` | `ret.p.*` | No |

After B2, [C2](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L30)
rejects an exact child strictly below a STAR entry. The child entry
admits the input at its own path. It lets `wrap` return an exact NORMAL
value that the child move copies to `result`.

Matching starts alone would also be insufficient. For the same entry
`arg.ANY` and exact actual `arg`, a root STAR exit allows one field.
The exit `ret.f.*` allows two. On the same raw `ret.f.g`, C5 returns
`ret.f.WO-ANY` on DEMAND in the first case and keeps the exact NORMAL
value in the second (`Witness.budget`). A coverage check at the point
cannot substitute for these two consumer checks.

## 2. Scope and invariants

Select a member only when **all** conditions hold.

- The run is restricted, backward and at least B4. The method has no
  loop blocks (`binding == null` and `rootRouting == null`).
- It is an ordinary nonterminal output through `BlockRunState.completeOutput`.
  Include outputs of statements, calls and unchanged inputs. Use
  the result after the existing validation, field limits and split by
  `membershipPackets`, before admission to the completed output store.
- The original premise is the single canonical ZERO. The data is
  TAINT on `AccessPathBase.LocalVar`, DEMAND, unprotected, with
  `Tail.ANY`, `AnyKind.RW` and empty exclusions. Select each nonzero
  concrete mark in `TaintLeaves.any`. Preserve its ID. Ignore the
  `exact` slot, including at a node with both slots.

This scope includes the two moves in §1. It isolates the first
observed loss from B2 carry, nonzero identity storage and the separate
[loop completion store](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/MethodBlockRuntime.kt#L94).
A point in a method with loops remains outside this proposal, even
if the point is in the root block.

Fix the run instance and direction, method and context, block scope,
point directory and index, complete original premise, base, layer,
protection, tail, kind and exclusions. These values identify one
history. Within it, equality means the **entire accessor sequence and
mark ID**. Include the empty path. A strict prefix, an admitting
exclusion, a related mark or a shared tree node does not give equality.
Different producers at the same completed output share this history.
Separate points and run instances never share it.

| Invariant | Current | Proposed | Proof or check |
| --- | --- | --- | --- |
| D1. Delivery | Only the canonical fresh part leaves the point. | Also send previously unsent selected members of the offer. | `history_step`, `support`, `exact_delivery` |
| D2. Order and packing | Equal offered members can give different sends. | Under the selection condition in §3, the same members reach each destination in any order or split. | `repartition`, `Store.delivered`, `routed` |
| D3. Repetition | The visible store controls suppression. | Suppress repeated supplements, including after retirement. Keep every ordinary delta. | `extra_once`, `retire_correct`, `sparse_eq` |
| D4. Consumers | A missing child can change a later start, link, exit or layer. | Existing consumers see the additional data through their ordinary inputs. | `through_point`, `Witness.rows`, `Witness.result_regression`, §7 |

D1 is the selected change to semantics. D2–D4 specify its guarantees
and limits. The compact store, its canonical deltas and their order
for the **same input trace** must stay identical. Additional inputs
can change later stores, demand, targets and reports. Compare these
changes with the reference in §3. Do not preserve a result by sorting
the children first. A parent can arrive in an earlier work item.

## 3. Reference algorithm

At one key, let `A` be the selected members of this offer. Let `V` and
`V'` be the selected members visible before and after the current
store call. Let `D` be the complete ordered list of ordinary deltas,
including all other headers. Its selected members are `F`. Require
`F = V' \ V` at this boundary. Check this equation for each membership
packet using the existing same-header comparison and exact trie
difference. A ZERO premise uses full rows and has no implicit identity
to restore.

Start with an empty store and empty history `S`. Use finite sets for
the following equations. The backslash removes equal members only.

```text
D = existing admission of the original packet
F = selected members of D
E = A \ (S ∪ F)
S' = S ∪ F ∪ A
send D in its original order
send each member of E as a singleton in offer traversal order
```

Commit `S'` with the obligation to complete both sends (§5). Each
singleton keeps its ANY tail and all other annotations. Equality on
paths never converts ANY to EXACT. An empty `D` can still require
a send. If `A` is empty, the store can still generate `F`, for example
by joining RO and WO. Never use `S` to filter `D`, even if the same
member becomes visible again.

**D1.** After every finite prefix, the union of selected members sent
is exactly the union of all `A` and all `F` in that prefix. An extra
member has an explicit offer. A child that nobody offered cannot
appear as an extra. Each member can occur in `E` at most once per key.

**D2.** If each step satisfies `V' ⊆ V ∪ A` (`Selects`), then all
selected members sent are exactly the union of the offers. This holds
for a single RW-ANY header with only ANY marks, where merge combines
positions and compaction only removes them. Permutation, duplicates
and packing preserve this union. There is no requirement that two
traces have the same sequence of work items.

For mixed headers, D1 still applies. Equality of the unions of `A ∪ F`
is sufficient for equal sent membership. Equal raw RW offers alone
cannot establish that condition when other kinds generate RW facts.
Observe every update to this projection, including updates from other
kinds. A proof for the homogeneous case gives no permission to group
mixed inputs.

## 4. Smaller history

Reuse the visible tree. Store only `R = S \ V`, the members that
were sent but are no longer visible. Initially `R` is empty.

```text
E = (A \ V') \ (V ∪ R)
retired = V \ V'
R' = (R ∪ retired ∪ E) \ V'
```

Every new visible member already has an ordinary send. Every old
visible member already had one. Thus this `E` is the same ordered
list as in §3. After the update, `V' ∪ R' = S'` and `V' ∩ R' = ∅`.
The two algorithms give identical ordinary and extra lists on the
same trace, including a trace with generated members.

**Why retirement matters.** Offer child, parent, child. The first
child leaves in an ordinary delta. The parent replaces it without an
extra send. Remembering only suppressed offers loses the first child
from history. It sends the last child again. Move the retired child
to `R` on the second step (`Witness.retirement`).

**Cost.** For `n` distinct visible siblings in one packet, a separate
full index retains `n` entries. The smaller index retains zero.
These counts exclude the common point tree and temporary data.
With a covering parent and `n` distinct hidden children the smaller
index still needs `n` entries. For `u` distinct selected offers and
`d` fixed destination occurrences, at most `u × d` extra member
deliveries can occur per key. This bound excludes later work those
inputs cause. There is no speed or heap estimate for Kotlin yet.

## 5. Kotlin implementation boundary

Paths below are relative to the [dataflow package](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi).

1. Add a private delivery path at [`completeOutput`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockRunState.kt#L591).
   Keep the validation in `emitAfter`, `emitUnchanged`, `admitOutputs`
   and `ScopedEdgeStore`. Leave `completeMethodBoundary` and the
   boundary uses of `admitOutputs` unchanged.
2. First implement §3 with a private history in the owning block
   state. Observe the [membership split and admission](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/MethodEdges.kt#L86)
   once. Take `A` from the validated plain part, before compaction.
   A partial mask has a separate protected part. Preserve it in `D`.
   Do not send an invalid input or admit a packet twice. Finish all
   parts of the original store call before any fan-out. Keep the
   original packets of `D` together and in order, then send `E`.
3. For §4, expose the old and new selected roots to this owner only.
   Use immutable snapshots at the same store step. Use exact mark
   difference (`minusNode` on the selected projection), never
   prefix subtraction. Preserve the older root until retirement is
   complete. Check updates with empty `A` or empty `D`. Use the same
   trie order as the reference. Allocate a history entry only for a
   nonempty `R` and remove it when `R` becomes empty. Keep the index
   until the point store is released. Do not evict it under pressure.
4. Reserve the complete fan-out before a repeated offer can observe
   the updated history. Use the current actor and Work reservation.
   Route ordinary and extra packets through the same
   `forEachSuccessor → deliverAt → enqueueInput` calls. Keep all
   existing target filters and calls to `requestWork`. Never feed an
   extra back into its own admission step. At a yield each required
   delivery must be complete or pending. Preserve the current LIFO
   policy. Keep cancellation checks. A cancelled run cannot commit
   a partial history as a completed run. Clear the index with
   `edgeStore` on release, including error paths.

### Behavior that must stay unchanged

- Keep field transfer, aliases, moves, exclusions, mark matching,
  cleaners, premise matching, cut budgets, kind joins, protection,
  layers and canonicalization. Preserve every input and slot outside
  §2 on its current route. This includes FLOW, REACH, explicit ZERO
  control, nonzero and multiple premises, static data, NORMAL,
  protected facts and exact marks. Keep F1 batching and B2 carry.
- Keep C2, PJ links, subscriptions, saved reads and cover replay,
  targets, summaries, C5, publication, loop completion and handoff
  rules. Do not add a second route to demand. A handoff row must
  still come from the normal derivation.
- Keep sources, sink seeds, captures, ND joins, rule contributors,
  report keys, multiplicity and provisional status rules. Add no
  grounding support or field-sensitive writer validation.
- Keep equality and hashing of `Facts`, premises, work items, compiled
  forms, edges, stages, `PlanFact`, `CallerRef`, subscriptions, rows
  and reports. Keep counters, state and diagnostic IDs outside these
  objects. Use structural path equality within the owning manager.
  Array identity, hash equality alone and a grouping key are unsafe.

## 6. Proof coverage

| Lean module | What it checks |
| --- | --- |
| [PointDelivery](lean/ApSpec/PointDelivery.lean) | `history_step` and `support` prove D1. `exact_delivery` and `repartition` prove D2. `same_extra`, `retire_correct` and `sparse_eq` prove D3 by induction over arbitrary finite traces. `work_bound` and `sibling_space` give the two cost results. |
| [PointDeliveryStore](lean/ApSpec/PointDeliveryStore.lean) | `Store.update_subset` proves the selection condition for the position projection of [FocusedTaintGroup.K](lean/ApSpec/FocusedTaintGroup.lean). `Store.delivered` applies it to arbitrary packets. `routed` and `complete_one` check the accounting of done and pending members. `through_point` connects [typed collection](lean/ApSpec/TreeImplementation.lean) to a fixed restricted call, including starts, links, subscriptions and saved and live effects. |
| [PointDeliveryWitness](lean/ApSpec/PointDeliveryWitness.lean) | Runs the old focused admission and both new orders. Checks the packed input, replay, two marks at one path, siblings, parent alone, generated deltas, the reversed moves, B4 C2 and C5, handoff construction, F5 admission, forward transfer and exact result. Checks the independent C5 budget example. |

The focused example uses four steps of fuel per store call. Its
`K` model includes equal-header merging and compaction. It omits
cross-kind synthesis. `Store.delivered` holds for every fuel bound.
`Store.fresh_projection` proves that the old fresh operation gives
`V' \ V` for one RW-ANY header, including an empty old or new row
and a change of slot. Check this equation against the native store
when other headers or protection classes share the input.

The call proof fixes one context, a leafwise decoder and one demand
and row snapshot. The routing proof assumes that completed and pending
work account for the fan-out. Test this obligation in the scheduler.
The witness starts with `ret.p.ANY → arg.v.EXACT` in B4 and the
marked exact `arg.v` in F5. It observes the exact NORMAL value before
the exit rule. The native test must establish these inputs from an
empty driver, the final report and termination. These proofs do not
cover arbitrary changes to upstream offers, feedback through other
stores, or whole-program convergence.

Run the constructive checks from the repository root.

```sh
cd spec/lean
lake build
lake env lean order-independent-propagation-audit.lean
lake env lean audit.lean
```

Both audits allow only `propext` and `Quot.sound` in transitive
dependencies. All examples use executable definitions.

## 7. Implementation and acceptance tests

1. **Reproduce the loss first.** Extend [PassGroupingReportTest](../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/PassGroupingReportTest.kt).
   Run the same two edges in both orders in one stage and in two
   stages. Also inject one real two-member packet at the point.
   A single stage alone does not ensure packing. Before the fix,
   observe the failure in the parent-first and packed cases. Keep
   the child-first case green. Record the selected key, raw members,
   visible roots, deltas and successor inputs. Verify the scope
   predicate on the failing trace before changing delivery.
2. **Implement the reference.** Require the sends in §1. Check both
   B4 starts and both complete handoff pairs, including the exclusion.
   From an empty driver require the F5 exact NORMAL path, one
   confirmed `result`, no provisional entry, no residual demand and
   normal completion. Require no child or exact result for a parent
   alone. Compare C2 and C5 separately. Run the existing test from
   `core` with the following command.

   ```sh
   ./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
     --tests 'org.opentaint.dataflow.bidi.PassGroupingReportTest'
   ```

3. **Compare the smaller index with the reference.** Enumerate orders
   and packet splits for root, child and sibling, two marks, identical
   duplicates, and child–parent–child. Include empty deltas, identity
   outputs, two destinations, partial masks, co-located exact and ANY
   marks, RO plus WO, and a later ordinary re-emission. At each step
   check `F = V' \ V`, ordinary packet order, extra singleton order,
   `S = V ∪ R`, disjointness and pending work per destination. Test
   independent keys, equal paths built separately, reset, cancellation,
   one-item work quanta and multiple workers. Compare excluded cases
   with the unchanged engine. Include the separate FLOW sibling case
   with different exclusions. It remains outside this fix.
4. **Measure before rollout.** Replay identical inputs with the current
   engine, the full history and the smaller index. Use the existing
   [measurement controls](../docs/design/bidirectional-next-iteration-tree-20261222.md#measurement-controls).
   First check whether the B6 point from the
   [earlier replay](../docs/reports/bidirectional-grouping-safety-20261222.md#which-rows-still-have-a-provider-in-stirling-pdf)
   is in scope. Compare the offered parent, `bytes` and sibling, then
   compare starts, subscriptions, C5 answers, summaries, targets,
   source seeds, subsequent handoffs and report identities with
   multiplicity. Trace each change from the old engine to an added
   send. Do not assume a fixed number of recovered project rows.
   The two corrected implementations must agree for a fixed trace.
   Treat any new change to field transfer, premise matching, layers
   or report rules as a separate proposal.
5. Record raw and distinct selected members, ordinary and extra sends,
   retirements, peak history size, queue depth, steps, worker CPU,
   GC, elapsed time per run, peak memory, last complete run and
   timeout or memory stops. Compare like stopping points. Keep the
   configured budgets. The [earlier B6 control](../docs/reports/bidirectional-tree-invariance-20261222.md#stirling-pdf-replay)
   had 6,093,636 TAINT offers and 1,836,809 fresh deltas in one
   method. These are counts for all its TAINT traffic. Measure the
   selected subset separately.

Stop rollout on an unexplained difference, a missing obligation or a
resource regression. Reduce the first difference to a finite trace.
Add it to the model and the failing tests before revising the design.
Keep loop blocks, other headers and any proposal to restore pass
grouping as separate decisions. The next comparison for grouping must
use the corrected direct engine and include all downstream observers.
