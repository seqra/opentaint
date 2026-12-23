# Publish new FLOW members after summary compaction

**Proposal for `6545f36fe`, 23 December 2026.** Keep every notification
that the current engine sends. At the end of one publication batch,
append the new FLOW members that the final summary retains and that
the batch missed. Use the existing eligibility check. Keep point
subsumption unchanged and pass grouping off.

The [implementation proposal](flow-publication-implementation.md)
gives the Kotlin edits, refinement proofs and isolated prototype
results. Production integration and native acceptance tests are pending.

## 1. Failure and scope

The [sibling test](../docs/reports/bidirectional-star-grouping-20261223.md#where-the-caller-loses-the-update)
has one premise and two fields. Write `f/U` for field `f` with mark U
excluded. Write `fg/-` for one tree with both fields and no excluded
mark. All three inputs have the same DEMAND layer and RW ANY kind.

| Step | Retained rows | Pending additions so far |
| --- | --- | --- |
| Insert `f/U` | `f/U` | `f/U` |
| Insert `fg/T` | `f/U, fg/T` | `f/U, fg/T` |
| Insert `g/U` before the rebuild | `fg/U, fg/T` | `f/U, fg/T, g/U` |
| Rebuild the equal roots | `fg/-` | `f/U, fg/T, g/U` |
| Filter by the final headers | `fg/-` | Empty |
| Apply this proposal | `fg/-` | `fg/-` |

[FlowBackedSummaries](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/FlowBackedSummaries.kt#L80)
computes a delta before `recompact`. The rebuild intersects the mark
exclusions. [PublicationIndex.addAll](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/PublicationIndex.kt#L16)
correctly removes all three stale additions. It has no packet for the
new header. A registered caller misses both fields. A later lookup
finds them. The grouped driver ends at F5 with no demand and no result.

**Selected change.** Repair the returned data batch of a FLOW-backed
`PublicationIndex`. This includes method summaries and local block
summaries for one exit. Apply the rule in both directions and all runs.
Include both FLOW layers. The driver trace used DEMAND. The
[direct index test](#first-failing-test) reproduces the failure on
DEMAND and NORMAL with grouping off. The existing aligned coverage
test must still accept each extra NORMAL member.

| Observation | Current | Proposed | Invariant |
| --- | --- | --- | --- |
| Eligible FLOW member gains a new header or path | The pre-rebuild delta can miss it | Send it once if the existing batch omits it | Soundness and completeness |
| A valid packet survives while a different one disappears | A nonempty batch can hide the loss | Repair the missing part in every batch | Completeness |
| A different premise changes during a rebuild | The input premise alone labels the immediate deltas | Use each missing member's own premise | Ownership |
| Earlier outputs, including repeated packets | Order and boundaries come from the current engine | Keep the exact sequence as a prefix | Packet order |
| Subscriber present before publication | A later lookup can see more | Cover every newly eligible member for the same match | Live delivery |

### Behavior that must stay unchanged

- Keep validation, canonical FLOW pairs, field transfer, cuts, layers,
  kinds, exclusions, mark projection, coverage, subsumption and the
  contents of each store for the same sequence of offers. A covered
  child absent from the final basis contributes nothing.
- Preserve the existing TAINT, protected, diagonal, REACH, target and
  request paths. Preserve the final filter, including its effect on
  marked rows when FLOW arrives late. Do not repair those classes here.
- Keep C2, C5, premise matching, binding, handoff selection, saved
  records, source and exit rules, grounding support and static writer
  validation unchanged. The experimental STAR grant and the
  [covered-child proposal](order-independent-propagation.md) are excluded.
- Keep subscription registration, candidate and match predicates,
  replay, event scheduling and work accounting unchanged. Keep all
  publication and target postings under the existing index rules.
  No extra state participates in equality, hashing or interning.
- New valid notifications can cause more work, new demand and a
  different report. Each such difference needs a trace back to a
  missing member. Equality of stored rows is a local guarantee for
  identical offers. It does not imply equality of later inputs.

## 2. Reference contract

Fix a run and a single publication index. For a method this fixes the
callee and context. For a block it also fixes the block entry scope and
exit. One batch is exactly one successful `PublicationIndex.addAll`
call. A new call gets a new comparison, even within the same work turn.

A FLOW member is the triple `(premise, header, path)`.

- The premise is the complete interned `InitialAp` in this manager.
  Use identity, including when two premises have the same base and
  path. A FLOW premise is a single initial with a STAR mark.
- The header is the exact [GroupKey](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Conclusions.kt#L82)
  of the `FlowTree`. Keep the kind of fact, layer, output base, field
  exclusion, mark exclusion, tail, protection field and ANY kind.
- The path is the entire output accessor sequence, including an empty
  path. Ignore trie sharing and allocation identity. Require exact
  path and header equality. Prefix coverage does not count.

For a stable state `S` and a premise `k`, define `view(S,k)` by reading
`backed.borrow(k)`. In that iteration order, take each FLOW row `r`,
call `backed.retainedPart(k,r)` in the same state and drop nulls. This
uses [normalization and exact membership](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/FlowBackedSummaries.kt#L123).
On DEMAND FLOW, normalization leaves the row alone. On NORMAL STAR
FLOW it can subtract positions supplied by aligned providers.
Use the same check in both snapshots. A change of eligibility counts
even if the physical root is unchanged. Raw replay still reads
`borrow`. Compare its eligible projection when checking this contract.

Let `A` and `B` be the members of these views immediately before the
first write and after the last rebuild. Let `L` be the complete
current return list after the final filter. Let `F(L)` be its FLOW
members. Use set operations only for the membership tests.

```text
missing = B \ (A ∪ F(L))
result  = L ++ packets(missing)
```

**Soundness.** Every added member is in `B`. Keep the existing
obligation that `F(L) ⊆ B`. Removed or covered rows never justify a
new notification. Do not withdraw a packet from an earlier batch.

**Completeness and uniqueness.** The returned FLOW membership is
`F(L) ∪ (B \ A)`. Every missing member occurs once in the suffix.
A repeated offer with an unchanged view adds no suffix. If a member
leaves and returns within the batch, keep any existing notification.
A member absent at the start of a later batch can become new again.

**Ownership.** Read and subtract only within the same endpoint,
premise and header. A change at an extension belongs to that
extension. Never pair a replacement root with the triggering premise
unless the two keys are identical.

**Packet order.** Preserve every packet in `L` in its existing
position, including interleaved non-FLOW packets. Visit
premises in §3 order. Walk the final view for each key. For each
row take exactly its missing positions, keep its header, and omit
an empty result. Never merge two rows, split a surviving old packet
or rebuild the suffix through an admission store. This rule assumes
one occurrence of each member in the final view. Check this property
in the reference tests.

**Live delivery and replay.** For a fixed subscription and the
same member predicate, a member accepted in `B` was available in
`A` or is in the returned batch. Starting with a complete replay,
this gives coverage after any sequence of completed batches.
Compare observations restricted to the final eligible members.
This law allows earlier observations, queued delivery and duplicate
replay during registration. It does not claim that a callback fires
exactly once or that processing different packet partitions has
identical downstream effects.

### Slow oracle for tests

Read all FLOW keys before the batch, including any key with an empty
eligible view. Snapshot their views. Run the existing insertion and
final filtering once. Enumerate the final keys independently from the
authoritative store. Verify that every final key was present before
or was an input. Inspect the union of the old and input keys. Use the
visit order below followed by all remaining keys in any fixed order.
Those remaining keys must produce no extra rows. For each final row,
test every path against the two exact sets in the formula. Rebuild
the residual packet with the same header. This is the reference for
the ordered result, including the case when `L` is empty.

## 3. Indexed implementation

Keep the comparison inside one call to `PublicationIndex.addAll`.
Use a private read-only adapter to the existing FLOW directory in
`FlowBackedSummaries`. Leave `addAll`, `addPacket`, `recompact` and
the meaning of their return values unchanged for all owners. In
particular, [BlockRunState](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockRunState.kt#L809)
continues to send the same admitted deltas to the publication index.
The contract starts with the batch that reaches this index. It cannot
recover a fact missing from the index's own final state.

### Visit order and snapshots

1. Walk the input list in its existing order before the first write.
   Consider FLOW inputs admitted by the current runtime-domain gate
   with a valid single FLOW initial. Leave the existing validation,
   failures and assertion order in the write loop. This read-only
   pass must never convert an invalid offer into a valid one.
2. For each distinct input premise, visit that premise first, then
   every key from the pre-batch
   [lookupExtensions](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/PathTrie.kt#L68)
   at its base and path, in the returned order. Include equal paths
   with other initial identities. Keep the first visit to each key.
   Maintain separate sets for inputs already queried and keys already
   visited. A key seen as an extension can be an input later. Use an
   ordered list and identity membership. Do not iterate an identity
   hash table to choose the send order.
3. Before any mutation, materialize the eligible FLOW view for each
   visited key. A missing key has an empty view. Retain immutable roots
   and complete keys only for this batch. Finish each borrowed read
   before any store mutation. Never save a sequence or a group object.
4. Execute the current write loop and the current final filter.
   Index the surviving FLOW packets of `L` by premise identity and
   full header for subtraction. Keep the original list intact.
5. Read the eligible final rows under the visited keys. Take the
   difference by exact path. Use the existing
   [FLOW new-part operation](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt#L165)
   to subtract the old and already sent rows. A missing old
   header subtracts nothing. A missing final header emits nothing.
6. Append the packets to `L` and return an immutable list. If the
   suffix is empty, the result must equal the current return list.
   Release the temporary directories and snapshots on every exit.

The following pseudocode uses proposed private helpers. `ordinary`
denotes the existing insertion and final filter, including its current
index maintenance. It runs once.

```text
keys = firstVisits(inputs, oldFlowDirectory)
if keys.isEmpty:
    return ordinary(inputs)

old = snapshotViews(keys)
live = ordinary(inputs)
sent = indexFlowRoots(live)
extra = []

for k in keys:
    for row in view(currentState, k):
        root = row.root
        for prior in concatenate(old[k, row.groupKey], sent[k, row.groupKey]):
            root = minusNode(root, prior)
            if root is null:
                break
        if root is not null:
            extra.add(Publication(k, row.withRoot(root)))

return immutable(live ++ extra)
```

Check cancellation in each walk and subtraction. Do not use
`subtractSubsumed`, a spatial cover test, or a fresh call to
`ConclusionGroup.addAll` to compute this difference. Each can change
membership or headers. Do not retain the old view beyond the call.
No stored key, row, subscription, report identifier or data-class
constructor gains a field.

### Why these keys suffice

The implementation must establish these four conditions. They are
the hypotheses of the indexed proof.

| Condition | Kotlin check |
| --- | --- |
| Directory | Before the batch, every active FLOW premise is in the FLOW directory. Each query returns exactly the active keys at or below that base and path. Compare against `backed.all()` in the test oracle. |
| Local writes | An insertion changes its own FLOW group. The [rebuild](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/FlowBackedSummaries.kt#L38) can replace or remove other FLOW groups only at equal or deeper positions. Concrete and diagonal writes cannot create or change FLOW groups. |
| Local reads | A FLOW view depends on its own group and its same-base prefix providers. [Aligned normalization](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/AlignedFlowRelations.kt#L26) reads these providers. A change to a provider can therefore affect the view of a descendant. |
| New premises | Only an input can create a previously absent FLOW premise. A rebuild iterates existing keys. An eligible row always has a stored premise. |

For a key outside the visit set, no input is its prefix. No input
can be a prefix of one of its providers either. Thus neither the key
nor any provider can change, and the eligible view is unchanged.
Every new key appears explicitly in the input list. The argument
includes removal, reinsertion and several writes at overlapping paths.
An optimization that watches just the input identities fails this test.

If the directory lacks the required coverage, use the full oracle
for the affected comparison until the index contract is established.
A local check on the keys returned by an incomplete lookup cannot
detect an omitted key. Test the invariant independently before using
the indexed path.

### Delivery and lifetime

- [SummaryStorage.publish](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/SummaryStorage.kt#L50)
  computes the entire result and snapshots the recipients under its
  existing lock. Test for an empty batch after appending the suffix.
  Notify once through the existing protocol after releasing the lock.
- [BlockSummaryLinks.publish](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockSummaryLinks.kt#L95)
  queues the result through its existing match and delivery paths.
  Keep a separate index for each exit. A callback can offer a new
  input. Finish the batch before running any callback.
- Verify that each eligible final premise remains discoverable by
  `candidates` and the applicable static lookup. Keep the existing
  target-aware removal rule. If a surviving key lacks a posting,
  record that separate index failure. Sending an extra packet alone
  cannot repair replay.
- Preserve registration before replay, snapshot after insertion,
  caller-side matching at delivery and all existing work reservations.
  Cancellation or failure before return must expose no partial suffix.
  Keep current failure handling for mutations already made. This
  proposal adds no rollback or retry to the engine.

### Cost

Let `N` be the number of distinct old or input FLOW premises, `V` the
number visited, and `E` the total number of extension entries returned
before deduplication. The oracle compares `N` premises. The proposed
version compares `V`. It saves exactly `N − V` comparisons. One
unrelated new premise costs one comparison for any number of old
premises. A root write can visit all premises on its base.

Charge the input scan, path walks, `E` directory entries, normalization
of both views, all subtractions and output handling separately. Hold
only the visited old roots, the visit and input lists, references to
live FLOW packets and the new packets. Overlapping prefixes can make
`E` much larger than `V`. The bound compares two correct designs.
The present engine makes no such comparison. A speedup over it has
not been measured.

## 4. Proof and counterexamples

The model uses [GroupingPublication](lean/ApSpec/GroupingPublication.lean)
for the observed insertion history and [FlowGroupImpl.delta](lean/ApSpec/FlowGroupIncrementalImpl.lean#L80)
for the exact per-header difference. The new comparison is at the
batch boundary. It retains all current notifications, including any
ordinary re-emission after a temporary removal.

| Status | Check | Result |
| --- | --- | --- |
| Proved | [FlowPublication](lean/ApSpec/FlowPublication.lean), `scalar_eq`, `decode`, `ordered`, `once` | Row subtraction equals the scalar specification and preserves path order. A duplicate-free final view gives a duplicate-free suffix. |
| Proved | `mem_missing`, `delivered`, `sound`, `no_extra`, `reference_eq` | Soundness, completeness and packet order for FLOW. The original filter must be sound. A fully served final view requires no extra packet. |
| Proved | `live_replay`, `history` | Live delivery for a stable per-member match and a reader that received the prior eligible members. The observation log exists only in the proof. |
| Proved | [FlowPublicationIndex](lean/ApSpec/FlowPublicationIndex.lean), `provider`, `frame`, `visit_mem`, `order_nd`, `support` | Ownership under the four store conditions. Keys can share positions. A provider of an unvisited key cannot change. |
| Proved | `indexed_eq`, `indexed_delivered`, `comparisons`, `strict`, `one_write` | Ordered FLOW packets equal the oracle. The indexed version makes fewer premise comparisons whenever an old key is unrelated. |
| Checked | [FlowPublicationWitness](lean/ApSpec/FlowPublicationWitness.lean), `siblings`, `splits` | Closing the first batch after zero, one or two offers gives the same repaired membership. On the B4 trace the direct engine keeps two old packets. The grouped engine gains one packet with both leaves. Both send the two final members. |
| Checked | `partial_batch`, `extensions`, `coordinates` | Reject a repair limited to empty batches, a scan of input identities alone, and subtraction by path alone. Check duplicates, old members, removals, changed kinds, exclusions and a subsumed child. |

The extension example supplies abstract boundary states. Only the
sibling history comes from the driver. The model treats complete
headers and exact paths as values. It assumes correct native decoding,
the four store conditions, the existing eligibility filter and
consistent match predicates. It does not prove Kotlin concurrency,
cover correctness, full driver equivalence or grouping safety.
In particular, the [STAR admission and C5 depth cases](../docs/reports/bidirectional-star-grouping-20261223.md#can-the-parent-alone-serve-the-original-example)
remain separate.

Run the constructive checks from `spec/lean`.

```sh
lake build
lake env lean flow-publication-audit.lean
lake env lean audit.lean
```

The focused audit checked 164 declarations. The full audit checked
55,866 declarations. Both allowed only `propext` and `Quot.sound`.

## 5. Native tests and acceptance

### First failing test

Use this body in the test package `org.opentaint.dataflow.bidi` with
the existing [StoreValues](../core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/MethodEdgeStoreTest.kt#L20)
and `StoreFixtures`. Run each combination independently. A split of
zero puts all three offers in the last batch. A split of two puts
only the last offer there.

```kotlin
for (layer in Layer.entries) for (mixed in listOf(false, true)) for (split in 0..2) {
    with(StoreValues(StoreFixtures())) {
        val index = PublicationIndex(m, fixture.ops, flowBacked = true)
        val k = premise(tail = Tail.STAR, mark = MarkSlot.STAR)
        fun packet(mx: MarkSet, vararg fields: Int) = Publication(k, pack(
            *fields.map { flow(p(it), layer, mx = mx) }.toTypedArray()
        ))
        val batch = listOf(packet(marks(u.id), f), packet(marks(t.id), f, g), packet(marks(u.id), g))
        val control = if (mixed) listOf(Publication(m.zero, Reach.NORMAL)) else emptyList()
        index.addAll(batch.take(split))
        val live = index.addAll(control + batch.drop(split))
        val expected = packet(MarkSet.EMPTY, f, g)
        val replay = index.candidates(m.zero, fixture.fact(), ApMode(false, Direction.BACKWARD, 3), false)
            .map { it.first }.filter { it.premise === k }
        assertEquals(listOf(expected), replay)
        assertTrue(index.addAll(batch).isEmpty())
        assertEquals(control + expected, live, "layer=$layer mixed=$mixed split=$split")
    }
}
```

**Measured on `6545f36fe` with grouping off.** I ran these 12 cases in
an isolated test harness. The fixture uses ANY on DEMAND and STAR
on NORMAL. Each lookup returned the expected FLOW packet. Repeating
the three offers returned nothing. In all 12 cases the last live
batch contained only `control`. The six mixed cases disprove a repair
that runs only when the current return list is empty.

I also fed the same batches to a separate `FlowBackedSummaries` in
the harness. For the single FLOW key I used `retainedPart` before
and after each batch, then subtracted old and live roots by header.
Appending the residual gave `control + expected` in all 12 cases.
It preserved the first batch and added nothing on repeat. This checks
the difference on native trees. The
[prototype results](flow-publication-implementation.md#6-prototype-results-and-acceptance)
also cover the indexed comparison and the sibling driver.

### Development order

1. **Reproduce the loss.** Add the test above. Require the final
   assertion to fail before the change. Add a second test with a
   surviving FLOW row under a different key. Check that the existing
   packet is the first result and the missing packet is the second.
2. **Implement the oracle in tests.** Drive two independent indexes
   from the same offers. Compare authoritative rows before and after
   every batch. Check the directory and all eligibility decisions.
   Check the entire ordered packet list against §2. Repeat each batch.
   Include empty input, deleted and reinserted keys, root paths,
   same-position initials with different field exclusions, several
   output bases, multiple headers on one path, FULL and GROUP mark
   exclusions, RO, WO, RW, STAR and MUST. Generate orders and splits
   of two and three siblings. Include a parent and covered child in
   both orders. Require no new packet for the retired child.
3. **Implement the indexed comparison.** Check the exact same-key
   difference across partially shared roots and an old header that
   gains only one path. Include a NORMAL prefix provider that removes
   an aligned leaf, a surviving unrelated leaf and a DEMAND row at
   the same path. Test simultaneous changes at several premises.
   Compare all candidate postings, target-only keys, concrete residuals,
   diagonal rows and protection masks. Ensure all new packets have
   canonical shapes, and equality and hash tests still pass.
4. **Exercise live subscribers.** Extend `SummaryStorageProtocolTest`
   and `BlockSummaryLinksTest`. Register before, during and after the
   batch. Queue replay and delivery in both orders. Hold the same
   actual input and match rule fixed. Compare the eligible matched
   members after draining, including a static lookup, two exits and a
   reentrant local offer. Test cancellation during the snapshot, the
   difference and delivery. Require no partial returned list, retained
   scratch data, duplicate reservation or lost work.
5. **Check the driver.** Run `PassGroupingSiblingTest` on the direct
   engine and with the withdrawn collector in an isolated test build.
   Both stage layouts must confirm `output` and end at F5 with
   `NO_DEMAND_EDGE`. Check the B4 caller notification and F5 source
   admission. Keep `PassGroupingReportTest` as a separate STAR control.
   This fix does not require the grouped STAR case to pass.
6. **Measure before rollout.** Compare current, oracle and indexed
   results on identical batches. Count input and extension visits,
   distinct keys, rows examined, subtractions, missing members and
   extra packets. Measure temporary memory, lock time, run time and
   handoff size. Follow the [existing measurement controls](../docs/design/bidirectional-next-iteration-tree-20261222.md#measurement-controls)
   for the implementation iteration. Check reports and trace new work
   to the repaired notifications before considering a performance claim.

The following control suites passed 91 tests on the unchanged engine.
Add the first failing test to `PublicationFinalBasisTest`. Run these
suites from `core` after each implementation step.

```sh
./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests 'org.opentaint.dataflow.bidi.PublicationFinalBasisTest' \
  --tests 'org.opentaint.dataflow.bidi.SummaryStorageProtocolTest' \
  --tests 'org.opentaint.dataflow.bidi.BlockSummaryLinksTest' \
  --tests 'org.opentaint.dataflow.bidi.FlowBacked*Test' \
  --tests 'org.opentaint.dataflow.bidi.PassGrouping*Test'
```
