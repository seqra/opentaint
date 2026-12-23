# Implementation proposal for FLOW publication after compaction

**23 December 2026 · Base `bb63f83d8` · Proposed.** Implement the
[publication contract](flow-publication.md) in `PublicationIndex.addAll`.
Keep the current result. Append only the new eligible FLOW paths that
the result missed. An isolated prototype restored the sibling result.
The grouped STAR case still fails. Keep pass grouping off.
The production engine is unchanged.

## 1. Failure and scope

A summary insertion computes a delta. A later rebuild can replace
several rows with one row under a new header. The final filter
correctly removes the obsolete deltas. It cannot supply the new row.
A registered caller can then miss a row that a later lookup finds.

Write `fg/T` for one tree with sibling fields `f` and `g` and mark T
excluded. A dash means no mark exclusion. Fix a single FLOW premise.

| Offers in one call | Final row | Current packets | Proposed packets |
| --- | --- | --- | --- |
| `f/U, fg/T, g/U` | `fg/-` | Empty | `fg/-` |
| `h/-, f/T, fg/U, g/T` | `fgh/-` | `h/-` | `h/-, fg/-` |
| `f/T, fg/U, g/T` after a prior call sent `h/-` | `fgh/-` | Empty | `fg/-` |

The second case rules out a repair limited to empty batches.
The third case rules out sending the entire final row.

Use one comparison per successful call. Apply it to method summaries
and to each block exit separately. Include both directions, every run
and both FLOW layers. For a stable store, read `borrow(k)` in order.
For each FLOW row, call `retainedPart(k, row)` and skip null results.
This is the eligible view. A NORMAL STAR provider can remove paths
from that view. Apply this check on both sides of the write loop.

```text
member = (interned InitialAp identity, complete GroupKey, exact output path)
A      = eligible members before the first write
B      = eligible members after the last rebuild
L      = existing list after the final filter, including all fact classes
extra  = B \ (A ∪ FLOW(L))
return L ++ packets(extra)
```

Include the empty path. Compare all `GroupKey` fields by value.
Keep the fact kind, layer, output base, field and mark exclusions,
tail, protection and ANY kind. A prefix alone cannot cancel a path.
Emit at most one packet per final row. Keep its premise and header.

| Change | Current behavior | Proposed behavior | Invariant and proof in §4 |
| --- | --- | --- | --- |
| Select affected keys | Immediate deltas carry the input key | Compare the input and its old extensions | Ownership and locality, P1–P2 |
| Select paths | The filter can discard every delta for a replacement | Remove old and already sent paths from each eligible row | Exact difference, P3–P4 |
| Return packets | A live reader can miss a newly eligible member | Keep the entire list as a prefix and append the residual packets | Order and delivery, P5 |

Keep admission, coverage, subsumption, transfer, cuts, matching, C2,
C5, mark projection, layers, handoff and source and exit rules unchanged.
Keep the STAR policy, grounding support and static writer validation.
Keep TAINT, protected, diagonal, REACH, request and target behavior.
Do not add metadata to any fact, key, report or compiler object.
Keep equality, hashing and interning unchanged.

For identical offers, the stores and their postings must stay equal.
New deliveries can change later offers, demand and reports. Trace each
such change to a new packet. This repair cannot recover an input that
never reached the index or a covered child absent from its final view.

## 2. Changes to the Kotlin code

Paths start at the [dataflow package](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi).
Only two production files need edits.

In [`store/FlowBackedSummaries.kt`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/FlowBackedSummaries.kt#L14),
expose a read-only query on the existing FLOW directory. Use it only
on the publication store with `replaceCovered = true`. The query returns
a separate list. Do not expose the trie or store the list on the owner.

```kotlin
internal fun flowExtensions(p: InitialAp) =
    flowIndex.lookupExtensions(p.base, p.pathData)
```

In [`engine/PublicationIndex.kt`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/PublicationIndex.kt#L16),
import `java.util.IdentityHashMap`. Make these edits in `addAll`.
The comment stands for the entire current loop. Keep the validation
order, failure paths, index updates and each call to the store.

```kotlin
ap.cancellation.checkpoint()
val batch = backed?.let { FlowPublicationBatch.prepare(ap, it, pubs) }
val out = ArrayList<Publication>()
// Keep the existing for (pub in pubs) loop here.
val current = out.mapNotNullTo(ArrayList<Publication>()) { pub ->
    val retained = checkNotNull(backed).retainedPart(pub.premise, pub.conclusion)
    retained?.let { Publication(pub.premise, it) }
}
batch?.complete(current)
return Collections.unmodifiableList(current)
```

Add this private class in the same file. The input scan reads the
runtime gate. It does not admit a packet. Keep the gate in the original
loop. A target-only index skips preparation. A batch without a valid
FLOW input allocates no comparison tables.

```kotlin
private class FlowPublicationBatch(
    private val ap: ApManager,
    private val store: FlowBackedSummaries
) {
    private val queried = Collections.newSetFromMap(IdentityHashMap<InitialAp, Boolean>())
    private val order = ArrayList<InitialAp>()
    private val roots = IdentityHashMap<InitialAp, MutableMap<GroupKey, MutableList<FlowNode>>>()

    private fun visit(k: InitialAp) {
        ap.cancellation.checkpoint()
        if (roots.containsKey(k)) return
        order += k
        roots[k] = HashMap()
    }

    private fun remember(k: InitialAp, row: FlowTree) {
        roots[k]?.getOrPut(row.groupKey) { ArrayList() }?.add(row.root)
    }

    private fun view(k: InitialAp, consume: (FlowTree) -> Unit) {
        ap.cancellation.checkpoint()
        for (row in store.borrow(k)) {
            ap.cancellation.checkpoint()
            if (row !is FlowTree) continue
            val retained = store.retainedPart(k, row) ?: continue
            consume(retained as FlowTree)
        }
    }

    companion object {
        fun prepare(ap: ApManager, store: FlowBackedSummaries,
                    pubs: List<Publication>): FlowPublicationBatch? {
            var batch: FlowPublicationBatch? = null
            for (p in pubs) {
                ap.cancellation.checkpoint()
                if (p.conclusion !is FlowTree) continue
                val k = p.premise as? InitialAp ?: continue
                if (!k.isFlow || !RuntimeDataDomain.packet(k, p.conclusion)) continue
                val b = batch ?: FlowPublicationBatch(ap, store).also { batch = it }
                if (!b.queried.add(k)) continue
                b.visit(k)
                for (q in store.flowExtensions(k)) b.visit(q)
            }
            val b = batch ?: return null
            for (k in b.order) b.view(k) { b.remember(k, it) }
            return b
        }
    }

    fun complete(current: MutableList<Publication>) {
        for (p in current) {
            ap.cancellation.checkpoint()
            val row = p.conclusion as? FlowTree ?: continue
            remember(p.premise as InitialAp, row)
        }
        for (k in order) view(k) { row ->
            var rest = row.root
            for (prior in roots.getValue(k)[row.groupKey].orEmpty()) {
                ap.cancellation.checkpoint()
                rest = FlowAlgebra.minusNode(rest, prior, ap.cancellation) ?: return@view
            }
            current += Publication(k, if (rest === row.root) row else row.withRoot(rest))
        }
    }
}
```

## 3. Order, ownership and lifetime

- Query each distinct input once. Visit the input, then its pre-batch
  extensions in directory order. Include all identities at an equal
  base and path. A key can first occur as an extension and later as an
  input. Use `queried` for the queries and `roots` for first visits.
  Only `order` determines the order of the extra packets.
- Finish all old reads before the first write. Keep immutable roots.
  Never save a borrowed sequence or a group. Record each live FLOW
  root before appending anything. Two packets can have the same header.
  Overwriting the first root can send its paths again.
- Use [`minusNode`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/TrieOps.kt#L342)
  for exact subtraction. Stop at null. Continue with the next row.
  Never submit the residual to admission. A new compaction could
  change its header or remove a required path.
- Keep the entire batch and the subscriber snapshot under the current
  `SummaryStorage.publish` lock. Check for an empty result after the
  append. Notify through the current protocol outside the lock.
  Let `BlockSummaryLinks.publish` queue the completed result for its
  exit. Finish this comparison before any reentrant callback.
- Keep registration before replay, raw replay, matching, target-aware
  removal and work reservations unchanged. Leave `BlockRunState` and
  all other users of `FlowBackedSummaries.addAll` unchanged.
- The batch is local to the call. A failure returns no partial list.
  Keep existing handling of completed mutations. Add no rollback,
  callbacks, persistent cache or retry.

## 4. Proof obligations

The Lean model uses a token for the full initial identity. A path is
a list of accessor labels. Each immutable FLOW trie has distinct
child labels and a nonempty subtree at each node. A shared node
contributes once per path. The row id is a proof label only.

| ID | Constructive proof | Result |
| --- | --- | --- |
| P1 | [Owner](lean/ApSpec/FlowPublicationOwner.lean) · `maintained`, `directory`, `birth`, `local_read`, `visible` | Posting the input and retiring empty keys preserves directory membership. Only the input can create a group. Reading an eligible row requires an active key and uses only its prefix groups. |
| P2 | [Collect](lean/ApSpec/FlowPublicationCollect.lean) · `skip_repeated`, `plan_eq`, `query_count` | Querying each input once gives the exact first-visit order. |
| P3 | [Trie](lean/ApSpec/FlowPublicationTrie.lean) · `minus_eq`, `reduce_eq`, `identical`, `good_reduce`, `null_iff` | Subtracting successive roots keeps exactly the surviving paths in order. The result is valid. Null means no paths remain. |
| P4 | [Impl](lean/ApSpec/FlowPublicationImpl.lean) · `prepare_mem`, `emit_eq`, `rows_eq` | For each visited key and header the table contains exactly the old and live paths. Each residual packet equals the scalar path filter. |
| P5 | [Impl](lean/ApSpec/FlowPublicationImpl.lean) · `implementation_eq`, `projection` and [Owner](lean/ApSpec/FlowPublicationOwner.lean) · `ordered_batch`, `delivered_batch` | The ordered mixed list equals the full scan. For each member of `B`, the result contains it exactly when it occurs in `L` or is absent from `A`. |

The owner allows arbitrary replacements at the input and its active
extensions. The check on a borrowed row can read all same-base prefix
groups, including its own. By prefix transitivity, a write that misses
a key also misses every provider of that key. The
[index proof](lean/ApSpec/FlowPublicationIndex.lean) then excludes
unvisited keys. A newly active key must be an input.

Use the [publication proofs](lean/ApSpec/FlowPublication.lean)
`sound`, `once`, `live_replay` and `history`. Require `FLOW(L) ⊆ B`
and unique members in each final view. For an initially complete
reader with the same per-member match, prior observations plus the
returned list cover the final eligible matches. Replay during
registration can repeat a member. This guarantee concerns coverage.
It leaves callback counts and downstream grouping equivalence open.

**Native checks.** Lean models the store interface. It does not verify
JVM code, interning, trie sharing, locking or cancellation. Check each
link to that interface in tests.

| Kotlin operation | Required observation |
| --- | --- |
| `addPacket`, `recompact` | Only an input or its active extensions can change FLOW rows. Concrete and diagonal writes leave those rows intact. |
| `flowExtensions` | Compare with every active FLOW key from `all()` at the same base and an equal or deeper matching path. Include keys with no eligible row. |
| `retainedPart` | Use the same exact membership and aligned coverage checks in both views. Check final uniqueness and membership of every retained notification. |
| `minusNode`, `withRoot` | Check against decoded paths. Keep the full header, canonical form, premise and row order. |
| `candidates`, `staticCandidates` | Check the applicable replay postings separately. A new notification cannot fix a missing posting. |

If a directory check fails, use the full comparison until the
directory meets its contract. A query cannot detect a missing key
by examining only the entries it returned.

Run from `spec/lean`. The implementation audit checked 290 declarations.
The publication audit checked 164. The full audit checked 56,156.
All passed with only `propext` and `Quot.sound` permitted.

```sh
lake build
lake env lean flow-publication-implementation-audit.lean
lake env lean flow-publication-audit.lean
lake env lean audit.lean
```

## 5. Test first

Start with the [12 sibling cases](flow-publication.md#first-failing-test).
Add the following NORMAL STAR test to `PublicationFinalBasisTest`.
One variant uses a different identity at the same position. The
other uses a strict prefix. Each provider covers only `g` in the old rows. The
remaining `f/T` and `f/U` compact to `f/-`. The current result has
only the provider. Keep that packet first and send `f/-` under `child`.

```kotlin
with(StoreValues(StoreFixtures())) {
    val child = premise(p(g), Tail.STAR, MarkSlot.STAR, ex(h))
    val peer = premise(p(g), Tail.STAR, MarkSlot.STAR)
    val parent = premise(p(), Tail.STAR, MarkSlot.STAR)
    fun packet(k: InitialAp, mx: MarkSet, vararg paths: List<Int>) =
        Publication(k, pack(*paths.map { flow(it, Layer.NORMAL, mx = mx) }.toTypedArray()))

    val start = listOf(packet(child, marks(t.id), p(f)),
                       packet(child, marks(u.id), p(f), p(g)))
    for (provider in listOf(packet(peer, marks(), p(g)), packet(parent, marks(), p()))) {
        val index = PublicationIndex(m, fixture.ops, flowBacked = true)
        assertEquals(start, index.addAll(start))
        val expected = listOf(provider, packet(child, marks(), p(f)))
        assertEquals(expected, index.addAll(listOf(provider)))
    }
}
```

Also test both `h/-` cases in §1. The
[executable examples](lean/ApSpec/FlowPublicationExamples.lean)
check these boundary states, a lookup that omits the child, and
two live packets with one header and intervening non-FLOW events.

### Independent comparison

Use two indexes with the same offers. Keep the old implementation in
the test reference. Read both authoritative stores through a test
adapter. Preserve packet order and boundaries when decoding. Use sets
only for the membership checks.

```text
oldKeys = activeFlowKeys(reference.all())
checkDirectory(oldKeys)
A = members(eligibleRows(reference, oldKeys))
visits = firstVisits(inputs, reference.directory)
L = reference.addAll(inputs)
actual = proposed.addAll(inputs)
finalKeys = activeFlowKeys(reference.all())
check finalKeys ⊆ oldKeys ∪ flowInputKeys(inputs)
checkDirectory(finalKeys)
check equal rows in both stores, in order within each key
rows = eligibleRows(reference, visits ++ remaining(oldKeys, visits))
check unique members(rows) and FLOW(L) ⊆ members(rows)
expected = copy(L)
for (key, header, paths) in rows:
    keep = [p for p in paths if (key, header, p) ∉ A ∪ FLOW(L)]
    if keep is not empty:
        check key in visits
        expected.append(packet(key, header, keep))
check actual == expected
```

Compute the expected directory membership from bases and path lists.
Use the checked directory order for the visits. Enumerate the final
keys from `all()` independently. The reference must never call the
proposed table, collection helper or trie subtraction for its difference.

## 6. Prototype results and acceptance

I compiled copies of the two Kotlin files with the changes in §2.
I loaded those classes first on the test classpath. For the grouped
control I also loaded the withdrawn collector from `85a03bf69`.
All inputs were synthetic. No production file changed.

| Check | Current | Isolated prototype |
| --- | --- | --- |
| Both layers × three splits × with or without REACH | All 12 miss the new FLOW packet | All 12 match replay for FLOW, preserve REACH and add nothing on repeat |
| Two provider cases in §5 | Only the provider | Provider followed by `child` with `f/-` |
| Two partial rows in §1 | Only `h/-` or empty | Append only `fg/-` in both cases |
| Existing [control suites](flow-publication.md#development-order), grouping off | 91 passed | 91 passed |
| `PassGroupingSiblingTest`, grouping off | Both layouts confirm `output` | Both confirm `output` |
| Same test with the withdrawn collector | Only separate stages confirm `output` | Both confirm `output` at F5 with `NO_DEMAND_EDGE` |
| `PassGroupingReportTest`, grouping off | Both layouts confirm `result` | Both confirm `result` |
| Same STAR test with the withdrawn collector | One stage loses `result` | One stage still loses `result` |

**Full comparison.** The prototype matched the scalar reference on
5,040 batches. All 100,800 directory checks passed. The two stores
agreed after each batch. Of 113 extra packets, 11 contained part of
a final row and two belonged to a key absent from the batch inputs.
The [STAR case](../docs/reports/bidirectional-star-grouping-20261223.md#can-the-parent-alone-serve-the-original-example)
still prevents a general grouping claim.

To repeat the comparison, use `StoreValues(StoreFixtures())` and fresh
indexes for each Kotlin `Random(seed)`, with seeds 0 through 79.
Use STAR initials on argument 0. Pair each input path with the empty
field exclusion and then with `{h}`. Use RW trees with no output field
exclusion. Each seed has three fixed batches and 30 random batches.
Run each random batch twice in succession.

```text
input paths  = [ε, f, g, f.g, g.h]
output paths = input paths ++ [h, h.f, g.f, f.h]
masks        = [∅, {T}, {U}, {T,U}]
layer        = Layer.entries[seed % 2]
siblings     = [f/U, fg/T, g/U] at input f with empty field exclusion
split        = seed % 3
test(siblings.take(split))
test([h/- at input g with empty field exclusion] ++ siblings.drop(split))
test(siblings)
repeat 30 times:
    draw a size from 0..6
    for each offer:
        if nextInt(10) == 0: use REACH at zero with a random layer
        else: draw a key, layer, mask, size in 1..3 and that many output paths
    test(batch)
    test(batch)
```

Draw each choice uniformly with replacement. Keep separate packets
in the result. Compare each FLOW packet as the full key, header and
ordered leaf paths. Compare the original prefix as Kotlin values.

### Cost and rollout

The [index proof](lean/ApSpec/FlowPublicationIndex.lean) gives
`comparisons`, `strict` and `one_write`. For `N` distinct old or input
keys and `V` visited keys, the full scan compares `N` keys. The proposed
code compares `V`. A single unrelated input needs one comparison.
A root write can visit every key on its base.

Charge the extra input scan and one trie query per distinct FLOW
input. Count all returned entries before deduplication. Overlapping
queries can visit the same posting many times. Charge both eligible
reads, the scan of `L` and each subtraction up to the first null.
The tables hold one entry per visited key and references to its old
and live roots. Also count temporary results of normalization and
subtraction. The current engine has no comparison cost. These checks
establish no speedup over it.

1. Reproduce the failure with the tests and independent reference. Add
   the two edits in §2. Repeat the comparisons. Extend them to FULL
   and GROUP exclusions, RO, WO, RW, MUST, multiple bases, key removal
   and reinsertion, concrete residuals, diagonal rows and protected masks.
2. Run the [native acceptance suite](flow-publication.md#development-order).
   Add registration races, reentrant offers, static replay, two block
   exits and cancellation in each new loop. Check work reservations,
   immutable output, equality and hashes. Trace the B4 caller and F5
   admission in the sibling driver.
3. Before rollout, measure comparison counts, root subtractions,
   temporary memory, lock time, run time, extra packets and handoff
   size on identical inputs. Use the existing
   [measurement controls](../docs/design/bidirectional-next-iteration-tree-20261222.md#measurement-controls).
   Keep grouping disabled. Resolve the separate STAR and C5 questions
   in their own iteration.
