# Implementation proposal for tree invariance and conclusion grouping

**Proposed on 22 December 2026 for `b2b6289bc`.** This is the
implementation plan for [A, R, C and G](tree-invariance-and-pass-grouping.md).
The [implementation report](../docs/reports/bidirectional-tree-invariance-20261222.md)
records the results on `0679dcccf`. A, R and C are active. G was
withdrawn because the next run received different demand rows.
The Lean models in §7 check the local algorithms.
The [sibling counterexample](../docs/reports/bidirectional-star-grouping-20261223.md)
shows why the final summary alone cannot establish safe publication.

A tree denotes a set of annotated paths. The correctness reference
sends the same paths individually. Fix admission, row application
and field cuts first. Then compare grouping with the corrected engine
with grouping off. Implement each change separately.

Paths below are relative to the
[Kotlin dataflow package](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi).
Names in pseudocode that do not exist at this revision are proposed
private helpers.

## 1. Change map and invariants

| Rule | Current | Proposed implementation | Proof |
| --- | --- | --- | --- |
| A | One C2 success subscribes all siblings. | Keep one complete C2 query. Filter only the live subscription by successful input membership. | IP1 |
| R | A collapsing row can copy the joined kind to unrelated marks. A saved cover can make another input lose its kind. | Separate the contributing positions and tails. Gate each before assigning the kind. Keep the singleton choice at the cover branch. | IP2, IP3 |
| C | The field cut can give all overflow leaves one joined kind. | Keep the two TAINT slots through the cut. Convert the slots separately when their cut kinds differ. | IP4 |
| G | Each result can start another traversal of the same continuation. | At alias, summary and rule outputs, combine adjacent compatible data in every iteration. Use one pending result. | IP5, IP6 |

### Data and comparison

F and B indicate the direction. The number is the run index.
F1 is the first forward run. B2 is the first backward run.
[C2](summary-application.md) emits callee starts from a caller
input and the callee's demand entries. PJ projects the input to
an entry and records a link to the resulting start. PR uses that
link to read current rows and targets. [SA1 and SA7](must-cover-rules.md)
control which saved replies cover a live reply for the same input
and when to resend a used cover.

```text
membership = (base, path, tail, kind, mark, exclusions, layer, protection)
coordinate = membership with only the access kind removed
context    = run, direction, scope, owner, site, full premise,
             input, operation, caller layer, continuation and support
```

Fix the context, demand snapshot and row version. Compare key sets,
link pairs, live memberships, saved replies and current effects.
Compare raw and limited data per coordinate. An absent coordinate
differs from a present fact with no ANY kind. Use the existing K.4
join at equal coordinates. RO joined with WO gives RW. Never join
kinds across coordinates. A map used for comparison is not a new
store. Keep all required intermediate deliveries and redeliveries.

### Unchanged behavior

- Keep field transfer, aliases, matching, C2 emission, static carry,
  PJ and PR, NZ1, C5, subsumption, publication and next-run demand.
  No synthetic callee or RO promotion is needed.
- Keep ZERO control, REACH, NORMAL and DEMAND, ND joins, target
  bindings, source and sink evidence, cleaners and saved cover
  policy. Preserve F1 mark projection, requests, static operations
  and writer validation. Add no grounding support.
- Keep the existing equality and hash functions. Add no fields to
  `Facts`, `PlanFact`, `CallerRef`, `Subscription`, compiled forms,
  micro-edges, rules, stages or report keys. Use local variables
  for grouping state. Do not retain diagnostic IDs in those values.
- Preserve cancellation checks, same-unit re-entry order and the
  current scheduling of effects. An optimization that needs a new
  scheduling contract falls outside this proposal.

## 2. A. Restrict live admission

Change `engine/RunMethodCallServices.kt` in `enterCallees` and
`engine/RestrictedInitialEmission.kt`. Reuse the pre-deduplication
callback in `store/DemandResultCoverage.kt`. The unit is one
original offer to one ordinary resolved callee in a restricted
run. A ZERO caller premise can carry ordinary data. Leave explicit
ZERO control and run 1 on their existing routes.

### A1. Keep the sequence of effects

```text
for each callee
    validate the original subscription part as today
    if run1
        subscribe and link as today
        continue

    replayPersistedSummaries(part)                  // entire original
    replay eligible forward saved targets(part)   // entire original
    evidence = new query-local collector
    keys = emitRestrictedInitials(config, ops, callee, part.added, evidence)
    if keys.isEmpty()
        continue

    live = selectOriginals(part.added, evidence)
    install the original PJ pairs in pjLinks
    for each packet in live
        subscribe(part.copy(added = packet))        // same link layer and ref
    startInitials(callee, keys)                      // even if no fresh delta
```

The input to C2 is independent of subscription freshness. Keep
the complete `LinkedHashSet<AdmittedInitial>`, including the layer.
Keep the existing PJ cache key and lifetime. Write both the raw PJ
pattern and its NZ1 key before the first replay. A live path reads
all compatible current rows and targets. Only projected reads use
the link test. Leave fresh replay and cumulative notification in
`SubscriptionManager` and `CalleeSubscriptions` unchanged.

### A2. Record success before key deduplication

The current `InitialLinkSink.start(actual, start, pj)` also sees
non-PJ successes. Wrap it for each bounded result of `ops.limit`.
The query identity is the bounded `Pattern` and its actual layer
within this frozen policy and callee. The C2 policy consumes the
pattern and layer. Preserve the original kind and protection for
restoration. Do not use the emitted start as the lookup key.

```text
query = actual.withoutProtection()
for each bounded packet b from ops.limit(query, config.fieldLimit, out)
    sink.start(actual, start, pj)
        rememberPositive(b.layer, actual)
        if pj
            keep both start and nz1Key(start) under the current link key

    keys.addAll(demand.initials(callee, b, policy, sink))
```

Keep the existing bounded packet order, including B2 validation.
Use the C2 cut without a start premise. It gives RW on overflow.
C2 does not read the protection mask. Keep this query on the
original ordinary geometry even if C separates protection classes
for data output. Do not run a separate inherited search per class.

Store the first positive inline. Allocate a set only for a second
distinct image. A known singleton with a start uses the original
packet. Trie node count is not a test for a single membership. One
terminal can hold several marks.

### A3. Restore original members

```text
image(c)
    i = first counted accessor past the run field limit
    if no such i
        return (c.layer, c.pattern)
    return (DEMAND, pattern(c.base, c.path.take(i), ANY, c.mark, emptyFieldExclusion))

accept(q)
    if q is positive
        return true
    if this query exhausts all entries
        return false
    return cachedSingletonSuccess(q)
```

Walk the original trie only when selection is necessary. For FLOW
keep the admitted terminals. For TAINT test each exact and non-exact
mark independently. Use the same scalar projection as `LeafViews.kt`.
Retain the original path, tail, kind, exclusions, layer and mask.
A stack frame holds the current prefix and remaining counted budget.
For an overflowing subtree reuse the bounded prefix and look up each
mark there. A shared node may occur at different prefixes. Never
cache this predicate by node identity alone.

Build the result with existing trie constructors. Reuse unchanged
subtrees. Drop empty children and intersect the original protection
mask with the retained root. Use the native exact-only header when
the last non-exact membership disappears. Before class-aware
admission, use `membershipPackets` if the mask is partial.
The simple test oracle can enumerate leaves and rebuild each with
`factsOf(pattern.fact, pattern.exclusion, original.layer,
original.leafKind(pattern))` and the original protection membership.
Omitting the last argument defaults an ANY kind to RW.

### A4. Preserve B2 completion

The local loop in `DemandStore.initials` visits each bounded input.
It also offers static carry. When the method has completion,
`StaticEntryLookup` can skip an entry or stop once the required
start set is covered. Treat missing callbacks as unknown in this
case. A conservative check uses `demand.hasStaticCompletion`.

On a miss run the same bounded singleton search with the same
snapshot and layer. Extract the search body in `store/DemandStore.kt`.
Reuse `InitialDemandResults` with a structural-only mode. Keep
the `InitialEmission` keys and the existing `has`, `requireFamily`
and `fullyCovered` tests. In this mode skip `ap.initial`, pass no
link sink and return only whether any emission exists. Cache the
Boolean in this query. Publish no additional starts or links.

Keep the original visited pairs, including the selected B2 exception.
The fast empty case requires coverage of all possible singleton
starts. Check this in shadow mode. A mismatch in starts or a false
positive callback blocks A. Never infer completion of PJ links
from coverage of start keys.

```text
budget 2
inputs                      successful images           live input
x.f.f.f.$(T)                x.f.f.[any](T)              x.f.f.f.$(T)
x.f.f.g.$(T)                same                         x.f.f.g.$(T)
x.g.$(T)                    none                         absent
```

A second collision case has different bounded inputs with one
common start. Keep both inputs if both succeed. Test the B2 case
where the second succeeds only on the singleton check. Its missing
PJ link remains missing.

## 3. R. Keep a kind with the marks that produced it

### R1. Separate contributions at a collapsing row

Change the TAINT branch of `ap/EdgeApplication.kt`. A row with
an ANY target can send both the marks at the premise and the marks
below it to the same output path. The current `joinKinds` uses all
positions in the packet, even when `MarkGate` removes a mark.
In the key-rule branch it can also join unrelated residual marks.

Keep the existing source selection, RR1 inputs, exclusions,
`admitsRest`, edge layer, target path and type filters. Keep the
ABOVE walk and the STAR move. For a `KindRule.Row` with target
`Tail.ANY`, replace both collapsing TAINT joins with one helper.
Work on one uniform protection class at a time.

```text
u = node at the source path, after the existing ABOVE walk
if absent
    return
below = retainChildren(u, admitsRest)
belowMarks = foldAll(below) or EMPTY
keyAt = must && keyRule(c.anyTail, c.layer) && e.isSubsetOf(ce.exclusion)

offer(AT,    EXACT,     u.leaf.exact)
if keyAt
    if gate.taintMarks(u.leaf.any) yields marks
        put(NORMAL, ANY_TAINT, marks)
else
    offer(AT,    c.anyTail, u.leaf.any)
offer(BELOW, EXACT,     belowMarks.exact)
offer(BELOW, c.anyTail, belowMarks.any)

offer(position, tail, inputMarks)
    marks = gate.taintMarks(inputMarks) or return
    if tail == EXACT
        kind = kindOf(position, EXACT, RW, Empty, c.layer)
    else
        kind = kindOf(position, c.anyTail, c.anyKind, e, c.layer)
    put(layer, ce.toTail, marks, ce.toExclusion, kind)
```

There are at most four source classes here, even if a subtree
contains many paths. Fold only children admitted by the old
suffix test. Do not send the AT must slot through the D branch
after the key rule uses it. Keep the exact slot and the BELOW
slots. Use the existing `Results` collector to union equal typed
outputs. It already keys on kind. Do not join kinds at another
mark before the normal store or combine marks at different paths.

For FLOW the collapsing path has one mark payload. Keep one
`flowHit` call at the existing position. Inside its successful
callback send the present AT and BELOW results with their own
`kindOf` values when the row target is ANY. Equal headers merge
in `Results.flow`. Preserve the existing key-rule split and the
request callback, including exclusion requests before filtering.
This avoids introducing a join before a subsequent cut.

Leave statement and rule transfers unchanged. They share the
edge interpreter, so guard the new branch by the row rule. Keep
the existing record-view target kind, `Summary.leafKinds` graft,
run-1 policy, static routing and backward source discharge.
Compare the raw map before the call cut and the final map after it.

### R2. Keep protection through a many-to-one transfer

Use `ap/ApOps.kt` and `ap/FlowBackedProtection.kt`. The current
`transportProtection` computes positive marks on the protected part
and attaches them to the ordinary result. This is safe for a
uniform input. A partial mask can lose a plain membership when
two inputs map to one coordinate.

```text
dataParts(x)
    if x is TAINT with a partial mask
        return x.membershipPackets(manager)
    return [x]

row(input, conclusion)
    for a in dataParts(input)
        for g in dataParts(conclusion)
            apply the existing summary wrapper to a and g
            keep masks, restored marks and results inside this application

recordView(input, view)
    for a in dataParts(input)
        apply the existing record-view wrapper to a and view
```

Extract private uniform implementations of `applySummary` and
`applyRecordLeaf`. Keep the existing public signatures. Split only
the TAINT operands. A FLOW caller requires a FLOW result. This
avoids repeating FLOW mark requests. Preserve the original caller
premise, restored marks, record protection and the original trigger.
Scope `ProtectionOutputs` to each uniform application. After
restoration keep both memberships if protected and plain results
coincide. A consumer that needs a uniform header takes membership
packets before it reads `groupKey`. Never call `protectionClass()`
on a partial mask. Keep the general transport primitive unchanged
for other operations.

### R3. Keep the singleton decision at SA1

In `RunMethodCallServices.applyPerLeaf` a forward restricted call
with a ZERO caller premise can compare a DEMAND reply against
saved covers. The function uses `annotatedLoopScalars` for cover
lookup. This helper rebuilds facts with `factsOf` and omits the
ANY kind. The default is RW. If any leaf has a cover, the function
also uses these rebuilt facts for all the live reads.

This is a second way to change a sibling's kind. The following
reduction uses the existing scalar row operations. The saved row
targets `y`, so it does not cover the reply on `ret`.

```text
caller premise     ZERO
inputs             x.[ro](T), x.[ro](U)
saved row          x.$(U) -> y.$(U)
current row        x.*    -> ret.[ro]

                              reply for T      reply for U
separate, current singleton        RO               RW
together, current branch           RW               RW
together, proposed branch          RO               RW
```

Preserve the current singleton action for a covered input. For an
uncovered input, use the original annotated member even when its
sibling has a cover. Keep the same cache keys and the same SA7
once-only resend.

```text
leaves = current scalar enumeration with the original kind alongside
covers = savedCoverSet for each legacy scalar, in the same order
if every list is empty
    applyParts(original input)                       // corrected R1 and R2
else
    for each (legacy, originalKind, ownCovers)
        actual = legacy
        if ownCovers is empty and legacy is ANY
            actual = same member with originalKind   // keep mask and layer
        replies = applyParts(actual)
        if ownCovers is nonempty
            coverReplies(replies, ownCovers)
        append replies in order
```

Read the original kind before reconstruction. Do not change
`annotatedLoopScalars` globally. It also serves block and loop
consumers. Assigning RO to the covered U member in this example
would change a singleton result. This proposal preserves it.
The reduction is checked in Lean. Confirm the full cache and
replay path in a native test.

## 4. C. Assign kinds before combining overflow results

Change `ap/Limit.kt` and the data wrapper in `ap/ApOps.kt`.
Keep the positive public budget and the iterative stack. The
first counted edge after the budget selects the cut prefix.
Class accessors stay in that prefix without using budget.

### C1. Retain the source slots

The old `FieldLimitCut` converts every overflowing child with
`asAny(foldAll(child))`. The later `taintCutKind` walk can see
that both source slots exist, but it has already lost which slot
supplied each overflow position.

Add a raw overflow mode to the private walker. Keep memoization
per walk by node identity and remaining budget. Use a fixed mode
for the whole walk. The kept tree does not depend on the mode.

```text
visit(node, remaining)
    if node.boundedDepth <= remaining
        return (node, empty)
    keptHere = node.leaf
    overflowHere = empty
    for each (accessor, child)
        if accessor.isCounted and remaining == 0
            raw = foldAll(child)
            overflowHere = union(overflowHere, raw if rawMode else asAny(raw))
        else
            next = remaining - (1 if accessor.isCounted else 0)
            (keptChild, overflowChild) = visit(child, next)
            attach nonempty children under the same accessor
    return (keptNode, overflowNode)
```

This recursive notation describes the stack frames. Do not add a
recursive Kotlin walk. In raw mode the slots at each overflow
node are still the source exact marks and source non-exact marks.
No destination has been widened yet.

### C2. Convert each slot to its own typed ANY result

```text
if no overflow
    emit the original packet
else for each uniform protection part of a TAINT packet
    ex = cutKind(premise, run1, EXACT, RW, Empty, input.layer)
    an = cutKind(premise, run1, input.anyTail, input.anyKind, input.exclusion, input.layer)
    rawMode = (ex != an) and input.root.hasAny
    (kept, overflow) = walk(input.root, budget, rawMode)
    emit the kept part if present
    if no overflow in this part
        continue
    if rawMode
        emitAny(mapLeaves(overflow, p -> marksInAny(p.exact)), ex)
        emitAny(mapLeaves(overflow, p -> marksInAny(p.any)), an)
    else
        emitAny(overflow, ex)

emitAny(root, kind)
    skip empty roots
    use the original base, DEMAND, ANY, empty field exclusion and kind
    if the source part was protected, protect the whole output root
```

`marksInAny(ms)` builds `taintLeaves(EMPTY, ms)`. With no
non-exact members, only `ex` can occur. With equal kinds one
ordinary converted overflow tree suffices. Use the existing
`cutKind` function. A missing premise yields RW for both slots.
Remove the extra packet-wide `taintCutKind` and `cutLeaves` pass
once the data path uses this walker. Keep FLOW and REACH on
their current paths.

Use the same class separation as R2 before a lossy data cut.
For example, protected `x.f.g.*(T)` and plain `x.f.h.*(T)` with
limit one and a STAR start can both yield `x.f.[wo](T)`.
Retain two memberships. One positive mask on a combined root
would erase the plain one. Keep the C2 query path in A2 separate
from the annotated data path. At a data cut under a null premise,
the default RW rule does not remove this protection obligation.

## 5. G. One pending result at each producer

Use the same collector from F1 onwards in both directions. The
collector needs one local pending result and its typed header.
It needs no global state or new stored edge. Apply G after A, R
and C. Each producer must finish its existing effects at the
original point.

### G1. Eligibility and exact union

Add an internal helper in `ap/Conclusions.kt` or a package-local
sibling. Use the existing `Facts.groupKey` and `mergeAdd` in
`ap/TrieOps.kt`. The class constructors are internal to this module.

```text
header(f)
    if f is REACH or unsupported
        return NONE
    if f is TAINT and f.nonSubsumable is neither null nor the full root
        return NONE
    return f.groupKey

unionSameHeader(a, b)
    require equal valid headers
    if a.root === b.root
        return a
    if FLOW
        return a.withRoot(FlowAlgebra.mergeAdd(a.root, b.root, cancellation))
    root = taintAlg.mergeAdd(a.root, b.root, cancellation)
    mask = root if a is fully protected else null
    return TaintTree(a.base, a.layer, root, a.exclusion, a.anyTail, mask, a.anyKind)
```

Use already uniform results or bypass a partial mask. A check for
the same root reference is sufficient for a fast positive test.
A non-null mask that cannot be shown full is a barrier. Never
call `groupKey` first. The typed key includes family, layer, base,
field and mark exclusions, tail, access kind and protection.
Use the runtime's existing marks and K6 validation.

Two details matter for TAINT.

1. `a.withRoot(merged)` intersects the old mask with the new root.
   It can lose protection on incoming members.
2. `withRoot` and `ApManager.taintTree` can normalize an exact-only
   packet. Preserve its input header during G so the next header
   comparison sees the same key. This is different from selecting
   a subset in A, where a slot can actually disappear.

Keep every path paired with its own exact and non-exact marks.
No homogeneity test on depth, number of marks or kind RO is needed.
Do not enumerate leaves or call the store to decide a union.

### G2. Segment and scan

A segment has one input, run, actor, scope, call or statement,
producer, operation, direction and successor. Keep the complete
caller reference, caller layer, resume point, pending state, origin
and support. End the segment before a callback, request, discharge,
write, re-entry or observation whose order can change. If the
current producer already buffers all results until it finishes,
run G over its completed list, limited to that input.

```text
key(result)
    if output premise is not one InitialAp or this route is unverified
        return NONE
    if B2 and the continuation may change inherited entry visits
        return NONE
    h = header(result.facts) or return NONE
    return (result.premise, result.identityCandidate, pendingDemotion, h)

pending = empty
for each result in the segment, in encounter order
    cancellation.checkpoint()
    k = key(result)
    if k exists and pending exists and k == pending.key
        pending.facts = unionSameHeader(pending.facts, result.facts)
    else
        flush()
        if k exists
            pending = (k, result)
        else
            send(result)
flush()

flush()
    p = pending
    pending = empty
    if p exists
        send(p.result with p.facts)
```

Preserve the three identity states `true`, `false` and unclassified.
A ZERO premise carrying data can qualify. Explicit ZERO control,
multi-member premises, ND joins and targets cannot. A change of
input or segment flushes even if the keys compare equal. Two A
results separated by B stay separate. Clear pending state before
calling out. On cancellation propagate the cancellation. Do not
send a pending result from a `finally` block.

In B2, a snapshot with `demand.hasStaticCompletion == false` passes
the inherited search check. With completion, allow only a route shown to leave
the affected C2 visits unchanged. Default to direct dispatch when
unknown. A non-static base alone is insufficient. A later rule
can write a static or move the value into another call.

Use an invocation-local variable or a write cursor that compacts
only the newly appended subrange of an existing result list.
For zero or one result skip compaction. Preserve the reference
order of all other entries. Never read or move an earlier input's
output when compacting a list suffix.

### G3. Attach the collector

| Site | Input and output span | Order constraints |
| --- | --- | --- |
| Call aliases and modeled pass rules | `RunMethodCallServices.applyStage`, inside the `for (fact in facts)` loop. Save `out.size` and compact the appended suffix after `core.applier.stage`. | Keep guard, filters, operation results and identity assignment first. Separate alias, bind-back, identity, pass and pass-over stages. |
| Live summary | `applySummary` for one ordinary publication member. Compact the completed result list just before `resumeCallees`. | Finish identity split, covers, SA7, static routing and source discharge. Each projected read has its own invocation. |
| Saved summary | `applyRecord` and `applyRecordView`, one record or view. | Compact native and pending lists separately. Set the pending identity tag before compaction. Retain the native resume before the pending resume. |
| Local alias writes and rules | `BlockRunState.runStatement`, for one call of `applier.statement`. Collect compatible post-`Cut.STATEMENT` results before `emitAfter`. | Leave untouched input and direct writes separate. Flush before observable effects. Do not delay a callback that can affect the next operation. |
| Entry and exit rules | `BlockRunState.RuleWorklist.input`, after the boundary cut and before the existing insertion. | Keep each seed and invocation separate. Preserve the existing worklist equality, drain, sink witnesses and exit processing. |
| Source actions and cleaner steps | One already completed action or one input of one phase in `cleanChain`. | Finish acceptance, triggers, captures, mark requests and static effects first. Keep step order, intermediate cuts and F1 FULL cleanup batches. |

For a shared sink use an invocation-local producer callback. Do not
infer which edge produced a result from `identityCandidate`.
`FormApplier.statement` currently hides the edge. For a streaming
adapter expose a local before-effect or end-of-segment callback
where the producer is known. When provenance or effect order is
unavailable, **keep the direct sink**. Do not derive alias metadata
from a copied compiler object or change its equality. Start with
already materialized lists. Instrument streaming opportunities before
changing those sites.

```text
for each input in an eligible call edge stage
    run the original guard
    first = out.size
    run the original stage and append the classified results
    compactTail(out, first, continuation)
```

Avoid an extra collector inside `ApOut.Results`. It already unites
equal headers for one micro-edge. Do not batch across separate
record or view resumes, saved and live reads, publications, block
exits or iterations. Keep block DATA admission, physical discovery,
loop restriction and borrowed exceptional control unchanged. Leave
G off on paths where their input partition law remains unverified.

## 6. Implementation and test order

Write failing native tests first. The diagnostic commits are
sources of fixtures. Port their inputs and the singleton assertions.
Do not import their instrumentation, old whole-packet expectations
or the old RO-only guard as the acceptance policy.

```sh
git show 2472cfea4:core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/TreeInvariantCallTest.kt
git show 043b88468:core/opentaint-dataflow-core/opentaint-dataflow/src/test/kotlin/org/opentaint/dataflow/bidi/PassGroupingSubscriptionTest.kt
```

For each applicable input use both singleton orders, one tree,
overlap and duplicates. Compare a row already in the replay index
with the same row published after both offers. Keep unrelated
events fixed. Compare semantic coordinates before comparing counts.

| Order | Commit and focused tests | Required observation |
| --- | --- | --- |
| 1 | A with `TreeInvariantCallTest` and `PassGroupingSubscriptionTest` | In F3 only the root starts and returns live. The exact return-field sink has zero confirmed entries for every partition. In B6 only the first sibling returns. Keep saved replies with no start and live matches from another start. |
| 2 | A collision and completion tests | Both originals survive a shared image or key. A fallback is silent. Compare visited PJ pairs, NZ1 keys, start layers, targets, saved replay and direct plus projected reads. |
| 3 | C with `TreeInvariantKindsTest` and `PassGroupingCutTest` | At limit two with a STAR start, `x.f.f.f.$` cuts to RW at `x.f.f`. `x.g.g.g.*` cuts to WO at `x.g.g`. Keep the in-budget `x.f.*`. Test equal output with two protection classes, class accessors and shared nodes at different budgets. |
| 4 | R with `TreeInvariantTimingTest` and `PassGroupingRowTest` | For `x.[ro](T)` and `x.f.[ro](U)` read by `x.* → ret.[ro]`, T stays RO and U gets RW. Exclude U and T stays RO. Test the AT must key, concrete target, FLOW, pending lanes and protected collisions. |
| 5 | R3 mixed saved covers | Reproduce §3 with a real saved record and a ZERO original. Compare cover lookup keys, SA7 resends, U alone, T alone, both output orders and a protected input. |
| 6 | G collector tests | Check zero and one output, an interleaved barrier, equal paths, distinct marks at different depths, partial and full masks, exact-only header preservation, and separate identity and pending states. |
| 7 | G adapters, one at a time | Start with the unresolved pass, then aliases, summaries and other rule sites. Check all run modes. Compare original producer effects, source actions, static tickets, sink evidence, seeds, block ingress, resume order, point deltas and handoffs. |

For every adapter generate small partitions with the same annotated
memberships. Include distinct input objects with equal values.
Check that a new invocation never consumes a pending packet from a
previous one. Test cancellation during selection, cut, merge and
flush. Verify that hashing, equality and deduplication of old keys
are unchanged.

Run the focused tests after porting them, then the full module and
the existing JVM rule and integration suites. For example, from
`core` run

```sh
./gradlew :opentaint-dataflow-core:opentaint-dataflow:test \
  --tests '*TreeInvariant*' --tests '*PassGrouping*' \
  --tests '*FlowBackedProtectionTest' --tests '*FieldLimitTest' \
  --tests '*RestrictedInitialPolicyTest' --tests '*SelectedCallPolicyTest' \
  --tests '*AnyKind*' --tests '*PjCellTest' --tests '*PrLawTest' \
  --tests '*MustCoverApplyTest' --tests '*CallPlanTest'
./gradlew :opentaint-dataflow-core:opentaint-dataflow:test
```

If a test fails, preserve the first input, branch and different
coordinate. Reduce it to a new witness before changing a rule.
Do not change the baseline to make a test pass.

## 7. Proofs and implementation obligations

The [specification models](tree-invariance-and-pass-grouping.md#7-proof-coverage)
define the scalar results and the reference grouping scan. The
implementation models give executable constructions. A theorem
about a typed packet assumes that the adapter supplies a valid
native header and its actual memberships.

| Proof | Checked construction | Correspondence to check in Kotlin |
| --- | --- | --- |
| IP1 | [TreeAdmissionImpl](lean/ApSpec/TreeAdmissionImpl.lean) `local_starts`, `local_links`, `scalar_live`, `partial_trace_correct` and `empty_starts`. Complete callbacks recover singleton admission. With sound positive callbacks the fallback preserves the original starts and links. [TreeBucketsImpl](lean/ApSpec/TreeBucketsImpl.lean) `queryImage_eq` checks the bounded prefix. | The original B2 search must cover the singleton start keys. Each positive needs a real witness. The model does not complete the inherited search. |
| IP2 | [TreeTransferImpl](lean/ApSpec/TreeTransferImpl.lean) `classKind_eq`, `collapsingBucket_kind` and `collapsingBucket_key` check sharing within a source class. `rawRowOutputs_refines` and `rowOutputs_refines` check both maps. [TreeBucketsImpl](lean/ApSpec/TreeBucketsImpl.lean) `gate_membership` checks set-valued mark filtering and concrete targets. | Keep scalar selection, suffix admission and the projected mark catalog. Check the actual graft, restoration, protection, key rule, requests and source discharge. |
| IP3 | [TreeCoverImpl](lean/ApSpec/TreeCoverImpl.lean) `Ex.mixed` exposes the kind change. `single` and `refine` show that the corrected input list equals the concatenation of the old singleton lists for any fixed cover predicate. | Check saved cache construction, absence of new keys and once-only resend. The example models a saved match and an unrelated output, without a mutable SA cache. |
| IP4 | [TreeBucketsImpl](lean/ApSpec/TreeBucketsImpl.lean) `walk_eq_cutIndex`, `slot_eq` and `materialize_eq` check the counted walk and both TAINT decisions. [TreeTransferImpl](lean/ApSpec/TreeTransferImpl.lean) `overflowPrefix_eq`, `uniform_overflow`, `cutOutputs_refines` and `typedPackets_lookup` check prefix selection, the common-kind case and reassembly. | Compare the stack walker and DAG memoization with the path model. Check protected and plain collisions, including `Examples.protected_collision`. |
| IP5 | [ConclusionGroupingImpl](lean/ApSpec/ConclusionGroupingImpl.lean) `typed_flow`, `typed_taint` and `header_key_correct` justify header checks. `collect_refines` preserves packet order and exact membership within corresponding packets. `emit_effect_order` preserves the sequence of supplied barriers. `collect_cost` and `dispatch_break_even` check the cost equations. | Use exact trie union and stable headers. Supply the actual segment boundaries. The theorem cannot detect an omitted effect or decide whether a future call reaches B2 completion. |
| IP6 | [TreeImplementation](lean/ApSpec/TreeImplementation.lean) `collect_call` composes typed grouping with local C2 restoration, PJ links, saved and live reads. `collect_transfer` compares the grouped implementation with the ungrouped raw row, limited row and cut maps at every coordinate. | A fixed decoder maps each member to its downstream inputs. For several steps, [`chain`](lean/ApSpec/ConclusionGrouping.lean) requires each step to respect equal data and observable effects. |

The models do not prove equivalence of arbitrary publication
schedules, global convergence, native memory use or runtime.
A packet can expose a consumer that depends on its history. A
failed correspondence check blocks the affected optimization.

From `spec/lean` run

```sh
lake build ApSpec
lake env lean tree-invariance-audit.lean
lake env lean tree-invariance-implementation-audit.lean
```

The build passed with 242 jobs. The [spec audit](lean/tree-invariance-audit.lean)
checked 606 declarations. The [implementation audit](lean/tree-invariance-implementation-audit.lean)
checked 725 declarations in the six implementation modules. Both
check transitive dependencies and allow only `propext` and
`Quot.sound`. No classical choice or proof holes are allowed.

## 8. Cost and acceptance gates

Use a fresh prototype branch and worktree for each isolated
change. Keep counters, shadow copies and feature flags in the
prototype. Commit its evidence and remove the temporary worktree.
A rule is eligible for landing only after its own gate passes.

| Site | Prior measurement on Stirling | What to measure in this proposal |
| --- | --- | --- |
| A, per ordinary restricted offer | [1,020,283 offers](../docs/reports/bidirectional-stirling-tree-invariance-20261221.md#L176), 3,195 multi-path and three mixed through B6 | Empty, singleton and multi-path queries, positive images, restoration visits, fallback reads, admitted originals and subscription deltas. |
| R and C, per row and cut | [149 selected conflict replays](../docs/reports/bidirectional-stirling-tree-invariance-20261221.md#L226) agreed on raw maps through B4. This sample excludes subsequent mask attachment. | Total operations, empty buckets, extra packets, mask splits, protected collisions, memoized node visits and time. Isolate the R3 branch. |
| G, per producer input | [2,986,848 unresolved inputs](../docs/reports/bidirectional-stirling-pass-grouping-20261221.md#L118) in the B6 controller control. The narrow prototype directly saved 8,614 dispatches in the grouped engine. | Outputs per full premise, consecutive compatible lengths, exact duplicates, distinct unions, effect barriers, next dispatches, allocations, time and fresh deltas. Split by run, site, direction and producer. |

For a segment of `n` packets the reference dispatches `n` times.
The modeled collector uses `max(n - 1, 0)` comparisons. Each
successful union saves one dispatch. A run of seven compatible
siblings gives one packet with seven paths. For a fixed cost `d`
per dispatch the cost condition is

```text
collection overhead < successful unions * d
```

Count eligibility, key comparisons and trie work in overhead. Time
the actual continuation. The model assigns no fixed price to a
trie union. Separate repeats across invocations from opportunities
inside a segment. In one [B6 trace](../docs/reports/bidirectional-late-run-propagation-20261221.md#L282)
833,195 of 833,213 equal terminal repeats crossed the identity and
pass stages. Exclude these from the claimed direct savings.

1. Shadow the new decisions before activating them. Compare with
   independent singletons for A, R and C. For G use the corrected
   engine with G off, then compare duplicate removal alone and
   exact union. Run each adapter separately before combining them.
2. Pin builds, model, input, budgets and stopping point. Replay
   Stirling B6 from a common F5 handoff, then run the full driver
   through F7 and later iterations as budgets permit. Include
   Conductor and OWASP. Exclude ThingsBoard. Use isolated processes
   and one launch per measurement. Repeat only if the result cannot
   support a decision.
3. Compare local cells, saved and live reads, targets, summary and
   demand edges with payload, and confirmed report identities with
   multiplicity. Record provisional results separately. Require
   equal confirmed findings and no worse wall time or peak RSS on
   each project. Count local work and new inter-run edges separately.
4. Stop on a changed finding. Reduce it to the first different
   event. A deliberate baseline change for a scalar fix requires
   a separate decision. G cannot change semantic results. Use an
   unchanged repeat to investigate frontier drift. Keep an
   unexplained difference open.
5. Withdraw a failing rule. Do not repair it with a new promotion,
   stronger subsumption, reordered replay or extra callee handling.

**Evidence limits.** The earlier narrow backward pass prototype
reduced B6 engine time from 120.27 s to 35.62 s on a cached Stirling
model. It failed a sibling subscription fixture. That timing cannot
establish the cost of the new fixes, the broader collector, forward
runs or the other projects. This proposal includes no native
implementation or new benchmark result. No rule is classified WI.
