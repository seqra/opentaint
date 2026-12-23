# Tree invariance and conclusion grouping

**Proposed contract, 22 December 2026.** A tree represents a set of
annotated paths. Sending the paths one at a time defines the result.
Fix the three consumers that can observe packet boundaries. Then
group compatible conclusions after alias, summary and rule application
in every iteration. The optimization must preserve the result of the
**corrected, ungrouped** analyzer.

This document specifies the change and its acceptance tests. The
[implementation proposal](tree-invariance-and-pass-grouping-implementation.md)
maps each rule to Kotlin and checks the local algorithms in Lean.
The [native checks and project results](../docs/reports/bidirectional-tree-invariance-20261222.md)
cover the implementation of A, R and C and the withdrawal of G.
The [grouping status report](../docs/reports/bidirectional-grouping-status-20261223.md)
explains the measured savings, current blockers and remaining checks.
No rule has WI status.

## 1. Evidence and decision

In Stirling B6, one reversed pass can prepend seven fields to the
same suffix. Aliases carry the alternatives to the next getter.
A read-only parent can coexist with its descendants. Separate
deliveries repeat the work on those suffixes. The
[paired B6 runs](../docs/reports/bidirectional-stirling-pass-grouping-20261221.md#repeat-with-a-fixed-build-and-follow-f7)
used the same F5 handoff for both engines.

| Observation | Separate | Grouped prototype |
| --- | ---: | ---: |
| Steps in `SettingsController.updateConnectionsSettings` | 2,172,916 | 17,472 |
| Local TAINT offers there | 6,307,860 | 40,136 |
| Project B6 engine time | 120.27 s | 35.62 s |
| Explicit demand rows for F7 | 2,571 | 2,569 |

All 491 local cells matched. Project frontiers varied even on repeats
with the same switch setting. A native two-field test **did** change
a live return under grouping. The prototype was withdrawn. It gives
a reason to reduce dispatches and a regression test for the design.
It gives no project equivalence result. F7 has a separate bottleneck.

The [tree investigation](../docs/reports/bidirectional-stirling-tree-invariance-20261221.md)
counted 1,020,283 ordinary restricted offers from B2 through B6.
Of 3,195 multi-path offers, three contained both accepted and rejected
paths. The sites were `PipelineController.handleData` in F3 and
`AuthController.login` in B4 and B6. No extra path matched a live row
in that trace. A second run through B4 checked 70 mixed cuts, 75 FLOW
row operations and four TAINT row operations. All 149 output maps
agreed before protection attachment. Native reductions expose each
failure below. The measurements do not attribute B6 cost to these
bugs, PJ or a change in findings.

### Evidence for each producer

| Producer | Observation | Implication |
| --- | --- | --- |
| Aliases | [Removing caller aliases](../docs/reports/bidirectional-stirling-amplification-20261221.md#L150) reduced controller inputs from 2,089,432 to 282 in a separate B6 experiment. A [native control](../docs/reports/bidirectional-backward-work-amplification-20261101.md#L230) had 65 finishes for 64 alias alternatives and a pass-over, with two stored leaves. | Aliases carry fan-out. Removing them changes transfer. Measure the outputs that actually share a continuation. |
| Summaries | A [historical Stirling replay](../docs/design/next-iteration-f1-replay-order-20261201.md#L260) counted 269,505 record and view reads in 222,578 batches across runs 2–11. [Two opposite views](../docs/reports/bidirectional-backward-work-amplification-20261101.md#L278) produced two finishes and one stored result in a control. | The count spans multiple callbacks. Measure compatible conclusions inside each application separately. |
| Rules | The [B6 controller trace](../docs/reports/bidirectional-stirling-pass-grouping-20261221.md#L118) had 348,692 multi-output inputs among 2,986,848 unresolved stage inputs. The decoder had 81,496 multi-output inputs and no merges under the narrow guard. | Count compatible outputs and avoided dispatches as well as fan-out. Only the narrow backward pass has a measured grouping gain. |

A [separate B6 trace](../docs/reports/bidirectional-late-run-propagation-20261221.md#L282)
attributed 833,195 of 833,213 equal terminal repeats within an
invocation to the pass stage following the identity stage. They
are separate stage invocations even when their final results agree.
G does not combine them.

Measure the reversed getter pass first. In the grouped B6 trace
1,714 controller inputs saved 8,614 dispatches directly. Work also
fell at earlier getters on the backward walk. A producer whose
results immediately fan out again can therefore matter more than
one with many duplicates at a terminal store. Measure the alias
and summary sites independently. The forward runs and wider
eligibility also need their own measurements.

### Selected changes

| Rule | Current behavior | Required behavior | Invariant and proof |
| --- | --- | --- | --- |
| A. Ordinary restricted admission | Any start admits the entire offer to live delivery | Admit each original path with a start | A1–A6, `TreeCall.repartition` and `restore_correct` |
| R. Row application | One joined kind can reach every output of a matched tree | Compute a kind for each surviving scalar contribution | K.4 and cumulative delivery, `TreeKinds.rawRowMap_congr` and `rowMap_congr` |
| C. Field limit | One joined kind can reach every overflow path | Cut each contribution with its own kind and protection | CT rules and K.4, `TreeKinds.cutMap_congr` and `cut_protection` |
| G. Conclusion grouping | Several results can repeat the same continuation | In all runs, group adjacent compatible data results of one alias, summary or rule application by exact union | `ConclusionGrouping.packed_membership`, `TreeRefinement.group_call` and `group_kinds` |

A, R and C are independent correctness changes. Apply them also when G
is off. Adoption of A replaces only the whole-offer live retention
clause of [analyzer core](analyzer-core.md) and the
[restricted call policy](../docs/design/bidirectional-selected-call-policy-implementation-20261030.md).
It implements the leaf decision in [summary application, §3.1](summary-application.md#31-the-algorithm).
R and C retain the [scalar kind rules](any-kinds.md).
G has no selected semantic change. Retaining old packet boundaries
cannot establish this contract.

## 2. What must be invariant

Fix the run, direction, site, owner, scope, complete caller premise,
layer, stage, continuation state, callee, demand snapshot and transfer
policy. For a row read, also fix its role, contents and version. For a
cut, fix the budget and starting premise. Include the same external
events in both executions.

Decode a packet into the memberships of its paths. A membership
includes the base, ordered accessors, tail form and kind, mark or FLOW
payload, exclusions, layer and protection. Keep the association with
the original caller and every annotation needed to restore a result.
Split a partial protection mask by membership for this definition.
A prefix with a terminal and a descendant has both memberships.

Let `U(P)` be the union of memberships in a sequence of packets `P`.
Let `single(P)` send each membership on its own. For each operation
below require

```text
U(P) = U(Q)  implies  observe(P) = observe(single(P)) = observe(Q)
```

This includes either order, repeated paths, overlap and a tree sent
after one of its members. An empty set contributes nothing. Compare
initial keys, original subscriptions, link pairs, replies and target
members by membership. Compare kinds by the coordinate map in §4.
Keep independent supports where the consumer distinguishes them.
Callback counts, tree layout and iteration order have no semantic role.

For stateful delivery, compare replay and notification after both
sides have processed the same available row and inputs. A row version
change is a new event. Preserve intermediate deliveries required by
the store. This law does not allow skipping repeat saved reads,
changing which publications occur, or reordering arbitrary updates.
[Subsumption and delivery](subsumption-invariant-proof.md) already
give cases where different histories leave different stored edges.
Test final stores and reports separately under controlled runs.

## 3. A. Restrict the live subscription

Apply A to ordinary resolved data calls in restricted runs, once per
callee. Use the complete original input of
[`enterCallees`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L310).
A ZERO caller premise can carry ordinary data. Explicit ZERO control
has its own route.

For a membership `c`, let `E(c)` be the complete set of initial
emissions of the existing singleton C2 query. It includes all
applicable entry sources. Success means that the query has a result,
even if that result is already known. Compute three separate objects.

```text
starts(S) = union of E(c) for c in S
live(S)   = { c in S | E(c) is nonempty }
links(S)  = { (c, k) | PJ emits s for c and k is s or nz1Key(s) }
```

1. Replay saved direct records, opposite views and eligible saved
   targets on all of `S` on every offer. Keep the existing direction,
   K8, RR1, mark and target tests. Do this before live admission.
2. Run C2 on the original offer. Never use a fresh subscription delta,
   a previously accepted key set or a subsuming representative as the
   query input. If there is no start, stop current work for this offer.
3. Keep both the emitted PJ pattern and its NZ1 key in the link
   cache. Install the links before any live replay. Subscribe
   exactly `live(S)` with the original caller reference, layer, full
   paths and protection. Keep fresh-only replay and cumulative
   notification. Register before the callee can publish.
4. Send all final initial keys, including when a duplicate subscription
   produced no fresh delta. Keep callee start deduplication.
5. Apply ordinary current summary and target tests to every admitted
   membership for every compatible row. Another start can supply that
   row ([W5](summary-application.md#33-why-these-reads-and-why-no-read-is-skipped)).
   Only the PR read uses the PJ link test. A row already in the index
   cannot open a rejected path.

### Computing the subset

The executable reference filters the original memberships by C2.
This input cut has no start premise. Keep its default RW overflow
policy. The existing scalar C2 model uses an unannotated ANY for
that bounded query. Compare admission on the native query image.
One implementation can collect successful **bounded inputs** in the
[initial emission callback](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/DemandResultCoverage.kt#L33).
Collect both PJ and other successes before the result key set removes
duplicates. Keep the full input identity used by C2 with its fixed
context. Restore all original preimages of each successful input.
Two paths can cut to the same input. Two different inputs can emit
the same key. Neither collision may discard an eligible original.
Never subscribe a cut path in place of its original.

Use the mask only where the query supplies complete success information.
A missing callback in a search with early exit gives no negative
evidence. Resolve ambiguous membership with the same singleton policy,
without publishing extra keys or links. Check the equality of start
sets against singleton C2. Any discrepancy needs its own review.
The common empty and singleton cases need no new traversal.

**Existing B2 exception.** Keep the selected
[D-1 static completion](summary-application-implementation.md#d-1-the-run-2-static-completion-gives-incomplete-pj-links).
The inherited search can stop once all required starts exist. Keep
the PJ links of the entries actually visited. A membership check must
not complete missing links. Thus a universal partition law for B2
inherited PJ links and their PR effects remains open. Changing that
policy requires a separate decision. G must preserve this
exception wherever a grouped result can reach it. See §5.

## 4. R and C. Keep the kind with its contribution

For a fixed consumer and outer context, index each raw result by its
entire fact with just the access kind erased, plus its protection
membership. In particular retain the base, path, tail form, mark
including exclusions, field exclusions and layer. Keep different
premises, roles, supports and continuation states separate where
they affect later use. An absent coordinate differs from a present
fact without an ANY kind.

At each coordinate take the [K.4 join](any-kinds.md#k4-lattice-and-join)
of the kinds of the results present there. Equal kinds stay equal.
RO joined with WO gives RW. RW absorbs either. A different coordinate
contributes nothing. This map defines the comparison at a boundary.
It gives no permission to join inputs early, discard a delivery or
move canonicalization across a transfer.

### R. Apply a row

For each source membership, use the existing scalar selection, mark
filter, exclusions, path transfer, key rule, kind rule, layer and
protection policy for that row and role. A membership that produces
no result contributes no kind. Keep each result with its own kind
through the subsequent cut. Compare both raw results and final
limited results. If a native tree has one kind in its header, emit
as many compatible packets as necessary.

This applies at [row application](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/EdgeApplication.kt#L216)
for FLOW and TAINT. Preserve at-premise and descendant contributions
until the output membership is known. A single join across the
selected input tree is invalid. The same row applied to fresh
deltas must give the same map, joined pointwise, as that row applied
to the cumulative input. This is the transfer obligation of
[cumulative subscriptions](lean/ApSpec/CumulativeSubscriptions.lean).

### C. Apply the field limit

At [the field cut](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Limit.kt#L40)
use the existing counted-accessor test, prefix, budget, premise,
run policy, tail conversion, layer and CT kind for each source.
Keep the in-budget part. Assign each overflow result its own kind.
Transport the protection mask through the public operation, including
overflow. Preserve protected and plain memberships independently.
A shared maximum depth or packet header does not license a shared
overflow kind.

R and C apply wherever the same operation runs, including with G off.
Keep all scalar rules for records, views, current rows, run 1 and
statics. After transfer, keep the existing store rules for exclusions,
coverage, subsumption, kind changes and redelivery. A prior result
stays subject to those rules. Do not retract it or suppress a new RW
delivery. The models use lists for the reference. The implementation
can partition the trie by result class and share unchanged subtrees.

## 5. G. Group conclusions after fan-out

Apply the same rule in **every iteration**, starting in F1, in
both directions. Run number and direction identify the execution.
They do not determine whether grouping is profitable. The dispatch
unit is a set of compatible data conclusions for **one complete
output premise and one continuation**.

The reference runs the corrected producer and dispatches its
results separately. G runs the same producer. It collects results
after the producer has performed its effects and before the next
operation repeats work on each result. A producer can supply many
paths via one packet. Count packets that cause separate dispatches.

### Where work can multiply

| Producer | Current fan-out | Where to apply G |
| --- | --- | --- |
| Alias application at a call | Several applicable alias edges can map a single input to different paths or to the same image. | Inside the per-input loop of [`applyStage`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L132), after the alias guard, filters, operation results and identity classification. Group that input's alias results before the successor frame. |
| Alias application at a local write | A [field or array write](../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRStatementForms.kt#L89) copies to several weak alias destinations. | For one [statement input](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockRunState.kt#L552), group its compatible alias results after the statement cut and before `emitAfter`. Keep the untouched input, direct write and static writer effects separate. |
| Summary application | A current row, saved record or opposite view can produce several results under one caller premise. Identity splitting, per-leaf covers and projection can affect those results. | Group the completed `PlanFact` list of one [current application](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L419), [saved record or view](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L594) before [`resumeCallees`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L730). Treat each native and pending-demotion list separately. |
| Rule application at a call or statement | Several micro-edges, copy actions or accepted source actions can emit results for one input. The reversed getter pass is one example. | After [`FormApplier.stage`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/interp/FormApplier.kt#L49) finishes a single input, group compatible results for the same successor. At a local statement use the post-cut boundary above. Run a result through G once even when the form includes aliases. |
| Entry, exit and cleaner rules | [`RuleWorklist`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockRunState.kt#L640) and [cleaner steps](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L183) already collect equal results. Distinct paths can remain as separate packets. | Group post-cut data within one rule input before the next consumer, or within one completed cleaner step and phase before the next step. Require the same sink witnesses, rule contributors and requests. Leave existing specialized run-1 batches intact. |

[`ApOut.Results`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/ApOut.kt#L16) already combines results
inside an AP operation. The opportunity is at the next level where
several operations can feed one continuation. Do not add a second
union inside the same micro-edge. At each site, bypass a list of
zero or one result. Preserve the current path when the producer
cannot delimit a safe group, including an immediate callback whose
effects can influence the next result.

### Boundaries

Start and finish a scan within one synchronous application to one
input. An invocation may have several segments. End a segment at
any observable operation that would change order if a pending
dispatch were deferred. Preserve all producer effects, including
ones that produce no result. In an existing list the producer can
finish before G reads the list. In a streaming path flush before
an effect, re-entry or a change of destination. Never wait for a
future output.

- At a call, an entire `flow` frame or `applyStage` invocation can
  contain several inputs. Finish G for each input separately. Keep
  the [parallel identity and pass stages](../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRCallPlanBuilder.kt#L124)
  separate. Keep binding, alias and backward pass-over routes distinct.
  Apply the forward `MemoryEffect` guard as today. Keep reversed
  alias-prefix selection and the weak-write identity.
- For summaries use the resulting caller premise. Keep the full
  caller reference and original offer. Complete matching, identity
  splitting, SA cover checks and once-only resend, source discharge
  and static routing first. Preserve ordinary and PJ-projected reads.
  Each publication, record, view, request reply and projection that
  resumes the caller has its own segment. Keep target and ND joins,
  block exit selection and loop restriction outside this collector.
- For rules preserve filters, occurrence and action identities, origin
  and support, predicate joins, source hits, backward seeds, captures
  and sink checks. Keep separate resumes, rule inputs and ordered
  cleaner steps, including READ, CLEAN and WRITE phases. Shared code
  for a rule and an alias must not change their classification.
- In F1 preserve mark requests on the original operation input,
  group versus full mark interpretation, static routing and writes,
  and protection. A static write still occurs if its result is later
  killed. In B2 require that the changed packet cannot affect the
  inherited search in §3. If this is unknown, leave that segment
  separate. An unaffected B2 summary application is eligible.

Do not collect all saved views of an offer across separate resumes.
This could remove more duplicate work but would delay the first
continuation. A change to that ordering needs independent evidence.
The [replay review](../docs/design/next-iteration-f1-replay-order-20261201.md#L760)
also shows how subsumption before a cut can lose a DEMAND image.
G uses exact union throughout.

### Compatibility

Keep invocation, segment, producer, actor, run, direction, scope,
site, stage ordinal or operation, input, caller layer, destination,
support and resume state fixed. Then compare

```text
(complete output premise, identity candidate, pending demotion, Facts.groupKey)
```

- Compare the complete singleton premise, including a ZERO premise
  carrying ordinary data. REACH, explicit control, ND premise sets,
  unsupported domains and unknown provenance end a group.
- Keep `true`, `false` and an unclassified identity distinct.
  Two unclassified results can share the same continuation when
  that is their actual state. Never infer origin from this flag.
- Require the same [native header](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Conclusions.kt#L82).
  It includes FLOW or TAINT, layer, output base, tail, ANY kind,
  field and mark exclusions and protection class. Both NORMAL and
  DEMAND are candidates in their own groups. A partial protection
  mask cannot be keyed directly. Use an existing split into
  [uniform memberships](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/FlowBackedProtection.kt#L13) or pass
  the packet through unchanged. A fully protected union must protect
  its entire new root.
- Paths, path depths and TAINT marks are trie contents. Preserve the
  exact and non-exact marks **at each path**. When the header agrees,
  these contents may differ. Never form a Cartesian product of paths
  and marks. Do not mix independent supports or origins by marking
  them as ordinary payload. Keep mixed-depth and mixed-mark cases
  behind the corrected consumers in sections 2 through 4.

These conditions replace the earlier backward-only, non-identity,
equal-depth, one-mark, unprotected RO restriction. A common premise
alone does not suffice. For example, two results with one premise
can have different identity flags, so a later alias guard can accept
only one of them.

### Scan and cost

```text
pending = empty
for each completed data result of this segment, in order
    if pending and result are eligible and their keys agree
        pending.tree = exact union(pending.tree, result.tree)
    else
        emit pending if present
        pending = result
emit pending if present
```

Keep the native order across incompatible results. For keys
`A, B, A` the two A packets remain separate. Use the existing
[trie union](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/TrieOps.kt#L112) and retain cancellation checks.
Read typed headers directly. Avoid enumerating paths for a group
test. Do not perform coverage, admission or a new kind join here.

For `k > 0` consecutive compatible alternatives G dispatches one
packet in place of `k`. Equal memberships occur once in the union.
Different memberships all remain. The scan compares adjacent results
at most `n - 1` times for `n > 0` outputs. Trie unions cost extra.
There is no bound here on the number of paths, total analysis time
or work at later statements.

## 6. Preserved contracts and open boundaries

- Keep field reads, writes, alias transfer, path matching, premise
  selection, demand intersection, C2 emission, PJ, PR, NZ1, C5,
  publication, summary subsumption and next-run demand construction.
  No RO promotion, synthetic callee or new pass summary is selected.
  The direct effects of A, R and C can change later edges and reports.
- Keep NORMAL and DEMAND, ZERO and REACH, protection transport,
  identity, demotion, source, sink, cleaner and observation semantics.
  Keep target joins, support, confirmation, report identity and
  multiplicity. Do not infer a report from a count of callbacks.
- Keep run-1 mark groups, requests and coverage, static carry,
  completion and writer validation. No new grounding support or
  field-sensitive writer validation is selected. Keep equality and
  hashing of compiled rules, stages, facts, subscriptions, store
  keys and reports. The Lean invocation token is a proof parameter.
  Do not put it in a Kotlin data class used for equality.
- A changes only ordinary restricted data calls. Preserve physical
  ingress, block links, method starts, borrowed and exceptional
  routes and explicit control. [`offerChild`](../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/MethodBlockRuntime.kt#L322)
  also offers a whole value after an admission test. Check ordinary
  block DATA against its own singleton admission and local link
  semantics. A proof for method C2 cannot justify changing block
  admission or discovery.

G must remain off for a continuation where partition invariance
is unresolved. This includes any affected block or stateful consumer.
A violation requires a reduced witness and a new scope review before
extending the fixes. Do not restore the incoming packet boundaries
as the semantic reference.

## 7. Proof coverage

The reference is executable. The models use finite lists for membership
and explicit output witnesses. The [tree definition](lean/ApSpec/AnyKindsOps.lean#L264),
[C2 and call reads](lean/ApSpec/PjPrOps.lean) and scalar kind tables
are reused. The legacy reductions model the failing decision on the
given inputs. The cache model checks both keys of each local PJ
start using [IP3](lean/ApSpec/SappImpl.lean#L408). The scalar reader
uses the normalized row key. Check both native keys in replay tests.

| Module | Checked result | Boundary of the result |
| --- | --- | --- |
| [TreeCall](lean/ApSpec/TreeCall.lean) | `scalar_replies_eq_applyAtCallR` ties the scalar data result to the existing call model. `same_image`, `mask_correct` and `restore_correct` justify filtering by complete successful images. `repartition` preserves starts, subscriptions, saved and live effects. | Fixed policy, local pairs, rows, views and single-member targets at the callee base. No inherited completion search, multi-member target join, scheduler or publication closure. |
| [TreeKinds](lean/ApSpec/TreeKinds.lean) | Coordinate join is commutative, associative and idempotent. `outputMap_append` covers deltas. `outputMap_congr` covers equal membership. `rowLeaf_facts` agrees with scalar `applyNew`. Raw row, limited row and cut maps respect repartition. | One fixed role and premise. A supplied function gives protection per source and raw result. The proof assumes correct decoding of partial masks and correct native restoration. |
| [ConclusionGrouping](lean/ApSpec/ConclusionGrouping.lean) | `key_spec` and `merge_guard` check compatibility and its preservation. `unpack_group` preserves ordered concatenation before duplicate removal. `packed_membership` preserves exact annotated membership after it. `dispatch_bound`, `strict_saving` and `Ex.sibling_cost` check the dispatch cost. | An invocation token fixes the input and continuation. The adapter supplies a valid typed header, segment boundaries and B2 exposure. List union models exact trie union. |
| [TreeRefinement](lean/ApSpec/TreeRefinement.lean) | `packed_view` allows a fixed per-leaf continuation. `group_call` preserves starts, PJ link pairs, subscriptions and effects. `group_kinds` preserves all three maps for every coordinate. | Composition through a per-leaf transfer. No assumption that arbitrary native packet operations already have this property. |

`Ex.all_sites` proves that two compatible siblings can become one
dispatch at all three producers for every positive run and either
direction. `Ex.forward_and_backward` checks F1 NORMAL FLOW, B2 with
and without exposure, and protected TAINT with a ZERO caller premise.
`Ex.path_mark_pairs` keeps two distinct path and mark pairs intact.
`Ex.header_barrier` keeps a WO result between two RO results.

`chain` proves that a sequence of steps preserves the ordered list of
effects and final data membership if each step respects equal input
membership. The step must include all state visible to a later step.
A producer with an effect that depends on packet count fails that
hypothesis. The theorem does not authorize delaying callbacks.

The [earlier stage merge analysis](call-stage-result-merging-analysis-proofs.md)
does not prove grouping of sibling paths. These new results do not
prove the full analyzer invariant either. In particular the runtime
must establish equivalence for native trie union, complete C2 evidence,
subscription deltas, protection, stores, blocks, and target and report
assembly. A native failure refines this model before a rule can ship.

From `spec/lean` run

```sh
lake build ApSpec
lake env lean tree-invariance-audit.lean
```

The [audit](lean/tree-invariance-audit.lean) checks every declaration
in the four modules and its dependencies. It permits only `propext`
and `Quot.sound`. It rejects classical choice and proof holes.

## 8. Acceptance tests and withdrawal

Start with failing native tests on the unchanged engine. Reuse the
[tree fixtures](../docs/reports/bidirectional-stirling-tree-invariance-20261221.md#reproduction)
and [grouping fixture](../docs/reports/bidirectional-stirling-pass-grouping-20261221.md#reproduction).
For each applicable case send both singleton orders, one tree,
overlap and duplicates. Publish the same row before and after the
offers. Test both direct replay and later notification.

| Case | Required observations |
| --- | --- |
| A, F3. `x.$(T)` and `x.f.$(T)` with a root FLOW STAR demand and a return of `x` | Only the root emits. Only `ret.$(T)` returns live. The exact return-field sink has zero confirmed entries for every partition. The old tree produced one. |
| A, B6. Sibling RO fields `first` and `second` with a concrete demand only for `first` and an independent root FLOW row | Starts agree. Only `first` subscribes. Only `y.first` returns, even from the grouped pass. |
| A, collisions and saved data | Preserve both eligible originals with distinct suffixes and protection when they share a cut image or start. Reject an unrelated third path. Keep saved replies with no start and live matches from another start. Check PJ links and target layers. |
| R. `x.[ro](T)` and `x.f.[ro](U)` through `x.* → ret.[ro]` | T gets RO and U gets RW in all orders. If the output excludes U, T still gets RO and U contributes nothing. |
| C. Limit two with a STAR premise, `x.f.*`, `x.f.f.f.$` and `x.g.g.g.*` | The two overflows give RW at `x.f.f` and WO at `x.g.g`. A protected overflow retains protection. |
| R and C controls | Same-coordinate RO and WO join to RW. Separate marks, exclusions, layers and protection stay distinct. Check partial masks, FLOW and TAINT, and a kind change that must redeliver. |
| G, aliases | Forward aliases to two fields of one base keep both. Reversed alias paths with the same image give one continuation. Keep the pass-over branch and the identity guard. Check a static alias writer in F1. |
| G, summaries | Compare one result list with its packed form. Keep independent publication, projection and view callbacks. A pending result stays separate through demotion. Compare SA resend, targets and saved cover state. |
| G, rules | Seven getter siblings give one dispatch and seven paths. Forward rules keep separate actions, source hits, mark requests, origins and sink support. Reversing the rule preserves seeds and captures. |
| G, headers | Exercise NORMAL FLOW, protected TAINT, mixed depths and different marks on different paths. Check every path and mark pairing. Vary kind, base, exclusions, layer and protection separately. A mask split must retain both classes. |
| G, boundaries | Check F1, B2 with and without exposure and later runs in both directions. Vary the full premise, identity, input, pending state, rule phase and stage. Check ND, REACH, missing origin and the sequence `A, B, A`. |

Add generated small packet partitions to these reductions. Check
the scalar oracle at the first differing operation before comparing
downstream effects. Exercise ordinary calls, targets, block DATA,
exceptional control, alias steps, static searches, run-1 requests,
cleaners and sources and sinks. Check equality, hash behavior and
report multiplicity with the existing data classes.

### Project gates

1. Use the [design guide](guide/design-guide.md) for isolated, flagged
   prototypes. Shadow each decision where possible. Test A, R and C
   separately against singleton delivery, then together with G off.
   Compare the simple scalar implementation and the optimized tree
   implementation. For G, compare with the same fixes enabled and G
   off. Enable one producer site at a time before combining sites.
   Compare exact duplicate removal alone with full trie union. Keep
   the existing rule suites.
2. Pin inputs, build, budgets, configuration, stop point and comparison
   baseline. Use a common F5 handoff for Stirling B6, then measure the
   full driver including F7. Run Stirling-PDF, Conductor and OWASP.
   Exclude ThingsBoard. Use one launch per measurement. Repeat only
   when a measurement cannot support a decision.
3. Count all and mixed offers, successful images and fallback queries
   for A. Count all row applications and cuts, trie nodes visited,
   partitions and additional packets for R and C. The 149 replays
   count selected conflicts only. For G record a histogram per run,
   producer, site and direction of output packets per input and
   complete premise. Count the eligible consecutive groups, exact
   repeats, unions of distinct paths, barriers and next dispatches.
   For a group of size `k` count `k - 1` avoided dispatches. Separate
   these from repeats across stages or callbacks. Measure packets
   after the next cut, fresh store deltas, trie work, allocation and
   time at the producer and its continuation. Retain the first input
   and key of each high-volume case for replay.
4. Compare local cells, saved and live reads, starts, targets, summary
   and demand edges, handoffs and report identities with multiplicity.
   Distinguish fewer local offers from fewer new edges across runs.
   Record provisional reports separately. Compare time and peak RSS
   in isolated processes. A paired engine timer cannot pass this gate.
5. Require equal confirmed findings against the pinned baseline and
   no worse wall time or peak RSS on each project. Stop on a changed
   finding. For a fix, reduce it against the singleton oracle and
   obtain a scope decision before changing the project baseline.
   G may introduce no semantic difference. Investigate frontier drift
   with a same-setting control and a replay of the first divergent
   event. An unexplained difference leaves the gate open.

Withdraw any failing rule. Do not compensate with a new promotion,
admission or demand rule. Keep G disabled until all its dependencies
and its own gates pass. The prior traces cover a cached Stirling model,
include instrumentation and an alias time limit, and supply no
isolated project gate for this proposal.
