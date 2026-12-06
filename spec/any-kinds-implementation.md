# Implementation proposal: `[any]` kinds

Status: PROPOSAL, 6 Dec 2026, branch `saloed/bidirectional`. No engine change yet. Spec:
[any-kinds.md](any-kinds.md), round 39 (`52bbbc158`). Formal model of this proposal:
[lean/ApSpec/AnyKindsImpl.lean](lean/ApSpec/AnyKindsImpl.lean) (NEW, 14 theorems). It builds on
`ApSpec.AnyKinds`, `ApSpec.AnyKindsEmission`, `ApSpec.AnyKindsOps` and `ApSpec.AnyKindsOpsExamples`. `lake build ApSpec`
passes. Axioms: `propext` and `Quot.sound` only.

This proposal follows [impl-proposal-guide.md](impl-proposal-guide.md) and [proof-guide.md](proof-guide.md). Two
questions are open (§Questions, Q1 and Q2). Each has an example. Each blocks one part only.

Paths are below `core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/` unless
stated. Line numbers are at `52bbbc158`.

**Labels.** CURRENT: the code does this today. NEW: the spec adds this. CHANGED: NEW replaces CURRENT. Evidence:
VERIFIED (read in the code), PROVED (Lean), ASSUMED (not proved; the check is given). A spec id (TR1, CA7, ST6, …)
points to a row of [any-kinds.md](any-kinds.md).

## Overview

> The spec gives each `[any]` leaf a kind: `ro`, `wo` or `rw`. A kind is a claim about all derivations of the leaf.
> The engine must carry the kind with the leaf, make it at each creation site, join it where two derivations meet,
> and deliver each change again. Then four readers use it: the key rule and ES1-ES3. The spec also changes C2 and C5
> in ways that do not read a kind (NF1, CP1, SC1, EA1, EE1, IA1-IA4, CL10).

Three steps. Each step is one commit series and one gate.

| Step | Content | Readers of the kind | Result change that the spec permits | Gate |
|---|---|---|---|---|
| 1 | C2: NF1, CP1, SC1, EA1, EE1 (the `entryExcl` payload); C5: IA1-IA4; the cleaner CL10 (the exclusion part) | none | EA1 closes the recall gap EAE1 (new routes); NF1 removes FLOW-form starts; CL10 adds an exclusion | §Gate G-1 |
| 2 | the `KindMap` payload; every creation site of §1-§3, §5.1 (NZ5c), §7.3; the store join and lift (§6); the delta with kinds and the re-delivery (DV1); the pair kind and `entryKind` (§7.3, PD5) | none (`entryKind` is built but C2 reads `rw`) | none: no reader, so no fact changes | §Gate G-2 |
| 3 | the readers: the key rule (§2.3) and ES1, ES2, ES3 (§4.1-§4.3) | all | the key rule: one N fact for one D reply (K1, K3, K9); DV1; ES1-ES3: fewer starts | §Gate G-3 |

Why this order: step 1 has no payload, so its gate isolates the C2 and C5 changes. Step 2 changes no fact, so its gate
is "results equal, events within DV1". Step 3 is the only step that can change a report through a kind.

**Parts.** Notation · Part I the payload · Part II creation · Part III stores and re-delivery · Part IV C2 · Part V C5 ·
Part VI the hand-off · Part VII readers · Inventory · Semantic scope · Proofs · Tests · Gate · Blind spots ·
Questions · Code map.

## Notation

### N.1 Spec terms (from [any-kinds.md](any-kinds.md), Notation and Kinds)

| Term | Meaning |
|---|---|
| fact | a `Conclusion`: base, path, tail (`$`, `*`, `[any]`, `[any-taint]`), mark (`*` FLOW or concrete TAINT), exclusion, layer (N or D) |
| `[k-any]` | an `[any]` leaf with the kind `k`. `[any]` facts are D and have the exclusion `∅` (`FlowTree` init, `Conclusions.kt:30-34`) |
| kind | `ro`: every part of the leaf region comes from a premise location. `wo`: every premise location reaches a part of the region. `rw`: no claim (CURRENT) |
| join `⊔` | `ro ⊔ ro = ro`, `wo ⊔ wo = wo`, else `rw` (K.4). The join holds on each derivation (`Kind.join_holds_left/right`) |
| row | a summary edge: premise member → conclusion leaf |
| start | a C2 initial fact (`InitialEmission`) |
| pair | a demand pair (entry, exit) with the NEW pair kind (§7.3) |
| `entryKind`, `entryExcl` | the join of the pair kinds and the intersection of the produced exclusions of the pairs of one entry pattern (PD5, EE1). Fixed in a run (K.4) |
| DV1 | a change of a stored kind (`ro → rw`, `wo → rw`) is delivered again, at most once per row (`changes_le_one`) |

### N.2 Terms of this proposal

| Term | Meaning |
|---|---|
| position | FLOW: the path of an `[any]` leaf of a `FlowTree` with tail `ANY`. TAINT: (path, mark) of an `any` mark of a `TaintTree` with `anyTail == ANY` |
| `KindMap` | a sparse map position → `RO` or `WO`. No entry = `RW`. It is a field of `FlowTree` and `TaintTree`, outside `equals` and `hashCode` |
| kinded delta | the delta of a merge: the positions that are new, and the positions whose joined kind is not the stored kind (§III.1) |
| `KindRule` | the rule that gives the kind of an `[any]` result in `EdgeApplication`: `Statement`, `Rule`, `Row(rowKind, ctx)`, `View` (§II.2) |
| `KindCtx` | the caller side of a row application: the start premise of the caller fact, run 1 or not, the direction, the read role (Lean `Ctx`) |
| `EntryInfo` | the value of the C2 entry index: `(entryKind, entryExcl)` (§IV.1) |

## Part I. The payload: `KindMap`

### I.1 Representation

```kotlin
/** Sparse kinds of the [any] positions of one tree. Only RO and WO are stored; no entry is RW.
 *  Invariant (Lean `KTree.Wf`): no RW entry; an entry only at a position of the tree. */
class KindMap private constructor(private val keys: LongArray, private val kinds: ByteArray) {
    fun kindOf(pos: PosKey): Kind              // entry, or RW
    fun isEmpty(): Boolean
    companion object { val EMPTY: KindMap }
}

enum class Kind { RO, WO, RW; fun join(o: Kind) = if (this == o) this else RW }

// PosKey: FLOW = the interned path node id; TAINT = (path node id, mark id). One Long.
class FlowTree(..., val tail: Tail, val kinds: KindMap = KindMap.EMPTY)      // kinds non-empty only for tail == ANY
class TaintTree(..., val anyTail: Tail, ..., val kinds: KindMap = KindMap.EMPTY)  // only for anyTail == ANY
```

Decision D1 (my call): a side map, not a kind in the leaf. Reasons:

* Interning merges equal nodes (`TaintAlgebra.intern`, `Trie.kt:140`). A kind in the leaf makes nodes of one position
  differ. That changes node identity, the `===` fast paths (`TrieOps.kt:33`) and every geometry map
  (`DiagonalRelations.kt:25`).
* `FlowGroup.insert` compares roots (`Groups.kt:37-49`). A kind in the leaf changes the CURRENT position law (R0).
* No entry = `rw` = CURRENT. A tree with an empty map is the CURRENT tree. So step 2 starts from CURRENT, and each
  lost entry is a sound loss, not a wrong claim (`rw_holds`).

The Lean model of a tree is `KTree` (`pos`, `entry`). `kindOf` is `entry.getD rw`.

### I.2 Equality and hashing

`FlowTree.equals/hashCode` (`Conclusions.kt:37-39`) and `TaintTree.equals/hashCode` (`:62-65`) do NOT read `kinds`.
`GroupKey` does not read `kinds`. Interner keys do not read `kinds`. So positions, groups and dedup stay CURRENT (R0).

Consequence: two trees that differ only in kinds are equal. Each site that keys on `Facts` and reads a kind of the key
must change (§I.4, rows K-*). Each site that drops an equal arrival must use the kinded delta (§III.1).

### I.3 Transport rules

Each operation that builds a tree from another tree follows one rule. The default is the sound one.

| # | Operation | Rule | Why |
|---|---|---|---|
| T1 | `withRoot(root)` (`Conclusions.kt:36`, `:60`) | drops the map (`EMPTY`) | the new root can have other positions; `rw` is sound |
| T2 | NEW `withSubRoot(root)`: a sub-part in the same coordinates (`minus`, `retain`, `subtract`, split by layer) | keeps the entries at the positions of `root` | a sub-part has the same derivations |
| T3 | merge (`mergeAddDelta`, `mergeAdd`, `union`) | `KindMap.merge` (§III.1) | K.4 |
| T4 | move: `prepend`, `graft`, rebase to another base | relocates the keys | the region moves with its kind (TR6, TR6', MV1-MV9) |
| T5 | cut (`limitFacts`, `Limit.kt:14-17`) | the cut kind (CT rows, `cutKind`) at the cut position | §II.3 |
| T6 | a tree from one leaf (`factsOf`, `ApManager.kt:164`) | the kind of the leaf (Lean `factsOf`, `kindList`) | NZ5 |
| T7 | `normalize` (`Reference.kt:378` in the model) | keeps the kind | TR14 |
| T8 | a creation site (§II) | the spec rule | §1-§3 |

Each `withRoot` call site (27 sites: `Groups.kt` 9, `Summary.kt` 3, `AlignedFlowRelations.kt` 3, `Limit.kt` 2,
`Run1SummaryAliases.kt` 2, `CrossLayerCover.kt` 2, and one each in `Filter.kt`, `FlowBackedCoverage.kt`,
`MarkCheck.kt`, `TrieOps.kt`, `FlowBackedSummaries.kt`) gets T1, T2, T3 or T4. Each of the 47 tree constructor sites
gets T5, T6 or T8. Test T-TRANSPORT checks each site (§Tests).

### I.4 Sites that drop or key by `Facts` (VERIFIED by a code sweep)

A same-position arrival stops at about a dozen gates. Each gate tests new positions or marks only. Each must pass a
kind change. The rule per class:

| # | Site | CURRENT | NEW |
|---|---|---|---|
| G-core | `ApManager.mergeAddDelta` (`TrieOps.kt:149-165`; null delta at `:141`, `:33`, `:152`) | delta = new positions; the merged tree is built from `old` | merged kinds by `KindMap.merge`; delta = the kinded delta (`deltaPos`). Most gates below use this function, so they pass a kind change with no other edit |
| G-group | `FlowGroup.insert` `:30`, `:32`; `addAll` `:69` (`sameRows`); `newPart` `:136`; `TaintGroup` `:243`, `:250`, `:273` | drop an arrival that adds no coordinate | add the kind-changed positions to the delta and to the packet (§III.2) |
| G-reach | `ConclusionGroup` `:451`; `MethodEdges.kt:113` | REACH bit | no change: `Reach` has no `[any]` leaf |
| G-ident | `MethodEdges.kt:132` (identity bit, no `Facts` kept) | identity image as one bit | no change. ASSUMED A-START: a start has no `[any]` leaf (§Proofs). NEW `check(f.kinds.isEmpty())` at the bit store |
| G-geom | `DiagonalRelations.kt:25`, `:132`, `:179` (rows `FlowNode → Masks`) | geometry only | the row key is (geometry, path kinds). A relation with other kinds is another row |
| G-batch | `NeutralBatchWorklist.kt:34`, `NeutralRelationBatch.mergeIfSameGeometry` `:25-30` | a queued batch takes the marks of an equal-geometry batch | `geometryKey` includes the template kinds per path. `decode(mark)` (`:36`) keys the kinds by (path, mark) |
| G-step | `BlockRunState.kt:752` (`items` by `(PremiseKey, Facts)`); `RunMethodCallServices.kt:44`, `:55` (`PlanFact`) | the first value stays | join the kinds of the second value into the kept item. The item is not yet processed, so no re-delivery is needed |
| G-input | `CallerInputValues.kt:76` → `CalleeSubscriptions.kt:43` → `SubscriptionManager.kt:36`; `AddedFacts.kt:53` → `RunMethodCallServices.kt:331`; `BlockSummaryLinks.kt:102` | a caller input with no new coordinate is not replayed | the kinded delta replays the stored publications against the changed caller kinds (`callKind` reads the caller kind, CA4, CA9, MV1-MV7) |
| G-sub | `SubscriptionManager.kt:117` (`Subscription.equals` reads `added`) | the first `added` stays | the `added` payload joins its kinds (T3) |
| G-pub | `RunSummaries.kt:27` → `FlowBackedSummaries.kt:101`, `:103`, `:108`, `:112`; `PublicationIndex.kt:37`, `:44-46`; `SummaryStorage.kt:62-63` | an empty delta stops the delivery | the kinded delta reaches `SubscriptionManager.kt:250` (DV1) |
| G-loop | `MethodBlockRuntime.kt:119`, `:601` (loop fixpoint); `:592` (`crossLayerRemaining`) | drops same-position completions | the kinded delta re-routes a kind change once |
| G-rule | `KaryJoin.kt:18`; `ConjunctionStore.kt:49`, `:103`; `RulePredicateStore.kt:270`; `Run1OriginPredicateStore.kt:333`; `Run1OriginConjunctionStore.kt:51`; `NormalRuleContributorStore.kt:140`; `Run1PointResume.kt:89-92` | drop an equal input | no change: a rule condition reads no kind (§3.1 SK1, CO1, CO2: a pattern has no kind; PD7) and a rule result is `rw` (TR10, BR9) |
| G-query | `DemandResultCoverage.kt:157` (`ExactDemandResults`); `DemandScalarStreams.kt:5-6`; `PreparedOutputPrograms.kt:52` | a query-local set of positions | join the kinds of equal members (NZ5). The C5 result carries the kind (§V.2) |
| G-rebuild | `BlockRunState.kt:865`; `LoopOutputRestriction.kt:69` (`ap.factsOf` from leaves) | rebuilds from positions | T6 from the leaf kinds, not `rw` |
| K-memo | `RunMethodCallServices.kt:25` (`(MethodKey, CallerRef, Facts) → SavedCover`); `MethodBlockRuntime.kt:494`, `:501`; `LoopQueryScratch.kt:9`, `:34`, `:40`; `RecordStore.kt:129-130` | memo by `Facts` equality | the key is `(Facts, KindMap)` where the cached value reads a kind of the key (a row application, `callKind`). A key whose value reads no kind stays (records, `LoopObservedMember`, `LoopOutputRestriction.kt:42`, `:190`) |
| — | `PersistedSummaryReplay.kt:20`; `LoopConsumerObservation.kt:99` | per call / per observation | no change |

The intra-procedural path-edge store (`BlockRunState.kt:695`, `:706` → `MethodEdges.kt:123` packed
`FlowBackedSummaries`, `:128` `ConclusionGroup`; the batch path `:632` → `DiagonalRelations`) is G-core, G-group and
G-geom. Its NEW behaviour is Q2.

## Part II. Creation (spec §1-§3, §5.1)

### II.1 One kind function per edge origin

`ApOps.applyCompiledEdge` (`ApOps.kt:42`) has three callers. Each passes a `KindRule`:

| Caller | Edges | `KindRule` |
|---|---|---|
| `ApOps.applyEdge` `:14-33` | statement edges (`statementEdge = true`) and rule edges | `Statement(premise, run1, dir)` or `Rule` |
| `applySummaryPart` `Summary.kt:150` | summary rows | `Row(rowKind, ctx: KindCtx)` |
| `applyRecordLeafPart` `Summary.kt:171` | record views (§2.4) | `View` |

`CompiledEdge` (`EdgeApplication.kt:12`) is a plain class with identity equality. It gets no field. So the edge cache
`e.compiled` (`ApOps.kt:35-39`) does not change.

```kotlin
sealed interface KindRule {
    data class Statement(val start: InitialAp, val run1: Boolean) : KindRule   // §1, Lean `stepKind`
    object Rule : KindRule                                                      // §3: TR10, BR9, CO2 → RW
    data class Row(val rowKind: Kind, val ctx: KindCtx) : KindRule             // §2.1 callKind, moveKind
    object View : KindRule                                                      // §2.4: RV1, RV2 → WO
}
class KindCtx(val start: InitialAp, val run1: Boolean, val dir: Direction, val role: SummaryReadRole)
```

`EdgeApplication` gets `kindRule`. Each `results.flow(DEMAND, …, ANY)` and each `results.taint(…, ANY)` call gets the
kind of its contribution. `Results` (`ApOut.kt:17-45`) keeps a `KindMap` per key and joins it on `mergeAdd` (T3).
`flush` passes the map to `m.flowTree`/`m.taintTree`.

### II.2 Statement kinds (`KindRule.Statement`)

The function follows Lean `stepKind` (`AnyKinds.lean:744`) and the §1 tables. `starId` = the STAR fact keeps its
identity claim: N, or D in a restricted run (K.2).

```kotlin
// one contribution of EdgeApplication.flow/taint to an [any] result
fun statementKind(at: Contribution, ce: CompiledEdge, fact: LeafView, rule: KindRule.Statement): Kind = when {
    at == ABOVE && fact.tail == STAR ->                       // a read from above: the promotion
        if (!starId(fact, rule.run1)) RW                       // TR3a', BR7a
        else if (ce.exclusion.isEmpty) RO else RW              // TR1, TR3, TR3c, BR1, BR7, BR7c; CL11
    at == ABOVE && fact.tail == ANY ->
        if (fact.kind == RO && ce.exclusion.isEmpty) RO else RW   // TR4, TR5, BR5, MV7
    ce.toTail == STAR && fact.tail == ANY ->                   // a move of the region
        if (ce.exclusion.admits(firstBelow)) fact.kind else RW // firstBelow: the first accessor of the fact path
                                                               // below the edge source path; TR6, TR6', BR4, BR4';
                                                               // TR7, BR6 (the keep with {g})
    else -> RW                                                 // a may edge (Rule), cleaner residuals
}
```

| Site | Spec rows | Kind |
|---|---|---|
| `EdgeApplication.flow` above hits `:83-95`, at-leaf `:104-112`, non-STAR `:114-125`; `taint` `:135-166` | TR1-TR9, TR14, BR1-BR7c | `statementKind` |
| `Clean.kt` residuals; `:202` (CL10, §II.4) | CL3, CL4, CL6, CL7, CL7', CL8, CL10-CL13 | `RW` |
| `CaptureTree.kt:62-69`, `:504-515` (the B seed) | S3 | `RO` (`start_identity`) |
| `Run1StaticService.kt:409-424` | S2 | `RW` |
| rule edges (`KindRule.Rule`) | TR10, BR9, CO2 | `RW` |

### II.3 Cut kinds (`Limit.kt`)

`limitFacts` cuts a leaf at the field limit to `[any]` D with `∅` (`Limit.kt:14-17`). NEW: the cut leaf gets
`cutKind(premise, run1, leaf)` (Lean `cutKind`, `AnyKindsOps.lean:954`). Leaves that the cut moves to one path join
(K.4).

```kotlin
fun cutKind(premise: InitialAp, run1: Boolean, leaf: LeafView): Kind = when (leaf.tail) {
    ANY      -> if (leaf.kind == WO) WO else RW                                     // CT3, CT4, CT5, CT10
    STAR     -> if ((leaf.layer == NORMAL || !run1) && premise.tail == STAR &&
                    leaf.exclusion.isSubsetOf(premise.exclusion)) WO else RW         // CT1, CT2, CT9
    EXACT    -> if (premise.tail == EXACT && (!premise.mark.isStar || leaf.exclusion.isEmpty)) WO else RW  // CT6, CT6x, CT6', CT8
    ANY_TAINT -> RW                                                                  // CT7
}
```

`limitFacts` gets the premise and `run1`. Callers: the statement cut, the call cut (Lean `limitNew` in `applyNew`), and
the C5 cut (NZ5c, §V.2).

### II.4 CL10 (step 1 and step 2)

`Clean.kt:202` (`else -> put(Layer.DEMAND, at, tail, removed, c.exclusion)`), for a TAINT `*` fact, a cleaner path
that ends in `[*]` below the fact path (`d` = the depth of the cleaned field):

```kotlin
// CURRENT: x.*(T)/excl D, no exclusion added
// NEW (CL10):
put(Layer.DEMAND, at, Tail.STAR, removed, c.exclusion.add(path[d]))            // x.*(T)/(excl ∪ {f}) D
if (d < path.size - 1)                                                          // no residual one accessor below
    putResidual(Layer.DEMAND, path.take(d + 1), Tail.ANY, removed, kind = RW)   // x.f.[rw-any](T) D
```

Step 1 lands the exclusion and the residual with no map (`rw`). Step 2 adds nothing here: `RW` is no entry. Run 1: the
run-1 cover drops `{f}` later (DS5); no change here.

### II.5 Row kinds (`KindRule.Row`)

`callKind` and `moveKind` follow Lean `callKind` and `moveKind` (`AnyKindsOps.lean:1308-1356`) line by line. They read
the caller leaf (tail, kind, exclusion, layer, relative position) and the row premise. They read the row conclusion only
through its tail with the kind, its exclusion and its layer (`callKind_leaf_free`). So:

* `leafKinds` (`Summary.kt:184`) splits each `[any]` group by kind: one `CompiledEdge` per (tail, mark, kind) that occurs.
  The graft predicate selects the leaves of that kind. A group with no map entry gives one edge, as CURRENT.
* A STAR-target group needs no split: `moveKind` takes the kind from the caller leaf.

```kotlin
is FlowTree -> if (g.tail != Tail.ANY || g.kinds.isEmpty()) listOf(CURRENT edge)
               else Kind.entries.mapNotNull { k ->
                   val part = g.leavesOfKind(k) ?: return@mapNotNull null        // T2 restriction
                   SummaryLeafKind(edge(...), rowKind = k) { graftSummary(m, part.root, LEAF, it) }
               }
```

The result of one edge is grafted under each row leaf. The graft relocates the result kinds (T4).

## Part III. Stores and re-delivery (spec K.4, §6, DV1)

### III.1 `KindMap.merge` and the kinded delta

```kotlin
// Lean `merge`, `deltaPos` (AnyKindsImpl.lean §1-§2)
fun merge(old: Tree, new: Tree): KindMap = entries at p ∈ pos(old) ∪ pos(new):
    p in both  -> if (old.kindOf(p) == new.kindOf(p)) old.entry(p) else none   // equal kinds keep; else RW
    p in old   -> old.entry(p)
    p in new   -> new.entry(p)
fun deltaPos(old, new, p) = p ∈ pos(new) && (p ∉ pos(old) || merged.kindOf(p) != old.kindOf(p))
```

`mergeAddDelta` returns the merged tree with `merge` and a delta tree. The delta root is the CURRENT delta root plus the
kind-changed positions (`withSubRoot` of `new`). The delta map is the merged map on the delta positions.

PROVED: `merge_kind` (the K.4 join at each position), `merge_wf`, `delta_kind` (a delta carries the final kind),
`delta_cur` (with empty maps the delta is CURRENT), `redelivery_once` and `deliveries_le_two` (a position is delivered
at most twice: new, then one change to `rw`), `view_step` and `view_seq` (a subscriber that merges the deltas holds the
store, for each arrival order).

### III.2 The store insert with join and lift (§6, LJ1-LJ3)

`FlowGroup.insert` (`Groups.kt:20-57`) and `TaintGroup.insert` (`:218-397`) keep the CURRENT position law. NEW:

| Case (spec `insertNEW`) | Site | NEW |
|---|---|---|
| equal position | `mergeAddDelta` `:32`; LJ2 `:37-49` (one root and tail, other mark exclusions) | join (ST1-ST5). LJ2: a derivation that loses a mark gives `rw` (LF9, ST10) |
| the arrival is covered | `subtractSubsumed` `:183-204`, TAINT `:372` | the covered part is dropped (CURRENT). Each stored row that covers it joins `lift(covered)` (LF1-LF8, ST6-ST6d, ST9, ST9a, ST11). The changed rows go to the delta |
| the arrival covers stored rows | `canonicalize` `:86-101`, TAINT `:285`; `compactPacket` `:163-181` | the covered rows go (CURRENT); the new row joins their lifts (ST7-ST7b) |

```kotlin
// subtractSubsumed with the lift: test the cover against the ORIGINAL arrival (Lean `subtractLift`)
var rest = pending
for (i in list.indices) {
    val covered = coveredPart(list[i], pending)          // from `pending`, NOT from `rest`
    if (covered != null) liftInto(i, covered)            // list[i].kinds ⊔ lift(covered); a change goes to the delta
    rest = rest?.let { minusCovered(list[i], it) }
}
```

PROVED: `subtractLift_eq_insertNew`. The loop that tests against `rest` misses a second covering row
(`naive_lift_misses`: a must row and an `[ro-any]` row both cover `ret.f.g.[any-taint](T)`; the second stays `ro`).

`lift` follows Lean `lift` (`AnyKindsOps.lean:1039`). It needs the premise exclusion and `run1`. `ConclusionGroup`
(`:435`) gets a `LiftCtx(premiseExclusion, run1)` from its store.

### III.3 Other covers (LJ4-LJ10)

| # | Site | NEW |
|---|---|---|
| LJ4 | `removeFlowCovered` (`FlowBackedCoverage.kt:39-56`, via `FlowBackedSummaries.normalize` `:136-149`) | open: Q1 |
| LJ5, LJ6, LJ10 | `removeAlignedFlowCovered`, `mergeMustOverlap`, `promotion`, `mergeSpanExclusions`, records | no `[any]`: no change |
| LJ7 | `packRestrictedSelections` (`Demand.kt:128-130`), `finalMembershipPart` (`AlignedFlowRelations.kt:44-65`) | join (T3) |
| LJ8 | H1S `subsumeTaintLane` (`Groups.kt:398`) via `HandoffLaneNormalization.kt:11-46` | lift-join into the pair kind of the covering row (§VI) |
| LJ9 | HZ `crossLayerRemaining` (`CrossLayerCover.kt:21-62`) | no change: the covered D part leaves the hand-off (HS1) |

### III.4 Re-delivery of a row (DV1)

With G-core and G-pub, a kind change of a stored row is a delta. The delta goes the CURRENT way:
`BlockRunState.kt:963` → `Publication(premise, delta)` `:966` → `SummaryStorage.kt:62` → `PublicationIndex.kt:37` →
`SubscriptionManager.kt:250` → `:291` → `applySummary` (`:233`) → `RunMethodCallServices.kt:741`. The caller applies
the row again with the new kind. The fact of the first application stays (DV1: sound on its derivation). The block path
(`BlockRunState.kt:967` → `BlockSummaryLinks.kt:126`) is the same.

## Part IV. C2 (spec §4, §7.4)

### IV.1 The entry index carries `EntryInfo`

```kotlin
data class EntryInfo(val kind: Kind, val excl: ExclusionSet)   // PD5, EE1
// DemandStore.Builder (store/DemandStore.kt:425-465, index :543-560)
add(pair):  key = (method, owned pattern)                       // CURRENT key, no kind, no exclusion
            info[key] = info[key]?.let { EntryInfo(it.kind.join(pair.kind), it.excl ∩ pair.entryExcl) }
                        ?: EntryInfo(pair.kind, pair.entryExcl) // PD1: join, not "first wins"
index():    entries.add(demand.entry, infoOfEntry(demand.entry)) // join over the pairs of the entry pattern
```

Control pairs and the static carry are `EntryInfo(RW, ∅)` (PD2, SC1, EE-S3). PROVED: `indexKind_eq_entryKindOf` (the
index gives `entryKindOf`; with `fold_perm`, for each pair order). The store is frozen at `build()`, so `EntryInfo` is
fixed in a run (K.4, VK1-VK4).

`DemandStore.initials` (`:157-199`) passes the `EntryInfo` of each visited entry to `InitialEmissionResults.offer`
(`DemandResultCoverage.kt`) and on to `RestrictedInitialPolicy.emitAdmissions`. The `offered` dedup key
(`entry to actual`) stays: `EntryInfo` is a function of `entry` in a run.

### IV.2 `emitNew`

The code follows Lean `Policy.emitNew` (`AnyKindsOps.lean:874-890`):

```kotlin
// RestrictedInitialPolicy.emitAdmissions(demand, actual, layer, info): List<InitialEmission>
ea1(demand, actual)?.let { return listOf(admit(it, actual, layer)) }                 // EA1 (§4.4), first
val below = demand.path.size < actual.path.size && actual.path.startsWith(demand.path)
if (demand.tail == STAR && below && !info.excl.admits(actual.path[demand.path.size])) // EE1 (§4.5)
    return emptyList()
if (demand.tail == ANY && info.kind == RO) return when {                              // step 3: ES1, ES2
    !below -> listOfNotNull(emitAdmission(demand.with(tail = STAR, excl = ∅), actual, layer))
    !demand.mark.isStar -> emptyList()                                                // ES2f
    emitAdmission(demand, actual, layer) != null -> listOf(companion(demand))         // ES1f
    else -> emptyList()
}
if (demand.tail == ANY && info.kind == WO && below)                                    // step 3: ES3
    return listOfNotNull(emitAdmission(demand, actual, layer))
val primary = emitAdmission(demand, actual, layer) ?: return emptyList()              // NF1: no FLOW form
return if (demand.mark.isStar && companionApplies(demand, actual))                    // CP1
    listOf(primary, companion(demand)) else listOf(primary)
```

| Rule | Step | CURRENT site | Change |
|---|---|---|---|
| NF1 | 1 | `emitAdmissions` `:77-79` (FLOW form) | removed |
| CP1 | 1 | companion `:80-84` | only when `demand.mark.isStar` |
| EA1 | 1 | `emit` `:53-62` (above) | NEW first case; start `x.q.*(boundMark)/∅` (Lean `Policy.ea1`) |
| EE1 | 1 | `emit` `:17` (`normalizeDemandFieldExclusion` drops the FLOW STAR exclusion) | test the first accessor below against `info.excl` |
| ES1, ES2 | 3 | at/above `:30-39`, below `:40-51` | as above |
| ES3 | 3 | below `:40-51` | primary only |

In steps 1 and 2, `info.kind` is not read (the two `ANY` branches land in step 3).

### IV.3 The entry walk for EA1

`FrozenDemandTrie.kt:129-133`: `if (kind == INITIAL_C2 && !actual.fact.tail.isAny) return values(node)…` stops the
walk at the added fact path. EA1 needs the entries below a STAR added fact. NEW:
`if (kind == INITIAL_C2 && actual.fact.tail == Tail.EXACT) return values(node)…`. A STAR added fact walks the subtree
(as an `[any]` added fact does today).

### IV.4 SC1

`DemandStore.kt:177` offers the static carry entry `staticCarry(leaf).entry`. NEW: the entry with `MarkSlot.STAR`
(Lean `carryEntryNew`), `EntryInfo(RW, ∅)`.

## Part V. C5 (spec §5)

### V.1 IA1-IA4

| Rule | Site | Change |
|---|---|---|
| IA1 | `canEmitInitial` `:90-110`, `canStoreInitial` `:113-127` | add `aboveImage` (Lean `Policy.aboveImage`); remove the FLOW-form clause `:123-126` (NF1) |
| IA3 | `DemandStore.kt:79`, `:247` (`byEntry.lookupPrefixes`) | `byEntry.around`: entries at, above or below the start path (Lean `around`) |
| IA2, IA4 | `EntryRestrictionTicket.prepare` (`Demand.kt`) | as Lean `canStoreInitialNew` |

### V.2 The kind through C5

| Step | Site | NEW |
|---|---|---|
| NZ1 | `normalizeFlowSummary` (`FlowSummaryNormalization.kt`) | keeps the kind (T7); LX: a `wo` that loses an exclusion turns `rw` (§5.1, NZE) |
| restrict | `ops.restrict` in `offerDataPair` (`DemandStore.kt:271-300`) | Lean `restrictNew`: at or below the exit the row kind stays; above the exit `ro` stays and `wo` gives `rw`. `Conclusion` is a data class, so the kind goes in a wrapper `KindedConclusion(c, kind)`, not in `Conclusion` |
| NZ5 | `packRestrictedSelections` (`Demand.kt:122-132`) | `factsOf` with the kind (T6); `mergeAddDelta` joins (LJ7) |
| NZ5c | `ops.limit(kept, budget, …)` in `offerDataPair` | `cutKind` with the premise member and `run1` (§II.3) |

The restriction does not read the pair kind (§8.2). So C5 needs no `EntryInfo`.

## Part VI. The hand-off (spec §7.3)

| # | Site | NEW |
|---|---|---|
| HN-payload | `projectSummaryGuidance` (`HandoffCompactor.kt:111-125`) | each pair gets `pairKind(members, leaf, member)` (Lean `pairKind`, DC1-DC14) from the leaf kind in the row map; `entryExcl` = the leaf exclusion before `guidancePattern` (`StaticGuidance.kt:50`) drops it (EE1, HN7) |
| PD1 | `DemandStore.Builder.add` `:425-465` | equal keys join the kinds and meet `entryExcl` (§IV.1) |
| LJ8 | H1S `subsumeTaintLane` | a covered coordinate lift-joins into the pair kind of the covering row (PD3) |
| DC14 | `projectTargetGuidance` `:127-131` | Target entries: no kind |

`PairedDemand` and `DemandPattern` keep their equality. The kind and `entryExcl` are payload fields outside the key.

## Part VII. Readers (step 3)

### VII.1 The key rule (§2.3)

In `EdgeApplication`, with `KindRule.Row(RO, ctx)`, a FLOW row (`ce.fromMark` and `ce.toMark` STAR, `ce.fromTail ==
STAR`), forward, not run 1, the caller leaf an N must leaf:

```kotlin
// flow(): above hit (:89-93) and the at-leaf of the non-STAR branch (:114-125); taint(): :143, :161-163
if (keyFires(ctx, leaf, ce)) results.flow(NORMAL, ExclusionSet.Empty, mx, node, Tail.ANY_TAINT)   // [any-taint]/∅ N
else results.flow(DEMAND, ExclusionSet.Empty, mx, node, Tail.ANY, kind = callKind(...))         // the D reply
```

`instanceCovers` above is the walk test `c.exclusion.admits(fromPath[depth])` (PROVED `instanceCovers_above`). At the
premise it is `c.exclusion ⊆ ce.exclusion`. The at-leaf contribution and the kids below are split: the kids give the
`rw` D reply (K5). `keyFires_leaf_free` shows that one edge per kind decides the rule for all its leaves.

### VII.2 ES1-ES3

The two `ANY` branches of §IV.2.

## Inventory: each application and storage point

| Point | Step | Rule |
|---|---|---|
| statement and rule edges (`ApOps.applyEdge`) | 2 | §II.2 |
| summary rows (`applySummaryPart`) | 2 (kinds), 3 (key rule) | §II.5, §VII.1 |
| record views (`applyRecordLeafPart`) | 2 | `View` → `WO` (RV1, RV2) |
| cleaners (`Clean.kt`) | 1 (CL10), 2 | §II.2, §II.4 |
| cuts (`Limit.kt`) | 2 | §II.3 |
| intra-procedural edges (`MethodEdges`, `DiagonalRelations`, batches) | 2 | §I.4 G-core, G-geom, G-batch; Q2 |
| method and block summary stores (`RunSummaryStore`, `FlowBackedSummaries`, `ScopedEdgeStore`, `PublicationIndex`) | 2 | §III |
| caller inputs and subscriptions | 2 | §I.4 G-input, G-sub |
| C2 (`RestrictedInitialPolicy`, `DemandStore.initials`, `FrozenDemandTrie`) | 1, 3 | §IV |
| C5 (`offerDataPair`, `packRestrictedSelections`, `EntryRestrictionTicket`) | 1, 2 | §V |
| hand-off (`HandoffCompactor`, `DemandStore.Builder`, H1S, HZ) | 1 (EE1), 2 | §VI |

## Semantic scope

**Major changes (all from the spec; none added here).** C2: NF1, CP1, SC1, EA1, EE1, ES1-ES3. C5: IA1-IA4, the kind
through NZ1/restrict/NZ5/NZ5c. Facts: the kind payload, its creation and join. Stores: the lift and DV1. Calls: the key
rule. Cleaners: CL10.

**CURRENT vs NEW per step.** Step 1 = the spec C2/C5/CL10 rows with all kinds `rw`. Step 2 = step 1 plus the payload;
no fact changes; new events only by DV1 and by the G-input replays. Step 3 = the spec.

**Affected invariants.** R0 per operation (§8.1): positions and counts stay CURRENT (`insert_forget`, `merge_kind`
does not touch `pos`). The C2 contract and EM1 (PROVED in the spec, §4). The identity-bit store needs A-START.

**Hidden-change check.**

| Item | Check | Result |
|---|---|---|
| `FlowTree`, `TaintTree` equality and hash | `kinds` is not read | positions, groups, dedup unchanged (§I.2) |
| `GroupKey`, interner keys | `kinds` is not read | unchanged |
| `CompiledEdge` | no field added; identity equality | the edge cache unchanged |
| `Conclusion` (data class) | not changed; `KindedConclusion` wraps it | equality unchanged |
| `PairedDemand`, `DemandPattern` | payload outside the key | `Builder` keys unchanged |
| `Subscription.equals` (reads `added`) | `added` joins (G-sub) | unchanged key |
| `NeutralRelationBatch.geometryKey`, `DiagonalRelations` rows | CHANGED: the key reads the kinds | an equal geometry with other kinds is another batch or row. With all maps empty: CURRENT |
| K-memo keys | CHANGED where the value reads a kind | with all maps empty: CURRENT |
| `EdgeApplication` with `KindRule` | the result positions and layers do not depend on `KindRule`, except the key rule in step 3 | Lean `applyNew` maps each `applyRaw` result to one result at the same path (spec §8.1, `key_rule_count`, `key_rule_paths`) |

No unselected major change is added. Decisions of this proposal (D1 side map, the per-kind edge split, the G-* site
rules) are representation choices with an R0 proof or a "CURRENT with empty maps" check.

## Proofs

### Theorems

| # | Claim | Status | Lean (`ApSpec.AnyKindsImpl` unless stated) |
|---|---|---|---|
| P.1 | The sparse merge computes the K.4 join at each position and keeps the map invariant | PROVED | `merge_kind`, `merge_wf`, `join_ne` |
| P.2 | A delta position carries the final kind; with empty maps the delta is CURRENT | PROVED | `delta_kind`, `delta_cur` |
| P.3 | A stored position is re-delivered only on `ro → rw` or `wo → rw`; each position is delivered at most twice | PROVED | `redelivery_once`, `deliveries_le_two` |
| P.4 | A subscriber that merges the deltas holds the store, for each arrival order | PROVED | `view_step`, `view_seq` |
| P.5 | `callKind`, `moveKind` and `keyFires` do not read the conclusion path: one edge per kind serves a group | PROVED | `callKind_leaf_free`, `keyFires_leaf_free` |
| P.6 | The lift loop against the original arrival is the spec insert; against the rest it misses a row | PROVED | `subtractLift_eq_insertNew`, `naive_lift_misses` |
| P.7 | The builder index gives `entryKindOf`, independent of the pair order | PROVED | `indexKind_eq_entryKindOf`; `AnyKinds.fold_perm` |
| P.8 | The walk test above the premise is `instanceCovers` | PROVED | `instanceCovers_above` |
| P.9 | The spec rules (creation, C2, C5, store, hand-off, key rule) | PROVED in the spec | `ApSpec.AnyKinds`, `ApSpec.AnyKindsEmission`, `ApSpec.AnyKindsOps` (153 example checks) |
| P.10 | Dropping a map entry is sound (T1) | PROVED | `AnyKinds.rw_holds` |

### Concept and optimization

| # | Optimization | Concept | Equivalence |
|---|---|---|---|
| O1 | sparse `KindMap` (no `rw` entry) | a kind at each `[any]` position | P.1 (`merge_kind`: `kindOf` of the sparse merge = the join) |
| O2 | the kinded delta, one per arrival | re-deliver the whole stored tree on each change | P.4 (the subscriber view equals the store) |
| O3 | one `CompiledEdge` per (tail, mark, kind) | one application per row leaf | P.5; with one kind per group: CURRENT |
| O4 | the aggregated `EntryInfo` in the index | the fold over the pairs at each C2 call | P.7 |

### Assumptions (model versus production)

| # | Assumption | Status | Check |
|---|---|---|---|
| A-START | No start has an `[any]` leaf, so an identity image has no kind (G-ident) | ASSUMED; the C2 starts of Lean `emitNew` have tails `*`, `$`, `[any-taint]`. The B condition seed `y.[ro-any](T)` (S3) is a fact under the ZERO premise (B10), not an identity image | `check` at `MethodEdges.kt:132`; T-START |
| A-TREE | A tree is the set of its leaves: a kind per position is a kind per leaf | ASSUMED (the model works per row) | T-TRANSPORT |
| A-GATE | §I.4 lists every gate that drops a same-position arrival | ASSUMED (one code sweep) | T-REDELIVER on each store class |

## Tests (write them first)

| # | Test | Kind |
|---|---|---|
| T-ORACLE | for small facts and rows, the engine result kinds equal Lean `applyNew`, `emitNew`, `restrictNew`, `insertNew`, `buildNew` (the `AnyKindsOpsExamples` cells) | differential, `Reference.kt` + Lean values |
| T-TRANSPORT | each `withRoot` and constructor site: a tree with `RO`/`WO` entries keeps them (T2, T4), drops them (T1) or computes them (T5, T6, T8) as §I.3 says | unit |
| T-MERGE | `mergeAddDelta` with kinds: ST1-ST11, the delta has the changed positions | unit |
| T-REDELIVER | a decayed row reaches a subscribed caller once; a second decay does not occur (P.3) | engine |
| T-LIFT | two covering rows both take the lift (`naive_lift_misses` as a unit test) | unit |
| T-C2 | every C2 cell of the spec (§4 matrices, EAE1, VK1-VK4, EE1) | unit, from `AnyKindsOpsExamples` |
| T-KEY | K1-K13 | engine |
| T-START | no start with an `[any]` tail (A-START) | engine, all analysis tests |
| T-EMPTY | with all maps empty, step 2 gives the step-1 facts and events | engine |
| analysis tests | the analysis test suite (the recall gate; about one minute) | each step |

## Gate

| # | Step | Criteria |
|---|---|---|
| G-1 | 1 | analysis tests pass; reports equal on the gate projects, or each difference traced to EA1 (EAE1) or NF1 and reported; Stirling run-7 storm rate measured (G1, open in the spec) |
| G-2 | 2 | reports equal to G-1; the events differ only by DV1 and G-input replays (count per cause on a proto branch, B2) |
| G-3 | 3 | reports: every source/sink pair kept; a change only by DV-N with a sound produced fact (spec, Reports) |

Memory gates run solo (no parallel arms).

## Blind spots

| # | Blind spot | Check |
|---|---|---|
| BS1 | a gate missed by the sweep (A-GATE) | T-REDELIVER per store class; a debug-only assert on a proto branch: no `Facts` equal by position with another `KindMap` is dropped |
| BS2 | DV1 volume (spec B2) and the G-input replays | count per cause, proto branch only |
| BS3 | a K-memo key that should read the kind but does not | T-ORACLE on calls with two caller kinds |
| BS4 | the per-kind split in `leafKinds` triples the work for mixed groups | measure; P.5 permits a later `pick` form if needed |

## Questions

### Q1. LJ4: the kind of a FLOW row that covers TAINT leaves of another premise

`removeFlowCovered` (`FlowBackedCoverage.kt:39-56`) drops TAINT `[any](T)` leaves of the TAINT premise that the FLOW
`[any]` row of the FLOW premise covers (the same locations, `flowInitialForCoverage` `:7-13`). The spec says "lift-join
into the FLOW row" (LJ4). Lean `lift` gives `rw` on a mark mismatch (`covering.mark.isStar && covered.mark !=
covering.mark`). The §6 text defines `lift` for the same premise. B17 is open.

Example (F, the same callee `m`, two starts of one path):

```
FLOW start x.*/∅:      row x.*/∅    → ret.[ro-any]    D      (TR1 at ret = x.f)
TAINT start x.*(T)/∅:  row x.*(T)/∅ → ret.[ro-any](T) D      (TR3)
removeFlowCovered drops the TAINT leaf. Then:
  (a) Lean lift (mark mismatch):  FLOW row ro ⊔ rw = rw   → one re-delivery; K1 at a caller gives r.[rw-any] D
  (b) lift by the TAINT leaf kind (LF rows; at the position: ro): FLOW row stays ro → K1 gives r.[any-taint]/∅ N
```

(b) is sound when a TAINT `[ro-any]` leaf comes only from value flows, which are FLOW flows too. TAINT-only edges give
`rw` or must leaves (PO4-2, PO4-7). (b) is the maximal sound kind. Which rule do you want? Until you answer, LJ4 uses
(a). It is sound and it is the Lean model.

### Q2. The kind join in the intra-procedural path-edge store

K.4 and DV1 speak of rows. The spec does not say what a path-edge store does when a second derivation reaches one
position with another kind. Soundness needs the join and one re-propagation per change:

```java
Object m(A x) {           // start x.*/∅ N
  Object y;
  if (c) y = x.f;          // TR1: y.[ro-any] D   — arrives first at the join point
  else   y = r(x);         // TR10 (CopyAllMarks(arg(0) → result.<any>)): y.[rw-any] D
  return y;                // exit
}
CURRENT: the second y.[any] D is dropped (same position). The exit row is x.*/∅ → ret.[any] D.
NEW without re-propagation: the exit row stays x.*/∅ → ret.[ro-any] D. The key rule then gives a must fact at a
  caller, but r(x) can move x.f to ret.g (TR10): UNSOUND.
NEW with join + re-propagation: the stored y.[any] becomes rw; the delta re-propagates it once; the exit row joins to
  x.*/∅ → ret.[rw-any] D (ST2, DV1).
```

This proposal implements the join and one re-propagation (G-core, G-group on `MethodEdges`). The cost is at most one
extra propagation per position (`deliveries_le_two`), the intra-procedural form of DV1. Do you confirm this, or do you
want another rule (for example: keep the kind in the position key, so two kinds give two facts)?

## Code map

| File | Change | Step |
|---|---|---|
| `ap/Conclusions.kt` | `kinds` field; `withSubRoot`; equality unchanged | 2 |
| NEW `ap/KindMap.kt` | `Kind`, `KindMap`, `merge`, `deltaPos`, relocate, restrict | 2 |
| `ap/TrieOps.kt` | `mergeAddDelta` with kinds | 2 |
| `ap/ApOut.kt` | `Results` keeps and joins maps | 2 |
| `ap/ApOps.kt`, `ap/EdgeApplication.kt` | `KindRule`, `statementKind`, `callKind`, `moveKind`; key rule | 2, 3 |
| `ap/Summary.kt` | `leafKinds` split by kind; graft relocates kinds | 2 |
| `ap/Limit.kt` | `cutKind` | 2 |
| `ap/Clean.kt` | CL10 | 1 |
| `ap/Groups.kt` | join, lift, kinded delta, `LiftCtx` | 2 |
| `ap/RestrictedInitialPolicy.kt` | `emitNew` (EA1, EE1, NF1, CP1; ES1-ES3) | 1, 3 |
| `ap/Demand.kt`, `ap/FlowSummaryNormalization.kt` | IA2, IA4; NZ1, NZ5 kinds | 1, 2 |
| `store/DemandStore.kt`, `store/FrozenDemandTrie.kt`, `store/DemandResultCoverage.kt` | `EntryInfo`; IA3; SC1; EA1 walk; NZ5c | 1, 2 |
| `store/FlowBackedSummaries.kt`, `store/AlignedFlowRelations.kt`, `store/RunSummaries.kt`, `store/MethodEdges.kt`, `store/DiagonalRelations.kt`, `store/CallerInputValues.kt`, `store/AddedFacts.kt` | §I.4 gates | 2 |
| `engine/*` (`BlockRunState`, `RunMethodCallServices`, `SubscriptionManager`, `PublicationIndex`, `NeutralRelationBatch`, `MethodBlockRuntime`, `LoopQueryScratch`, `LoopOutputRestriction`, `BlockSummaryLinks`) | §I.4 gates and memo keys; `KindCtx` | 2 |
| `driver/HandoffCompactor.kt`, `driver/HandoffLaneNormalization.kt`, `driver/StaticGuidance.kt` | pair kind, `entryExcl` | 1, 2 |
| `ap/CaptureTree.kt`, `engine/Run1StaticService.kt` | S3, S2 | 2 |
| NEW `spec/lean/ApSpec/AnyKindsImpl.lean` | P.1-P.8 | — |
