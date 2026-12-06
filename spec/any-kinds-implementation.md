# Implementation proposal: `[any]` kinds

Status: PROPOSAL rev 2, 6 Dec 2026, branch `saloed/bidirectional`. No engine change yet. Spec:
[any-kinds.md](any-kinds.md), round 40 (`92ab1a859`). Formal model of this proposal:
[lean/ApSpec/AnyKindsImpl.lean](lean/ApSpec/AnyKindsImpl.lean) (12 theorems). It builds on `ApSpec.AnyKinds`,
`ApSpec.AnyKindsEmission`, `ApSpec.AnyKindsOps` and `ApSpec.AnyKindsOpsExamples`. `lake build ApSpec` passes. Axioms:
`propext` and `Quot.sound` only.

This proposal follows [impl-proposal-guide.md](impl-proposal-guide.md) and [proof-guide.md](proof-guide.md).

Rev 1 (`e37712858`) kept the kind in a side map outside equality (its D1). The user moved the kind into the fact
(spec round 40: "ro/wo/rw are a new kinds (instead of any). We should handle them as any other kind -- keep inside the
fact"). This revision replaces Part I (the payload), Part III (the stores), the gate table of rev 1 §I.4, the proofs
and the questions. The rev-1 questions have answers: Q1 (LJ4) by "we shouldn't add a new one and we must kepp the both
edges" and Q-B; Q2 (the join in the path-edge store) by "when we promote ro -> rw, we must redeliver the edge" and Q-A
(§III.5). One question is open (QZ, the store law that round 40 applied). It has an example.

Paths are below `core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/` unless
stated. Line numbers are at `92ab1a859`.

**Labels.** CURRENT: the code does this today. NEW: the spec adds this. CHANGED: NEW replaces CURRENT. Evidence:
VERIFIED (read in the code), PROVED (Lean), ASSUMED (not proved; the check is given). A spec id (TR1, CA7, ST6, …)
points to a row of [any-kinds.md](any-kinds.md).

## Overview

> The spec gives each `[any]` fact a kind: `ro`, `wo` or `rw`. A kind is a claim about all derivations of the fact. The
> kind is part of the fact. The engine makes the kind at each creation site and keeps it in the tree header. The store
> joins two kinds at one position into one `rw` fact and delivers it. Only an `rw` fact drops a fact of another position.
> Four readers use the kind: the key rule and ES1-ES3. The spec also changes C2 and C5 in ways that do not read a kind
> (NF1, CP1, SC1, EA1, EE1, IA1-IA4, CL10).

Three steps. Each step is one commit series and one gate.

| Step | Content | Readers of the kind | Result change that the spec permits | Gate |
|---|---|---|---|---|
| 1 | C2: NF1, CP1, SC1, EA1, EE1 (the `entryExcl` payload); C5: IA1-IA4; the cleaner CL10 (the exclusion part) | none | EA1 closes the recall gap EAE1 (new routes); NF1 removes FLOW-form starts; CL10 adds an exclusion | §Gate G-1 |
| 2 | the kind field of the tree header; every creation site of §1-§3, §5.1 (NZ5c), §7.3; the store law of round 40 (§6: the join KJ1, the cover C1); the pair kind and `entryKind` (§7.3, PD5) | none (`entryKind` is built but C2 reads `rw`) | no report change; more rows (DV-K) and deliveries (DV1) | §Gate G-2 |
| 3 | the readers: the key rule (§2.3) and ES1, ES2, ES3 (§4.1-§4.3) | all | the key rule: one N fact for one D reply (K1, K3, K9); ES1-ES3: fewer starts | §Gate G-3 |

Why this order: step 1 has no kind, so its gate isolates the C2 and C5 changes. Step 2 changes no report, so its gate
is "reports equal; rows and events only by DV-K and DV1". Step 3 is the only step that can change a report through a
kind.

**Parts.** Notation · Part I the kind in the fact · Part II creation · Part III stores and delivery · Part IV C2 ·
Part V C5 · Part VI the hand-off · Part VII readers · Inventory · Semantic scope · Proofs · Tests · Gate · Blind spots ·
Questions · Code map.

## Notation

### N.1 Spec terms (from [any-kinds.md](any-kinds.md), Notation and Kinds)

| Term | Meaning |
|---|---|
| fact | a `Conclusion`: base, path, tail (`$`, `*`, `[any]`, `[any-taint]`), mark (`*` FLOW or concrete TAINT), exclusion, layer (N or D); since round 40 also the kind of an `[any]` tail |
| `[k-any]` | an `[any]` fact with the kind `k`. `[any]` facts are D and have the exclusion `∅` (`FlowTree` init, `Conclusions.kt:30-34`) |
| kind | `ro`: every part of the leaf region comes from a premise location. `wo`: every premise location reaches a part of the region. `rw`: no claim (CURRENT) |
| join `⊔` | `ro ⊔ ro = ro`, `wo ⊔ wo = wo`, else `rw` (K.4). The join holds on each derivation (`Kind.join_holds_left/right`) |
| row | a summary edge: premise member → conclusion leaf |
| start | a C2 initial fact (`InitialEmission`) |
| pair | a demand pair (entry, exit) with the NEW pair kind (§7.3) |
| `entryKind`, `entryExcl` | the join of the pair kinds and the intersection of the produced exclusions of the pairs of one entry pattern (PD5, EE1). Fixed in a run (K.4) |
| Q-A | at an equal position the kinds join into one row; a changed kind is a new fact, which the store delivers (DV1) |
| Q-B, DV-K | a cover that the kinds do not permit keeps both rows; round 40: only an `rw` row (or a row with no kind) drops a row of another position (§6) |

### N.2 Terms of this proposal

| Term | Meaning |
|---|---|
| `AnyKind` | the engine enum `RO`, `WO`, `RW`. `RW` is the default and the CURRENT `[any]` |
| header | the fields of a tree other than its root: base, layer, exclusion, mark exclusion, tail, and NEW `anyKind`. One header holds one kind |
| position | FLOW: the path of a leaf of a `FlowTree` with tail `ANY`. TAINT: (path, mark) of an `any` mark of a `TaintTree` with `anyTail == ANY` |
| C1 | the cover rule of `subtractSubsumed` with kinds: only an `RW` `[any]` leaf covers another position; an `RO` or `WO` leaf covers only the equal leaf of its own kind (§III.1) |
| C2 | the compaction rule: an `RO` or `WO` tree is not compacted (§III.1) |
| KJ1 | the kind join: a position in both an `RO` and a `WO` tree of one header goes to the `RW` tree (Q-A, §III.1) |
| KJ2 | the kind of the LJ2 merge (one root, other mark exclusions): `rw` where a derivation loses a mark (§III.1) |
| rule K, C, R | the transport rules of a tree constructor: keep the source kind, compute the spec kind, or `RW` (§I.3) |
| `KindRule` | the rule that gives the kind of an `[any]` result in `EdgeApplication`: `Statement`, `Rule`, `Row(rowKind, ctx)`, `View` (§II.1) |
| `KindCtx` | the caller side of a row application: the start premise of the caller fact, run 1 or not, the direction, the read role (Lean `Ctx`) |
| `EntryInfo` | the value of the C2 entry index: `(entryKind, entryExcl)` (§IV.1) |

## Part I. The kind in the fact

### I.1 Representation

```kotlin
enum class AnyKind { RO, WO, RW; fun join(o: AnyKind) = if (this == o) this else RW }

class FlowTree internal constructor(
    base, layer, exclusion, markExclusion, root, tail,
    val anyKind: AnyKind = AnyKind.RW,                    // NEW: the kind of every [any] leaf of this tree
) : Facts {
    init { check(anyKind == AnyKind.RW || tail == Tail.ANY) { "Only an ANY FLOW tree has a kind" } }
    internal fun withRoot(root: FlowNode) = FlowTree(base, layer, exclusion, markExclusion, root, tail, anyKind)
}
class TaintTree internal constructor(
    base, layer, root, exclusion, anyTail, nonSubsumable,
    val anyKind: AnyKind = AnyKind.RW,                    // NEW: the kind of the any marks of this tree
) : Facts {
    init { check(anyKind == AnyKind.RW || anyTail == Tail.ANY && root.hasAny) }
    internal fun withRoot(root: TaintNode) = TaintTree(base, layer, root, …, nonSubsumable…,
        if (root.hasAny) anyKind else AnyKind.RW)        // as anyTail: no any mark, no kind
}
```

A summary row, a path edge and a record hold trees, so they hold the kind. A tree with `RW` is the CURRENT tree.
Leaves of two kinds are two trees (two facts), as leaves of two tails are today.

Decision D1 (my call): a header field with the default `RW`, not two new `Tail` values. Reasons:

* 121 sites test `Tail.ANY` (25 in `Reference.kt`, 13 in `EdgeApplication.kt`, 11 in `RestrictedInitialPolicy.kt`).
  New `Tail` values must pass each of them as `[any]`; a missed site treats an `[ro-any]` fact as not `[any]`, which
  changes CURRENT behaviour. With a field, every CURRENT test of `Tail.ANY` stays right.
* A site that builds a tree and forgets the field gives `RW`. That is the CURRENT fact: a loss of precision, never a
  wrong claim (`rw_holds`).
* Trie nodes do not change. Node interning (`TrieInterner`, `Trie.kt:140`) and the `===` fast paths (`TrieOps.kt:33`)
  stay as they are: the kind is in the header, not in a node.

### I.2 Equality, hash and keys

The kind is part of the fact (user, round 40). So every key that holds the tail of a tree also holds its kind.

| Site | CURRENT key | NEW |
|---|---|---|
| `FlowTree.equals/hashCode` (`Conclusions.kt:37-39`), `TaintTree.equals/hashCode` (`:62-65`) | base, layer, tail, exclusion, mark exclusion, root | + `anyKind` |
| `GroupKey` (`Conclusions.kt:69-80`), `Facts.groupKey` (`:89-93`) | kind of facts, layer, base, exclusion, mark exclusion, tail, protected | + `anyKind`. `NeutralRelationBatch.geometryKey` (`NeutralRelationBatch.kt:20-22`) reads `template.groupKey`, so it gets the kind with no edit |
| `Results.FlowKey`, `TaintKey` (`ApOut.kt:19-20`) | layer, exclusion, mark exclusion, tail | + `anyKind` (`RW` when the node has no any mark, as `anyTail`) |
| `DiagonalRelations.Header`, `Rows` (`DiagonalRelations.kt:13-25`) | scope, tail, exclusion | + `anyKind` |
| `CallerInputValues` header (`CallerInputValues.kt:12`, read at `:102`) | path, tail, exclusion | + `anyKind` |
| `Conclusion` (the data class of `Reference.kt`, C5 `restrict`) | the fact fields | + `kind: AnyKind = RW`; patterns stay `RW` (PD7) |
| memo maps keyed by `Facts` (`RunMethodCallServices.kt:25`, `MethodBlockRuntime.kt:494`, `:501`, `LoopQueryScratch.kt:9`, `:34`, `:40`, `RecordStore.kt:129-130`), work items keyed by `(PremiseKey, Facts)` (`BlockRunState.kt:752`), subscriptions (`SubscriptionManager.kt:117`) | `Facts` equality | no edit: `Facts` equality has the kind |

Consequence: the dozen gates of rev 1 §I.4 are gone as a class. A gate that drops an arrival equal to a stored fact
compares the kind too, so an arrival with another kind is another fact and passes. Where two kinds meet at one
position, the store law joins them (KJ1) and delivers the `RW` fact (§III.4).

### I.3 Transports

A tree constructor follows one of three rules. A site that forgets the field gets rule R, which is sound.

| Rule | Meaning | Sites (VERIFIED by a grep of `FlowTree(`, `TaintTree(`, `flowTree(`, `taintTree(`) |
|---|---|---|
| K | keep the kind of the source tree | `withRoot` (`Conclusions.kt:36`, `:60`; 26 callers); `Conclusions.kt:109`, `:114` (`run1CoverFacts`, the `[any]` part); `ApManager.kt:76`, `:87` (layer change); `TrieOps.kt:159`, `:161` (`mergeAddDelta`); `Filter.kt:18`; `MarkCheck.kt:33`; `FlowBackedProtection.kt:24`, `:28`, `:32`; `Groups.kt:34` (the delta), `:210` (`packet`); `Summary.kt:46`, `:51`, `:57`, `:60` (graft results); `NeutralRelationBatch.kt:41`, `:75`, `:186`, `:198`; `DiagonalRelations.kt:339`; `CallerInputValues.kt:102` (from the header) |
| C | compute the spec kind | `ApOut.kt:52`, `:56` (`flush`: the `Results` key, §II.1); `Limit.kt:14`, `:17` (`cutKind`, §II.3); `ApManager.kt:175`, `:181` (`factsOf`: the leaf kind, NZ5); `Groups.kt:44` (KJ2), the KJ1 tree (§III.1); `CaptureTree.kt:69` (S3, the B seed: `RO`); `Clean.kt:87` (the cleaner rows of §II.2) |
| R | `RW`: no `[any]` leaf, or `rw` by the spec | `Conclusions.kt:112` (the exact part); `FlowSummaryNormalization.kt:13` (tail STAR); `AlignedFlowRelations.kt:19` (N); `FlowBackedSummaries.kt:32` (tail STAR); `Groups.kt:122`, `:151` (`ANY_TAINT`); `LiteralInitialImage.kt:70`, `:77`, `Demand.kt:15`, `:23` (starts, A-START); `LocalStaticInputRequests.kt:90`; `Run1StaticService.kt:421` (S2: `rw`) |

`ApManager.flowTree` and `taintTree` (`ApManager.kt:146-160`) get a parameter `anyKind: AnyKind = RW` and pass it on.
T-TRANSPORT tests each K and C site (§Tests).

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
kind of its contribution. `Results` (`ApOut.kt:17-45`) has the kind in `FlowKey` and `TaintKey` (§I.2), so the
contributions of one kind merge into one tree (`mergeAdd`, one kind: K.4 `k ⊔ k = k`), and two kinds give two trees.
`flush` passes the kind to `m.flowTree`/`m.taintTree`. Two kinds at one path meet in the store (KJ1, §III.1).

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

Step 1 lands the exclusion and the residual with the default kind `RW`. Step 2 adds nothing here. Run 1: the run-1
cover drops `{f}` later (DS5); no change here.

### II.5 Row kinds (`KindRule.Row`)

`callKind` and `moveKind` follow Lean `callKind` and `moveKind` (`AnyKindsOps.lean:1308-1356`) line by line. They read
the caller leaf (tail, kind, exclusion, layer, relative position) and the row premise. They read the row conclusion only
through its tail with the kind, its exclusion and its layer (`callKind_leaf_free`). So:

* A row conclusion is one tree with one kind (§I.1). So `leafKinds` (`Summary.kt:184-216`) makes the CURRENT edges of
  the tree and passes `rowKind = tree.anyKind` with them. No split is needed: one `CompiledEdge` serves every leaf of
  the tree (`callKind_leaf_free`).
* A STAR-target tree has no kind: `moveKind` takes the kind from the caller leaf.

```kotlin
// Summary.kt leafKinds: one more field per edge, no other change
is FlowTree -> listOf(SummaryLeafKind(edge(g.tail, …), rowKind = g.anyKind) { graftSummary(m, g.root, LEAF, it) })
```

The result of one edge is grafted under each row leaf. The graft keeps the result kind: it is in the `Results` key.

## Part III. Stores and delivery (spec K.4, §6, DV1, DV-K)

The spec law (§6, round 40) on rows: an equal position joins (Q-A); a join that gives `rw` drops the rows that the row
covers; a row of another position is dropped only by an `rw` row or by a row with no kind (CURRENT); an `ro` or `wo` row
drops no other row (Q-B, DV-K). The engine keeps one tree per header. With the kind in the header, the law takes four
local edits in `FlowGroup` and the same four in `TaintGroup`. PROVED on the group model: `group_eq_spec`,
`group_eq_spec_multi` (§Proofs).

### III.1 `FlowGroup` (`Groups.kt:14-205`)

| # | Site | CURRENT | NEW |
|---|---|---|---|
| C1 | `subtractSubsumed` `:183-204` | a stored `ANY` tree covers leaves at and below (`atOk`, `belowOk`) | only an `RW` `ANY` tree does; an `RO` or `WO` tree covers only equal leaves of a tree of its own kind |
| C2 | `compactPacket` `:163-181` | an `ANY` tree drops its own leaves below its leaves | an `RO` or `WO` tree is not compacted |
| KJ1 | `canonicalize` `:86-101` | — | NEW step: the positions of both an `RO` and a `WO` tree of one header (but the kind) go to the `RW` tree |
| KJ2 | `insert` `:37-49` (LJ2: one root and tail, other mark exclusions) | one tree with the intersection | the same; its kind is the join of the kinds, each `RW` where its mark exclusion is not the intersection (LF9, ST10, ST11); trees of one root and two kinds take the same rule |

```kotlin
// C1: subtractSubsumed(t, others), per stored tree
val rwAny = stored.tail == Tail.ANY && stored.anyKind == AnyKind.RW           // the CURRENT [any] cover
val ownKind = stored.tail == Tail.ANY && t.tail == Tail.ANY && stored.anyKind == t.anyKind
val atOk = marks && when (stored.tail) {
    Tail.ANY -> rwAny || ownKind                                              // RO/WO: the equal leaf of its kind only
    Tail.STAR -> t.tail == Tail.STAR && stored.exclusion.isSubsetOf(t.exclusion)        // CURRENT
    Tail.EXACT -> t.tail == Tail.EXACT && stored.exclusion.isSubsetOf(t.exclusion)      // CURRENT
    Tail.ANY_TAINT -> t.tail == Tail.ANY_TAINT && stored.exclusion.isSubsetOf(t.exclusion)
}
val belowOk = marks && (rwAny || stored.tail == Tail.ANY_TAINT && t.tail == Tail.ANY_TAINT)

// C2: compactPacket(row)
if (row.tail != Tail.ANY && row.tail != Tail.ANY_TAINT || row.tail == Tail.ANY && row.anyKind != AnyKind.RW) return row

// KJ1: one step of canonicalize, after mergeMustOverlap and before promotion
private fun kindJoin(list: MutableList<FlowTree>): FlowTree? {
    for (ro in list) if (ro.tail == Tail.ANY && ro.anyKind == AnyKind.RO)
        for (wo in list) if (wo.tail == Tail.ANY && wo.anyKind == AnyKind.WO && wo.markExclusion == ro.markExclusion) {
            val diff = FlowAlgebra.minusNode(ro.root, wo.root, m.cancellation)
            val common = if (diff == null) ro.root else FlowAlgebra.minusNode(ro.root, diff, m.cancellation) ?: continue
            replaceRest(list, ro, common); replaceRest(list, wo, common)       // the rest keeps its kind; empty: removed
            return m.flowTree(ro.base, ro.layer, ExclusionSet.Empty, ro.markExclusion, common, Tail.ANY, AnyKind.RW)
        }
    return null
}
// canonicalize: if (mergeMustOverlap(list)) continue; kindJoin(list)?.let { insert(it); continue }; insert(promotion(list) ?: break)

// KJ2: insert, the LJ2 branch (k >= 0): the merged header
val mx = stored.markExclusion.intersect(pending.markExclusion)
val kind = (if (stored.markExclusion == mx) stored.anyKind else AnyKind.RW)
    .join(if (pending.markExclusion == mx) pending.anyKind else AnyKind.RW)
val merged = m.flowTree(…, mx, stored.root, pending.tail, kind)
if (merged.exclusion == stored.exclusion && merged.markExclusion == stored.markExclusion && kind == stored.anyKind) return null
```

The KJ2 condition `it.tail == pending.tail && it.root == pending.root` does not read the kind. So two trees with one
root and two kinds meet there too, and the CURRENT early return `return null` must also compare the kind (the last
line). Without that comparison a `WO` arrival with the root of a stored `RO` tree is dropped: that is the gap that rev 1
§I.4 listed for the side map.

The `RW` tree of KJ1 goes through `insert`, so C1 and the next `canonicalize` pass drop the `RO`, `WO` and STAR leaves
at and below it (ST7d). The order of the steps does not change the result: `group_eq_spec` checks every order of three
arrivals.

### III.2 `TaintGroup` and the lane (`Groups.kt:208-431`)

The TAINT rules are the FLOW rules per (path, mark). An exact (`$`) or STAR leaf has no kind and covers as CURRENT.

```kotlin
// C1T: TaintGroup.subtractSubsumed (:372-387) and subsumeTaintLane.covered (:402-417), per stored tree
val may = stored.anyTail == Tail.ANY && stored.anyKind == AnyKind.RW          // CURRENT: anyTail == ANY
val kinded = stored.anyTail == Tail.ANY && stored.anyKind != AnyKind.RW
val coversAny = may || stored.anyTail == t.anyTail && stored.anyKind == t.anyKind
val atAny = coversAny && (may || stored.exclusion.isSubsetOf(t.exclusion))
at    = { alg.leaves(if (may) it.exact + it.any else it.exact, if (atAny) it.any else MarkSet.EMPTY) }
below = { alg.leaves(if (may) it.any else MarkSet.EMPTY, if (coversAny && !star && !kinded) it.any else MarkSet.EMPTY) }

// C2T: canonicalize (:290): compact only an RW ANY tree or an ANY_TAINT tree
if (value.anyTail == Tail.ANY && value.anyKind == AnyKind.RW || value.anyTail == Tail.ANY_TAINT) { … CURRENT … }

// KJ1T: in canonicalize (:285-289), next to mergeEqualHeaders: the any marks that both an RO and a WO tree of one
// header (but the kind) hold at one path go to the RW tree; TaintAlgebra.minusNode on the any marks, as KJ1
```

### III.3 Other covers (LJ4-LJ11)

| # | Site | NEW |
|---|---|---|
| LJ4 | `removeFlowCovered` (`FlowBackedCoverage.kt:39-56`), `flowCoversAny` (`:22-34`) | a FLOW candidate with `tail == ANY` covers only if `anyKind == RW`: add `|| candidate.tail == Tail.ANY && candidate.anyKind != AnyKind.RW` to the `continue` test (`:45-47`), and `flow.anyKind == AnyKind.RW` to `eligibleAnyHeader` (`:16-18`). The FLOW row never changes (no lift). The stores are those with `replaceCovered = true` (spec LJ4, B17 CLOSED) |
| LJ5, LJ6, LJ10 | `removeAlignedFlowCovered`, `mergeMustOverlap`, `promotion`, `mergeSpanExclusions`, records | no `[any]`: no change |
| LJ7 | `Results` (`ApOut.kt`), `packRestrictedSelections` (`Demand.kt:128-130`), `finalMembershipPart` (`AlignedFlowRelations.kt:44-65`) | a union of trees of one kind (the key has the kind); two kinds stay two trees until the store (KJ1) |
| LJ8 | H1S `subsumeTaintLane` (`Groups.kt:398`) | C1T; under an `RO` or `WO` row both rows stay and make their own pairs (PD3) |
| LJ9 | HZ `crossLayerRemaining` (`CrossLayerCover.kt:21-62`) | no change: an N row covers; the covered D part leaves the hand-off (HS1), it is not dropped from the store |
| LJ11 | `DiagonalRelations.subtract` (`DiagonalRelations.kt:285-292`) | `if (tail == Tail.STAR || kind != AnyKind.RW) subtractExact(a, b) else subtractCovered(a, b)`: an `RO` or `WO` relation removes equal leaves only |

### III.4 Delivery (DV1)

No new code. `FlowGroup.addAll` returns `newPart(row, before)` per group key (`Groups.kt:61-75`, `:130-139`). The kind is
in the group key, so after KJ1 the `RW` tree's new part holds the joined position: the store delivers the `rw` fact as
a new fact. The `RO` and `WO` trees only lose leaves, so they deliver nothing. The delivery goes the CURRENT way:
`BlockRunState.kt:963` → `Publication(premise, delta)` `:966` → `SummaryStorage.kt:62` → `PublicationIndex.kt:37` →
`SubscriptionManager.kt:250` → `:291` → `applySummary` (`:233`) → `RunMethodCallServices.kt:741`. The caller applies
the `rw` row. The fact of the first application stays (DV1: sound on its derivation). The block path
(`BlockRunState.kt:967` → `BlockSummaryLinks.kt:126`) is the same.

PROVED: `delivery_eq_spec` (each step delivers exactly the rows that the spec store gains), `join_delivered` (`ro`,
then `wo`: the second step delivers `rw`), `deliveries_le_two` (a position is delivered at most twice).

### III.5 The path-edge store (rev-1 Q2, answered)

`MethodEdges` keeps path edges in `FlowBackedSummaries` and `ConclusionGroup` (`MethodEdges.kt:123`, `:128`), and the
batch path in `DiagonalRelations` (`BlockRunState.kt:632`). These are the groups of §III.1-§III.3, so the same law holds
inside a method. The user: "when we promote ro -> rw, we must redeliver the edge".

```java
Object m(A x) {           // start x.*/∅ N
  Object y;
  if (c) y = x.f;          // TR1: y.[ro-any] D  — arrives first at the join point
  else   y = r(x);         // TR10 (CopyAllMarks(arg(0) → result.<any>)): y.[rw-any] D
  return y;
}
CURRENT: the second y.[any] D is dropped (same position). The exit row is x.*/∅ → ret.[any] D.
NEW: y.[rw-any] D is another fact. C1: the RW tree covers the RO leaf at its position, so canonicalize drops
  y.[ro-any] D and newPart delivers y.[rw-any] D. The statement after the join gets the rw edge (one more propagation),
  and the exit row is x.*/∅ → ret.[rw-any] D (ST2).
NEW, other order (rw first): y.[ro-any] D is covered by the RW leaf (C1): no delivery. The same exit row.
```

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
| NZ1 | `normalizeFlowSummary` (`FlowSummaryNormalization.kt`) | keeps the kind (rule K, §I.3); LX: a `wo` that loses an exclusion turns `rw` (§5.1, NZE) |
| restrict | `ops.restrict` in `offerDataPair` (`DemandStore.kt:271-300`) | Lean `restrictNew`: at or below the exit the row kind stays; above the exit `ro` stays and `wo` gives `rw`. The kind is part of the fact, so `Conclusion` (a data class) gets `kind: AnyKind = RW` in its equality; patterns keep `RW` (PD7) |
| NZ5 | `packRestrictedSelections` (`Demand.kt:122-132`) | `factsOf` with the kind of the leaf (rule C); trees of one kind merge; two kinds at one position join in the store (KJ1, LJ7) |
| NZ5c | `ops.limit(kept, budget, …)` in `offerDataPair` | `cutKind` with the premise member and `run1` (§II.3) |

The restriction does not read the pair kind (§8.2). So C5 needs no `EntryInfo`.

## Part VI. The hand-off (spec §7.3)

| # | Site | NEW |
|---|---|---|
| HN-payload | `projectSummaryGuidance` (`HandoffCompactor.kt:111-125`) | each pair gets `pairKind(members, leaf, member)` (Lean `pairKind`, DC1-DC14) from the kind of the row tree; `entryExcl` = the leaf exclusion before `guidancePattern` (`StaticGuidance.kt:50`) drops it (EE1, HN7) |
| PD1 | `DemandStore.Builder.add` `:425-465` | equal keys join the kinds and meet `entryExcl` (§IV.1) |
| LJ8 | H1S `subsumeTaintLane` (`Groups.kt:398-431`) | only an `RW` tree (or a tree with no `[any]` leaf) removes a coordinate; under an `RO` or `WO` tree both rows stay and make their own pairs (PD3, round 40). The code is the C1T edit of §III.2 |
| DC14 | `projectTargetGuidance` `:127-131` | Target entries: no kind |

`PairedDemand` and `DemandPattern` keep their equality. The pair kind and `entryExcl` are fields outside the pattern key:
pairs with one key join their kinds (PD1, the hand-off form of Q-A). This is the spec (§7.3, §8.2); a pair is not a
fact.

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
| intra-procedural edges (`MethodEdges`, `DiagonalRelations`, batches) | 2 | §III.1-§III.3, §III.5 |
| method and block summary stores (`RunSummaryStore`, `FlowBackedSummaries`, `ScopedEdgeStore`, `PublicationIndex`) | 2 | §III |
| caller inputs and subscriptions | 2 | §I.2 (keys), §III.4 |
| C2 (`RestrictedInitialPolicy`, `DemandStore.initials`, `FrozenDemandTrie`) | 1, 3 | §IV |
| C5 (`offerDataPair`, `packRestrictedSelections`, `EntryRestrictionTicket`) | 1, 2 | §V |
| hand-off (`HandoffCompactor`, `DemandStore.Builder`, H1S, HZ) | 1 (EE1), 2 | §VI |

## Semantic scope

**Major changes (all from the spec; none added here).** C2: NF1, CP1, SC1, EA1, EE1, ES1-ES3. C5: IA1-IA4, the kind
through NZ1/restrict/NZ5/NZ5c. Facts: the kind in the fact, its creation and join. Stores: the round-40 law (KJ1, C1,
C2; DV1, DV-K). Calls: the key rule. Cleaners: CL10.

**CURRENT vs NEW per step.** Step 1 = the spec C2/C5/CL10 rows with all kinds `rw`. Step 2 = step 1 plus the kinds:
the facts that the rows denote are the step-1 facts; the stores hold more rows (DV-K) and deliver each join to `rw`
once (DV1). Step 3 = the spec.

**Affected invariants.** R0 per operation (spec §8.1) with the deviations DV1 and DV-K (spec §8.5). With every kind
`RW` the store law is CURRENT (`insertKeep_rw`; on the group model `group_eq_spec` with `RW` arrivals). The C2 contract
and EM1 (PROVED in the spec, §4). The identity-bit store needs A-START.

**Hidden-change check.**

| Item | Check | Result |
|---|---|---|
| `FlowTree`, `TaintTree` equality and hash | CHANGED (user decision): they read `anyKind` | two kinds at one position are two facts until KJ1; with all kinds `RW`: CURRENT |
| `GroupKey`, `Results` keys, `DiagonalRelations` and `CallerInputValues` headers, `NeutralRelationBatch.geometryKey` | CHANGED: they read `anyKind` (§I.2) | a kind is another group, tree, row or batch; with all kinds `RW`: CURRENT |
| trie nodes and their interner | not changed | node identity and `===` fast paths unchanged |
| `CompiledEdge` | no field added; identity equality | the edge cache unchanged; `rowKind` comes with the edge from `leafKinds` |
| `Conclusion` (data class) | CHANGED: `kind` with the default `RW` | patterns and CURRENT facts unchanged |
| `PairedDemand`, `DemandPattern` | the pair kind is outside the pattern key; equal keys join (PD1) | `Builder` keys unchanged |
| memo and work-item maps keyed by `Facts` | read the kind through `Facts` equality | a fact of another kind is another entry, as the spec needs (`callKind` reads the caller kind) |
| store covers (C1, C2, C1T, C2T, LJ4, LJ8, LJ11) | CHANGED: an `RO` or `WO` tree drops no other fact | DV-K: more rows; the facts are CURRENT facts |
| `EdgeApplication` with `KindRule` | the result positions and layers do not depend on `KindRule`, except the key rule in step 3 | Lean `applyNew` maps each `applyRaw` result to one result at the same path (spec §8.1, `key_rule_count`, `key_rule_paths`) |

No unselected major change is added. Decisions of this proposal (D1 a header field; the per-site transport rules;
the KJ1 step in `canonicalize`) are representation choices with a "CURRENT with all kinds `RW`" check.

## Proofs

### Theorems

| # | Claim | Status | Lean (`ApSpec.AnyKindsImpl` unless stated) |
|---|---|---|---|
| P.1 | The group with one tree per kind, C1, C2 and KJ1 holds the rows of the round-40 spec store, for every arrival order (three single-leaf arrivals; two arrivals of one or two leaves) | PROVED (bounded) | `group_eq_spec`, `group_eq_spec_multi` |
| P.2 | `newPart` per group key delivers exactly the rows that the spec store gains; a join to `rw` is delivered as a new fact | PROVED (bounded) | `delivery_eq_spec`, `join_delivered` |
| P.3 | A position is delivered at most twice: its first kind, then `rw` | PROVED (bounded, four arrivals) | `deliveries_le_two`; spec `AnyKinds.changes_le_one` |
| P.4 | The round-40 spec store: every drop is by an `rw` row; with every kind `rw` it is CURRENT; it does not depend on the order | PROVED (order: bounded) | `AnyKinds.insertRw_permits`, `AnyKinds.insertKeep_rw`, `AnyKinds.insertRw_order_triples`, `AnyKindsOpsExamples.insertNew_order_taint`, `insertNew_order_flow` |
| P.5 | `callKind`, `moveKind` and `keyFires` do not read the conclusion path: one edge per tree serves all its leaves | PROVED | `callKind_leaf_free`, `keyFires_leaf_free` |
| P.6 | The builder index gives `entryKindOf`, independent of the pair order | PROVED | `indexKind_eq_entryKindOf`; `AnyKinds.fold_perm` |
| P.7 | The walk test above the premise is `instanceCovers` | PROVED | `instanceCovers_above` |
| P.8 | The spec rules (creation, C2, C5, store, hand-off, key rule) | PROVED in the spec | `ApSpec.AnyKinds`, `ApSpec.AnyKindsEmission`, `ApSpec.AnyKindsOps` (159 example checks) |
| P.9 | A tree that loses its kind (rule R) is sound | PROVED | `AnyKinds.rw_holds` |
| P.10 | Why only `rw` drops a row: a cover with a per-pair permission depends on the order (Z1), and a STAR row hides derivations (Z2) | PROVED (vectors) | `AnyKinds.permitted_order_vector`, `AnyKindsOpsExamples.insertPermitted_order_vector`, `z2_vector`, `insertLift39_order_vector` |

The bounded checks use `decide` on finite sets of rows (spec §11.1 rows and the paths `[]`, `[0]`, `[0, 1]`, `[1]`
with every kind). They are checks, not proofs for every store: see A-ORDER.

### Concept and optimization

| # | Optimization | Concept | Equivalence |
|---|---|---|---|
| O1 | one tree per header (kind in the header) | one row per leaf position with its kind | P.1 |
| O2 | `newPart` per group key | deliver every row that the store gains | P.2 |
| O3 | one `CompiledEdge` per tree | one application per row leaf | P.5 |
| O4 | the aggregated `EntryInfo` in the index | the fold over the pairs at each C2 call | P.6 |

### Assumptions (model versus production)

| # | Assumption | Status | Check |
|---|---|---|---|
| A-START | No start has an `[any]` leaf, so an identity image has no kind (`MethodEdges.kt:132`) | ASSUMED; the C2 starts of Lean `emitNew` have tails `*`, `$`, `[any-taint]`. The B condition seed `y.[ro-any](T)` (S3) is a fact under the ZERO premise (B10), not an identity image | `check` at `MethodEdges.kt:132`; T-START |
| A-COVER | §III lists every site where an `[any]` leaf drops another fact. A missed site lets an `RO` or `WO` tree drop a fact, and its kind then claims a derivation that it does not hold (Z2): a wrong claim | ASSUMED (a grep of the cover functions: `subtractSubsumed` ×2, `compactPacket`, TAINT `canonicalize`, `subsumeTaintLane`, `removeFlowCovered`, `flowCoversAny`, `DiagonalRelations.subtract`, `crossLayerRemaining`) | T-COVER |
| A-ORDER | The order checks are bounded (three or four arrivals, small path sets) | ASSUMED beyond the bound | T-ORDER on random arrival orders of the ST rows |
| A-TREE | The group model has paths only; the engine has marks, exclusions and layers in the header | ASSUMED: the edits act per header; marks and exclusions are CURRENT | T-STORE |

## Tests (write them first)

| # | Test | Kind |
|---|---|---|
| T-ORACLE | for small facts and rows, the engine result kinds equal Lean `applyNew`, `emitNew`, `restrictNew`, `insertNew`, `buildNew` (the `AnyKindsOpsExamples` cells) | differential, `Reference.kt` + Lean values |
| T-STORE | ST1-ST11, ST7c, ST7d, ST9b on `FlowGroup` and `TaintGroup`: the stored trees and kinds as the spec table | unit, from `AnyKindsOpsExamples` |
| T-ORDER | every order of the arrivals of each ST row and of random sets of five rows gives one store | unit (A-ORDER) |
| T-DELIVER | ST2 and the §III.5 example: `addAll` returns the `rw` tree once; a second join returns nothing (P.3) | unit, engine |
| T-COVER | a debug-only hook on a proto branch: no fact is dropped or removed by an `RO` or `WO` tree, except an equal fact of its kind (A-COVER) | engine, all analysis tests |
| T-TRANSPORT | each K and C site of §I.3: an `RO`/`WO` tree keeps or computes its kind | unit |
| T-C2 | every C2 cell of the spec (§4 matrices, EAE1, VK1-VK4, EE1) | unit, from `AnyKindsOpsExamples` |
| T-KEY | K1-K13 | engine |
| T-START | no start with an `[any]` tail (A-START) | engine, all analysis tests |
| T-RW | with every kind `RW`, step 2 gives the step-1 facts, rows and events | engine |
| analysis tests | the analysis test suite (the recall gate; about one minute) | each step |

## Gate

| # | Step | Criteria |
|---|---|---|
| G-1 | 1 | analysis tests pass; reports equal on the gate projects, or each difference traced to EA1 (EAE1) or NF1 and reported; Stirling run-7 storm rate measured (G1, open in the spec) |
| G-2 | 2 | reports equal to G-1; rows and events differ only by DV-K and DV1 (count per cause on a proto branch: spec B2, B16); time and memory measured solo against G-1 |
| G-3 | 3 | reports: every source/sink pair kept; a change only by DV-N with a sound produced fact (spec, Reports) |

Memory gates run solo (no parallel arms).

## Blind spots

| # | Blind spot | Check |
|---|---|---|
| BS1 | a cover site missed by the grep (A-COVER): unsound, not only imprecise | T-COVER |
| BS2 | a K site that drops the kind: sound (`RW`), but the key rule and ES1-ES3 fire less | T-TRANSPORT; count `RO`/`WO` trees per run on a proto branch |
| BS3 | DV-K cost in step 2: more rows before any reader uses a kind (spec B16) | G-2 time and memory; if the cost is too high, the user decides |
| BS4 | DV1 volume (spec B2) | count deliveries of joined `RW` trees per run, proto branch only |

## Questions

### QZ. The store law of round 40 (confirm, or name another law)

Q-B says: a cover that the kinds do not permit keeps both rows. Read per pair of rows, `wo` permits a `wo` row below
(LF1) and the kind of a STAR row at the same path (LF5). Spec round 40 found that this reading fails twice, and applied
the law "only an `rw` row (or a row with no kind) drops a row of another position":

```
Z1 (order). Rows of one premise x.*/∅, D:
  ret.[wo-any], ret.f.[ro-any], ret.f.[wo-any]   → ret.f.[ro-any] + ret.f.[wo-any] join: ret.f.[rw-any], ret.[wo-any]
  ret.[wo-any], ret.f.[wo-any], ret.f.[ro-any]   → ret.f.[wo-any] dropped under ret.[wo-any] (LF1); then ret.f.[ro-any]
                                                    stays: ret.f.[ro-any], ret.[wo-any]
  Two stores for one set of derivations (permitted_order_vector).
Z2 (a hidden derivation). Rows of x.*(T)/∅, TAINT, D:
  ret.*(T)/{g}, ret.*(T)/∅, ret.[ro-any](T)      → ret.*(T)/∅ covers ret.*(T)/{g} (CURRENT); ret.[ro-any](T) covers
                                                    ret.*(T)/∅ (LF5) → ret.[ro-any](T) alone. But the /{g} derivation
                                                    is not ro (LF5: rw). A wrong claim (z2_vector).
```

Options:

* (a) only `rw` drops (spec round 40, my recommendation). Sound and order independent (P.4). Cost: DV-K rows also
  where `wo` would cover `wo` (ST6b, ST7a).
* (b) (a), and also a `wo` row drops a `wo` row below (LF1, ST6b, ST7a). Sound, but the store depends on the arrival
  order (Z1). The engine order is the work order, so a launch can differ from another launch.

A drop of a STAR row by an `ro` or `wo` row (LF4, LF5) is not an option: Z2 makes it unsound. Until you answer, this
proposal implements (a): it is the spec text.

## Code map

| File | Change | Step |
|---|---|---|
| `ap/Conclusions.kt` | `AnyKind`; `anyKind` in `FlowTree`, `TaintTree`, `withRoot`, equality, hash, `GroupKey` | 2 |
| `ap/ApManager.kt` | `flowTree`, `taintTree` with `anyKind`; `factsOf` (rule C); layer change (rule K) | 2 |
| `ap/ApOut.kt` | `FlowKey`, `TaintKey` with the kind; `flush` | 2 |
| `ap/ApOps.kt`, `ap/EdgeApplication.kt` | `KindRule`, `statementKind`, `callKind`, `moveKind`; key rule | 2, 3 |
| `ap/Summary.kt` | `leafKinds` passes `rowKind = tree.anyKind`; graft keeps the kind | 2 |
| `ap/Limit.kt` | `cutKind` | 2 |
| `ap/Clean.kt` | CL10; the cleaner kinds | 1, 2 |
| `ap/Groups.kt` | C1, C2, KJ1, KJ2; C1T, C2T, KJ1T; `subsumeTaintLane` (C1T) | 2 |
| `ap/FlowBackedCoverage.kt` | LJ4: `RW` candidates only | 2 |
| `ap/TrieOps.kt`, `ap/Filter.kt`, `ap/MarkCheck.kt`, `ap/FlowBackedProtection.kt` | rule K | 2 |
| `ap/CaptureTree.kt`, `engine/Run1StaticService.kt` | S3 (`RO`), S2 (`RW`) | 2 |
| `ap/RestrictedInitialPolicy.kt` | `emitNew` (EA1, EE1, NF1, CP1; ES1-ES3) | 1, 3 |
| `ap/Demand.kt`, `ap/FlowSummaryNormalization.kt` | IA2, IA4; NZ1, NZ5 kinds | 1, 2 |
| `ap/Reference.kt` | `Conclusion.kind`; the reference law of §III for T-ORACLE | 2 |
| `store/DemandStore.kt`, `store/FrozenDemandTrie.kt`, `store/DemandResultCoverage.kt` | `EntryInfo`; IA3; SC1; EA1 walk; NZ5c | 1, 2 |
| `store/DiagonalRelations.kt`, `store/CallerInputValues.kt` | headers with the kind; LJ11 | 2 |
| `engine/NeutralRelationBatch.kt` | rule K (the key gets the kind through `groupKey`) | 2 |
| `driver/HandoffCompactor.kt`, `driver/StaticGuidance.kt` | pair kind from the tree kind, `entryExcl` | 1, 2 |
| `spec/lean/ApSpec/AnyKindsImpl.lean` | P.1-P.3, P.5-P.7 | — |
