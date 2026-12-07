# Implementation proposal: `[any]` kinds

Status: PROPOSAL rev 3, 7 Dec 2026, branch `saloed/bidirectional`. No engine change yet. Spec:
[any-kinds.md](any-kinds.md), round 43 (round 42 `a2718e128` plus the LJ11 text fix of round 43). This proposal reads only
the current spec text and the current Lean definitions. It does not use a rule of an earlier round. Formal model of this proposal:
[lean/ApSpec/AnyKindsImpl.lean](lean/ApSpec/AnyKindsImpl.lean) (23 theorems). It builds on `ApSpec.AnyKinds`,
`ApSpec.AnyKindsEmission`, `ApSpec.AnyKindsOps` and `ApSpec.SubsumptionDelay`. `lake build ApSpec.AnyKindsImpl` passes.
Axioms: `propext` and `Quot.sound` only.

This proposal follows [impl-proposal-guide.md](impl-proposal-guide.md) and [proof-guide.md](proof-guide.md). The
review of rev 2 against the guide, the spec, the Lean model and the arrival order is in §Review. No question is open:
the user answered Q1 and Q2 on 7 Dec (§Questions).

Paths are below `core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/` unless
stated. Line numbers are at `a2718e128` (no `core/` change since `92ab1a859`).

**Labels.** CURRENT: the code does this today. NEW: the spec adds this. CHANGED: NEW replaces CURRENT. Evidence:
VERIFIED (read in the code), PROVED (Lean), CHECKED (Lean, bounded `decide`), ASSUMED (not proved; the check is
given). A spec id (TR1, CA7, ST6, …) points to a row of [any-kinds.md](any-kinds.md).

## Overview

> The spec gives each `[any]` fact a kind: `ro`, `wo` or `rw`. A kind is a claim about all derivations of the fact. The
> kind is part of the fact. The engine makes the kind at each creation site and keeps it in the tree header. At one
> position the store joins the kinds into one fact, and it delivers a fact whose kind changes. Only an `rw` fact (or a
> fact without a kind) drops a fact of another position. Four readers use the kind: the key rule and ES1-ES3. The spec
> also changes C2 and C5 in ways that do not read a kind (NF1, CP1, SC1, EA1, EE1, IA1-IA4, CL10).

Three steps. Each step is one commit series and one gate.

| Step | Content | Readers of the kind | Result change that the spec permits | Gate |
|---|---|---|---|---|
| 1 | C2: NF1, CP1, SC1, EA1, EE1 (the `entryExcl` payload); C5: IA1-IA4; the cleaner CL10 (the exclusion part) | none | EA1 closes the recall gap EAE1 (new routes); NF1 removes FLOW-form starts; CL10 adds an exclusion | §Gate G-1 |
| 2 | the kind field of the tree header; every creation site of §1-§3, §5.1 (NZ5c), §7.3; the store law of §6 (Q-A with LF9, Q-B; Part III); the pair kind and `entryKind` (§7.3, PD5) | none (`entryKind` is built, C2 reads `rw`) | no report change; more rows (DV-K) and deliveries (DV1) | §Gate G-2 |
| 3 | the readers: the key rule (§2.3) and ES1, ES2, ES3 (§4.1-§4.3) | all | the key rule: one N fact for one D reply (K1, K3, K9); ES1-ES3: fewer starts | §Gate G-3 |

Why this order: step 1 has no kind, so its gate isolates the C2 and C5 changes. Step 2 changes no report, so its gate
is "reports equal; rows and events only by DV-K and DV1". Step 3 is the only step that can change a report through a
kind.

**Parts.** Notation · Part I the kind in the fact · Part II creation · Part III stores and delivery · Part IV C2 ·
Part V C5 · Part VI the hand-off · Part VII readers · Part VIII arrival order · Inventory · Semantic scope · Proofs ·
Tests · Gate · Blind spots · Questions · Review · Code map.

## Notation

### N.1 Spec terms (from [any-kinds.md](any-kinds.md), Notation, Kinds and §6)

| Term | Meaning |
|---|---|
| fact | a `Conclusion`: base, path, tail (`$`, `*`, `[any]`, `[any-taint]`), mark (`*∖X` FLOW or concrete TAINT), exclusion, layer (N or D), and the kind of an `[any]` tail |
| `[k-any]` | an `[any]` fact with the kind `k`. `[any]` facts are D and have the exclusion `∅` (`FlowTree` init, `Conclusions.kt:30-34`) |
| kind | `ro`: every part of the leaf region comes from a premise location. `wo`: every premise location reaches a part of the region. `rw`: no claim (CURRENT) |
| join `⊔` | `ro ⊔ ro = ro`, `wo ⊔ wo = wo`, else `rw` (K.4). The join holds on each derivation (`Kind.join_holds_left/right`) |
| position | the place of a row in the store (Lean `posKey`): premise, base, layer, path, tail without kind; for TAINT also the mark. FLOW `[any]` rows of one path have one position whatever their mark exclusions (LJ2) |
| row | a summary edge: premise member → conclusion leaf |
| start | a C2 initial fact (`InitialEmission`) |
| pair | a demand pair (entry, exit) with the pair kind (§7.3) |
| `entryKind`, `entryExcl` | the join of the pair kinds and the intersection of the produced exclusions of the pairs of one entry pattern (PD5, EE1). Fixed in a run (K.4) |
| Q-A | at one position the kinds join into one row; a changed kind is a new fact, which the store delivers (DV1) |
| LF9 | the join of two FLOW rows with other mark exclusions: the mark exclusion is the intersection, the kind is the join (a derivation that excludes a mark adds no flow for it; ST10, ST11) |
| Q-B, DV-K | only an `rw` row (or a row with no kind: STAR, `$`, `[any-taint]`) drops a row of another position; an `ro` or `wo` row drops no other row, and both rows stay |
| `insertNEW` | the store law of §6: join at one position; else drop the new row when a stored row drops it; else store it and drop the rows that it drops. A join to `rw` drops the rows that the joined row covers (ST7d) |

### N.2 Terms of this proposal

| Term | Meaning |
|---|---|
| `AnyKind` | the engine enum `RO`, `WO`, `RW`. `RW` is the default and the CURRENT `[any]` |
| header | the fields of a tree other than its root: base, layer, exclusion, mark exclusion, tail, and NEW `anyKind`. One header holds one kind |
| E0, E0T, E0I | the header tests with the kind: `FlowGroup.insert` (E0), `TaintGroup.sameHeader` and `restoreCurrent` (E0T), the identity-image test `sameCanonicalHeader` (E0I) |
| C1, C1T | the cover rule of `subtractSubsumed` with kinds: only an `RW` `[any]` leaf covers another position; an `RO` or `WO` leaf covers only the equal leaf of a tree of its own kind |
| C2, C2T | the compaction rule: an `RO` or `WO` tree is not compacted |
| KJ, KJT | the kind join: two `[any]` trees of other headers (not both `RW`) with a common leaf; the common leaves go to one tree with the joined kind and the intersection of the mark exclusions (Q-A, LF9) |
| KJ2 | the kind of the CURRENT LJ2 merge in `FlowGroup.insert` (one root, other mark exclusions): the join of the kinds (LF9) |
| LJ4-D | the LJ4 rule at `DiagonalRelations.compact`: only an `RW` FLOW row removes TAINT diagonal rows |
| KS | the kind of a position on its may union: an `ro` or `wo` row has the kind of every derivation at its position that shares a mark with it, unless a stored `rw` row at a strict prefix holds that derivation (Lean `ks`, Part VIII) |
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

Decision D1: a header field with the default `RW`, not two new `Tail` values. Reasons:

* 121 sites test `Tail.ANY` (25 in `Reference.kt`, 13 in `EdgeApplication.kt`, 11 in `RestrictedInitialPolicy.kt`).
  New `Tail` values must pass each of them as `[any]`. A missed site treats an `[ro-any]` fact as not `[any]`, and
  that changes CURRENT behaviour. With a field, every CURRENT test of `Tail.ANY` stays correct.
* A site that builds a tree and does not set the field gives `RW`. That is the CURRENT fact: a loss of precision,
  never a wrong claim (`rw_holds`).
* Trie nodes do not change. Node interning (`TrieInterner`, `Trie.kt:140`) and the `===` fast paths (`TrieOps.kt:33`)
  stay as they are: the kind is in the header, not in a node.

### I.2 Equality, hash and keys

The kind is part of the fact (spec §6). So every key that holds the tail of a tree also holds its kind.

| Site | CURRENT key | NEW |
|---|---|---|
| `FlowTree.equals/hashCode` (`Conclusions.kt:37-39`), `TaintTree.equals/hashCode` (`:62-65`) | base, layer, tail, exclusion, mark exclusion, root | + `anyKind` |
| `GroupKey` (`Conclusions.kt:69-80`), `Facts.groupKey` (`:89-93`) | kind of facts, layer, base, exclusion, mark exclusion, tail, protected | + `anyKind`. `NeutralRelationBatch.geometryKey` (`NeutralRelationBatch.kt:20-22`) reads `template.groupKey`, so it gets the kind with no edit |
| `Results.FlowKey`, `TaintKey` (`ApOut.kt:19-20`) | layer, exclusion, mark exclusion, tail | + `anyKind` (`RW` when the node has no any mark, as `anyTail`) |
| `DiagonalRelations.Header`, `Rows` (`DiagonalRelations.kt:13-25`), the header tests `:34`, `:46`, `:57`, `:202`, `decode` `:338` | scope, tail, exclusion | + `anyKind`; `decode` gives the tree the header kind |
| `CallerInputValues` header (`CallerInputValues.kt:12`, read at `:102`) | path, tail, exclusion | + `anyKind` |
| `Conclusion` (the data class of `Reference.kt`, C5 `restrict`) | the fact fields | + `kind: AnyKind = RW`; patterns stay `RW` (PD7) |
| memo maps keyed by `Facts` (`RunMethodCallServices.kt:25`, `MethodBlockRuntime.kt:494`, `:501`, `LoopQueryScratch.kt:9`, `:34`, `:40`, `RecordStore.kt:129-130`), work items keyed by `(PremiseKey, Facts)` (`BlockRunState.kt:752`), subscriptions (`SubscriptionManager.kt:117`) | `Facts` equality | no edit: `Facts` equality has the kind |

The store code does not use `GroupKey` for its header tests. It compares the fields. Part III lists these tests (E0,
E0T, E0I). A header test without the kind merges a leaf into a tree of another kind without the join: the tree then
claims its kind for a derivation of another kind. That is a wrong claim, so these edits are required for soundness.

### I.3 Transports

A tree constructor follows one of three rules. A site that does not set the field gets rule R, which is sound.

| Rule | Meaning | Sites (VERIFIED by a grep of `FlowTree(`, `TaintTree(`, `flowTree(`, `taintTree(`) |
|---|---|---|
| K | keep the kind of the source tree | `withRoot` (`Conclusions.kt:36`, `:60`; 26 callers); `Conclusions.kt:109`, `:114` (`run1CoverFacts`, the `[any]` part); `ApManager.kt:76`, `:87` (layer change); `TrieOps.kt:159`, `:161` (`mergeAddDelta`); `Filter.kt:18`; `MarkCheck.kt:33`; `FlowBackedProtection.kt:24`, `:28`, `:32`; `Groups.kt:34` (the delta), `:260` (`packet`); `Summary.kt:46`, `:51`, `:57`, `:60` (graft results); `NeutralRelationBatch.kt:41`, `:75`, `:186`, `:198`; `DiagonalRelations.kt:339` (`decode`, from the header); `CallerInputValues.kt:102` (from the header) |
| C | compute the spec kind | `ApOut.kt:52`, `:56` (`flush`: the `Results` key, §II.1); `Limit.kt:14`, `:17` (`cutKind`, §II.3); `ApManager.kt:175`, `:181` (`factsOf`: the leaf kind, NZ5); `Groups.kt:44` (KJ2), the KJ tree (§III.1); `CaptureTree.kt:69` (S3, the B seed: `RO`); `Clean.kt:87` (the cleaner rows of §II.2) |
| R | `RW`: no `[any]` leaf, or `rw` by the spec | `Conclusions.kt:112` (the exact part); `FlowSummaryNormalization.kt:13` (tail STAR); `AlignedFlowRelations.kt:19` (N); `FlowBackedSummaries.kt:32` (tail STAR); `Groups.kt:122`, `:151` (`ANY_TAINT`); `LiteralInitialImage.kt:70`, `:77`, `Demand.kt:15`, `:23` (starts, A-START); `LocalStaticInputRequests.kt:90`; `Run1StaticService.kt:421` (S2: `rw`) |

`ApManager.flowTree` and `taintTree` (`ApManager.kt:146-160`) get a parameter `anyKind: AnyKind = RW` and pass it on.
T-TRANSPORT tests each K and C site (§Tests).

## Part II. Creation (spec §1-§3, §5.1)

### II.1 One kind function per edge origin

`ApOps.applyCompiledEdge` (`ApOps.kt:42`) has three callers. Each passes a `KindRule`:

| Caller | Edges | `KindRule` |
|---|---|---|
| `ApOps.applyEdge` `:14-33` | statement edges (`statementEdge = true`) and rule edges | `Statement(premise, run1)` or `Rule` |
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
kind of its contribution. `Results` (`ApOut.kt:17-45`) has the kind in `FlowKey` and `TaintKey` (§I.2). So the
contributions of one kind merge into one tree (`mergeAdd`, one kind: K.4 `k ⊔ k = k`), and two kinds give two trees.
`flush` passes the kind to `m.flowTree`/`m.taintTree`. Two kinds at one path meet in the store (KJ, §III.1).

### II.2 Statement kinds (`KindRule.Statement`)

The function follows Lean `stepKind` (`AnyKinds.lean:747`) and the §1 tables. `starId` = the STAR fact keeps its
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
`cutKind(premise, run1, leaf)` (Lean `cutKind`, `AnyKindsOps.lean:954`, VERIFIED line by line). Leaves that the cut
moves to one path join (K.4).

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

`callKind` and `moveKind` follow Lean `callKind` and `moveKind` (`AnyKindsOps.lean:1362-1411`) line by line. They read
the caller leaf (tail, kind, exclusion, layer, relative position) and the row premise. They read the row conclusion
only through its tail with the kind, its exclusion and its layer (`callKind_leaf_free`). So:

* A row conclusion is one tree with one kind (§I.1). So `leafKinds` (`Summary.kt:184-216`) makes the CURRENT edges of
  the tree and passes `rowKind = tree.anyKind` with them. No split is necessary: one `CompiledEdge` serves every leaf
  of the tree (`callKind_leaf_free`).
* A STAR-target tree has no kind: `moveKind` takes the kind from the caller leaf.

```kotlin
// Summary.kt leafKinds: one more field per edge, no other change
is FlowTree -> listOf(SummaryLeafKind(edge(g.tail, …), rowKind = g.anyKind) { graftSummary(m, g.root, LEAF, it) })
```

The result of one edge is grafted under each row leaf. The graft keeps the result kind: it is in the `Results` key.

## Part III. Stores and delivery (spec K.4, §6, DV1, DV-K)

The spec law (§6, `insertNEW`) on rows: at one position the kinds join (Q-A; FLOW mark exclusions intersect, and the
kind is the join, LF9). A join that gives `rw` drops the rows that the joined row covers (ST7d). A row of another
position is dropped only by an `rw` row or by a row with no kind (CURRENT). An `ro` or `wo` row drops no other row
(Q-B, DV-K). The engine keeps one tree per header. With the kind in the header, the law takes these local edits.

### III.1 `FlowGroup` (`Groups.kt:14-205`)

| # | Site | CURRENT | NEW |
|---|---|---|---|
| E0 | `insert` `:25-28` (the tree of the same header) | tail, exclusion, mark exclusion | + `anyKind` |
| KJ2 | `insert` `:37-49` (LJ2: one root and tail, other mark exclusions) | one tree with the intersection | the same; the kind is the join of the kinds (LF9, ST10, ST11); the early return also compares the kind |
| C1 | `subtractSubsumed` `:183-204` | a stored `ANY` tree covers leaves at and below (`atOk`, `belowOk`) | only an `RW` `ANY` tree does; an `RO` or `WO` tree covers only equal leaves of a tree of its own kind |
| C2 | `compactPacket` `:163-181` | an `ANY` tree drops its own leaves below its leaves | an `RO` or `WO` tree is not compacted |
| KJ | `canonicalize` `:86-101` | — | NEW step: two `ANY` trees of other headers, not both `RW`, with a common leaf: the common leaves go to one tree with the joined kind and the intersection of the mark exclusions |

```kotlin
// E0: insert, the first branch
val i = list.indexOfFirst {
    it.tail == pending.tail && it.exclusion == pending.exclusion && it.markExclusion == pending.markExclusion &&
        it.anyKind == pending.anyKind                                         // NEW
}

// KJ2: insert, the LJ2 branch (k >= 0): the merged header
val mx = stored.markExclusion.intersect(pending.markExclusion)
val kind = stored.anyKind.join(pending.anyKind)                               // LF9: the join, also for other mark exclusions
val merged = m.flowTree(…, mx, stored.root, pending.tail, kind)
if (merged.exclusion == stored.exclusion && merged.markExclusion == stored.markExclusion &&
    kind == stored.anyKind) return null                                       // NEW: compare the kind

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

// KJ: one step of canonicalize, after mergeMustOverlap and before promotion
private fun kindJoin(list: MutableList<FlowTree>): FlowTree? {
    for (a in list) for (b in list) {
        if (a === b || a.tail != Tail.ANY || b.tail != Tail.ANY) continue
        if (a.anyKind == AnyKind.RW && b.anyKind == AnyKind.RW) continue      // CURRENT: LJ2 per root only
        val diff = FlowAlgebra.minusNode(a.root, b.root, m.cancellation)
        val common = if (diff == null) a.root else FlowAlgebra.minusNode(a.root, diff, m.cancellation) ?: continue
        replaceRest(list, a, common); replaceRest(list, b, common)           // the rest keeps its header; empty: removed
        return m.flowTree(a.base, a.layer, ExclusionSet.Empty, a.markExclusion.intersect(b.markExclusion),
            common, Tail.ANY, a.anyKind.join(b.anyKind))
    }
    return null
}
// canonicalize: if (mergeMustOverlap(list)) continue; kindJoin(list)?.let { insert(it); continue }; insert(promotion(list) ?: break)
```

Why E0 is necessary. Without it, an `RO` arrival with the header of a stored `WO` tree (but the kind) enters the first
branch. `mergeAddDelta` puts its leaves into the `WO` tree, and the `WO` tree claims `wo` for an `ro` derivation.

Why KJ reads two mark exclusions and two roots. An `RO` or `WO` tree is not compacted (C2), so its root can hold a leaf
and a leaf below it. The CURRENT LJ2 test (`it.root == pending.root`) then fails for two trees with one common leaf.
Example (CHECKED `rev2_vector`): `ret.[ro-any]∖{A}`, `ret.f.[ro-any]∖{A}`, `ret.[wo-any]∖{B}` give the trees
`RO∖{A} {ret, ret.f}` and `WO∖{B} {ret}`. LJ2 does not meet them (two roots). A join only of trees of one mark
exclusion does not meet them either. The store keeps `ro` and `wo` at `ret`, but the spec joins them:
`ret.[rw-any]∖∅` (KS fails). KJ moves `ret` to `RW∖∅`; then C1 drops `ret.f` under it (ST7d). The result is the spec
store.

Two `RW` trees with a common leaf stay as CURRENT (LJ2 per root). They claim nothing, so they need no join.

The `RW` tree of KJ goes through `insert`, so C1 and the next pass drop the `RO`, `WO` and STAR leaves at and below it
(ST7d). KJ ends: each step moves leaves to a header with a larger kind or a smaller mark exclusion, and both are finite.

### III.2 `TaintGroup` and the lane (`Groups.kt:218-431`)

The TAINT rules are the FLOW rules per (path, mark). An `ANY` TAINT tree has the exclusion `∅` (`admittedTree`
`:212`), so the `ANY` trees of one lane differ only by the kind. An exact (`$`) or STAR leaf has no kind and covers as
CURRENT.

```kotlin
// E0T: sameHeader (:257-258) and restoreCurrent (:223-227) read the kind
private fun sameHeader(a: TaintTree, b: TaintTree) =
    a.anyTail == b.anyTail && a.exclusion == b.exclusion && a.anyKind == b.anyKind
check(list.none { sameHeader(it, t) })                                   // restoreCurrent

// C1T: TaintGroup.subtractSubsumed (:372-387) and subsumeTaintLane.covered (:402-417), per stored tree
val may = stored.anyTail == Tail.ANY && stored.anyKind == AnyKind.RW          // CURRENT: anyTail == ANY
val kinded = stored.anyTail == Tail.ANY && stored.anyKind != AnyKind.RW
val coversAny = may || stored.anyTail == t.anyTail && stored.anyKind == t.anyKind
val atAny = coversAny && (may || stored.exclusion.isSubsetOf(t.exclusion))
at    = { alg.leaves(if (may) it.exact + it.any else it.exact, if (atAny) it.any else MarkSet.EMPTY) }
below = { alg.leaves(if (may) it.any else MarkSet.EMPTY, if (coversAny && !star && !kinded) it.any else MarkSet.EMPTY) }

// C2T: canonicalize (:290): compact only an RW ANY tree or an ANY_TAINT tree
if (value.anyTail == Tail.ANY && value.anyKind == AnyKind.RW || value.anyTail == Tail.ANY_TAINT) { … CURRENT … }

// KJT: in canonicalize (:285-289), next to mergeEqualHeaders: the any marks that both an RO and a WO tree of one
// lane hold at one path go to the RW tree (TaintAlgebra.minusNode on the any marks, as KJ). An RW tree covers the
// equal any marks of the other trees (C1T), so RO/RW and WO/RW need no step.
```

E0T is necessary for the same reason as E0: `mergeHeader` (`:268-278`) and `mergeEqualHeaders` (`:312`) merge by
`sameHeader`; without the kind they merge an `RO` packet into a `WO` tree. `restoreCurrent` is the entry of
`DiagonalRelations.addAll` (`DiagonalRelations.kt:176`): it rebuilds a `TaintGroup` from the diagonal rows of one mark,
so with two kinds at one tail its CURRENT check fails.

### III.3 Other covers and header tests (LJ4-LJ11)

| # | Site | NEW |
|---|---|---|
| LJ4 | `removeFlowCovered` (`FlowBackedCoverage.kt:39-56`), `flowCoversAny` (`:22-34`) | a FLOW candidate with `tail == ANY` covers only if `anyKind == RW`: add `|| candidate.tail == Tail.ANY && candidate.anyKind != AnyKind.RW` to the `continue` test (`:45-47`), and `flow.anyKind == AnyKind.RW` to `eligibleAnyHeader` (`:16-18`). The FLOW row never changes. The stores are those with `replaceCovered = true` (spec LJ4, B17 CLOSED) |
| LJ4-D | `DiagonalRelations.compact` (`DiagonalRelations.kt:236-262`), called from `FlowBackedSummaries.kt:63` with each FLOW tree of `coveringFlows` | the same rule as LJ4: `if (flowFacts.tail == Tail.ANY && flowFacts.anyKind != AnyKind.RW) return`. An `RW` FLOW row removes the covered TAINT diagonal rows of each kind (CURRENT `subtract`) |
| LJ5, LJ6, LJ10 | `removeAlignedFlowCovered`, `mergeMustOverlap`, `promotion`, `mergeSpanExclusions`, records | no `[any]`: no change |
| LJ7 | `Results` (`ApOut.kt`), `packRestrictedSelections` (`Demand.kt:128-130`), `finalMembershipPart` (`AlignedFlowRelations.kt:44-65`) | a union of trees of one kind (the key has the kind); two kinds stay two trees until the store (KJ) |
| LJ8 | H1S `subsumeTaintLane` (`Groups.kt:398`) | C1T; under an `RO` or `WO` row both rows stay and make their own pairs (PD3) |
| LJ9 | HZ `crossLayerRemaining` (`CrossLayerCover.kt:21-62`) | no change: an N row covers; the covered D part leaves the hand-off (HS1), it is not dropped from the store |
| LJ11 | `DiagonalRelations.compact` (`DiagonalRelations.kt:236-262`) and its `subtract` (`:285-292`) | spec LJ11 (round 43) is the diagonal half of LJ4; LJ4-D implements it; no edit in `subtract` (user decision Q2) |
| E0I | `sameCanonicalHeader` (`LiteralInitialImage.kt:38-42`) | `MarkSlot.Star` and `Concrete` cases: + `anyKind == RW`. A kinded fact is not the identity image of a start; without the test it is stored as the image and restored as `RW` by `initialImage` (`:62-80`) |

### III.4 Delivery (DV1)

No new code. `FlowGroup.addAll` returns `newPart(row, before)` per group key (`Groups.kt:63-80`, `:132-139`).
`TaintGroup.addAll` returns the new part per header (`:235-255`, with E0T). The kind is in the key, so after a join the
new tree's new part holds the joined position: the store delivers it as a new fact. The trees that only lose leaves
deliver nothing. The delivery goes the CURRENT way: `BlockRunState.kt:963` → `Publication(premise, delta)` `:966` →
`SummaryStorage.kt:62` → `PublicationIndex.kt:37` → `SubscriptionManager.kt:250` → `:291` → `applySummary` (`:233`) →
`RunMethodCallServices.kt:741`. The caller applies the new row. The fact of the first application stays (DV1: sound on
its derivation). The block path (`BlockRunState.kt:967` → `BlockSummaryLinks.kt:126`) is the same.

PROVED/CHECKED: `delivery_eq_spec` (each step delivers exactly the rows that the spec store gains), `join_delivered`
(`ro`, then `wo`: the second step delivers `rw`), `deliveries_le_two` (a position is delivered at most twice),
`flow_delivered` (with mark exclusions: every final row was delivered with its final header).

### III.5 The path-edge store

`MethodEdges` keeps path edges in `FlowBackedSummaries` and `ConclusionGroup` (`MethodEdges.kt:123`, `:128`), and the
batch path in `DiagonalRelations` (`BlockRunState.kt:632`). These are the groups of §III.1-§III.3, so the same law holds
inside a method. A join to `rw` is delivered again (DV1).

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

### III.6 The Lean model of Part III

| Model | Engine | Checks (`AnyKindsImpl`) |
|---|---|---|
| §1 `Group`: one header modulo the kind (`rw`, `ro`, `wo` leaf lists) | `TaintGroup` of one lane and mark; a `FlowGroup` of one mark exclusion | `group_eq_spec`, `group_eq_spec_multi` (against `AnyKinds.insertRw`); `taint_group_eq_insertNew` (against `AnyKindsOps.insertNew`, TAINT rows) |
| §6 `FTree` lists: header = kind and mark exclusion; `insertE` (E0, KJ2), `passE` (C1, C2), `kindJoinE` (KJ), `newPartE` | `FlowGroup` with mark exclusions | `flow_ks`, `flow_delivered`, `flow_engine_spec_order`, `flow_eq_spec_plain`, `flow_order_free_plain`; vectors `rev2_vector`, `lf9_engine`, `spec_order_vector`, `after_cover_vector`, `drop_first_vector` |

The §6 bound: single-leaf arrivals at `ret` and `ret.f`, mark exclusions `∅`, `{A}`, `{B}`, the three kinds (18
arrivals), every sequence of three (5,832 sequences, so every order of every three arrivals).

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

The code follows Lean `Policy.emitNew` (`AnyKindsOps.lean:874-890`, VERIFIED branch by branch):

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

The Lean entry pattern carries the entry exclusion in `excl`; the engine pattern loses it in `guidancePattern`
(`StaticGuidance.kt:50`), so the engine reads `info.excl` (EE1, HN7).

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
| NZ5 | `packRestrictedSelections` (`Demand.kt:122-132`) | `factsOf` with the kind of the leaf (rule C); trees of one kind merge; two kinds at one position join in the store (KJ, LJ7) |
| NZ5c | `ops.limit(kept, budget, …)` in `offerDataPair` | `cutKind` with the premise member and `run1` (§II.3) |

The restriction does not read the pair kind (§8.2). So C5 needs no `EntryInfo`.

## Part VI. The hand-off (spec §7.3)

| # | Site | NEW |
|---|---|---|
| HN-payload | `projectSummaryGuidance` (`HandoffCompactor.kt:111-125`) | each pair gets `pairKind(members, leaf, member)` (Lean `pairKind`, DC1-DC14) from the kind of the row tree; `entryExcl` = the leaf exclusion before `guidancePattern` (`StaticGuidance.kt:50`) drops it (EE1, HN7) |
| PD1 | `DemandStore.Builder.add` `:425-465` | equal keys join the kinds and meet `entryExcl` (§IV.1) |
| LJ8 | H1S `subsumeTaintLane` (`Groups.kt:398-431`) | only an `RW` tree (or a tree with no `[any]` leaf) removes a coordinate; under an `RO` or `WO` tree both rows stay and make their own pairs (PD3). The code is the C1T edit of §III.2 |
| DC14 | `projectTargetGuidance` `:127-131` | Target entries: no kind |

`PairedDemand` and `DemandPattern` keep their equality. The pair kind and `entryExcl` are fields outside the pattern key:
pairs with one key join their kinds (PD1, the hand-off form of Q-A). This is the spec (§7.3, §8.2); a pair is not a
fact.

The hand-off reads a complete run only (VERIFIED: `HandOff.kt:32` `check(result.status == RunStatus.COMPLETE)`;
`IterationDriver.kt:170` ends the iteration on any other status). So each pair kind comes from a store at its fixpoint
(Part VIII).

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
premise it is `c.exclusion ⊆ ce.exclusion`. The at-leaf contribution and the children below are split: the children
give the `rw` D reply (K5). `keyFires_leaf_free` shows that one edge per kind decides the rule for all its leaves.

### VII.2 ES1-ES3

The two `ANY` branches of §IV.2. They read `EntryInfo.kind`, which the hand-off of the complete producer run fixed.

## Part VIII. Arrival order (spec K.4, §6, DV1; the subsumption invariant)

The engine order of edge and fact arrivals is the work order. It can change from launch to launch. This part shows
that no order gives an unsound run-`i` result, and it lists what an order can change.

### VIII.1 What an order can change

| # | Change | Example | Sound in each order |
|---|---|---|---|
| OR1 | the kind of a stored row before the fixpoint | `ret.[ro-any]` D, later `ret.[wo-any]` D: `ro`, then `rw` (ST2) | yes: a kind holds on the derivations that arrived (`Kind.join_holds_left/right`) |
| OR2 | the result of a reader that read a kind before the join (the key rule) | the key rule fires on `ro` and gives an N fact; the join to `rw` is delivered and gives the D reply too (DV1) | yes: `key_produce_sound` holds per derivation, and the N fact stays (DV1). Spec analysis: K6, K7 of [subsumption-invariant-proof.md](subsumption-invariant-proof.md) (a delay, no loss: `SubsumptionDelay.no_loss`) |
| OR3 | the final store when an `rw` row has a mark exclusion | `ret.f.[ro-any]∖∅`, `ret.f.[wo-any]∖{A}`, `ret.[rw-any]∖{A}` (all D, one premise). Join first: `ret.f.[rw-any]∖∅`. If `ret.[rw-any]∖{A}` comes before `ret.f.[wo-any]∖{A}`, it drops it, and `ret.f.[ro-any]∖∅` stays | yes: KS holds in both stores (`flow_ks`). The spec law itself gives both stores (`spec_order_vector`); the user accepted this class for the store law (O5: "not a question") |
| OR4 | the rows of the final store, with the same claims | the joined `rw` row drops a row that only its new, smaller mark exclusion covers (`after_cover_vector`) | yes: the dropped row is under an `rw` row |

The final store does not depend on the order when no `rw` row has a mark exclusion (CHECKED `flow_order_free_plain`,
`AnyKindsOpsExamples.insertNew_order_flow`, `insertNew_order_taint`). OR3 needs an `rw` row with a mark exclusion
(all 156 order-dependent sequences of the §6 bound for `insertNew` have one). A rule change in which such a row drops only
`rw` rows and rows without a kind halves the count (76 of 5,832 in the same bound): a store with one kind per row
cannot remove OR3. Per-mark kinds would remove it, but they are a new representation; this proposal does not add them.

### VIII.2 The invariant: every stored kind is sound on its position

KS (Lean `ks`): for each stored `ro` or `wo` leaf and each mark that it does not exclude, each arrival at its path that
has this mark has the same kind, or a stored `rw` leaf at a strict prefix covers that arrival. Each engine step keeps
KS:

| Step | Why KS stays |
|---|---|
| creation (Part II) | each site gives the spec kind of its derivation (spec §1-§3); a missed site gives `RW` (rule R) |
| `Results`, LJ7, `mergeAddDelta` of one header | they unite leaves of one kind only (the key has the kind) |
| E0, E0T, E0I | a leaf enters only the tree of its own kind |
| KJ2, KJ, KJT | the kinds join (`⊔`) with the intersection of the mark exclusions; per mark the join holds on both derivations (`SubsumptionDelay.join_per_mark`, `lf9_keep_ro`) |
| C1, C1T, LJ4, LJ4-D, LJ8 | only an `RW` leaf (or a leaf without a kind) drops another position; an `RO` or `WO` leaf drops only an equal leaf of its own kind (the join of equal kinds) |
| C2, C2T | an `RO` or `WO` tree keeps the leaves below its leaves |

CHECKED `flow_ks`: KS holds after each step of each order of three arrivals (§6 bound), for the engine group and for
the spec store. Rev 2 failed it (`rev2_vector`, Part III.1).

### VIII.3 The readers

* The key rule reads a row when it is delivered. Its kind holds on the derivations that arrived (KS). The N fact is
  sound on those derivations (`key_produce_sound`). A later join delivers the joined row again (DV1, `flow_delivered`),
  and the reader applies it as a new row. The earlier N fact stays. So each order gives a sound result (OR2).
* ES1-ES3 read `entryKind`, the join of the pair kinds of one entry pattern (PD1, PD5; order free:
  `indexKind_eq_entryKindOf`). The hand-off reads only a complete run, that is a store at its fixpoint (VERIFIED,
  Part VI). At the fixpoint each row is final, KS holds, and each derivation is in a row of its position or under an
  `rw` row at a prefix, whose pair has the kind `rw`. So `entryKind` holds on every pair of the entry. A time limit,
  an OOM or a failure ends the iteration without a hand-off (`IterationDriver.kt:170`) and without a report
  (`Report.kt:33`).

Result: in each arrival order the run-`i` result is sound. The order can change it only by OR2 and OR3: a key-rule N
fact, or an ES restriction, in one order and the D reply, or a CURRENT start, in the other. Neither loses a
source/sink pair (spec analysis: `SubsumptionDelay.no_loss`, K1-K7).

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
| identity images (`LiteralInitialImage`) | 2 | E0I |
| caller inputs and subscriptions | 2 | §I.2 (keys), §III.4 |
| C2 (`RestrictedInitialPolicy`, `DemandStore.initials`, `FrozenDemandTrie`) | 1, 3 | §IV |
| C5 (`offerDataPair`, `packRestrictedSelections`, `EntryRestrictionTicket`) | 1, 2 | §V |
| hand-off (`HandoffCompactor`, `DemandStore.Builder`, H1S, HZ) | 1 (EE1), 2 | §VI |

## Semantic scope

**Major changes (all from the spec; none added here).** C2: NF1, CP1, SC1, EA1, EE1, ES1-ES3. C5: IA1-IA4, the kind
through NZ1/restrict/NZ5/NZ5c. Facts: the kind in the fact, its creation and join. Stores: the §6 law (Q-A with LF9,
Q-B; DV1, DV-K). Calls: the key rule. Cleaners: CL10.

**CURRENT vs NEW per step.** Step 1 = the spec C2/C5/CL10 rows with all kinds `rw`. Step 2 = step 1 plus the kinds:
the facts that the rows denote are the step-1 facts; the stores hold more rows (DV-K) and deliver each join once more
(DV1). Step 3 = the spec.

**Affected invariants.** R0 per operation (spec §8.1) with the deviations DV1 and DV-K (spec §8.5). With every kind
`RW` the store law is CURRENT (`insertKeep_rw`; E0, E0T, E0I, KJ2 and C1/C2 are CURRENT for `RW`; KJ does not fire for
two `RW` trees). The C2 contract and EM1 (PROVED in the spec, §4). The identity-bit store needs A-START. KS (Part VIII)
is NEW.

**Hidden-change check.**

| Item | Check | Result |
|---|---|---|
| `FlowTree`, `TaintTree` equality and hash | CHANGED (spec §6): they read `anyKind` | two kinds at one position are two facts until KJ; with all kinds `RW`: CURRENT |
| `GroupKey`, `Results` keys, `DiagonalRelations` and `CallerInputValues` headers, `NeutralRelationBatch.geometryKey` | CHANGED: they read `anyKind` (§I.2) | a kind is another group, tree, row or batch; with all kinds `RW`: CURRENT |
| store header tests (`FlowGroup.insert`, `TaintGroup.sameHeader`, `restoreCurrent`, `sameCanonicalHeader`) | CHANGED: they read `anyKind` (E0, E0T, E0I) | required for KS; with all kinds `RW`: CURRENT |
| trie nodes and their interner | not changed | node identity and `===` fast paths unchanged |
| `CompiledEdge` | no field added; identity equality | the edge cache unchanged; `rowKind` comes with the edge from `leafKinds` |
| `Conclusion` (data class) | CHANGED: `kind` with the default `RW` | patterns and CURRENT facts unchanged |
| `PairedDemand`, `DemandPattern` | the pair kind is outside the pattern key; equal keys join (PD1) | `Builder` keys unchanged |
| memo and work-item maps keyed by `Facts` | read the kind through `Facts` equality | a fact of another kind is another entry, as the spec needs (`callKind` reads the caller kind) |
| store covers (C1, C2, C1T, C2T, LJ4, LJ4-D, LJ8) | CHANGED: an `RO` or `WO` tree drops no other fact | DV-K: more rows; the facts are CURRENT facts |
| `EdgeApplication` with `KindRule` | the result positions and layers do not depend on `KindRule`, except the key rule in step 3 | Lean `applyNew` maps each `applyRaw` result to one result at the same path (spec §8.1, `key_rule_count`, `key_rule_paths`) |

No unselected major change is added. Decisions of this proposal (D1 a header field; the per-site transport rules; the
KJ step in `canonicalize`; the engine order of the cover and the join, user decision Q1) are representation choices with a "CURRENT
with all kinds `RW`" check.

## Proofs

### Theorems

| # | Claim | Status | Lean (`ApSpec.AnyKindsImpl` unless stated) |
|---|---|---|---|
| P.1 | One header modulo the kind (TAINT; FLOW of one mark exclusion): the group with C1, C2 and KJ holds the rows of the spec store, for every arrival order of the bound | CHECKED | `group_eq_spec`, `group_eq_spec_multi` (against `AnyKinds.insertRw`), `taint_group_eq_insertNew` (against `AnyKindsOps.insertNew`) |
| P.2 | FLOW with mark exclusions: with E0, KJ2, KJ, C1 and C2 the engine group of each order has the claims of the spec store of some order of the same arrivals; without an `rw` row with a mark exclusion, the claims of the same order, and no order dependence | CHECKED | `flow_engine_spec_order`, `flow_eq_spec_plain`, `flow_order_free_plain` |
| P.3 | KS holds after each step of each order, for the engine group and the spec store | CHECKED | `flow_ks` |
| P.4 | `newPart` per group key delivers exactly the rows that the spec store gains; a join to `rw` is delivered as a new fact; a position is delivered at most twice; every final row was delivered | CHECKED | `delivery_eq_spec`, `join_delivered`, `deliveries_le_two`, `flow_delivered`; spec `AnyKinds.changes_le_one` |
| P.5 | The spec store: every drop is by an `rw` row; with every kind `rw` it is CURRENT; LF9 keeps the join per mark | PROVED (order: bounded) | `AnyKinds.insertRw_permits`, `AnyKinds.insertKeep_rw`, `SubsumptionDelay.join_per_mark`, `lf9_keep_ro`; engine form `lf9_engine` |
| P.6 | `callKind`, `moveKind` and `keyFires` do not read the conclusion path: one edge per tree serves all its leaves | PROVED | `callKind_leaf_free`, `keyFires_leaf_free` |
| P.7 | The builder index gives `entryKindOf`, independent of the pair order | PROVED | `indexKind_eq_entryKindOf`; `AnyKinds.fold_perm` |
| P.8 | The walk test above the premise is `instanceCovers` | PROVED | `instanceCovers_above` |
| P.9 | The spec rules (creation, C2, C5, store, hand-off, key rule) | PROVED in the spec | `ApSpec.AnyKinds`, `ApSpec.AnyKindsEmission`, `ApSpec.AnyKindsOps` (160 example checks in `AnyKindsOpsExamples`) |
| P.10 | A tree that loses its kind (rule R) is sound; a key-rule N fact is sound on its derivation; a temporary kind loses no pair | PROVED | `AnyKinds.rw_holds`, `AnyKinds.key_produce_sound`, `SubsumptionDelay.no_loss` |
| P.11 | Why only `rw` drops a row (Z1, Z2) | PROVED (vectors) | `AnyKinds.permitted_order_vector`, `AnyKindsOpsExamples.insertPermitted_order_vector`, `z2_vector`, `insertLift39_order_vector` |
| P.12 | The gaps of rev 2 and the order cases | CHECKED (vectors) | `rev2_vector` (KJ1 per root and mark exclusion), `lf9_engine` (round-40 LF9 in KJ2), `spec_order_vector` (OR3), `after_cover_vector` (OR4), `drop_first_vector` (Q1, OR4) |

The bounded checks use `decide +kernel` on finite sets of rows: they are checks, not proofs for every store (A-ORDER).

### Concept and optimization

| # | Optimization | Concept | Equivalence |
|---|---|---|---|
| O1 | one tree per header (kind in the header) | one row per leaf position with its kind | P.1, P.2 |
| O2 | `newPart` per group key | deliver every row that the store gains | P.4 |
| O3 | one `CompiledEdge` per tree | one application per row leaf | P.6 |
| O4 | the aggregated `EntryInfo` in the index | the fold over the pairs at each C2 call | P.7 |

### Assumptions (model versus production)

| # | Assumption | Status | Check |
|---|---|---|---|
| A-START | No start has an `[any]` leaf, so an identity image has no kind (`MethodEdges.kt:132`) | ASSUMED; the C2 starts of Lean `emitNew` have tails `*`, `$`, `[any-taint]`. The B condition seed `y.[ro-any](T)` (S3) is a fact under the ZERO premise (B10), not an identity image. E0I keeps a kinded fact out of the identity image in any case | `check` at `MethodEdges.kt:132`; T-START |
| A-COVER | §III lists every site where an `[any]` leaf drops another fact, and every header test that merges trees. A missed cover lets an `RO` or `WO` tree drop a fact; a missed header test merges a leaf into a tree of another kind. Both break KS | ASSUMED (a grep of the cover functions and of the header tests `tail ==` with `exclusion ==`: `Groups.kt:27`, `:40`, `:146`, `:225`, `:257`; `LiteralInitialImage.kt:39`; `DiagonalRelations.kt:34`, `:46`, `:57`, `:202`) | T-COVER |
| A-ORDER | The order checks are bounded (three arrivals; two paths; three mark exclusions) | ASSUMED beyond the bound | T-ORDER on random arrival orders of the ST rows |
| A-TREE | The models have no layers, bases or STAR rows; §1 has no mark exclusion, §6 has one premise | ASSUMED: the edits act per header; layers, bases and the STAR cover are CURRENT | T-STORE |
| A-COMPLETE | Only a complete run hands off and reports | VERIFIED (`HandOff.kt:32`, `Report.kt:33`, `IterationDriver.kt:170`) | — |

## Tests (write them first)

| # | Test | Kind |
|---|---|---|
| T-ORACLE | for small facts and rows, the engine result kinds equal Lean `applyNew`, `emitNew`, `restrictNew`, `buildNew`; the store claims equal `insertNew` claims (`sameClaims`) of some order of the same arrivals (P.2) | differential, `Reference.kt` + Lean values |
| T-STORE | ST1-ST11, ST7c, ST7d, ST9b on `FlowGroup` and `TaintGroup`: the stored trees and kinds as the spec table; the vectors of P.12 | unit, from `AnyKindsOpsExamples`, `AnyKindsImpl` |
| T-ORDER | every order of the arrivals of each ST row and of random sets of five rows: KS after each step; the claims of each order are claims of a spec order (P.2, P.3) | unit (A-ORDER) |
| T-HEADER | E0, E0T, E0I: an `RO` arrival with the header of a `WO` tree (but the kind) gives two trees, then the KJ tree `RW`; `DiagonalRelations.addAll` with two kinds at one tail | unit |
| T-DELIVER | ST2 and the §III.5 example: `addAll` returns the `rw` tree once; a second join returns nothing (P.4) | unit, engine |
| T-COVER | a debug-only hook on a proto branch: no fact is dropped or removed by an `RO` or `WO` tree, except an equal fact of its kind; no tree takes a leaf of another kind (A-COVER) | engine, all analysis tests |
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
| G-3 | 3 | reports: every source/sink pair kept; a change only by DV-N with a sound produced fact (spec, Reports); two launches compared: a difference only by OR2 or OR3 |

Memory gates run solo (no parallel arms).

## Blind spots

| # | Blind spot | Check |
|---|---|---|
| BS1 | a cover site or a header test missed by the grep (A-COVER): unsound, not only imprecise | T-COVER, T-HEADER |
| BS2 | a K site that drops the kind: sound (`RW`), but the key rule and ES1-ES3 fire less | T-TRANSPORT; count `RO`/`WO` trees per run on a proto branch |
| BS3 | DV-K cost in step 2: more rows before any reader uses a kind (spec B16) | G-2 time and memory; if the cost is too high, the user decides |
| BS4 | DV1 volume (spec B2) | count deliveries of joined trees per run, proto branch only |
| BS5 | OR3: two launches can give two run-`i` results (both sound) | G-3 launch comparison |

## Questions

No question is open.

### Answered

* Q1 (7 Dec, user: "Q1 a"). The engine order of the cover and the join: keep the engine forms. `FlowGroup.insert`
  drops an arrival that a stored `RW` tree covers before KJ sees it (drop first), and a joined `RW` row drops every row
  that it covers (the §6 text). The spec text joins first, and Lean `insertNew` drops only the rows that the row before
  the join covered. Example (one premise `x.*/∅`, all D):

  ```
  arrivals:  ret.f.[ro-any]∖∅,  ret.[rw-any]∖{A},  ret.f.[rw-any]∖{A}
  spec:      the third row has the position of ret.f.[ro-any]∖∅ → join → ret.f.[rw-any]∖∅, ret.[rw-any]∖{A}
  engine:    ret.[rw-any]∖{A} covers the third row (same header RW∖{A}) → dropped → ret.f.[ro-any]∖∅, ret.[rw-any]∖{A}
  ```

  Each engine store is the spec store of some order of the same arrivals (P.2, `drop_first_vector`,
  `after_cover_vector`), and KS holds (P.3). So T-ORACLE compares the store claims with `insertNew` of some order, not
  of the same order. No join-first edit.
* Q2 (7 Dec, user: "Q2 a"). `DiagonalRelations.compact` follows LJ4 (LJ4-D): an `RO` or `WO` FLOW row removes no
  diagonal row; an `RW` FLOW row removes as CURRENT; `DiagonalRelations.subtract` does not change. Spec round 43
  rewrote LJ11 to this rule (its round-40 text, "an `ro` or `wo` relation takes the equal-leaf form", read `subtract` as
  a cover of relations by relations; the covering tree is the FLOW row of `coveringFlows`). The round-40 text could
  remove a TAINT row of another kind:

  ```
  FLOW row:       x.*/∅ → ret.[ro-any] D            (covering)
  TAINT diagonal: x.*(T)/∅ → ret.[rw-any](T) D      (covered, equal leaf)
  round-40 LJ11:   the TAINT row is removed; the ro FLOW row then holds an rw derivation: KS fails (Z2)
  LJ4-D:           nothing is removed; both rows stay (Q-B, DV-K)
  ```
* QZ (rev 2: the store law of round 40). The user (6 Dec): "All the rows must follow subsumtion rules: including the
  wo rows (this answers QZ question). The implementation must stay robust to edge/fact arrival order … The main
  tecnique -- redeliver." The spec rounds 41 and 42 keep the law "only an `rw` row drops a row of another position"
  (O5: "not a question"; Z1 and Z2 are an order dependence that is sound). This proposal implements the round-42 law
  and the redelivery (DV1, §III.4); Part VIII gives the order analysis.

## Review (rev 2 → rev 3, 7 Dec 2026)

The four review points of the request and their result:

| # | Point | Finding | Fix in rev 3 |
|---|---|---|---|
| R1 | the guide (self-contained, proofs, snippets, STE, gaps as questions with examples) | rev 2 cited rev-1 decisions and round numbers as guidance; QZ was open after the user answered it | pinned to round 42 (then 43: LJ11 fix); history references removed; QZ answered; Q1, Q2 asked with examples and answered (a, a) |
| R2 | only the latest spec | KJ2 used the round-40 LF9 (`rw` where a derivation loses a mark); round 41 keeps the join (ST10, ST11 give `ro`). DM1 (round 41) is reverted in round 42: rev 2 and rev 3 do not contain it. All cited spec ids exist in round 42 | KJ2 = `stored.anyKind.join(pending.anyKind)` (`lf9_engine`) |
| R3 | the Lean model | `emitNew`, `cutKind` match the pseudocode (VERIFIED); `callKind`/`moveKind` and `stepKind` line numbers moved. The rev-2 group model had no mark exclusion, so it could not see three gaps: E0 (the first `insert` branch does not read the kind), E0T (`TaintGroup.sameHeader`, `restoreCurrent`), and KJ1 (one mark exclusion, one root; `rev2_vector`: `ro` and `wo` kept at one path) | E0, E0T, KJ; §6 of `AnyKindsImpl` (FLOW with mark exclusions against `insertNew`), §7 (TAINT against `insertNew`) |
| R4 | the arrival order | rev 2 claimed "one store for every order". The spec store itself depends on the order when an `rw` row has a mark exclusion (OR3, 156 of 5,832 sequences); every order keeps KS (`flow_ks`); final readers read only complete runs (VERIFIED). Two more cover sites: `DiagonalRelations.compact` (LJ4-D) and the identity-image test (E0I) | Part VIII; LJ4-D; E0I; Q1, Q2 |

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
| `ap/Groups.kt` | E0, KJ2, C1, C2, KJ; E0T, C1T, C2T, KJT; `subsumeTaintLane` (C1T) | 2 |
| `ap/FlowBackedCoverage.kt` | LJ4: `RW` candidates only | 2 |
| `ap/LiteralInitialImage.kt` | E0I | 2 |
| `ap/TrieOps.kt`, `ap/Filter.kt`, `ap/MarkCheck.kt`, `ap/FlowBackedProtection.kt` | rule K | 2 |
| `ap/CaptureTree.kt`, `engine/Run1StaticService.kt` | S3 (`RO`), S2 (`RW`) | 2 |
| `ap/RestrictedInitialPolicy.kt` | `emitNew` (EA1, EE1, NF1, CP1; ES1-ES3) | 1, 3 |
| `ap/Demand.kt`, `ap/FlowSummaryNormalization.kt` | IA2, IA4; NZ1, NZ5 kinds | 1, 2 |
| `ap/Reference.kt` | `Conclusion.kind`; the reference law of §III for T-ORACLE | 2 |
| `store/DemandStore.kt`, `store/FrozenDemandTrie.kt`, `store/DemandResultCoverage.kt` | `EntryInfo`; IA3; SC1; EA1 walk; NZ5c | 1, 2 |
| `store/DiagonalRelations.kt`, `store/CallerInputValues.kt` | headers with the kind; `decode` with the kind; LJ4-D | 2 |
| `engine/NeutralRelationBatch.kt` | rule K (the key gets the kind through `groupKey`) | 2 |
| `driver/HandoffCompactor.kt`, `driver/StaticGuidance.kt` | pair kind from the tree kind, `entryExcl` | 1, 2 |
| `spec/lean/ApSpec/AnyKindsImpl.lean` | P.1-P.4, P.6-P.8, P.12 | — |
