# Implementation proposal: focused canonicalization of TAINT lanes and FLOW lists (Q2, Q4)

Status: **PROPOSAL for a possible next iteration, rev 2, 19 Dec 2026.** This document goes to review as a proposal.
Nothing in it is implemented, and no implementation is planned before the proposal is approved. If it is approved,
the code, the tests, the steps and the gate below are the proposed way to implement it. The user excluded NP
(19 Dec: "Don't include NP"). I1 is not in this proposal: the design round measured no gain (design §0). Two items
are new in this proposal and are not in the prototype: the compaction on the focus (L-1, §II.4) and the focus key
without objects (§III). §Decisions lists the questions for the review: D-4 is open; for D-2, D-3, D-5 and D-6 the
proposal follows the recommendations of the design document. Rev 2: the text says "proposed" for each code change,
step and check (user, 19 Dec: the document is a proposal for a possible next iteration). Rev 1: an independent review against the code found no exactness defect
and no compile defect, 2 gaps and 9 nits. Rev 1 closes them: G-1 (a T4 coverage assert that F makes impossible,
§II.3), G-2 (the link from `vis_sound` to `compactOn_eq`, now PROVED: `dom_eq_coveredIn`, `compactOn_eq_of_dom`).

| Item | Value |
| --- | --- |
| Spec | [next-iteration-q1-q2-q4.md](next-iteration-q1-q2-q4.md) rev 2, §3 (Q2) and §4 (Q4). This proposal uses its terms (§3.1, §4.1) and its labels |
| Design | [bidirectional-q2-q4-focus-design-20261218.md](../docs/design/bidirectional-q2-q4-focus-design-20261218.md): measurements, verdicts, D-1 to D-6 |
| Code base | `saloed/bidirectional`, head `662942df0`; the engine code is `e0d20fe02` (no engine change after it). Line numbers in this proposal are `e0d20fe02` lines. If the engine changes before an approval, the line numbers, the reference values of §Gate and the CURRENT copies of §Tests must be updated |
| Source of the code | the prototype `proto/q2q4-focus-20261218` (`da86337ad`; v2 walk `e2ee4047b`) without its diagnostics and switches (§Code map), plus L-1 (§II.4), the focus key without objects (§III) and D-3 (§II.6) |
| Formal model | spec: `lean/ApSpec/FocusedTaintGroup.lean` (Q2), `lean/ApSpec/FocusedFlowGroup.lean` (Q4). NEW: `lean/ApSpec/FocusImpl.lean` (IP1-IP4, §Proofs) |
| Guides | [impl-proposal-guide.md](impl-proposal-guide.md), [proof-guide.md](proof-guide.md) |
| Paths | below `core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/` unless stated |

## Overview

> The proposal: two rules that make one `addAll` call cheaper. If the proposal is approved, they land as two
> commits: commit 1 is Q2 (`TaintGroup`), commit 2 is Q4 (`FlowGroup`) with L-1 and D-3. Each proposed rule is plain
> semantics: no switch, no counter, no census, no shadow form. No proposed rule changes a stored row, a returned part
> or their order. The proof needs invariant F, and F holds by construction (N5 included). Only the work of one
> `addAll` call changes: the walks visit the focus of the call, not the whole list.

| # | Proposed rule | Where | What changes | Part | Proposed commit |
| --- | --- | --- | --- | --- | --- |
| L1 | N1: the focus is the packet | `ap/Groups.kt` `TaintGroup.addAll`, `canonicalize` | the pass visits only the packet paths, the paths above them and the paths below a packet leaf with an any mark | I | 1 |
| L2 | N2: FULL after a rule step | `TaintGroup.canonicalize` | a rule step sets the focus to FULL for the rest of the call | I | 1 |
| L3 | N5: the restored lane | `TaintGroup.restoreCurrent`, `addAll` | `restoreCurrent` marks its lane; the next storing call on that lane is FULL and clears the mark | I | 1 |
| L4 | the walk `subtractOn` | `ap/TrieOps.kt` | NEW generic walk: `subtract` on the nodes of a focus. A child off the focus gets no frame. The memo key holds the focus nodes, not a cursor object | III | 1 |
| L5 | F1: the call focus | `FlowGroup.addAll`, `canonicalize`, `mergeMustOverlap` | each non-null return value of `insert` in the call goes to `fresh`, and to `wide` for a `coversBelow` row | II | 2 |
| L6 | F1: the subsumption on the focus | `FlowGroup.subtractSubsumed` | the pass visits only the visible nodes; no NEW position: the row stays | II | 2 |
| L7 | F2 + L-1: `compactOn` | `FlowGroup` | `compactPacket` on the visible leaf positions only | II | 2 |
| L8 | F3: `kindJoin` on the focus | `FlowGroup.kindJoin`; `ap/TrieOps.kt` `intersectFlowOn` | a pair of two stored rows is skipped; the common part is read on `fresh` only | II | 2 |
| L9 | D-3: one predicate | `ap/Groups.kt` `coversBelow` | the `compactPacket` guard, `belowOk`, `Focus.add` and the `TaintGroup` compaction guard use one predicate | II | 2 |
| L10 | the comment of F | `FlowGroup`, `TaintGroup` | the comments of F name `kindJoin`, the focus and the restored lane (spec §4.2) | I, II | 1, 2 |

Not in this proposal: NP (user, 19 Dec), I1 (no gain), the size threshold of the design L-1 text (replaced by §II.4,
decision D-6), the shadow form, the census and the switches of the prototype.

**Parts.** Notation · Part I Q2 · Part II Q4 · Part III The walk · Inventory · Semantic scope · Code · Proofs · Tests
· Steps · Gate · Blind spots · Decisions · Code map.

**Labels.** CURRENT: `e0d20fe02` does this. CHANGED: the proposed rule replaces a CURRENT behavior. NEW: the proposed
rule adds it. DROPPED: a prototype part that the proposal does not include. Evidence: VERIFIED (code read of `e0d20fe02` and `da86337ad`), PROVED
(Lean), MEASURED (design round), ASSUMED (not proved; the reason and the check are given), OPEN (a question for the review).

## Notation

| Term | Meaning |
| --- | --- |
| lane | `TaintGroup`: one list `trees[lane(t)]`, the trees of one layer and one protection class (`Groups.kt:259-260`). |
| list, row | `FlowGroup`: one list `trees[layer]`; a row is one `FlowTree` (`Groups.kt:15`). |
| packet | `TaintGroup`: one membership packet that `addAll` merges into its lane (`Groups.kt:278-280`). |
| `S`, `before` | The stored list that a call reads (`Groups.kt:70`, `:281`). |
| pass | The compaction of each eligible row, then the subsumption of each row by the other rows. |
| rule step | Q2: the first of `mergeEqualHeaders`, `kindJoin`, `mergeSpanExclusions`, `fillMustHole` that changes the lane (`:329`). Q4: `mergeMustOverlap`, `kindJoin`, the promotion (`:103-106`). |
| storing call | Q2: a packet where `mergeHeader` changed the list (`:283`), so `canonicalize` runs and the lane is written (`:285-286`). Q4: a call past the P3 early return (`:74`). |
| F | Invariant F: between two calls each stored list is a fixpoint. No rule step applies and a pass changes nothing. |
| focus | The set of paths that a walk visits. FULL: every path. |
| focus of a packet (Q2) | The packet paths, every path above a packet path, and every path below a packet leaf with an any mark (spec §3.1). |
| `fresh`, `wide` (Q4) | Two call-local tries. `fresh` is the union of the non-null `insert` results of the call. `wide` is the union of those of a `coversBelow` header. `wide` ⊆ `fresh`. |
| visible (Q4) | A position in `fresh`, or strictly below a leaf of `wide` (spec §4.1). |
| `coversBelow(h)` | A header whose leaves cover or compact positions strictly below them: tail `ANY` with kind RW, or tail `ANY_TAINT` (C1, C2 of the any-kinds rules). |
| off the focus | A node whose path is not in the focus. Both foci are closed upward: each ancestor of a focus node is in the focus. So a child of a node off the focus is off the focus too. |
| restored lane | A lane that `restoreCurrent` wrote after the last storing call on that lane. |

Examples use the notation of the spec: `x.f.[any]7` is the any mark 7 at `x.f`; `x.f.g:7` is the exact mark 7 at
`x.f.g` (Q2). `[ro-any]∖{markA}: f.g, h` is a FLOW row with the header `[ro-any]`, the mark exclusion `{markA}` and
the positions `f.g`, `h` (Q4).

## Part I. Q2: focused lane canonicalization in `TaintGroup`

> The pass of one `TaintGroup.addAll` packet visits only the focus of the packet. A rule step and a restored lane
> make the walk FULL. For every sequence of `restoreCurrent` and `addAll` calls, the lanes and the fresh parts are
> the CURRENT lanes and fresh parts (spec `run_eq`; `FocusImpl.runN5_eq`).

### I.1 CURRENT

| Part | Lines | Behavior |
| --- | --- | --- |
| `restoreCurrent(t)` | 263-267 | appends a tree to its lane, with no `canonicalize`. Only caller: `DiagonalRelations.addAll` (`store/DiagonalRelations.kt:139-148`, a temporary group) |
| `addAll(t)` | 275-295 | per packet: copy the lane, `mergeHeader`; if it changed: `canonicalize(list)`, store, fresh parts |
| `canonicalize(list)` | 326-352 | loop: a rule step, else a pass (compaction with `subtract(T, T)` at `:336-341`, then the reversed subsumption sweep at `:344-349`); exit when the pass changes nothing |
| `subtractSubsumed(t, others)` | 432-452 | one `subtract` walk of the whole target per other tree |

### I.2 NEW

```kotlin
class TaintGroup(private val m: ApManager, private val interner: TrieInterner<TaintLeaves>) {
    private val trees = Array(4) { ArrayList<TaintTree>(1) }

    /** N5 (NEW): bit `lane` is set when [restoreCurrent] wrote that lane after its last store. Such a lane can be no
     * fixpoint (gap G1), so the next storing call on it walks the whole lane. */
    private var restored = 0

    internal fun restoreCurrent(t: TaintTree) {
        val lane = lane(t)
        val list = trees[lane]
        check(list.none { sameHeader(it, t) })
        list += t
        restored = restored or (1 shl lane)                                     // NEW (N5)
    }

    fun addAll(t: TaintTree): List<TaintTree> {
        m.cancellation.checkpoint()
        val result = ArrayList<TaintTree>()
        for (part in t.membershipPackets(m)) {
            val packet = part as TaintTree
            val lane = lane(packet)                                              // NEW: the lane index
            val authority = trees[lane]
            val before = authority.toList()
            val list = authority.toMutableList()
            if (!mergeHeader(list, packet)) continue
            // N1: the focus is the packet before the merge. N5: a restored lane walks FULL (null).
            canonicalize(list, if (restored and (1 shl lane) != 0) null else packet.root)   // CHANGED
            authority.clear()
            authority.addAll(list)
            restored = restored and (1 shl lane).inv()                           // NEW (N5): the lane is a fixpoint
            for (retained in list) { /* CURRENT :287-292 */ }
        }
        return result
    }

    /** Invariant F (NEW comment): between two calls each lane is a fixpoint. No rule step applies and a pass changes
     * nothing. Only [addAll] and [restoreCurrent] write a lane. [addAll] stores the exit list of this loop or nothing.
     * [restoreCurrent] can store a lane that is no fixpoint, and it sets [restored]. Under F a pass changes only the
     * nodes on the focus of the packet (Q2; spec next-iteration-q1-q2-q4 §3.3; Lean FocusedTaintGroup.call_eq).
     * [focus] is the packet root, or null for FULL. A new writer of a lane must keep F or set [restored]. */
    private fun canonicalize(list: MutableList<TaintTree>, focus: TaintNode?) {
        var on = focus
        while (true) {
            m.cancellation.checkpoint()
            if (mergeEqualHeaders(list) || kindJoin(list) || mergeSpanExclusions(list) || fillMustHole(list)) {
                on = null                                   // NEW (N2): a rule step moves atoms off the focus
                continue
            }
            var changed = false
            for (i in list.indices) {
                val value = list[i]
                if (value.anyTail == Tail.ANY && value.anyKind == AnyKind.RW || value.anyTail == Tail.ANY_TAINT) {
                    val may = value.anyTail == Tail.ANY
                    val compact = walk(value.root, value.root, on,                                   // CHANGED
                        at = { leaf -> if (may) m.taintLeaves(leaf.any, MarkSet.EMPTY) else TaintLeaves.EMPTY },
                        below = { leaf -> m.taintLeaves(if (may) leaf.any else MarkSet.EMPTY, leaf.any) },
                        admits = value.exclusion::admits)
                    checkNotNull(compact) { "An ancestor-canonical packet retains its first leaf" }
                    if (compact != value.root) { list[i] = packet(value, compact); changed = true }
                }
            }
            for (i in list.indices.reversed()) {
                val old = list[i]
                val kept = subtractSubsumed(old, list.filterIndexed { index, _ -> index != i }, on)   // CHANGED
                if (kept == null) { list.removeAt(i); changed = true }
                else if (kept.root != old.root) { list[i] = kept; changed = true }
            }
            if (!changed) return
        }
    }

    /** N3 (NEW): [subtract] on the focus [on] (null: FULL). Below a focus leaf with an any mark the walk is FULL: only
     * an any mark covers or compacts strictly below its path. The `below` functions of this class read only
     * `leaf.any` (laws L2, L4 of spec §3.3). */
    private fun walk(
        n: TaintNode, s: TaintNode, on: TaintNode?,
        at: (TaintLeaves) -> TaintLeaves, below: (TaintLeaves) -> TaintLeaves, admits: (AccessorIdx) -> Boolean,
    ): TaintNode? =
        if (on == null) m.taintAlg.subtract(n, s, TaintLeaves.EMPTY, at, below, admits, m.cancellation)
        else m.taintAlg.subtractOn(n, s, TaintLeaves.EMPTY, on, null, ANY_MARK_BELOW, at, below, admits, m.cancellation)

    private fun subtractSubsumed(t: TaintTree, others: List<TaintTree>, on: TaintNode?): TaintTree? {
        // CURRENT :433-449, with `alg.subtract(remaining, stored.root, TaintLeaves.EMPTY, at, below, admits, c)`
        // replaced by `walk(remaining, stored.root, on, at, below, admits)`.
    }
}

/** Q2 (NEW): the focus widens below a packet leaf with an any mark. */
private val ANY_MARK_BELOW: (TaintNode, TaintNode?) -> Boolean = { on, _ -> on.leaf.hasAny }
```

| Row | Label | Change |
| --- | --- | --- |
| N1 | CHANGED | `canonicalize` gets the packet root as the first focus. The same focus serves every tree of the lane, also the trees of other headers. |
| N2 | NEW | A rule step sets `on = null` (FULL) for the rest of the call. |
| N3 | NEW | The compaction and `subtractSubsumed` use `walk`: FULL is CURRENT `subtract`; else `subtractOn` (§III) with the widening `ANY_MARK_BELOW`. |
| N4 | DROPPED | The prototype mode property, counters and shadow call. The test-only assertion of spec N4 and §3.8 item 1 is option (b) of D-4; this proposal does not recommend it. |
| N5 | NEW | The bit `restored` (§I.4). |
| — | CURRENT | `mergeHeader`, the fresh parts, the rule steps, `packet`, `admittedTree`, `subsumeTaintLane` (H1S, `:461-498`, its own cover code). |

`TaintLeaves.hasAny` is `!any.isEmpty` (`Trie.kt:22`), the same field that the `below` functions read.

### I.3 Why it is exact

1. The spec proves the rule on the atom model (spec §3.3). On every lane with F, the focused call gives the CURRENT
   lane and fresh parts (`call_eq`). A rule step makes both forms FULL (`canon_widen`). The call stores a fixpoint
   (`call_fixpoint`). From the empty lane, every packet sequence gives the CURRENT results (`run_eq`).
2. The production walk is the model's focused test. The focus is closed upward, so `subtractOn` reaches each focus
   node with the same `above` as `subtract`. Off the focus it keeps the child. `FocusImpl.subOn_eq_of_noLoss`: the
   two walks are equal when `subtract` loses nothing off the focus. The spec invariant `Inv` gives "no atom off the
   focus is covered or compacted" (`inv_merge`, `inv_shrink`). With the atom form of `subtract` (A-1), this is the
   hypothesis `NoLoss` of IP2.
3. N5 keeps F for every sequence of calls (`FocusImpl.runN5_eq`, §I.4).

### I.4 N5: the flag at the writer

Spec D-Q2a (a) names the place `DiagonalRelations.kt:148` (the `addAll` call after the restores). Spec row N5 says
"a lane that `restoreCurrent` wrote uses the FULL focus". This proposal puts the flag in `restoreCurrent` itself, as
the prototype did. Reasons:

* One place covers each present and future caller of `restoreCurrent`. `addAll` gets no new parameter.
* For the only caller the walks are the same as the walks of spec N5: `DiagonalRelations.addAll` makes a new group,
  calls `restoreCurrent`, then one `addAll` of `f`, which is already one membership packet (`:135-148`). So the one
  storing packet is FULL.
* `FocusImpl.runN5_eq` proves the flag form for every sequence of restores and adds from the empty lane: restores
  after adds, several packets, and a packet where `mergeHeader` changes nothing (no store, the flag stays).

The flag is one `Int` per group (4 bits), not the `BooleanArray(4)` of the prototype: no extra object per group.

Example (E4 of spec §3.5; Lean `e4_flag_eq`, `e4_noflag_differs`):

| Step | Lane | Flag | Walk |
| --- | --- | --- | --- |
| `restoreCurrent` RW `[any]` `{x.f.[any]7, x.f.g.[any]7}` | the slice (no fixpoint) | set | — |
| `addAll` RW `[any]` `{x.h.[any]7}` | `{x.f.[any]7, x.h.[any]7}` (CURRENT) | clear | FULL: `x.f.g.[any]7` goes |
| without the flag | `{x.f.[any]7, x.f.g.[any]7, x.h.[any]7}` | — | focused: `x.f.g` is off the focus, so it stays |

### I.5 Principal examples

Spec §3.5 E1-E4 give the CURRENT lane and fresh parts for each case. They become unit tests by name (T3). E1: an
exact packet below an old `[any]` leaf. E2: an `[any]` packet above old exact leaves (`x.f.g:7` on the focus,
`x.h:8` off). E3: a rule step (the second round is FULL). E4: the restored lane (§I.4).

## Part II. Q4: the call focus for `FlowGroup`

> The pass and `kindJoin` of one `FlowGroup.addAll` call visit only the positions that the call made NEW, and the
> positions below a NEW leaf of a `coversBelow` row. On every stored list with F the call gives the CURRENT rows and
> new parts (spec `callFoc_eq`, `runFoc_eq`). F holds by construction: each storing call stores the exit list of the
> loop, the P3 early return stores nothing, and a throw restores `before`.

### II.1 CURRENT

Spec §4.2 lists each part with lines. In short: `insert` (`:20-62`) returns exactly the positions that the list got,
under their final header. `addAll` (`:68-82`) drops that value. `canonicalize` (`:91-108`) walks every row:
`compactPacket` (`:197-216`), `subtractSubsumed` (`:218-241`), and `kindJoin` (`:152-174`) with two `minusNode`
walks per pair.

### II.2 NEW: the call focus (L5)

```kotlin
/** Q4 (NEW): the NEW positions of one [addAll] call. Call-local, never stored. Under F only a visible position can
 * change in the call: a position in [fresh], or a position strictly below a leaf of [wide] (spec §4.1, vis_sound). */
private inner class Focus {
    /** Each NEW position of the call: the union of the non-null [insert] results. */
    var fresh: FlowNode? = null
        private set
    /** The NEW positions of rows with a [coversBelow] header. A subset of [fresh]. */
    var wide: FlowNode? = null
        private set

    fun add(delta: FlowTree?) {
        if (delta == null) return
        fresh = fresh?.let { FlowAlgebra.mergeAdd(it, delta.root, m.cancellation) } ?: delta.root
        if (coversBelow(delta)) wide = wide?.let { FlowAlgebra.mergeAdd(it, delta.root, m.cancellation) } ?: delta.root
    }

    /** A NEW leaf of a [coversBelow] row at the root: each position is visible. */
    val full: Boolean get() = wide?.leaf?.isEmpty == false
}

fun addAll(t: FlowTree): List<FlowTree> {
    val list = trees[t.layer.ordinal]
    val before = list.toList()
    try {
        val focus = Focus()                                         // NEW
        focus.add(insert(t))                                        // CHANGED: keep the NEW part
        if (sameRows(list, before)) return emptyList()              // CURRENT (P3)
        canonicalize(list, before, focus)                           // CHANGED
        return list.mapNotNull { row -> newPart(row, before) }      // CURRENT (NP excluded)
    } catch (e: Throwable) {
        list.clear(); list.addAll(before)                           // CURRENT: a throw keeps F
        throw e
    }
}

private fun canonicalize(list: MutableList<FlowTree>, clean: List<FlowTree>, focus: Focus) {
    var cleanRows = clean
    while (true) {
        val dirty = list.filter { row -> cleanRows.none { it === row } }
        val canonical = list.mapNotNull { row ->
            if (cleanRows.any { it === row }) subtractSubsumed(row, dirty, focus)                    // CHANGED
            else subtractSubsumed(compactOn(row, focus), list.filter { it !== row }, focus)          // CHANGED
        }
        list.clear(); list.addAll(canonical)
        cleanRows = canonical
        if (mergeMustOverlap(list, focus)) continue                     // CHANGED: its insert result goes to focus
        val joined = kindJoin(list, clean, focus)                       // CHANGED: clean = before (S)
        if (joined != null) { focus.add(insert(joined)); continue }     // CHANGED
        focus.add(insert(promotion(list) ?: break))                     // CHANGED
    }
}
```

`mergeMustOverlap(list, focus)` is CURRENT except one line: `insert(merged)` (`:191`) becomes
`focus.add(insert(merged))`. `insert`, `promotion` (`:112-136`), `newPart`, `sameRows` do not change. `insert` and
`promotion` call `subtractSubsumed` with no focus (FULL), as CURRENT.

The focus is a parameter, not a field: the prototype field `activeFocus` and its `insert` wrapper are not in the
proposed code (§Code map).

### II.3 The subsumption on the focus (L6)

```kotlin
/** [focus] null: FULL ([insert], [promotion]). Else only the visible nodes of the call are walked. With no NEW
 * position nothing is visible, and under F no position of [t] is covered (spec callFoc_eq). */
private fun subtractSubsumed(t: FlowTree, others: List<FlowTree>, focus: Focus? = null): FlowTree? {
    if (focus != null && focus.fresh == null) return t                                    // NEW
    val full = focus == null || focus.full                                                // NEW
    var root = t.root
    for (stored in others) {
        m.cancellation.checkpoint()
        val marks = stored.markExclusion.isSubsetOf(t.markExclusion)
        val rwAny = stored.tail == Tail.ANY && stored.anyKind == AnyKind.RW
        val ownKind = stored.tail == Tail.ANY && t.tail == Tail.ANY && stored.anyKind == t.anyKind
        val atOk = marks && when (stored.tail) { /* CURRENT :227-232 */ }
        // D-3 (CHANGED form, same value: Lean FocusImpl.belowOk_eq).
        val belowOk = marks && coversBelow(stored) && (stored.tail == Tail.ANY || t.tail == Tail.ANY_TAINT)
        val at: (FlowLeaf) -> FlowLeaf = { if (atOk) it else FlowLeaf.NONE }
        val below: (FlowLeaf) -> FlowLeaf = { if (belowOk) it else FlowLeaf.NONE }
        root = (if (full) FlowAlgebra.subtract(root, stored.root, FlowLeaf.NONE, at, below,
                    stored.exclusion::admits, m.cancellation)
                else FlowAlgebra.subtractOn(root, stored.root, FlowLeaf.NONE, focus!!.fresh!!, focus.wide,
                    WIDE_LEAF_BELOW, at, below, stored.exclusion::admits, m.cancellation))
            ?: return null
    }
    return if (root === t.root) t else t.withRoot(root)
}

/** Q4 (NEW, top level in Groups.kt): the focus widens below a NEW leaf of a [coversBelow] row. */
private val WIDE_LEAF_BELOW: (FlowNode, FlowNode?) -> Boolean = { _, wide -> wide?.leaf?.isEmpty == false }
```

`wide` ⊆ `fresh`, so a node of `wide` always has its `fresh` node: the child pair of `subtractOn` is consistent.

Under F a call past the P3 early return always has a NEW position (`fresh ≠ null`). Argument: if `insert` returns
null, its only writes are T2 removals (`:53`). A removed row R has the tail and the root of the pending row, and the
final pending header has smaller exclusions and a joined kind. The row that makes `insert` return null (T1 with the
merged header, or the equal header of T2) covers the pending row, so it also covers R in `S`. Then a pass on `S`
changes R, and `S` is no fixpoint. Example without F: `S = {[ro-any]∖{A}: f, [ro-any]: f}`, packet
`[ro-any]∖{B}: f`; T2 removes the first row, T1 returns null, the list changed. So the three `fresh == null`
returns (§II.3, §II.4, §II.5) do not run under F. They stay: `fresh` has a nullable type, and the prototype has the
same returns. The tests do not ask for coverage of them.

### II.4 The compaction on the focus (L7, design item L-1)

The design round measured +0.1-0.9 µs per call where CURRENT is cheap (runs 1-3, Conductor F5; design §4.5). JFR of
Conductor runs 1-3 shows the cause: the focused compaction (the prototype `compactFocused`, a `subtractFocused` walk
with frames, a memo and cursor objects) took 54 samples against 14 for `compactPacket`; `mapChildren` 49 against 21;
`subtractSubsumed` was equal (53 and 53). So L-1 replaces the compaction walk. It is `compactPacket`, restricted to
the visible leaf positions. It visits each visible node of the row once, with no memo, and builds a node only when a
leaf goes.

```kotlin
/** F2 with L-1 (NEW): [compactPacket] on the visible leaf positions. Under F no other leaf of the row is compacted
 * (spec vis_sound), so the result equals [compactPacket] (Lean FocusImpl.compactOn_eq). The removals come in the
 * order of [compactPacket], so the result has the same structure. */
private fun compactOn(row: FlowTree, focus: Focus): FlowTree {
    if (!coversBelow(row)) return row                            // C2: an RO or WO tree is not compacted
    val fresh = focus.fresh ?: return row                        // no NEW position: nothing is visible
    if (focus.full) return compactPacket(row)                    // each position is visible
    val any = row.tail == Tail.ANY
    var root = row.root
    val stack = ArrayDeque<CompactFrame>()
    stack.addLast(CompactFrame(row.root, fresh, focus.wide, EMPTY_PATH, covered = false))
    while (stack.isNotEmpty()) {
        m.cancellation.checkpoint()
        val f = stack.removeLast()
        if (f.covered && !f.node.leaf.isEmpty) {                 // the leaf test of compactPacket (:204-212)
            val at = FlowAlgebra.prepend(m, m.path(f.path.asList()), FlowAlgebra.LEAF_NODE)
            root = checkNotNull(FlowAlgebra.minusNode(root, at, m.cancellation))
        }
        val accessors = f.node.accessorData ?: continue
        val widened = f.on == null || f.wide?.leaf?.isEmpty == false
        val coversNext = !f.node.leaf.isEmpty
        for (i in accessors.indices.reversed()) {                // reversed push: pops in forEachLeafPosition order
            val a = accessors[i]
            val on = if (widened) null else f.on!!.child(a) ?: continue      // off the focus: skip the subtree
            val wide = if (widened) null else f.wide?.child(a)
            stack.addLast(CompactFrame(f.node.childData!![i], on, wide, f.path + a,
                f.covered || coversNext && (any || row.exclusion.admits(a))))
        }
    }
    return if (root === row.root) row else row.withRoot(root)
}

/** A node of the row, its focus pair (`on == null`: FULL below a `wide` leaf), its path, and "a leaf strictly above
 * covers this node" (the prefix test of [compactPacket]). */
private class CompactFrame(
    val node: FlowNode, val on: FlowNode?, val wide: FlowNode?, val path: IntArray, val covered: Boolean,
)
```

Why it equals `compactPacket` (`:197-216`):

| `compactPacket` | `compactOn` |
| --- | --- |
| C2 guard `tail ∉ {ANY, ANY_TAINT}` or (`ANY` and kind ≠ RW): return the row | `!coversBelow(row)`: the same set (`compactGuard_eq`) |
| a leaf position `p` goes when a proper prefix `q` of `p` has a leaf and (`ANY` or `E` admits `p[|q|]`) | `covered` of a frame is the same test, one step at a time: `covered(child a) = covered ∨ (leaf ≠ ∅ ∧ (ANY ∨ admits(a)))` |
| the test reads the original row; `minusNode` per covered leaf, in `forEachLeaf` order (pre-order, accessors ascending) | the same reads and the same `minusNode` calls in the same order, for the visible covered leaves |
| every leaf position | only visible positions. Under F a covered position is visible (`vis_sound`), so the set of removed leaves is equal (`compactOn_eq`) |

Work: `compactOn` visits a subset of the row nodes, each once. `compactPacket` walks from the root for each leaf
position. So `compactOn` never visits more nodes than `compactPacket` (VERIFIED by the code shapes; not measured).
`f.path + a` copies the path at each visited node, where `forEachLeaf` copies only at a leaf. The depth is at most
FL + 1 and the visited nodes are few; G7 measures the result.

### II.5 `kindJoin` on the focus (L8)

```kotlin
/** KJ with F3 (Q4): the CURRENT pair order and guards. A pair of two rows of [before] (the stored list S) has no
 * common leaf, because S has F (claim (a), claimA_stored_pair). In another pair a common leaf is NEW in one row of
 * the pair, so it is in [Focus.fresh] (kj_sound, commonFoc_eq). The rest is CURRENT. */
private fun kindJoin(list: MutableList<FlowTree>, before: List<FlowTree>, focus: Focus): FlowTree? {
    val fresh = focus.fresh ?: return null                                                 // NEW
    for (i in list.indices) for (j in list.indices) {
        m.cancellation.checkpoint()
        val a = list[i]; val b = list[j]
        if (i == j || a.tail != Tail.ANY || b.tail != Tail.ANY) continue
        if (a.anyKind == AnyKind.RW && b.anyKind == AnyKind.RW) continue
        if (before.any { it === a } && before.any { it === b }) continue                   // NEW: claim (a)
        val common = intersectFlowOn(a.root, b.root, fresh, m.cancellation) ?: continue    // CHANGED (:158-159)
        /* CURRENT :160-171 */
    }
    return null
}
```

`intersectFlowOn(a, b, f)` (`ap/TrieOps.kt`, from the prototype): the leaf positions of `f` that are leaves of `a`
and of `b`, or null. One walk of the three tries together; it enters only the children that all three have. Its
memo key `TripleKey` compares the three nodes by identity. In the prototype `TripleKey.b` is nullable for
`minusFlowOn` (NP); the proposed copy makes it `FlowNode` and drops the `!!`.

The CURRENT `kindJoin` (FULL form) goes: `canonicalize` is its only caller, and it now always has a focus.

### II.6 One predicate for "covers below" (L9, D-3)

```kotlin
/** C1, C2 of the any-kinds rules (NEW name for CURRENT conditions): a header whose leaves cover or compact positions
 * strictly below them. */
internal fun coversBelow(tail: Tail, kind: AnyKind): Boolean =
    tail == Tail.ANY && kind == AnyKind.RW || tail == Tail.ANY_TAINT

private fun coversBelow(t: FlowTree): Boolean = coversBelow(t.tail, t.anyKind)
```

| Use | CURRENT form | NEW form | Proof |
| --- | --- | --- | --- |
| `compactPacket` guard (`:198-199`) | two early returns | `if (!coversBelow(row)) return row` | `compactGuard_eq` |
| `FlowGroup.subtractSubsumed` `belowOk` (`:233-234`) | `marks && (rwAny \|\| stored.tail == ANY_TAINT && t.tail == ANY_TAINT)` | `marks && coversBelow(stored) && (stored.tail == ANY \|\| t.tail == ANY_TAINT)` | `belowOk_eq` |
| `Focus.add` | prototype `widens(t)` | `coversBelow(delta)` | the same expression |
| `TaintGroup` compaction guard (`:334`) | `value.anyTail == ANY && value.anyKind == RW \|\| value.anyTail == ANY_TAINT` | `coversBelow(value.anyTail, value.anyKind)` | the same expression |

So the focus widening of Q4 and the cover code read one predicate. If a later change of the cover rules changes
`coversBelow`, the focus follows. The Q2 widening reads `leaf.hasAny`, the field that the TAINT `below` functions read
(§I.2). A change of the TAINT `below` functions that reads more than `leaf.any` must change `ANY_MARK_BELOW` too; the
comment of `walk` says this.

### II.7 Why it is exact

1. The spec proves Q4 on the position model (spec §4.5). Under F, U and the call invariant (each NEW position is in
   `fresh`, each NEW position of a widening row is in `wide`), a position that is not visible is not compacted, and
   no other row covers it (`vis_sound`). The focused pass equals the P3 pass (`passFoc_eq`), also on a superset of
   the visible positions (`passFoc_superset`). The focused `kindJoin` finds the same first pair and the same common
   part (`kjFind_foc_eq`). The focused loop gives the P3 list (`loopFoc_eq`). One call gives the P3 call and the
   native call (`callFoc_eq`, `callFoc_native`). The stored list keeps F (`callFoc_stored`). A sequence of calls
   gives the native results (`runFoc_eq`).
2. The walk of `subtractSubsumed` visits the node paths of `fresh` and every node below a `wide` leaf. That is a
   superset of the visible positions, closed upward (`passFoc_superset`). `FocusImpl.subOn_eq_of_noLoss` gives
   "equal to `subtract`" under `NoLoss` off the focus, and `vis_sound` with the atom form A-1 gives `NoLoss`.
3. `compactOn` equals `compactPacket`. `compactOn_eq_of_dom`: if each position that another position of the row
   compacts (`Concrete.dom`, the relation of `vis_sound`) is in the visited set, the two compactions are equal.
   `dom_eq_coveredIn` proves that `Concrete.dom` is the covered test of the list model. `vis_sound` gives the
   hypothesis. The production stack walk is that filter (A-4, the table of §II.4).
4. `belowOk` and the compaction guard keep their values (`belowOk_eq`, `compactGuard_eq`).

### II.8 Principal examples

Spec §4.6 E1-E6 (Lean `ApSpec.FocusedFlowGroup.Concrete`) become unit tests by name (T4), from the prototype test
`FocusedFlowGroupProtoTest` without the switch. Each shows one correction of the proposal claims: E1 (widening below
an `rw` leaf), E2 (claim (a) with stored rows, not P3 clean rows), E3 (compaction below a NEW `rw` leaf), E4 (the
focus of the whole call: the second join), E5 (NEW by header: two T2 changes), E6 (`[any-taint]` widens). E5 needs a
stored list that `insert` cannot build; the test writes it by reflection, as the prototype test does.

### II.9 Not in this proposal

| Item | Reason |
| --- | --- |
| NP (new parts on `fresh`) | the user excluded it (19 Dec). `newPart` stays CURRENT |
| I1 (`insert` T1 subtracts its own row first) | no gain measured (design §0) |
| a size threshold for small calls (design L-1 text) | §II.4 removes the measured cause. A threshold is a tuning constant from one measurement. Decision D-6 |
| `minusFlowOn`, `newPartFocused` | NP code |

## Part III. The walk `subtractOn` (L4)

> One generic walk serves both groups: CURRENT `subtract` on the nodes of a focus. The focus at a node is FULL or a
> pair (`on`, `wide`) of nodes at the same path. The memo key holds the two nodes, so the walk allocates no cursor
> object. A child off the focus gets no frame and no memo entry.

```kotlin
/** The memo key of [subtractOn]. `on == null` is FULL; then `wide` is null too, so FULL regions share entries. */
private class OnKey<P : TrieLeaf>(
    val node: TrieNode<P>, val stored: TrieNode<P>?, val above: P, val on: TrieNode<P>?, val wide: TrieNode<P>?,
) {
    private val hash = (((System.identityHashCode(node) * 31 + System.identityHashCode(stored)) * 31 +
        above.hashCode()) * 31 + System.identityHashCode(on)) * 31 + System.identityHashCode(wide)
    override fun hashCode(): Int = hash
    override fun equals(other: Any?): Boolean = other is OnKey<*> && node === other.node &&
        stored === other.stored && above == other.above && on === other.on && wide === other.wide
}

private class OnFrame<P : TrieLeaf>(val key: OnKey<P>, var expanded: Boolean = false)

/**
 * Q2 N3, Q4 F1: [subtract] on the nodes of [n] that a focus sees. The focus of a child is FULL below a FULL node and
 * where [widens] holds for the pair; else it is the pair of the children ([wide] can be null). A child with no child
 * of [on] is off the focus: it stays as it is. [s] is not restricted. The result equals [subtract] when [subtract]
 * keeps each child off the focus (Lean FocusImpl.subOn_eq_of_noLoss). Where nothing goes, the result is the input
 * object, as in [subtract] ([mapChildren] keeps an unchanged node).
 */
internal fun <P : TrieLeaf> LeafAlgebra<P>.subtractOn(
    n: TrieNode<P>, s: TrieNode<P>?, above: P, on: TrieNode<P>, wide: TrieNode<P>?,
    widens: (TrieNode<P>, TrieNode<P>?) -> Boolean,
    at: (P) -> P, below: (P) -> P, admits: (AccessorIdx) -> Boolean, cancellation: Cancellation?,
): TrieNode<P>? {
    /** The key of a child, or null when the child is off the focus. */
    fun childKey(key: OnKey<P>, accessor: AccessorIdx, child: TrieNode<P>, next: P): OnKey<P>? {
        val stored = key.stored?.child(accessor)
        val childAbove = if (admits(accessor)) next else key.above
        val focus = key.on
        if (focus == null || widens(focus, key.wide)) return OnKey(child, stored, childAbove, null, null)
        val onChild = focus.child(accessor) ?: return null
        return OnKey(child, stored, childAbove, onChild, key.wide?.child(accessor))
    }
    val memo = HashMap<OnKey<P>, TrieNode<P>?>()
    val initial = OnKey(n, s, above, on, wide)
    val stack = ArrayDeque<OnFrame<P>>()
    stack.addLast(OnFrame(initial))
    while (stack.isNotEmpty()) {
        cancellation?.checkpoint()
        val frame = stack.peekLast()
        val key = frame.key
        if (memo.containsKey(key)) { stack.removeLast(); continue }
        if (key.stored == null && key.above.isEmpty) {                       // as subtract (:445-449)
            memo[key] = key.node.takeIf { !it.isEmpty }
            stack.removeLast(); continue
        }
        val next = key.stored?.let { union(key.above, below(it.leaf)) } ?: key.above
        if (!frame.expanded) {
            frame.expanded = true
            key.node.accessorData?.forEachIndexed { i, accessor ->
                cancellation?.checkpoint()
                val c = childKey(key, accessor, key.node.childData!![i], next) ?: return@forEachIndexed
                if (!memo.containsKey(c)) stack.addLast(OnFrame(c))
            }
        } else {
            val cover = key.stored?.let { union(key.above, at(it.leaf)) } ?: key.above
            memo[key] = mapChildren(key.node, minus(key.node.leaf, cover), cancellation) { accessor, child ->
                val c = childKey(key, accessor, child, next)
                if (c == null) child.takeIf { !it.isEmpty } else memo.getValue(c)
            }
            stack.removeLast()
        }
    }
    return memo.getValue(initial)
}
```

| Property | Argument | Evidence |
| --- | --- | --- |
| FULL equals `subtract` | a FULL key has the CURRENT step: the same shortcut, `next`, `cover`, `mapChildren` | PROVED `subOn_full` (model); VERIFIED (line by line against `TrieOps.kt:428-468`) |
| Focused equals `subtract` | where every skipped child loses nothing in `subtract` | PROVED `subOn_eq`, `subOn_eq_of_noLoss` |
| A too-small focus differs | a skipped child that `subtract` changes | PROVED `bFocG_differs`, `bFocG_not_agree` |
| Memo key | the result of a key is a function of its fields: `widens` reads only `on`, `wide`; the children derive from the fields. Identity is finer than equality, so a hit returns the right value | ASSUMED A-2 (as for `SubtractKey`, `:418-423`) |
| Object identity | an off-focus child returns the input object. `mapChildren` (`:173-194`) and `withLeaf` (`:167-171`) return the input node when the leaf is equal and each child is the same object. So, by induction, `subtractOn` returns the input object exactly where `subtract` does, and a new equal node elsewhere. Inside a changed shared sub-trie the node sharing can differ (`subtractOn` computes a shared node once per (`on`, `wide`) pair); no caller reads that sharing | ASSUMED A-3 (object form of `MkId`); test T5 |
| Allocation | one `OnKey` per visited child per phase, as `SubtractKey` in `subtract`. No cursor object, and no second type test (`is FocusCursor`) in `equals` | VERIFIED |

The two callers:

| Caller | `on` | `wide` | `widens` |
| --- | --- | --- | --- |
| Q2 `TaintGroup.walk` | the packet root | null | `ANY_MARK_BELOW`: `on.leaf.hasAny` |
| Q4 `FlowGroup.subtractSubsumed` | `fresh` | `wide` | `WIDE_LEAF_BELOW`: `wide?.leaf?.isEmpty == false` |

## Inventory

| File | Change | Size (estimate) | Commit |
| --- | --- | --- | --- |
| `ap/TrieOps.kt` | `OnKey`, `OnFrame`, `subtractOn` (C1) | +60 | 1 |
| `ap/Groups.kt` `TaintGroup` | `restored`, `restoreCurrent`, `addAll`, `canonicalize`, `walk`, `subtractSubsumed`, `ANY_MARK_BELOW`, the comment of F (C2) | +30 / −8 | 1 |
| `ap/TrieOps.kt` | `TripleKey`, `TripleFrame`, `intersectFlowOn` (C3) | +50 | 2 |
| `ap/Groups.kt` | `coversBelow` (2 functions) (C4) | +6 / −3 | 2 |
| `ap/Groups.kt` `FlowGroup` | `Focus`, `addAll`, `canonicalize`, `mergeMustOverlap` (1 line), `kindJoin`, `compactOn`, `subtractSubsumed`, the comment of F (C5); top level: `CompactFrame`, `WIDE_LEAF_BELOW` (no field per group) | +95 / −25 | 2 |
| test sources (`src/test/kotlin/org/opentaint/dataflow/bidi/`) | `CurrentTaintGroupReference`, `CurrentFlowGroupReference`, `FocusedTaintGroupTest`, `FocusedFlowGroupTest`, `SubtractOnTest` (C6) | ~+1,100 | 0, 1, 2 |
| `spec/lean/ApSpec/FocusImpl.lean`, `ApSpec.lean` | done with this proposal | +755, +1 | — |

No other main file changes. `ConclusionGroup`, `ConjunctionStore`, `DiagonalRelations` keep their calls.

## Semantic scope

| Part | Major semantic change | Affected invariants and proofs |
| --- | --- | --- |
| Q2 | None. The work of one `TaintGroup.addAll` call changes; the stored lanes and the fresh parts do not | F of `TaintGroup` (NEW comment, CURRENT behavior); spec §3; `FocusImpl` IP2, IP4 |
| Q4 | None. The work of one `FlowGroup.addAll` call changes; the stored lists and the new parts do not | F of `FlowGroup` (the comment names `kindJoin`); spec §4; `FocusImpl` IP1-IP3 |

Unchanged: field transfer, premise matching, C2, C5, layers, marks, kinds, sources and sinks, the rule steps of
both groups, the FL+1 caps, the hand-off, the driver, the reports, the trace build, `subsumeTaintLane`.

Hidden-change check:

| Check | Result |
| --- | --- |
| Data-class equality and hashing | No stored class changes. `TaintTree`, `FlowTree`, `TrieNode` and the leaf classes keep their fields, `equals` and `hashCode` (`Conclusions.kt:27-77`, `Trie.kt:79-101`). `Focus`, `OnKey`, `OnFrame`, `CompactFrame`, `TripleKey` are call-local. `TaintGroup` and `FlowGroup` have no `equals`; the new field `restored` is not read by any comparison. |
| Memo keys | `OnKey`: identity of `node`, `stored`, `on`, `wide`; `above` by `equals`, as `SubtractKey`. FULL keys have `on = wide = null`. `TripleKey`: identity of the three nodes. All memos live inside one call. |
| Object identity | Q4 reads identity: `cleanRows` (`:94-96`), `sameRows` (`:84-85`), `root === t.root` (`:240`), claim (a). The walks return the input object where nothing goes (A-3). `compactOn` returns `row` exactly when `compactPacket` does (§II.4). So the same rows are clean in each iteration. Test T4 compares the identity pattern. |
| Order | The lists and the returned parts keep their order (proved: the lists are equal as lists). `compactOn` makes the `minusNode` calls of `compactPacket` in its order. |
| The joined row | CURRENT can pass `a.root` itself as `common` (`:159`); Q4 passes an equal new trie. The row is equal after `insert`; only node sharing differs (spec §4.7). |
| Interner | Only `FlowGroup.insert` (`:34`, `:59`) and `TaintGroup.packet` (`:304`) intern. The same calls run in the same order. |
| Cancellation | Fewer checkpoints. Q2: a throw in `canonicalize` stores nothing and keeps `restored`. Q4: a throw restores `before` (P3). |
| Memory | Q4: two call-local tries (`fresh`, `wide`), one `mergeAdd` per non-null `insert` result. Q2: one `Int` per `TaintGroup`. MEASURED with the prototype (a `BooleanArray(4)` per group): no heap change beyond the run-1/2 spread (design §4.6). |
| Order of later events | Equal lists by value on each call. The KI1 stall and the Conductor F5 time depend on the order of arrivals, which follows identity hashes and allocations (design §4.4, D-5). The rules do not change a value, but they change allocations. |

## Code

> The proposed edits against `e0d20fe02`, per file. Each section gives the proposed code or the proposed edit; no
> edit is made before an approval.

### C1. `ap/TrieOps.kt`: `subtractOn` (commit 1)

Part III gives the proposed code. It goes after `subtract` (`:428-468`). `subtract` does not change.

### C2. `ap/Groups.kt`: `TaintGroup` (commit 1)

§I.2 gives the proposed code. The proposed edits against `e0d20fe02`:

| Line | Edit |
| --- | --- |
| 258-259 | add the field `restored` and its comment |
| 263-267 | `restoreCurrent` sets the bit of its lane |
| 280 | `val lane = lane(packet)`; `trees[lane]` |
| 284 | `canonicalize(list, if (restored and (1 shl lane) != 0) null else packet.root)` |
| 286 | clear the bit after the store |
| 326-352 | `canonicalize(list, focus)`: the comment of F, `var on`, N2, `walk` for the compaction, `on` for `subtractSubsumed` |
| new | `walk`, `ANY_MARK_BELOW` |
| 432-452 | `subtractSubsumed(t, others, on)`: `walk` replaces `alg.subtract` |

### C3. `ap/TrieOps.kt`: `intersectFlowOn` (commit 2)

The prototype code (`TrieOps.kt` of `da86337ad`, about `:550-605`): `TripleKey`, `TripleFrame`, `intersectFlowOn`.
Two proposed edits: the comment ("PROTO ONLY" goes; it says "Q4 F3"), and `TripleKey.b` becomes `FlowNode` (not nullable;
only the NP function `minusFlowOn` passed null), so `key.b!!` becomes `key.b`.

```kotlin
/** Q4 F3: the leaf positions of [f] that are leaves of [a] and of [b], or null. One walk of the three tries
 * together: it enters only the children that all three have, so it visits at most the nodes of [f]. */
internal fun intersectFlowOn(a: FlowNode, b: FlowNode, f: FlowNode, cancellation: Cancellation? = null): FlowNode?
```

### C4. `ap/Groups.kt`: `coversBelow` (commit 2)

§II.6 gives the code and the four uses.

### C5. `ap/Groups.kt`: `FlowGroup` (commit 2)

§II.2-§II.5 give the proposed code. The proposed comment of F (`:7-13`):

```kotlin
/** FLOW values for one base, separated by layer and both exclusions. One store writer owns this group.
 *
 * Invariant F: between two calls, each list of [trees] is a fixpoint. A pass, the MUST merge, [kindJoin] and the
 * promotion change nothing in it. The list starts empty, only [addAll] (through [insert], [mergeMustOverlap] and
 * [kindJoin]) writes it, and [addAll] stores a fixpoint or restores the list that it read. [addAll] needs F for its
 * early return and for its clean rows (spec/next-iteration-p3-p2m-implementation.md §3), and for its focus: under F
 * only the NEW positions of a call and the positions below a NEW leaf of a [coversBelow] row can change
 * (spec/next-iteration-q1-q2-q4.md §4). A new writer of [trees] must keep F. */
```

### C6. Tests

§Tests. The proposed reference copies go to the test sources, as `NativeFlowGroupReference.kt`. They are not test fixtures:
only the tests of this module use them.

## Proofs

### The spec theorems that this proposal uses

| Rule | Theorem (module) | Statement |
| --- | --- | --- |
| Q2 | `call_eq`, `canon_eq`, `canon_widen`, `inv_merge`, `inv_shrink` (`FocusedTaintGroup`) | on a lane with F, the focused call gives the CURRENT lane and fresh parts; after a rule step both are FULL |
| Q2 | `call_fixpoint`, `call_fixpoint_full`, `exit_fixpoint`, `run_eq` | a call stores a fixpoint; from the empty lane every packet sequence gives the CURRENT results |
| Q2 | `laws_K` | the laws L1-L7 hold for the transcribed cover rules of `Groups.kt` |
| Q2 | `e4_gap` | without N5, a restored lane gives a different stored lane |
| Q4 | `vis_sound`, `passFoc_eq`, `passFoc_superset` (`FocusedFlowGroup`) | off the visible positions nothing is compacted or covered; the focused pass (also on a superset) is the P3 pass |
| Q4 | `claimA_stored_pair`, `kj_sound`, `commonFoc_eq`, `kjFind_foc_eq` | stored pairs share no leaf; the focused `kindJoin` finds the same pair and the same common part |
| Q4 | `loopFoc_eq`, `callFoc_eq`, `callFoc_native`, `callFoc_stored`, `runFoc_eq` | the focused loop, call and run give the P3 and the native results; F is kept |
| Q4 | `Concrete.covLaw`, `Concrete.domLaw`, `Concrete.covRefl` | the cover and compaction relations of `Groups.kt` cover only at or below a leaf, and below only for a widening header |

### The proposal theorems (`lean/ApSpec/FocusImpl.lean`)

| # | Theorem | Statement | Used for |
| --- | --- | --- | --- |
| IP1 | `compactGuard_eq` | `coversBelow t k` equals the CURRENT `compactPacket` guard, for every tail and kind | L9 (D-3) |
| IP1 | `belowOk_eq` | the NEW `belowOk` form equals the CURRENT one, for every stored tail and kind and target tail | L9 (D-3) |
| IP2 | `subOn_full` | `subOn` with the FULL focus is `sub` | L4, the FULL keys |
| IP2 | `subOn_eq` | `subOn n s above f = sub n s above` when `Agree`: each child that the focus skips is kept by `sub` | L4 |
| IP2 | `sub_keep` | with `MkId` (`mapChildren` keeps an unchanged node), a walk with `NoLoss` returns `keep n` | L4 |
| IP2 | `subOn_eq_of_noLoss` | with `MkId`, `NoLoss` at the skipped children is enough: `subOn = sub` | L4, I.3, II.7 |
| IP2 | `bFocG_differs`, `bFocG_not_agree` | a focus that skips a child that `sub` changes gives another result (the hypothesis is needed) | — |
| IP3 | `compactOn_eq` | `compactOn vis = compactPacket` when each covered position is in `vis` | L7 (L-1) |
| IP3 | `compactOn_full`, `compactOn_small_differs` | the FULL `vis` is `compactPacket`; a `vis` that misses a covered position differs | L7 |
| IP3 | `dom_eq_coveredIn` (with `isPrefixOf_eq_take`) | for a widening header, "some position of the row compacts `p`" in the Q4 spec model (`Concrete.dom`, the pointwise `compactPacket` of `vis_sound`) is `coveredIn` | L7: links `vis_sound` to IP3 |
| IP3 | `compactOn_eq_of_dom` | `compactOn_eq` with its hypothesis in `Concrete.dom` terms: each position that `dom` compacts is in `vis` | L7, II.7 |
| IP4 | `runN5_eq` | with the restored-lane flag, every sequence of restores and adds from the empty lane gives the CURRENT lanes and fresh parts (needs `Laws c`, `RulesOk c`, the loop exit) | L3 (N5) |
| IP4 | `e4_flag_eq`, `e4_noflag_differs` | E4: the flag form equals CURRENT and clears the flag; the form without the flag differs | L3 |

The models: IP1 enumerates the enums `FTail`, `FKind`. IP2 models a trie as `Tr L` (a leaf and a list of
(accessor, child)) and the walk as two mutual recursions; `Alg` holds `minus`, `union`, `isE`, `at`, `below`,
`admits`, `mkNode` (for `mapChildren`) and `keep` (for `takeIf { !isEmpty }`). IP3 models a row as a list of
positions. IP4 reuses `Cfg`, `call`, `mergeIn`, `freshId` of `FocusedTaintGroup`.

Check (19 Dec, this tree): `cd spec/lean && lake build` builds 232 jobs; `lake env lean audit.lean` audits 54,052
ApSpec declarations, 0 with an axiom other than `propext` and `Quot.sound`. `FocusImpl.lean` has no `sorry`,
`axiom`, `Classical`, `noncomputable` or `native_decide`. It imports `FocusedTaintGroup` and `FocusedFlowGroup`.

### Assumptions (model against production)

| # | Assumption | Why it is not in Lean | Check |
| --- | --- | --- | --- |
| A-1 | The atom form of `subtract`: a leaf at `p` loses the atom `(p, b)` exactly when a stored atom covers it (`covAt`, `dom`) | Lean does not read Kotlin; spec §3.9, §4.10 | code read of `TrieOps.kt:428-468`, `Groups.kt:218-241, 432-452`; tests T3, T4 against the CURRENT copies |
| A-2 | The result of a memo key is a function of its fields | as for CURRENT `subtract` | code read; T5 with shared sub-tries |
| A-3 | Object identity: `mapChildren`, `withLeaf` keep the input node when nothing changes, so `subtractOn` returns the same objects as `subtract` | the model has no identity (IP2 has `MkId` on values) | code read of `TrieOps.kt:167-194`; T4 identity pattern, T5 |
| A-4 | `compactPacket` and the production `compactOn` are the filters `coveredIn` and `vis ∧ coveredIn` on the leaf positions, with `vis` = the visited set; the frame flag `covered` is `coveredIn` one step at a time; the removals by `minusNode` give the trie of the filtered set | positions as lists | code read of `Groups.kt:197-216` and §II.4 (step table); T4 |
| A-5 | The laws of `insert` and `mergeMustOverlap` (each step keeps U and moves a position only to its header or into a returned delta) | spec §4.5, code argument | spec; T4 coverage of T2 changes and MUST merges |
| A-6 | `canonicalize` ends (the `exits`, `AllExit` hypotheses) | older than this change | the comments at `Groups.kt:101-102, 149-151` |
| A-7 | One writer per group; no concurrent call | older than this change | the group ownership (`Groups.kt:7`) |
| A-8 | The only writers of a `TaintGroup` lane are `restoreCurrent` and `addAll` | `trees` is private | VERIFIED (`Groups.kt:258-453`) |
| A-9 | The four lanes are independent: a call reads and writes one lane and its own bit of `restored` | `runN5_eq` models one lane | VERIFIED (`lane(packet)`, `trees[lane]`, the bit `1 shl lane`) |

## Tests

> The proposed tests. In the proposed order they come first: on the head they pass, because the head is CURRENT and
> the tests check CURRENT values. They fail later only if a focused form changes a value. Test bodies have the type `Unit` (block bodies; a Kotlin
> expression body that returns a value is not run by JUnit 5).

| # | Test | Content | Step |
| --- | --- | --- | --- |
| T1 | `CurrentTaintGroupReference` | a copy of `TaintGroup` of `e0d20fe02` (`Groups.kt:257-453`) with `admittedTree` (`:246-255`). Only the name and test counters (rule steps, compactions, restored-lane calls) are new. Do not change the copied code | 0 |
| T2 | `CurrentFlowGroupReference` | a copy of `FlowGroup` of `e0d20fe02` (`Groups.kt:7-242`). New: the name and test counters (iterations per call, `kindJoin` steps, T2 header changes, MUST merges, promotions) | 0 |
| T3 | `FocusedTaintGroupTest` | E1-E4 of spec §3.5 by name. Random sequences of `restoreCurrent` and `addAll` (RW, RO, WO `[any]`, `[any-taint]`, STAR, field exclusions, protected and plain packets, both layers) against T1: after each operation, equal `all()` (values and order) and equal fresh parts. Coverage asserts > 0: rule steps, restored-lane calls, packets with an any mark, packets that change nothing. G1 through `DiagonalRelations`: `addDiagonal` with RW `[any]` `{f, f.g}` for a fresh mark, then `addAll` of `x.h.[any]`; expected rows `{f, h}` (spec §3.8 item 3) | 0 |
| T4 | `FocusedFlowGroupTest` | E1-E6 of spec §4.6 by name. Random sequences as `FlowGroupIncrementalTest`, with `ro`/`wo`/`rw` kinds, mark exclusions, `[any-taint]` rows, both layers, against T2: after each call, equal rows (values and order), equal new parts, an equal identity pattern (for each stored row: the index of the same object in `before`, or −1), and F of the stored list with `kindJoin` (spec §4.9 item 1). Coverage asserts > 0: `kindJoin` steps, T2 header changes, calls with `wide` ≠ ∅, calls with `Focus.full`, calls with two or more iterations. No assert for calls past P3 with no NEW position: under F they do not occur (§II.3) | 0 |
| T5 | `SubtractOnTest` | random FLOW and TAINT tries, also with shared sub-tries: (a) `on = n`, no widening: equal to `subtract` and the same object where `subtract` keeps it; (b) a random focus closed upward, where each skipped subtree is one that `subtract` keeps: equal, same objects; (c) a widening at the root: equal to `subtract` | 1 |
| T6 | existing | `FlowGroupIncrementalTest`, `AnyKindStoreTest`, `AnyKindOrderTest`, `AnyKindOracleTest`, `GroupMergeTest`, `TaintGroupKeysTest`, `TaintCanonicalClassesTest`, `Run1FieldPreservationTest`, `DiagonalTypedAdmissionTest` stay unchanged and pass | each |

The prototype test `Q2Q4AttackTest` (env-gated, shadow) does not land; its random generators feed T3 and T4.

## Steps

> The proposed steps, only if the proposal is approved. Each step is one commit on a landing branch from the approved
> base. Each step builds and runs its tests. The full suites and the project launches run alone, under
> `flock /drive-testcomp/opentaint-go-rules/termination-next-20261119/.projects.lock`.

| Step | Content | Check |
| --- | --- | --- |
| 0 | T1-T4 and their samples; the head engine | T3, T4 pass on the head; record the coverage counts; the other suites unchanged |
| 1 | commit 1: C1 (`subtractOn`), C2 (`TaintGroup`), T5 | T3, T5, T6 pass |
| 2 | the Q2 gate on commit 1 (§Gate, G1-G6) | all pass, or withdraw Q2 and stop |
| 3 | commit 2: C3, C4, C5 | T4, T6 pass |
| 4 | the full gate on commit 2 (G1-G8) | all pass, or withdraw Q4 (commit 1 stays if its gate passed) |
| 5 | the landing report (`docs/reports/`), the progress file, memory | — |

## Gate

> The proposed acceptance gate: the checks of spec §6 plus G5, G7 and G8 of this proposal. Commit 1 runs G1-G6 with Q2 only; commit 2 runs G1-G8.
> The reference is `e0d20fe02`: dataflow 3,005 tests, 0 failures, 137 skipped; jvm 460 / 0; root 834, 18 failures
> (the known list), 22 skipped; rule suite OK 786, FP 0, FN 0, disabled 22.

| # | Check | Pass condition |
| --- | --- | --- |
| G1 | build; search the main and test sources | no `FocusProto`, `Q2_FOCUS`, `Q4_FOCUS`, `KI1_FOCUS`, `Ki1Focus`, `FocusFull`, `FocusCursor`, `FocusedKey`, `subtractFocused`, `Q4Focus`, `activeFocus`, `PROTO ONLY`, `minusFlowOn`, `newPartFocused`; no new `System.getProperty` or `getenv` |
| G2 | dataflow suite (the task of the included build `opentaint-dataflow-core`; a bare `gradlew test` skips it) | the reference plus the new tests, 0 failures. Under load, run a timeout test again alone (`PjRecursionFieldEnumerationTest` timed out at load 100+ in the design round and passed alone) |
| G3 | jvm, root, rule suites | jvm 460 / 0; root: the 18 known failures, no other; rule suite OK 786, FP 0, FN 0 |
| G4 | Lean | `lake build` passes; `audit.lean` 0 failures |
| G5 | shadow differential on a proto branch from the commit (never landed): the shadow form of the prototype on top of the proposed code (both forms on copies, compare values) | the dataflow suite and Stirling-PDF to the B6 barrier (Q2), the B10 census (Q4): 0 differences |
| G6 | launches, paired with `e0d20fe02` under one machine state | OWASP: NO_DEMAND_EDGE run 7, SARIF 2,633, equal. Conductor: 7 confirmed, equal (B6 TIMEOUT as the reference). Stirling-PDF: at least 3 launches; each launch has results equal to its reference (a complete launch: the final bundle, 33 + 3; a stalled launch: a stalled reference launch). The acyclic baselines converge with equal results |
| G7 | L-1 per call (commit 2): a proto branch from commit 2 with only the `canonicalize` timers of the design census | `canonicalize` per call past the P3 early return in runs 1-3 of Conductor and Stirling-PDF: not more than the Q4-off values of design §4.5 plus 0.1 µs; B8 and B10 per call: not more than the prototype values (design §4.2) |
| G8 | Conductor F5 (D-5), commit 2 | two launches; report F5. With equal results, an F5 above 60 s in both is the order effect of D-5: report it, no withdrawal |

Proposed withdrawal rule: withdraw the commit and report if a confirmed or provisional result differs from `e0d20fe02`; a suite has
a failure outside the known lists; G5 finds a difference; the time or the heap after GC is worse than `e0d20fe02`
beyond the launch noise (except G8). If G7 fails, Q4 stays withdrawn until D-6 is decided again.

## Blind spots

* The proposed code is not built or measured. `compactOn` and the `OnKey` walk are new: IP2 and IP3 prove them equal
  to CURRENT on the models, and G5 and G7 check them natively. The measured prototype used `compactFocused` and
  cursor objects.
* The atom form of the walks (A-1) and object identity (A-3) are code arguments. The design-round shadow checks
  stored the CURRENT list and compared values, so they never saw an identity effect; the ON launches did (equal
  results), and T4 compares the identity pattern.
* D-5: the Conductor F5 time with both rules (62.9-65.4 s against 48-56 s) is an INFERENCE of an order effect. The
  differing records are not known.
* KI1: Stirling-PDF stalls depend on the order of arrivals. A launch difference after a landing cannot be told from
  KI1 without more launches; G6 asks for at least 3.
* IP2 models a trie with no shared nodes; the memo and node sharing are not in the model (A-2). IP3 models positions
  as lists.
* `runN5_eq` models `restoreCurrent` without its check `list.none { sameHeader(it, t) }`; this only makes the theorem
  more general.

## Decisions

| # | Question for the review | Options | Proposal |
| --- | --- | --- | --- |
| D-1 | NP | (a) land with Q4; (b) leave out | **DECIDED** (user, 19 Dec): (b) |
| D-2 | Landing order | (a) Q2, then Q4 as a second commit, each gated; (b) one commit | (a) as recommended in the design; this proposal follows (a) |
| D-3 | Form of the focus widening | (a) derive it from the cover predicates; (b) keep the prototype copies | (a) as recommended; L9 |
| D-4 | The guard of N5 and F (spec D-Q2b, design D-4) | (a) N5 at the writer (§I.4), the CURRENT copies T1-T4 in the test sources, and the shadow gate G5 on a proto branch; (b) (a) plus a check in main: `org.opentaint.util.assert` in `TaintGroup.addAll` that compares the focused lane with a FULL `canonicalize` of a copy (runs only with JVM assertions) | **OPEN**. Recommendation (a): the user moved test-only code out of the main sources (D-6 of 17 Dec, Part V R5), and the rules that landed so far have no diagnostics. With the flag in `restoreCurrent`, a new caller of `restoreCurrent` cannot break F; only a new writer inside `TaintGroup` can, and the comment of F names that rule. Option (b) also checks every call of every suite run after a landing, and it roughly doubles the lane time in the tests |
| D-5 | Conductor F5 +10 s with Q2 + Q4 | (a) accept as an order effect, check in G8; (b) find the differing records before the landing | (a) as recommended |
| D-6 | Form of L-1 | (a) `compactOn` and the `OnKey` walk (§II.4, §III): the JFR cause, no constant, proved equal; (b) the design text: the CURRENT walk when the call is small, by a measured size | (a), CHANGED from the design text (which predates the JFR read). G7 checks it. If G7 fails: (b) or no L-1, a new decision |

Example for D-4 (b), the check in main:

```kotlin
if (!mergeHeader(list, packet)) continue
canonicalize(list, focus)
org.opentaint.util.assert({ before.toMutableList().also { mergeHeader(it, packet); canonicalize(it, null) } == list }) {
    "Q2: the focused lane differs from the FULL lane"
}
```

## Code map

| Prototype (`da86337ad`) | Proposed | Label |
| --- | --- | --- |
| `FocusProto.kt` (switches, counters, difference log); the `IterationDriver` hook | — | DROPPED |
| `FlowGroup.activeFocus`, the `insert` wrapper, `call`, `shadow`, `loopInsert`, the census fields | the focus is a parameter; callers pass `insert` results to `Focus.add` | DROPPED |
| `Q4Focus(use)` with counters; `cursor()` | `Focus` (`fresh`, `wide`, `full`) | CHANGED |
| `compactFocused` (a `subtractFocused` walk) | `compactOn` (L-1) | CHANGED |
| `kindJoinFocused` and the CURRENT `kindJoin` | `kindJoin` (the focused form only) | CHANGED |
| `widens(t)` | `coversBelow` (D-3) | CHANGED |
| `flowFocusChild`, `FocusCursor`, `FocusFull`, `FocusedKey`, `subtractFocused` | `subtractOn`, `OnKey` (`on == null` = FULL), `WIDE_LEAF_BELOW` | CHANGED |
| `TaintGroup` `BooleanArray(4)`, `canonicalizeProto` | `restored: Int`, `canonicalize(list, focus)` | CHANGED |
| `taintFocusChild` | `ANY_MARK_BELOW` | CHANGED |
| `intersectFlowOn`, `TripleKey`, `TripleFrame` | the same; only the comment changes | CURRENT (prototype code) |
| `minusFlowOn`, `newPartFocused` (NP); the I1 scan in `insert` | — | DROPPED |
| `FocusedFlowGroupProtoTest` | T4 (E1-E6 without the switch; random against T2) | CHANGED |
| `Q2Q4AttackTest` | the generators of T3, T4 | CHANGED |
| `benchmark_bidi_projects.py` `FOCUS_JVM_ARGS`, `FOCUS_OUTER_TIMEOUT` | — (proto branch only) | DROPPED |
