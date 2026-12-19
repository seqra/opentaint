package org.opentaint.dataflow.bidi.ap

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.access.util.AccessorIdx
import org.opentaint.dataflow.util.Cancellation
import org.opentaint.dataflow.util.SoftReferenceManager
import java.util.ArrayDeque

/** FLOW values for one base, separated by layer and both exclusions. One store writer owns this group.
 *
 * Invariant F: between two calls, each list of [trees] is a fixpoint. A pass, the MUST merge, [kindJoin] and the
 * promotion change nothing in it. The list starts empty, only [addAll] (through [insert], [mergeMustOverlap] and
 * [kindJoin]) writes it, and [addAll] stores a fixpoint or restores the list that it read. [addAll] needs F for its
 * early return and for its clean rows (spec/next-iteration-p3-p2m-implementation.md §3), and for its focus: under F
 * only the NEW positions of a call and the positions below a NEW leaf of a [coversBelow] row can change
 * (spec/next-iteration-q1-q2-q4.md §4). A new writer of [trees] must keep F. */
class FlowGroup(private val m: ApManager, private val interner: TrieInterner<FlowLeaf>) {
    private val trees = arrayOf(ArrayList<FlowTree>(1), ArrayList<FlowTree>(1))

    /** Q4: the NEW positions of one [addAll] call. Call-local, never stored. Under F only a visible position can
     * change in the call: a position in [fresh], or a position strictly below a leaf of [wide] (spec §4.1,
     * vis_sound). */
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

    fun all(): Sequence<FlowTree> = trees[0].asSequence() + trees[1].asSequence()

    /** T4: return the new part, or the merged value when T2 changes an annotation. */
    private fun insert(t: FlowTree): FlowTree? {
        val list = trees[t.layer.ordinal]
        var pending = t
        while (true) {
            m.cancellation.checkpoint()
            val i = list.indexOfFirst {
                m.cancellation.checkpoint()
                it.tail == pending.tail && it.exclusion == pending.exclusion && it.markExclusion == pending.markExclusion &&
                    it.anyKind == pending.anyKind  // E0: a leaf enters only a tree of its own kind
            }
            if (i >= 0) {
                val rest = subtractSubsumed(pending, list) ?: return null
                val (merged, delta) = FlowAlgebra.mergeAddDelta(list[i].root, rest.root, m.cancellation)
                if (delta == null) return null
                list[i] = list[i].withRoot(interner.internIfRequired(merged))
                return m.flowTree(pending.base, pending.layer, pending.exclusion, pending.markExclusion, delta, pending.tail,
                    pending.anyKind)
            }

            val k = list.indexOfFirst {
                m.cancellation.checkpoint()
                it.tail == pending.tail && it.root == pending.root &&
                    (it.markExclusion == pending.markExclusion || it.exclusion == pending.exclusion)
            }
            if (k >= 0) {
                val stored = list[k]
                // KJ2 (LF9): the merged header has the join of the kinds, also for other mark exclusions.
                val kind = stored.anyKind.join(pending.anyKind)
                val merged = m.flowTree(pending.base, pending.layer,
                    stored.exclusion.intersect(pending.exclusion),
                    stored.markExclusion.intersect(pending.markExclusion), stored.root, pending.tail, kind)
                if (merged.exclusion == stored.exclusion && merged.markExclusion == stored.markExclusion &&
                    merged.anyKind == stored.anyKind) return null
                list.removeAt(k)
                pending = merged
                continue
            }

            val fresh = subtractSubsumed(pending, list) ?: return null
            list += fresh.withRoot(interner.internIfRequired(fresh.root))
            return fresh
        }
    }

    fun add(t: FlowTree): FlowTree? = addAll(t).also {
        check(it.size <= 1) { "Use addAll for multiple canonical FLOW headers" }
    }.singleOrNull()

    fun addAll(t: FlowTree): List<FlowTree> {
        val list = trees[t.layer.ordinal]
        val before = list.toList()
        try {
            val focus = Focus()
            focus.add(insert(t))
            // F: `before` is a fixpoint. When the insert keeps the same row objects, nothing changes.
            if (sameRows(list, before)) return emptyList()
            canonicalize(list, before, focus)
            return list.mapNotNull { row -> newPart(row, before) }
        } catch (e: Throwable) {
            // A throw (a cancellation) keeps F: restore the list that this call read.
            list.clear(); list.addAll(before)
            throw e
        }
    }

    private fun sameRows(a: List<FlowTree>, b: List<FlowTree>): Boolean =
        a.size == b.size && a.indices.all { a[it] === b[it] }

    /** The loop of passes, MUST merges and promotions. A row that is still an object of [clean]
     * (the stored fixpoint, then the last pass output) is compact, and no other clean row covers it.
     * So only the changed rows can cover it. The loop ends after a pass, so a final pass would
     * change nothing (Lean `final_pass_noop`, `addAllImpl_eq`). The walks visit only the positions of [focus]
     * (Q4: each insert result of the call goes to it; spec/next-iteration-q1-q2-q4.md §4, Lean callFoc_eq). */
    private fun canonicalize(list: MutableList<FlowTree>, clean: List<FlowTree>, focus: Focus) {
        var cleanRows = clean
        while (true) {
            val dirty = list.filter { row -> cleanRows.none { it === row } }
            val canonical = list.mapNotNull { row ->
                if (cleanRows.any { it === row }) subtractSubsumed(row, dirty, focus)
                else subtractSubsumed(compactOn(row, focus), list.filter { it !== row }, focus)
            }
            list.clear(); list.addAll(canonical)
            cleanRows = canonical
            // Fill one complete immediate MUST branch at a time. Each promotion
            // strictly reduces a finite exclusion; admitted headers are canonical.
            if (mergeMustOverlap(list, focus)) continue
            val joined = kindJoin(list, clean, focus)
            if (joined != null) { focus.add(insert(joined)); continue }
            focus.add(insert(promotion(list) ?: break))
        }
    }

    /** The first header with an ANY_TAINT parent whose excluded field has a full child at a leaf
     * position of the parent, or null. */
    private fun promotion(list: List<FlowTree>): FlowTree? {
        var promoted: FlowTree? = null
        outer@ for (parent in list.toList()) {
            if (parent.tail != Tail.ANY_TAINT) continue
            val fields = (parent.exclusion as? ExclusionSet.Concrete)?.ids ?: continue
            m.forEachLeafPosition(parent) { _, path ->
                if (promoted != null) return@forEachLeafPosition
                for (field in fields) {
                    val full = list.any { child ->
                        child.tail == Tail.ANY_TAINT && child.exclusion == ExclusionSet.Empty &&
                            child.markExclusion.isSubsetOf(parent.markExclusion) &&
                            child.root.walk(path + field) { _, _ -> m.cancellation.checkpoint() }
                                ?.leaf?.isEmpty == false
                    }
                    if (!full) continue
                    val e = ExclusionSet.of(fields.filter { it != field }.toIntArray())
                    val root = FlowAlgebra.prepend(m,m.path(path.asList()),FlowAlgebra.LEAF_NODE)
                    val candidate = m.flowTree(parent.base,parent.layer,e,parent.markExclusion,root,parent.tail)
                    if (subtractSubsumed(candidate,list) != null) { promoted = candidate; break }
                }
            }
            if (promoted != null) break@outer
        }
        return promoted
    }

    /** The part of [row] that is not in a row of [before] with the same group key, or null. */
    private fun newPart(row: FlowTree, before: List<FlowTree>): FlowTree? {
        var root: FlowNode? = row.root
        for (old in before) {
            if (old.groupKey == row.groupKey) root = root?.let {
                FlowAlgebra.minusNode(it,old.root,m.cancellation)
            }
        }
        return root?.let { row.withRoot(it) }
    }

    /** KJ (spec any-kinds §6, Q-A, LF9): two ANY trees of other headers, not both RW, with a common leaf. The common
     * leaves leave both trees and go to one tree with the joined kind and the intersection of the mark exclusions.
     * Each step moves leaves to a larger kind or a smaller mark exclusion, so the loop ends.
     * F3 (Q4): a pair of two rows of [before] (the stored list) has no common leaf, because the stored list has F
     * (Lean claimA_stored_pair). In another pair a common leaf is NEW in one row of the pair, so it is in
     * [Focus.fresh] (kj_sound, commonFoc_eq). */
    private fun kindJoin(list: MutableList<FlowTree>, before: List<FlowTree>, focus: Focus): FlowTree? {
        val fresh = focus.fresh ?: return null
        for (i in list.indices) for (j in list.indices) {
            m.cancellation.checkpoint()
            val a = list[i]; val b = list[j]
            if (i == j || a.tail != Tail.ANY || b.tail != Tail.ANY) continue
            if (a.anyKind == AnyKind.RW && b.anyKind == AnyKind.RW) continue
            if (before.any { it === a } && before.any { it === b }) continue
            val common = intersectFlowOn(a.root, b.root, fresh, m.cancellation) ?: continue
            val joined = m.flowTree(a.base, a.layer, ExclusionSet.Empty, a.markExclusion.intersect(b.markExclusion),
                common, Tail.ANY, a.anyKind.join(b.anyKind))
            val ar = FlowAlgebra.minusNode(a.root, common, m.cancellation)
            val br = FlowAlgebra.minusNode(b.root, common, m.cancellation)
            if (i > j) {
                if (ar == null) list.removeAt(i) else list[i] = a.withRoot(ar)
                if (br == null) list.removeAt(j) else list[j] = b.withRoot(br)
            } else {
                if (br == null) list.removeAt(j) else list[j] = b.withRoot(br)
                if (ar == null) list.removeAt(i) else list[i] = a.withRoot(ar)
            }
            return joined
        }
        return null
    }

    private fun mergeMustOverlap(list: MutableList<FlowTree>, focus: Focus): Boolean {
        for (i in list.indices) for (j in i+1 until list.size) {
            val a = list[i]; val b = list[j]
            if (a.tail != Tail.ANY_TAINT || b.tail != Tail.ANY_TAINT ||
                a.exclusion == b.exclusion && a.markExclusion == b.markExclusion ||
                a.exclusion != b.exclusion && a.markExclusion != b.markExclusion) continue
            val diff = FlowAlgebra.minusNode(a.root,b.root,m.cancellation)
            val common = if (diff == null) a.root else
                FlowAlgebra.minusNode(a.root,diff,m.cancellation) ?: continue
            val merged = m.flowTree(a.base,a.layer,a.exclusion.intersect(b.exclusion),
                a.markExclusion.intersect(b.markExclusion),common,a.tail)
            val ar = FlowAlgebra.minusNode(a.root,common,m.cancellation)
            val br = FlowAlgebra.minusNode(b.root,common,m.cancellation)
            if (br == null) list.removeAt(j) else list[j] = b.withRoot(br)
            if (ar == null) list.removeAt(i) else list[i] = a.withRoot(ar)
            focus.add(insert(merged))
            return true
        }
        return false
    }

    private fun compactPacket(row: FlowTree): FlowTree {
        if (!coversBelow(row)) return row  // C2: an RO or WO tree is not compacted
        var root = row.root
        FlowAlgebra.forEachLeafPosition(row.root,m.cancellation) { path ->
            var node = row.root
            var covered = false
            for (field in path) {
                if (!node.leaf.isEmpty && (row.tail == Tail.ANY || row.exclusion.admits(field))) {
                    covered = true; break
                }
                node = checkNotNull(node.child(field))
            }
            if (covered) {
                val at = FlowAlgebra.prepend(m,m.path(path.asList()),FlowAlgebra.LEAF_NODE)
                root = checkNotNull(FlowAlgebra.minusNode(root,at,m.cancellation))
            }
        }
        return if (root === row.root) row else row.withRoot(root)
    }

    /** F2 with L-1 (Q4): [compactPacket] on the visible leaf positions. Under F no other leaf of the row is compacted
     * (spec vis_sound), so the result equals [compactPacket] (Lean FocusImpl.compactOn_eq). The removals come in the
     * order of [compactPacket], so the result has the same structure. */
    private fun compactOn(row: FlowTree, focus: Focus): FlowTree {
        if (!coversBelow(row)) return row  // C2: an RO or WO tree is not compacted
        val fresh = focus.fresh ?: return row  // no NEW position: nothing is visible
        if (focus.full) return compactPacket(row)  // each position is visible
        val any = row.tail == Tail.ANY
        var root = row.root
        val stack = ArrayDeque<CompactFrame>()
        stack.addLast(CompactFrame(row.root, fresh, focus.wide, EMPTY_PATH, covered = false))
        while (stack.isNotEmpty()) {
            m.cancellation.checkpoint()
            val f = stack.removeLast()
            if (f.covered && !f.node.leaf.isEmpty) {  // the leaf test of compactPacket
                val at = FlowAlgebra.prepend(m, m.path(f.path.asList()), FlowAlgebra.LEAF_NODE)
                root = checkNotNull(FlowAlgebra.minusNode(root, at, m.cancellation))
            }
            val accessors = f.node.accessorData ?: continue
            val widened = f.on == null || f.wide?.leaf?.isEmpty == false
            val coversNext = !f.node.leaf.isEmpty
            for (i in accessors.indices.reversed()) {  // reversed push: pops in forEachLeafPosition order
                val a = accessors[i]
                val on = if (widened) null else f.on!!.child(a) ?: continue  // off the focus: skip the subtree
                val wide = if (widened) null else f.wide?.child(a)
                stack.addLast(CompactFrame(f.node.childData!![i], on, wide, f.path + a,
                    f.covered || coversNext && (any || row.exclusion.admits(a))))
            }
        }
        return if (root === row.root) row else row.withRoot(root)
    }

    /** [focus] null: FULL ([insert], [promotion]). Else only the visible nodes of the call are walked. With no NEW
     * position nothing is visible, and under F no position of [t] is covered (spec callFoc_eq). */
    private fun subtractSubsumed(t: FlowTree, others: List<FlowTree>, focus: Focus? = null): FlowTree? {
        if (focus != null && focus.fresh == null) return t
        val full = focus == null || focus.full
        var root = t.root
        for (stored in others) {
            m.cancellation.checkpoint()
            val marks = stored.markExclusion.isSubsetOf(t.markExclusion)
            // C1 (Q-B): only an RW ANY tree covers another position; an RO or WO tree covers only the equal leaf
            // of a tree of its own kind (the join of equal kinds).
            val rwAny = stored.tail == Tail.ANY && stored.anyKind == AnyKind.RW
            val ownKind = stored.tail == Tail.ANY && t.tail == Tail.ANY && stored.anyKind == t.anyKind
            val atOk = marks && when (stored.tail) {
                Tail.ANY -> rwAny || ownKind
                Tail.STAR -> t.tail == Tail.STAR && stored.exclusion.isSubsetOf(t.exclusion)
                Tail.EXACT -> t.tail == Tail.EXACT && stored.exclusion.isSubsetOf(t.exclusion)
                Tail.ANY_TAINT -> t.tail == Tail.ANY_TAINT && stored.exclusion.isSubsetOf(t.exclusion)
            }
            // D-3: the same value as `rwAny || stored.tail == ANY_TAINT && t.tail == ANY_TAINT` (Lean belowOk_eq).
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
}

/** C1, C2 of the any-kinds rules: a header whose leaves cover or compact positions strictly below them. */
internal fun coversBelow(tail: Tail, kind: AnyKind): Boolean =
    tail == Tail.ANY && kind == AnyKind.RW || tail == Tail.ANY_TAINT

private fun coversBelow(t: FlowTree): Boolean = coversBelow(t.tail, t.anyKind)

/** Q4: the focus widens below a NEW leaf of a [coversBelow] row. */
private val WIDE_LEAF_BELOW: (FlowNode, FlowNode?) -> Boolean = { _, wide -> wide?.leaf?.isEmpty == false }

/** A node of the row, its focus pair (`on == null`: FULL below a `wide` leaf), its path, and "a leaf strictly above
 * covers this node" (the prefix test of [FlowGroup.compactPacket]). */
private class CompactFrame(
    val node: FlowNode, val on: FlowNode?, val wide: FlowNode?, val path: IntArray, val covered: Boolean,
)

/** Construct a store result after its mask is proved to be included in root.
 * This is coordinate inclusion, not AP prefix coverage. General factories still trim. */
private fun admittedTree(
    m: ApManager, header: TaintTree, root: TaintNode, includedMask: TaintNode?,
    exclusion: ExclusionSet = header.exclusion, anyKind: AnyKind = header.anyKind,
): TaintTree = TaintTree(
    header.base, header.layer, root,
    if (!root.hasAny || header.anyTail == Tail.ANY) ExclusionSet.Empty else m.intern(exclusion),
    if (root.hasAny) header.anyTail else Tail.ANY_TAINT,
    includedMask,
    if (root.hasAny && header.anyTail == Tail.ANY) anyKind else AnyKind.RW,
)

/** TAINT values for one base. STAR and must spans keep distinct suffix semantics. */
class TaintGroup(private val m: ApManager, private val interner: TrieInterner<TaintLeaves>) {
    private val trees = Array(4) { ArrayList<TaintTree>(1) }

    /** N5: bit `lane` is set when [restoreCurrent] wrote that lane after its last store. Such a lane can be no
     * fixpoint, so the next storing call on it walks the whole lane. */
    private var restored = 0

    private fun lane(t: TaintTree) = t.layer.ordinal * 2 + if (t.protectionClass()) 1 else 0
    fun all(): Sequence<TaintTree> = trees.asSequence().flatMap { it.asSequence() }

    internal fun restoreCurrent(t: TaintTree) {
        val lane = lane(t)
        val list = trees[lane]
        check(list.none { sameHeader(it, t) })
        list += t
        restored = restored or (1 shl lane)
    }

    /** Convenience for a scalar/header offer. Runtime owners use the complete batch API. */
    fun add(t: TaintTree): TaintTree? = addAll(t).let { result ->
        check(result.size <= 1) { "Canonical TAINT admission produced several headers; use addAll" }
        result.singleOrNull()
    }

    fun addAll(t: TaintTree): List<TaintTree> {
        m.cancellation.checkpoint()
        val result = ArrayList<TaintTree>()
        for (part in t.membershipPackets(m)) {
            val packet = part as TaintTree
            val lane = lane(packet)
            val authority = trees[lane]
            val before = authority.toList()
            val list = authority.toMutableList()
            if (!mergeHeader(list, packet)) continue
            // N1: the focus is the packet before the merge. N5: a restored lane walks FULL (null).
            canonicalize(list, if (restored and (1 shl lane) != 0) null else packet.root)
            authority.clear()
            authority.addAll(list)
            restored = restored and (1 shl lane).inv()  // N5: the stored lane is a fixpoint
            for (retained in list) {
                val old = before.firstOrNull { sameHeader(it, retained) }
                val fresh = if (old == null) retained.root else
                    m.taintAlg.minusNode(retained.root, old.root, m.cancellation) ?: continue
                result += packet(retained, fresh)
            }
        }
        return result
    }

    /** E0T: the kind is part of the header. */
    private fun sameHeader(a: TaintTree, b: TaintTree) =
        a.anyTail == b.anyTail && a.exclusion == b.exclusion && a.anyKind == b.anyKind

    private fun packet(header: TaintTree, root: TaintNode,
                       exclusion: ExclusionSet = header.exclusion, anyKind: AnyKind = header.anyKind): TaintTree {
        if (root === header.root && exclusion == header.exclusion && anyKind == header.anyKind) return header
        val owned = interner.internIfRequired(root)
        return admittedTree(m, header, owned,
            if (header.protectionClass()) owned else null, exclusion, anyKind)
    }

    private fun mergeHeader(list: MutableList<TaintTree>, value: TaintTree): Boolean {
        val index = list.indexOfFirst { sameHeader(it, value) }
        if (index < 0) list += value else {
            val old = list[index]
            val merged = m.taintAlg.mergeAdd(old.root, value.root, m.cancellation)
            if (merged === old.root || merged == old.root) return false
            list[index] = packet(old, merged)
        }
        return true
    }

    private fun removeCoordinates(list: MutableList<TaintTree>, index: Int, mask: TaintNode) {
        val old = list[index]
        val remaining = m.taintAlg.minusNode(old.root, mask, m.cancellation)
        if (remaining == null) list.removeAt(index) else list[index] = packet(old, remaining)
    }

    /** Invariant F: between two calls each lane is a fixpoint. No rule step applies and a pass changes nothing.
     * Only [addAll] and [restoreCurrent] write a lane. [addAll] stores the exit list of this loop or nothing.
     * [restoreCurrent] can store a lane that is no fixpoint, and it sets [restored]. Under F a pass changes only the
     * nodes on the focus of the packet (Q2; spec/next-iteration-q1-q2-q4.md §3.3; Lean FocusedTaintGroup.call_eq).
     * [focus] is the packet root, or null for FULL. A new writer of a lane must keep F or set [restored]. */
    private fun canonicalize(list: MutableList<TaintTree>, focus: TaintNode?) {
        var on = focus
        while (true) {
            m.cancellation.checkpoint()
            if (mergeEqualHeaders(list) || kindJoin(list) || mergeSpanExclusions(list) || fillMustHole(list)) {
                on = null  // N2: a rule step moves atoms off the focus
                continue
            }
            var changed = false
            for (i in list.indices) {
                val value = list[i]
                // C2T: an RO or WO tree is not compacted.
                if (coversBelow(value.anyTail, value.anyKind)) {
                    val may = value.anyTail == Tail.ANY
                    val compact = walk(value.root, value.root, on,
                        at = { leaf -> if (may) m.taintLeaves(leaf.any, MarkSet.EMPTY) else TaintLeaves.EMPTY },
                        below = { leaf -> m.taintLeaves(if (may) leaf.any else MarkSet.EMPTY, leaf.any) },
                        admits = value.exclusion::admits)
                    checkNotNull(compact) { "An ancestor-canonical packet retains its first leaf" }
                    if (compact != value.root) { list[i] = packet(value, compact); changed = true }
                }
            }
            for (i in list.indices.reversed()) {
                val old = list[i]
                val kept = subtractSubsumed(old, list.filterIndexed { index, _ -> index != i }, on)
                if (kept == null) { list.removeAt(i); changed = true }
                else if (kept.root != old.root) { list[i] = kept; changed = true }
            }
            if (!changed) return
        }
    }

    private fun mergeEqualHeaders(list: MutableList<TaintTree>): Boolean {
        for (i in list.indices) for (j in i + 1 until list.size) {
            if (!sameHeader(list[i], list[j])) continue
            list[i] = packet(list[i], m.taintAlg.mergeAdd(list[i].root, list[j].root, m.cancellation))
            list.removeAt(j)
            return true
        }
        return false
    }

    /** KJT (spec any-kinds §6, Q-A): the any marks that both the RO and the WO tree of this lane hold at one path go
     * to the RW tree. An ANY TAINT tree has the exclusion Empty, so the ANY trees of a lane differ only by the kind;
     * an RW tree covers the equal any marks of the other two (C1T). */
    private fun kindJoin(list: MutableList<TaintTree>): Boolean {
        val ro = list.indexOfFirst { it.anyTail == Tail.ANY && it.anyKind == AnyKind.RO }
        val wo = list.indexOfFirst { it.anyTail == Tail.ANY && it.anyKind == AnyKind.WO }
        if (ro < 0 || wo < 0) return false
        val a = list[ro]; val b = list[wo]
        val overlap = intersectTaintMask(a.root, b.root, m.cancellation)?.let {
            m.taintAlg.mapLeaves(it, m.cancellation) { leaf -> m.taintLeaves(MarkSet.EMPTY, leaf.any) }
        } ?: return false
        val joined = packet(a, overlap, ExclusionSet.Empty, AnyKind.RW)
        removeCoordinates(list, maxOf(ro, wo), overlap)
        removeCoordinates(list, minOf(ro, wo), overlap)
        mergeHeader(list, joined)
        return true
    }

    /** Compare mark masks at equal coordinates; do not enumerate runtime marks. */
    private fun mergeSpanExclusions(list: MutableList<TaintTree>): Boolean {
        for (i in list.indices) {
            val a = list[i]
            if ((a.anyTail != Tail.ANY_TAINT && a.anyTail != Tail.STAR) || !a.root.hasAny) continue
            for (j in i + 1 until list.size) {
                val b = list[j]
                if (b.anyTail != a.anyTail || a.exclusion == b.exclusion) continue
                val overlap = intersectTaintMask(a.root, b.root, m.cancellation)?.let {
                    m.taintAlg.mapLeaves(it, m.cancellation) { leaf -> m.taintLeaves(MarkSet.EMPTY, leaf.any) }
                } ?: continue
                val merged = packet(a, overlap, a.exclusion.intersect(b.exclusion))
                // Remove common coordinates first; the replacement owns their union.
                removeCoordinates(list, j, overlap)
                removeCoordinates(list, i, overlap)
                mergeHeader(list, merged)
                return true
            }
        }
        return false
    }

    private fun fillMustHole(list: MutableList<TaintTree>): Boolean {
        for (i in list.indices) {
            val parent = list[i]
            val excluded = parent.exclusion as? ExclusionSet.Concrete ?: continue
            if (parent.anyTail != Tail.ANY_TAINT) continue
            val child = list.firstOrNull { it.anyTail == Tail.ANY_TAINT && it.exclusion == ExclusionSet.Empty }
                ?: continue
            var fill: Pair<TaintNode, Int>? = null
            m.taintAlg.forEachLeaf(parent.root, EMPTY_PATH, m.cancellation) { path, leaf ->
                if (fill == null && !leaf.any.isEmpty) for (field in excluded.data) {
                    val childLeaf = child.root.walk(path + field)?.leaf ?: continue
                    val marks = leaf.any intersect childLeaf.any
                    if (!marks.isEmpty) {
                        fill = m.taintAlg.prepend(m, m.path(path),
                            m.taintAlg.leafNode(m.taintLeaves(MarkSet.EMPTY, marks))) to field
                        break
                    }
                }
            }
            val (mask, field) = fill ?: continue
            val merged = packet(parent, mask, ExclusionSet.of(excluded.data.filter { it != field }.toIntArray()))
            removeCoordinates(list, i, mask)
            mergeHeader(list, merged)
            return true
        }
        return false
    }

    /** N3: [subtract] on the focus [on] (null: FULL). Below a focus leaf with an any mark the walk is FULL: only an
     * any mark covers or compacts strictly below its path. The `below` functions of this class read only `leaf.any`
     * (laws L2, L4 of spec/next-iteration-q1-q2-q4.md §3.3). A `below` function that reads more than `leaf.any`
     * must change [ANY_MARK_BELOW] too. */
    private fun walk(
        n: TaintNode, s: TaintNode, on: TaintNode?,
        at: (TaintLeaves) -> TaintLeaves, below: (TaintLeaves) -> TaintLeaves, admits: (AccessorIdx) -> Boolean,
    ): TaintNode? =
        if (on == null) m.taintAlg.subtract(n, s, TaintLeaves.EMPTY, at, below, admits, m.cancellation)
        else m.taintAlg.subtractOn(n, s, TaintLeaves.EMPTY, on, null, ANY_MARK_BELOW, at, below, admits, m.cancellation)

    private fun subtractSubsumed(t: TaintTree, others: List<TaintTree>, on: TaintNode?): TaintTree? {
        val alg = m.taintAlg
        var remaining = t.root
        for (stored in others) {
            m.cancellation.checkpoint()
            // C1T (Q-B): only an RW ANY tree covers another position; an RO or WO tree covers only the equal any
            // marks of a tree of its own kind.
            val may = stored.anyTail == Tail.ANY && stored.anyKind == AnyKind.RW
            val kinded = stored.anyTail == Tail.ANY && stored.anyKind != AnyKind.RW
            val star = stored.anyTail == Tail.STAR
            val coversAny = may || stored.anyTail == t.anyTail && stored.anyKind == t.anyKind
            val atAny = coversAny && (may || stored.exclusion.isSubsetOf(t.exclusion))
            remaining = walk(remaining, stored.root, on,
                at = { alg.leaves(if (may) it.exact + it.any else it.exact,
                    if (atAny) it.any else MarkSet.EMPTY) },
                below = { alg.leaves(if (may) it.any else MarkSet.EMPTY,
                    if (coversAny && !star && !kinded) it.any else MarkSet.EMPTY) },
                admits = stored.exclusion::admits) ?: return null
        }
        return if (remaining === t.root) t else packet(t, remaining)
    }
}

/** Q2: the focus widens below a packet leaf with an any mark. */
private val ANY_MARK_BELOW: (TaintNode, TaintNode?) -> Boolean = { on, _ -> on.leaf.hasAny }

/** Rule H1S (spec/must-cover-apply-implementation.md II.3, C5): the removal half of the [TaintGroup] law (rows
 * R1-R5 of the in-layer law) on one hand-off lane (the same store, premise, base, layer and protection class). A
 * store keeps the rows of one lane in two parts (the diagonal relations and the scalar groups) and never compares
 * them, so a row that the other part covers can stay. [ordered] is in a launch-independent order; each row in turn
 * loses the coordinates that the other current rows cover ([TaintGroup.subtractSubsumed]), until no row changes.
 * Rows are not merged. The result is aligned with [ordered]: null marks a removed row. */
internal fun subsumeTaintLane(m: ApManager, ordered: List<TaintTree>): List<TaintTree?> {
    if (ordered.size < 2) return ordered
    val alg = m.taintAlg
    val interner = TrieInterner<TaintLeaves>(m.softRefs, m.cancellation)
    fun covered(t: TaintTree, others: List<TaintTree>): TaintTree? {
        var remaining = t.root
        for (stored in others) {
            m.cancellation.checkpoint()
            // C1T (Q-B): only an RW ANY tree covers another position; an RO or WO tree covers only the equal any
            // marks of a tree of its own kind.
            val may = stored.anyTail == Tail.ANY && stored.anyKind == AnyKind.RW
            val kinded = stored.anyTail == Tail.ANY && stored.anyKind != AnyKind.RW
            val star = stored.anyTail == Tail.STAR
            val coversAny = may || stored.anyTail == t.anyTail && stored.anyKind == t.anyKind
            val atAny = coversAny && (may || stored.exclusion.isSubsetOf(t.exclusion))
            remaining = alg.subtract(remaining, stored.root, TaintLeaves.EMPTY,
                at = { alg.leaves(if (may) it.exact + it.any else it.exact,
                    if (atAny) it.any else MarkSet.EMPTY) },
                below = { alg.leaves(if (may) it.any else MarkSet.EMPTY,
                    if (coversAny && !star && !kinded) it.any else MarkSet.EMPTY) },
                admits = stored.exclusion::admits, cancellation = m.cancellation) ?: return null
        }
        if (remaining === t.root) return t
        val owned = interner.internIfRequired(remaining)
        return admittedTree(m, t, owned, if (t.protectionClass()) owned else null)
    }
    val list = ArrayList<TaintTree?>(ordered)
    while (true) {
        var changed = false
        for (i in list.indices) {
            val old = list[i] ?: continue
            val kept = covered(old, list.filterIndexed { index, it -> index != i && it != null }.map { it!! })
            if (kept == null) { list[i] = null; changed = true }
            else if (kept.root != old.root) { list[i] = kept; changed = true }
        }
        if (!changed) return list
    }
}

/** All conclusion bases and kinds for one premise key. REACH has one bit per layer. */
class ConclusionGroup(private val m: ApManager, private val interners: StoreInterners) {
    private val reach = BooleanArray(2)
    private val flow = HashMap<AccessPathBase, FlowGroup>(2)
    private val taint = HashMap<AccessPathBase, TaintGroup>(2)

    fun addAll(f: Facts): List<Facts> = f.membershipPackets(m).flatMap {
        when (it) {
            is TaintTree -> taint.getOrPut(it.base) { TaintGroup(m, interners.taint) }.addAll(it)
            is FlowTree -> flow.getOrPut(it.base) { FlowGroup(m, interners.flow) }.addAll(it)
            is Reach -> listOfNotNull(add(it))
        }
    }

    fun add(f: Facts): Facts? {
        m.cancellation.checkpoint()
        return when (f) {
            is Reach -> if (reach[f.layer.ordinal]) null else f.also { reach[f.layer.ordinal] = true }
            is FlowTree -> flow.getOrPut(f.base) { FlowGroup(m, interners.flow) }.add(f)
            is TaintTree -> taint.getOrPut(f.base) { TaintGroup(m, interners.taint) }.add(f)
        }
    }

    fun all(): Sequence<Facts> = Layer.entries.asSequence().filter { reach[it.ordinal] }.map(Reach::of) +
        flow.values.asSequence().flatMap { it.all() } + taint.values.asSequence().flatMap { it.all() }
}

/** Soft trie caches for one store, with a separate table for each leaf kind. */
class StoreInterners(refs: SoftReferenceManager, private val cancellation: Cancellation) {
    val flow = TrieInterner<FlowLeaf>(refs, cancellation)
    val taint = TrieInterner<TaintLeaves>(refs, cancellation)

    fun internIfRequired(f: Facts): Facts {
        cancellation.checkpoint()
        return when (f) {
            is Reach -> f
            is FlowTree -> flow.internIfRequired(f.root).let { if (it === f.root) f else f.withRoot(it) }
            is TaintTree -> taint.internIfRequired(f.root).let { if (it === f.root) f else f.withRoot(it) }
        }
    }
}
