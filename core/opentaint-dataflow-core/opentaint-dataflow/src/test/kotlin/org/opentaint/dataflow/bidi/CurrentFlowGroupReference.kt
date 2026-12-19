package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.*

/** Test reference T2 (spec/focused-canonicalization-implementation.md §Tests): the CURRENT `FlowGroup` of
 * `e0d20fe02` (`ap/Groups.kt` lines 7-242), the P3 form with kinds and `kindJoin`, before Q4. Only the name, the
 * test counters and [isFixpoint] are new. Do not change the copied code: the Q4 tests compare the landed group
 * with it.
 *
 * The counters do not change a value. [noteDelta] returns its argument; it records the facts of the Q4 call focus
 * (`wide` ≠ ∅, `Focus.full`) from the same non-null [insert] results that the focused group adds to its focus.
 *
 * FLOW values for one base, separated by layer and both exclusions. One store writer owns this group.
 *
 * Invariant F: between two calls, each list of [trees] is a fixpoint. A pass, the MUST merge and the
 * promotion change nothing in it. The list starts empty, only [addAll] (through [insert] and
 * [mergeMustOverlap]) writes it, and [addAll] stores a fixpoint or restores the list that it read.
 * [addAll] needs F for its early return and for its clean rows (spec/next-iteration-p3-p2m-implementation.md §3).
 * A new writer of [trees] must keep F. */
internal class CurrentFlowGroupReference(private val m: ApManager, private val interner: TrieInterner<FlowLeaf>) {
    /** Test counter: the loop iterations of `canonicalize` in the last call (0 after the P3 early return). */
    var lastIterations = 0
        private set
    /** Test counter: the calls with two or more loop iterations. */
    var multiIterationCalls = 0
        private set
    /** Test counter: the calls past the P3 early return. */
    var canonicalCalls = 0
        private set
    /** Test counter: the `kindJoin` steps (a joined row goes to [insert]). */
    var kindJoinSteps = 0
        private set
    /** Test counter: the T2 header changes of [insert] (a row is removed and the pending header changes). */
    var t2Changes = 0
        private set
    /** Test counter: the MUST merges. */
    var mustMerges = 0
        private set
    /** Test counter: the promotions. */
    var promotions = 0
        private set
    /** Test counter: the calls past the P3 early return with a non-null [insert] result of a header that covers
     * below (the Q4 `wide` is not empty). */
    var wideCalls = 0
        private set
    /** Test counter: the calls past the P3 early return where such a result has a leaf at the root (Q4
     * `Focus.full`). */
    var fullCalls = 0
        private set
    /** True when the last call went past the P3 early return with `wide` ≠ ∅. */
    var lastWide = false
        private set
    /** True when the last call went past the P3 early return with `Focus.full`. */
    var lastFull = false
        private set
    private var callWide = false
    private var callFull = false

    /** Test only: record one non-null [insert] result; return it unchanged. */
    private fun noteDelta(delta: FlowTree): FlowTree {
        val covers = delta.tail == Tail.ANY && delta.anyKind == AnyKind.RW || delta.tail == Tail.ANY_TAINT
        if (covers) callWide = true
        if (covers && !delta.root.leaf.isEmpty) callFull = true
        return delta
    }

    private val trees = arrayOf(ArrayList<FlowTree>(1), ArrayList<FlowTree>(1))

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
                return noteDelta(m.flowTree(pending.base, pending.layer, pending.exclusion, pending.markExclusion, delta, pending.tail,
                    pending.anyKind))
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
                t2Changes++  // test counter
                pending = merged
                continue
            }

            val fresh = subtractSubsumed(pending, list) ?: return null
            list += fresh.withRoot(interner.internIfRequired(fresh.root))
            return noteDelta(fresh)
        }
    }

    fun add(t: FlowTree): FlowTree? = addAll(t).also {
        check(it.size <= 1) { "Use addAll for multiple canonical FLOW headers" }
    }.singleOrNull()

    fun addAll(t: FlowTree): List<FlowTree> {
        val list = trees[t.layer.ordinal]
        val before = list.toList()
        lastIterations = 0; lastWide = false; lastFull = false; callWide = false; callFull = false  // test counters
        try {
            insert(t)
            // F: `before` is a fixpoint. When the insert keeps the same row objects, nothing changes.
            if (sameRows(list, before)) return emptyList()
            canonicalCalls++  // test counter
            canonicalize(list, before)
            if (lastIterations >= 2) multiIterationCalls++  // test counter
            lastWide = callWide; lastFull = callFull  // test counters
            if (callWide) wideCalls++  // test counter
            if (callFull) fullCalls++  // test counter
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
     * change nothing (Lean `final_pass_noop`, `addAllImpl_eq`). */
    private fun canonicalize(list: MutableList<FlowTree>, clean: List<FlowTree>) {
        var cleanRows = clean
        while (true) {
            lastIterations++  // test counter
            val dirty = list.filter { row -> cleanRows.none { it === row } }
            val canonical = list.mapNotNull { row ->
                if (cleanRows.any { it === row }) subtractSubsumed(row, dirty)
                else subtractSubsumed(compactPacket(row), list.filter { it !== row })
            }
            list.clear(); list.addAll(canonical)
            cleanRows = canonical
            // Fill one complete immediate MUST branch at a time. Each promotion
            // strictly reduces a finite exclusion; admitted headers are canonical.
            if (mergeMustOverlap(list)) { mustMerges++; continue }  // test counter
            val joined = kindJoin(list)
            if (joined != null) { kindJoinSteps++; insert(joined); continue }  // test counter
            insert(promotion(list)?.also { promotions++ } ?: break)  // test counter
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
     * Each step moves leaves to a larger kind or a smaller mark exclusion, so the loop ends. */
    private fun kindJoin(list: MutableList<FlowTree>): FlowTree? {
        for (i in list.indices) for (j in list.indices) {
            m.cancellation.checkpoint()
            val a = list[i]; val b = list[j]
            if (i == j || a.tail != Tail.ANY || b.tail != Tail.ANY) continue
            if (a.anyKind == AnyKind.RW && b.anyKind == AnyKind.RW) continue
            val diff = FlowAlgebra.minusNode(a.root, b.root, m.cancellation)
            val common = if (diff == null) a.root else FlowAlgebra.minusNode(a.root, diff, m.cancellation) ?: continue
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

    private fun mergeMustOverlap(list: MutableList<FlowTree>): Boolean {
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
            insert(merged)
            return true
        }
        return false
    }

    private fun compactPacket(row: FlowTree): FlowTree {
        if (row.tail != Tail.ANY && row.tail != Tail.ANY_TAINT) return row
        if (row.tail == Tail.ANY && row.anyKind != AnyKind.RW) return row  // C2: an RO or WO tree is not compacted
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

    private fun subtractSubsumed(t: FlowTree, others: List<FlowTree>): FlowTree? {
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
            val belowOk = marks && (rwAny ||
                stored.tail == Tail.ANY_TAINT && t.tail == Tail.ANY_TAINT)
            root = FlowAlgebra.subtract(root, stored.root, FlowLeaf.NONE,
                at = { if (atOk) it else FlowLeaf.NONE },
                below = { if (belowOk) it else FlowLeaf.NONE },
                admits = stored.exclusion::admits, cancellation = m.cancellation) ?: return null
        }
        return if (root === t.root) t else t.withRoot(root)
    }

    /** Test only: invariant F with `kindJoin` (spec next-iteration-q1-q2-q4 §4.9 item 1). A full pass, the MUST
     * merge, `kindJoin` and the promotion change nothing in [list] (one layer). The check runs on a scratch
     * reference, so it does not change this one. */
    fun isFixpoint(list: List<FlowTree>): Boolean {
        val scratch = CurrentFlowGroupReference(m, interner)
        val rows = scratch.trees[list.firstOrNull()?.layer?.ordinal ?: return true]
        rows.addAll(list)
        val pass = rows.mapNotNull { row -> scratch.subtractSubsumed(scratch.compactPacket(row), rows.filter { it !== row }) }
        if (pass != list) return false
        if (scratch.mergeMustOverlap(ArrayList(rows))) return false
        if (scratch.kindJoin(ArrayList(rows)) != null) return false
        return scratch.promotion(rows) == null
    }
}
