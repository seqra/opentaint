package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.*

/** Test reference T1 (spec/focused-canonicalization-implementation.md §Tests): the CURRENT `TaintGroup` of
 * `e0d20fe02` (`ap/Groups.kt` lines 246-453, with `admittedTree` as [currentAdmittedTree]), before Q2. Only the
 * name and the test counters are new. Do not change the copied code: the Q2 tests compare the landed group with it.
 *
 * The counters do not change a value. [restoredForCount] only feeds [restoredLaneCalls]; no copied line reads it. */
internal class CurrentTaintGroupReference(private val m: ApManager, private val interner: TrieInterner<TaintLeaves>) {
    /** Test counter: the rule steps (`mergeEqualHeaders`, `kindJoin`, `mergeSpanExclusions`, `fillMustHole`). */
    var ruleSteps = 0
        private set
    /** Test counter: the compactions that changed a tree. */
    var compactions = 0
        private set
    /** Test counter: the storing packets on a lane that [restoreCurrent] wrote after the last store on that lane. */
    var restoredLaneCalls = 0
        private set
    /** Test counter: the storing packets with an any mark. */
    var anyMarkPackets = 0
        private set
    /** Test counter: the packets where `mergeHeader` changed nothing (no store). */
    var unchangedPackets = 0
        private set
    /** Test counter: the packets where `mergeHeader` changed the lane (a store). */
    var storingPackets = 0
        private set
    /** Test only: bit `lane` is set when [restoreCurrent] wrote that lane after its last store. */
    private var restoredForCount = 0

    private val trees = Array(4) { ArrayList<TaintTree>(1) }
    private fun lane(t: TaintTree) = t.layer.ordinal * 2 + if (t.protectionClass()) 1 else 0
    fun all(): Sequence<TaintTree> = trees.asSequence().flatMap { it.asSequence() }

    internal fun restoreCurrent(t: TaintTree) {
        val list = trees[lane(t)]
        check(list.none { sameHeader(it, t) })
        list += t
        restoredForCount = restoredForCount or (1 shl lane(t))  // test counter only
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
            val authority = trees[lane(packet)]
            val before = authority.toList()
            val list = authority.toMutableList()
            if (!mergeHeader(list, packet)) { unchangedPackets++; continue }  // test counter
            storingPackets++  // test counter
            if (packet.root.hasAny) anyMarkPackets++  // test counter
            if (restoredForCount and (1 shl lane(packet)) != 0) restoredLaneCalls++  // test counter
            canonicalize(list)
            authority.clear()
            authority.addAll(list)
            restoredForCount = restoredForCount and (1 shl lane(packet)).inv()  // test counter only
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
        return currentAdmittedTree(m, header, owned,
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

    private fun canonicalize(list: MutableList<TaintTree>) {
        while (true) {
            m.cancellation.checkpoint()
            if (mergeEqualHeaders(list) || kindJoin(list) || mergeSpanExclusions(list) || fillMustHole(list)) {
                ruleSteps++  // test counter
                continue
            }
            var changed = false
            for (i in list.indices) {
                val value = list[i]
                // C2T: an RO or WO tree is not compacted.
                if (value.anyTail == Tail.ANY && value.anyKind == AnyKind.RW || value.anyTail == Tail.ANY_TAINT) {
                    val may = value.anyTail == Tail.ANY
                    val compact = m.taintAlg.subtract(value.root, value.root, TaintLeaves.EMPTY,
                        at = { leaf -> if (may) m.taintLeaves(leaf.any, MarkSet.EMPTY) else TaintLeaves.EMPTY },
                        below = { leaf -> m.taintLeaves(if (may) leaf.any else MarkSet.EMPTY, leaf.any) },
                        admits = value.exclusion::admits, cancellation = m.cancellation)
                    checkNotNull(compact) { "An ancestor-canonical packet retains its first leaf" }
                    if (compact != value.root) { list[i] = packet(value, compact); changed = true; compactions++ }
                }
            }
            for (i in list.indices.reversed()) {
                val old = list[i]
                val kept = subtractSubsumed(old, list.filterIndexed { index, _ -> index != i })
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

    private fun subtractSubsumed(t: TaintTree, others: List<TaintTree>): TaintTree? {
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
            remaining = alg.subtract(remaining, stored.root, TaintLeaves.EMPTY,
                at = { alg.leaves(if (may) it.exact + it.any else it.exact,
                    if (atAny) it.any else MarkSet.EMPTY) },
                below = { alg.leaves(if (may) it.any else MarkSet.EMPTY,
                    if (coversAny && !star && !kinded) it.any else MarkSet.EMPTY) },
                admits = stored.exclusion::admits, cancellation = m.cancellation) ?: return null
        }
        return if (remaining === t.root) t else packet(t, remaining)
    }
}

/** Construct a store result after its mask is proved to be included in root.
 * This is coordinate inclusion, not AP prefix coverage. General factories still trim.
 * (Copy of the CURRENT private `admittedTree` of `ap/Groups.kt` lines 246-255.) */
private fun currentAdmittedTree(
    m: ApManager, header: TaintTree, root: TaintNode, includedMask: TaintNode?,
    exclusion: ExclusionSet = header.exclusion, anyKind: AnyKind = header.anyKind,
): TaintTree = TaintTree(
    header.base, header.layer, root,
    if (!root.hasAny || header.anyTail == Tail.ANY) ExclusionSet.Empty else m.intern(exclusion),
    if (root.hasAny) header.anyTail else Tail.ANY_TAINT,
    includedMask,
    if (root.hasAny && header.anyTail == Tail.ANY) anyKind else AnyKind.RW,
)
