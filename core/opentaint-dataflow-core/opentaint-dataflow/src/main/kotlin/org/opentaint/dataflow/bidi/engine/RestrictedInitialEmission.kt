package org.opentaint.dataflow.bidi.engine

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.store.InitialLinkSink

/** Complete fixed-run admission, evaluated once in the caller on the original offer. */
internal fun emitRestrictedInitials(
    config: RunConfig,
    ops: ApOps,
    callee: MethodKey,
    actual: Facts,
    evidence: C2Evidence? = null,
): List<AdmittedInitial> {
    check(config.restricted)
    val ap = ops.manager
    val result = LinkedHashSet<AdmittedInitial>()
    // C2 queries the ordinary geometry once. A cut can otherwise split a partial protection mask.
    ops.limit(actual.withoutProtection(), config.fieldLimit, object : ApOut {
        override fun markRequest(mark: TaintMark): Nothing = error("A field cut cannot request a mark")
        override fun result(bounded: Facts) {
            for (leaf in ops.leaves(bounded)) {
                ap.cancellation.checkpoint()
                if (config.index == 2) validateRun2StaticFullInput(ap, leaf, config.fieldLimit)
                evidence?.input()
            }
            val links = evidence?.links(bounded.layer)
            result.addAll(checkNotNull(config.demand).initials(callee, bounded, config.admissionPolicy, links))
        }
    })
    return result.toList()
}

/** One ordinary offer to one callee. The C2 callback runs before start deduplication. */
internal class C2Evidence {
    private data class Image(val layer: Layer, val pattern: Pattern)

    private var inputs = 0L
    private var first: Pattern? = null
    private var firstLayer: Layer? = null
    private var others: HashSet<Image>? = null
    val pj = HashMap<Pattern, MutableSet<Pattern>>()

    fun input() { inputs++ }

    fun links(layer: Layer) = InitialLinkSink { actual, start, projected ->
        if (first == null) {
            first = actual
            firstLayer = layer
        } else if (firstLayer != layer || first != actual) {
            (others ?: HashSet<Image>().also { others = it }).add(Image(layer, actual))
        }
        if (projected) {
            val keys = pj.getOrPut(actual) { HashSet() }
            keys += start
            keys += nz1Key(start)
        }
    }

    /** Restore the original preimages of successful bounded inputs after a nonempty C2 result. */
    fun selectOriginals(config: RunConfig, ap: ApManager, callee: MethodKey, actual: Facts): Facts {
        ap.cancellation.checkpoint()
        // One bounded input can stand for several original paths. All of them succeed together.
        if (inputs == 1L + (others?.size ?: 0)) return actual
        val demand = checkNotNull(config.demand)
        var probes: HashMap<Image, Boolean>? = null

        fun accept(path: List<Int>, cut: Boolean, tail: Tail, mark: MarkSlot, exclusion: ExclusionSet): Boolean {
            ap.cancellation.checkpoint()
            val layer = if (cut) Layer.DEMAND else actual.layer
            val pattern = if (cut) Pattern(PathFact(actual.base, path, Tail.ANY, mark), ExclusionSet.Empty)
                else Pattern(PathFact(actual.base, path, tail, mark), exclusion)
            if (firstLayer == layer && first == pattern) return true
            val image = Image(layer, pattern)
            if (others?.contains(image) == true) return true
            // B2 inherited search can stop at key coverage. Resolve a miss without changing the visited PJ links.
            if (!demand.hasStaticCompletion) return false
            val cache = probes ?: HashMap<Image, Boolean>().also { probes = it }
            return cache.getOrPut(image) { demand.hasInitial(callee, pattern, layer, config.admissionPolicy) }
        }

        return when (actual) {
            is Reach -> actual
            is FlowTree -> {
                val mark = MarkSlot.Star(actual.markExclusion)
                val root = select(ap, FlowAlgebra, actual.root, config.fieldLimit) { leaf, path, cut ->
                    if (accept(path, cut, actual.tail, mark, actual.exclusion)) leaf else FlowLeaf.NONE
                }
                if (root === actual.root) actual else actual.withRoot(root)
            }
            is TaintTree -> {
                val root = select(ap, ap.taintAlg, actual.root, config.fieldLimit) { leaf, path, cut ->
                    fun keep(marks: MarkSet, tail: Tail, exclusion: ExclusionSet): MarkSet {
                        if (marks.isEmpty) return marks
                        val kept = marks.data.filter { id ->
                            accept(path, cut, tail, MarkSlot.Concrete(TaintMark(id)), exclusion)
                        }
                        return if (kept.size == marks.size) marks else MarkSet(kept.toIntArray())
                    }
                    ap.taintLeaves(keep(leaf.exact, Tail.EXACT, ExclusionSet.Empty),
                        keep(leaf.any, actual.anyTail, actual.exclusion))
                }
                if (root === actual.root) actual else ap.taintTree(actual.base, actual.layer, root, actual.exclusion,
                    actual.anyTail, actual.nonSubsumable, actual.anyKind)
            }
        }
    }
}

private class SelectionFrame<P : TrieLeaf>(val node: TrieNode<P>, val budget: Int) {
    val children = ArrayList<TrieNode<P>?>()
}

/** Visit each prefix separately. Below a cut all terminals have the same bounded prefix, so mapLeaves can share work. */
private fun <P : TrieLeaf> select(
    ap: ApManager, alg: LeafAlgebra<P>, root: TrieNode<P>, budget: Int,
    retain: (P, List<Int>, Boolean) -> P,
): TrieNode<P> {
    val stack = ArrayDeque<SelectionFrame<P>>()
    val path = ArrayList<Int>()
    stack.addLast(SelectionFrame(root, budget))
    while (true) {
        ap.cancellation.checkpoint()
        val frame = stack.last()
        val node = frame.node
        val index = frame.children.size
        val accessors = node.accessorData
        if (accessors != null && index < accessors.size) {
            val child = node.childData!![index]
            val accessor = accessors[index]
            val remaining = frame.budget - if (accessor.isCounted()) 1 else 0
            if (remaining < 0) {
                val prefix = path.toList()
                frame.children.add(alg.mapLeaves(child, ap.cancellation) {
                    if (it.isEmpty) it else retain(it, prefix, true)
                })
            } else {
                path.add(accessor)
                stack.addLast(SelectionFrame(child, remaining))
            }
            continue
        }
        val leaf = if (node.leaf.isEmpty) node.leaf else retain(node.leaf, path.toList(), false)
        var i = 0
        val selected = alg.mapChildren(node, leaf, ap.cancellation) { _, _ -> frame.children[i++] }
        stack.removeLast()
        if (stack.isEmpty()) return checkNotNull(selected) { "A C2 start must have an original input" }
        path.removeAt(path.lastIndex)
        stack.last().children.add(selected)
    }
}
