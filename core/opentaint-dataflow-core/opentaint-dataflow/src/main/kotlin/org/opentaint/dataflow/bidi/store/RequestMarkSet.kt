package org.opentaint.dataflow.bidi.store

import it.unimi.dsi.fastutil.ints.IntOpenHashSet
import org.opentaint.dataflow.bidi.ap.MarkSet
import org.opentaint.dataflow.bidi.ap.TaintMark

/** Owned request marks. Temporary versions never enter the AP manager's strong tables. */
interface RequestMarkSelection {
    fun containsId(id: Int): Boolean
    fun cursor(): RequestMarkCursor
}

interface RequestMarkCursor {
    val isComplete: Boolean
    /** Return source cells consumed, at most budget; deduplicating cursors can invoke fewer callbacks. */
    fun step(budget: Int, visit: (TaintMark) -> Unit): Int
}

class RequestMarkSet private constructor(private val data: IntArray, private val hash: Int = data.contentHashCode()) : ImmutableRequestMarks {
    val size: Int get() = data.size
    override val isEmpty: Boolean get() = data.isEmpty()

    override fun containsId(id: Int): Boolean = data.binarySearch(id) >= 0
    override fun cursor(): RequestMarkCursor = object : RequestMarkCursor {
        private var offset = 0
        override val isComplete: Boolean get() = offset == data.size
        override fun step(budget: Int, visit: (TaintMark) -> Unit): Int {
            require(budget > 0)
            var used = 0
            while (used < budget && offset < data.size) { visit(TaintMark(data[offset++])); used++ }
            return used
        }
    }
    operator fun contains(mark: TaintMark): Boolean = containsId(mark.id)
    fun forEachMark(visit: (TaintMark) -> Unit) { for (id in data) visit(TaintMark(id)) }

    /** Share an unchanged immutable set, including the common empty-exclusion case. */
    operator fun minus(excluded: MarkSet): RequestMarkSet {
        if (isEmpty || excluded.isEmpty) return this
        val result = IntArray(size)
        var count = 0
        var other = 0
        for (id in data) {
            while (other < excluded.data.size && excluded.data[other] < id) other++
            if (other == excluded.data.size || excluded.data[other] != id) result[count++] = id
        }
        return if (count == size) this else owned(result, count)
    }

    override fun equals(other: Any?): Boolean = this === other ||
        other is RequestMarkSet && hash == other.hash && data.contentEquals(other.data)
    override fun hashCode(): Int = hash
    override fun toString(): String = data.joinToString(prefix = "{", postfix = "}")

    companion object {
        @JvmField val EMPTY = RequestMarkSet(IntArray(0))
        fun of(mark: TaintMark): RequestMarkSet = RequestMarkSet(intArrayOf(mark.id))
        fun fromIds(ids: IntArray): RequestMarkSet {
            if (ids.isEmpty()) return EMPTY
            val sorted = ids.sortedArray()
            var count = 1
            for (index in 1 until sorted.size) if (sorted[index] != sorted[count - 1]) sorted[count++] = sorted[index]
            return owned(sorted, count)
        }
        private fun owned(ids: IntArray, size: Int): RequestMarkSet = when {
            size == 0 -> EMPTY
            size == ids.size -> RequestMarkSet(ids)
            else -> RequestMarkSet(ids.copyOf(size))
        }
    }
}

/** One writer owns the mutable frontier; build/takeSnapshot detach immutable primitive storage. */
class RequestMarkSetBuilder {
    private var values: IntOpenHashSet? = null
    val size: Int get() = values?.size ?: 0
    val isEmpty: Boolean get() = size == 0
    fun add(mark: TaintMark): Boolean = addId(mark.id)
    fun addId(id: Int): Boolean = (values ?: IntOpenHashSet().also { values = it }).add(id)
    fun build(): RequestMarkSet = values?.let { RequestMarkSet.fromIds(it.toIntArray()) } ?: RequestMarkSet.EMPTY
    fun takeSnapshot(): RequestMarkSet = build().also { clear() }
    fun clear() { values = null }
}
