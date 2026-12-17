package org.opentaint.dataflow.bidi.ap

/** A group ID set is never a set of opaque runtime atom IDs. */
class GroupSet(ids: IntArray) {
    private val data = ids.sortedDistinct()
    val ids: IntArray get() = data.copyOf()
    val size: Int get() = data.size
    val isEmpty: Boolean get() = data.isEmpty()
    operator fun contains(group: GroupId): Boolean = data.binarySearch(group.value) >= 0
    operator fun plus(other: GroupSet): GroupSet = GroupSet(sortedUnion(data, other.data))
    operator fun plus(group: GroupId): GroupSet = GroupSet(sortedUnion(data, intArrayOf(group.value)))
    infix fun intersect(other: GroupSet): GroupSet = GroupSet(data.filter { other.data.binarySearch(it) >= 0 }.toIntArray())
    fun forEach(visit: (GroupId) -> Unit) { data.forEach { visit(GroupId(it)) } }
    fun toList(): List<GroupId> = data.map(::GroupId)
    fun isSubsetOf(other: GroupSet): Boolean = sortedSubset(data, other.data)
    operator fun minus(other: GroupSet): GroupSet = GroupSet(data.filter { other.data.binarySearch(it) < 0 }.toIntArray())
    override fun equals(other: Any?): Boolean = other is GroupSet && data.contentEquals(other.data)
    override fun hashCode(): Int = data.contentHashCode()
    override fun toString(): String = data.contentToString()
    companion object {
        val EMPTY = GroupSet(IntArray(0))
        fun of(group: GroupId): GroupSet = GroupSet(intArrayOf(group.value))
        fun of(groups: Iterable<GroupId>): GroupSet = GroupSet(groups.map { it.value }.toIntArray())
        fun fromIds(ids: IntArray): GroupSet = GroupSet(ids)
    }
}

/** The group atoms of [groups]. */
fun MarkTable.atomsFor(groups: GroupSet): MarkSet = MarkSet(groups.ids.map { group(GroupId(it)).id }.toIntArray())
