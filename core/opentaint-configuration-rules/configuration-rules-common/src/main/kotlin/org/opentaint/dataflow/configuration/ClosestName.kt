package org.opentaint.dataflow.configuration

/** The name of [names] closest to [name] when one is close enough to be a typo of it. */
internal fun closestName(name: String, names: Collection<String>): String? =
    names.sorted()
        .map { it to editDistance(name.lowercase(), it.lowercase()) }
        .filter { (validName, distance) -> distance <= maxOf(1, minOf(name.length, validName.length) / 3) }
        .minByOrNull { (_, distance) -> distance }
        ?.first

private fun editDistance(a: String, b: String): Int {
    var previous = IntArray(b.length + 1) { it }
    for (i in 1..a.length) {
        val current = IntArray(b.length + 1)
        current[0] = i
        for (j in 1..b.length) {
            val substitution = previous[j - 1] + if (a[i - 1] == b[j - 1]) 0 else 1
            current[j] = minOf(previous[j] + 1, current[j - 1] + 1, substitution)
        }
        previous = current
    }
    return previous[b.length]
}
