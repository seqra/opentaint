package org.opentaint.dataflow.configuration

import com.charleskorn.kaml.UnknownPropertyException

private const val MAX_LISTED_NAMES = 5

/**
 * The cause for an unknown property: the closest valid name when one is close, else the valid
 * names when there are few of them, else null.
 */
fun UnknownPropertyException.validPropertiesCause(): String? =
    validNamesCause(propertyName, validPropertyNames, "properties")

/** The cause for an unknown [name] of [kind]: as for an unknown property. */
fun validNamesCause(name: String, validNames: Collection<String>, kind: String): String? {
    val sortedNames = validNames.sorted()
    val closest = sortedNames
        .map { it to editDistance(name.lowercase(), it.lowercase()) }
        .filter { (validName, distance) -> distance <= maxOf(1, minOf(name.length, validName.length) / 3) }
        .minByOrNull { (_, distance) -> distance }
    return when {
        closest != null -> "did you mean `${closest.first}`?"
        sortedNames.size <= MAX_LISTED_NAMES -> "valid $kind are ${sortedNames.joinWithAnd { "`$it`" }}"
        else -> null
    }
}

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
