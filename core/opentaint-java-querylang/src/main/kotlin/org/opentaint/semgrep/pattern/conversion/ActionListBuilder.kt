package org.opentaint.semgrep.pattern.conversion

import org.opentaint.semgrep.pattern.SemgrepJavaPattern
import java.util.concurrent.ConcurrentHashMap

interface ActionListBuilder<P : Any> {
    fun createActionList(pattern: P): PatternResult<SemgrepPatternActionList>

    fun cached(): ActionListBuilder<P> = CachedActionListBuilder(this)

    companion object {
        fun createJava(): ActionListBuilder<SemgrepJavaPattern> = PatternToActionListConverter()
    }
}

class CachedActionListBuilder<P : Any>(
    private val builder: ActionListBuilder<P>
) : ActionListBuilder<P> {
    private val cache = ConcurrentHashMap<P, PatternResult<SemgrepPatternActionList>>()

    override fun createActionList(pattern: P): PatternResult<SemgrepPatternActionList> =
        cache.computeIfAbsent(pattern, builder::createActionList)
}
