package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.ap.MarkSet
import org.opentaint.dataflow.bidi.ap.TaintMark
import org.opentaint.dataflow.bidi.store.RequestMarkSet
import kotlin.test.*

class RequestMarkSetTest {
    @Test
    fun `owned canonical request marks sort signed ids and detach caller arrays`(): Unit {
        val ids = intArrayOf(7, 0, -1, Int.MAX_VALUE, Int.MIN_VALUE, 7, 0)
        val set = RequestMarkSet.fromIds(ids)
        ids.fill(99)
        assertEquals(listOf(Int.MIN_VALUE, -1, 0, 7, Int.MAX_VALUE), buildList { set.forEachMark { add(it.id) } })
        assertEquals(set, RequestMarkSet.fromIds(intArrayOf(Int.MAX_VALUE, 7, 0, -1, Int.MIN_VALUE)))
        assertTrue(TaintMark(0) in set)
        assertFalse(set.containsId(99))
        assertSame(set, set - MarkSet.EMPTY)
        assertSame(set, set - MarkSet(intArrayOf(98)))
        assertEquals(RequestMarkSet.fromIds(intArrayOf(Int.MIN_VALUE, 0, Int.MAX_VALUE)), set - MarkSet(intArrayOf(-1, 7)))
    }
}
