package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.ap.ifds.ClassStaticAccessor
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.DriverFixtures
import org.opentaint.dataflow.bidi.fixtures.EngineShellFixtures
import org.opentaint.dataflow.bidi.store.DemandStore
import kotlin.test.*

class FieldLimitScheduleTest {
    @Test fun `run2 static validator accepts the selected bounded depth without broadening anchors`() {
        val f = EngineShellFixtures()
        val cls = f.manager.accessors.index(ClassStaticAccessor("C"))
        val path = listOf(cls, f.field("f"), f.field("g"))
        for (tail in listOf(Tail.EXACT, Tail.ANY, Tail.STAR)) {
            val actual = f.pattern(STATIC, path, tail)
            assertFailsWith<IllegalStateException> { validateRun2StaticFullInput(f.manager, actual) }
            assertTrue(validateRun2StaticFullInput(f.manager, actual, fieldLimit = 2))
            val tooDeep = actual.copy(fact = actual.fact.copy(path = path + f.field("h")))
            assertFailsWith<IllegalStateException> { validateRun2StaticFullInput(f.manager, tooDeep, 2) }
        }
        for (tail in listOf(Tail.ANY, Tail.STAR)) {
            assertFailsWith<IllegalStateException> {
                validateRun2StaticFullInput(f.manager, f.pattern(STATIC, listOf(cls), tail), 2)
            }
        }
        assertFailsWith<IllegalStateException> {
            validateRun2StaticFullInput(f.manager, f.pattern(STATIC, path, Tail.ANY_TAINT), 2)
        }
        for (limit in listOf(1, 2)) assertFailsWith<IllegalStateException> {
            validateRun2StaticFullInput(f.manager, f.pattern(STATIC, path.take(2) + cls), limit)
        }
    }

    @Test fun `default selection keeps the repeated first limit and a non-positive run fails`() {
        val default = assertIs<HardRunLimitPolicy>(configuredIncreasingLimits())
        assertEquals(11, default.lastForwardRun)
        assertEquals(listOf(1, 1, 2, 3, 4, 5), (1..6).map(IncreasingLimits::fieldLimit))
        assertEquals(listOf(1, 1, 2, 3, 4, 5), (1..6).map(default::fieldLimit))
        assertFailsWith<IllegalArgumentException> { IncreasingLimits.fieldLimit(0) }
        assertFailsWith<IllegalArgumentException> { IncreasingLimits.fieldLimit(-1) }
    }

    @Test fun `the schedule validates each config`() {
        val f = EngineShellFixtures()
        val demand = DemandStore.Builder(f.manager).build()
        for (index in 1..8) {
            val expected = IncreasingLimits.fieldLimit(index)
            val config = RunConfig(index, expected, if (index == 1) null else demand,
                f.records, SeedIndex.EMPTY, emptyList())
            assertEquals(expected, config.mode.fieldLimit)
            assertEquals(index > 1, config.restricted)
            assertEquals(index % 2 == 1, config.direction == org.opentaint.dataflow.bidi.ap.Direction.FORWARD)
            assertEquals(index > 1 && index % 2 == 1, config.seededSources)
            for (wrong in setOf(0, expected - 1, expected + 1)) {
                assertFailsWith<IllegalArgumentException> {
                    RunConfig(index, wrong, if (index == 1) null else demand,
                        f.records, SeedIndex.EMPTY, emptyList())
                }
            }
        }
        assertFailsWith<IllegalArgumentException> {
            RunConfig(2, 2, demand, f.records, SeedIndex.EMPTY, emptyList())
        }
    }

    @Test fun `actual driver keeps the schedule across barriers and later demand remains local`() {
        val selected = configuredIncreasingLimits()
        val policy = object : IterationPolicy by selected {
            override fun continueAfter(run: RunConfig, result: RunResult<RunMethodAnalyzer>,
                                       frontiers: List<Frontier>): Boolean = run.index < 3
        }
        DriverFixtures().use { f ->
            val program = f.persistentDemand()
            val driver = f.driver(policy)
            val report = driver.analyze(listOf(program.root))
            assertEquals(listOf(1, 1, 2), f.configs.map { it.fieldLimit })
            assertTrue(f.results.all { it.status == RunStatus.COMPLETE })
            assertEquals(listOf(1, 2, 3), driver.frontiers.map { it.run })
            assertFalse(f.configs[2].demand!!.hasStaticCompletion)
            assertEquals(3, report.end.run)
            assertEquals(EndReason.POLICY, report.end.reason)
            assertTrue(driver.frontiers.last().demandEdges.isNotEmpty(), "Intrinsic MAY still requires terminal refinement")
        }
    }
}
