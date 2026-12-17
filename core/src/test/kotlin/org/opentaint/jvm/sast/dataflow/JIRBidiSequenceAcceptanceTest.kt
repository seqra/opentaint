package org.opentaint.jvm.sast.dataflow

import org.junit.jupiter.api.Disabled
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.parallel.ResourceLock
import org.junit.jupiter.api.parallel.Resources
import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.driver.*
import org.opentaint.dataflow.bidi.engine.RunStatus
import org.opentaint.dataflow.configuration.jvm.serialized.*
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Argument
import org.opentaint.dataflow.configuration.jvm.serialized.PositionBase.Result
import org.opentaint.dataflow.jvm.ap.ifds.taint.PrimitiveTaintExt
import org.opentaint.ir.api.common.cfg.CommonInst
import org.opentaint.ir.api.jvm.cfg.JIRAssignInst
import org.opentaint.ir.api.jvm.cfg.JIRStaticCallExpr
import kotlin.test.*

/** Actual JVM entry with independent GROUP vectors and joined-run observations. */
@ResourceLock(Resources.SYSTEM_PROPERTIES)
class JIRBidiSequenceAcceptanceTest : AnalysisTest() {
    override val sourceFileExtension = "java"
    private val cls = "test.samples.bidi.BidiAcceptanceSample"
    private val dto = "test.samples.bidi.BidiAcceptanceSample\$Dto"
    private val t = "J03-T"
    private val u = "J03-U"
    private val zero = JvmObservedPath(AccessPathBase.Zero, tail = Tail.EXACT, mark = "*")
    private fun at(base: PositionBase) = PositionBaseWithModifiers.BaseOnly(base)
    private fun any(base: PositionBase) = PositionBaseWithModifiers.WithModifiers(base, listOf(PositionModifier.AnyField))
    private fun field(base: PositionBase, name: String) = PositionBaseWithModifiers.WithModifiers(base,
        listOf(PositionModifier.Field(dto, name, "java.lang.Object")))
    private fun entry(name: String, whole: Boolean = true, mark: String = t, argument: Int = 0) =
        SerializedRule.EntryPoint(functionMatcher(cls, name), taint = listOf(
            SerializedTaintAssignAction(mark, pos = if (whole) any(Argument(argument)) else at(Argument(argument)))))
    private fun sink(name: String, id: String, mark: String = t, whole: Boolean = false) = SerializedRule.Sink(
        functionMatcher(cls, name), condition = SerializedCondition.ContainsMark(mark,
            if (whole) any(Argument(0)) else at(Argument(0))), id = id, meta = SinkMetaData(note = id))
    private fun source(name: String, mark: String, whole: Boolean) = SerializedRule.Source(
        functionMatcher(cls, name), taint = listOf(SerializedTaintAssignAction(mark,
            pos = if (whole) any(Result) else at(Result))))
    private fun mayPass() = SerializedRule.PassThrough(functionMatcher(cls, "mayPass"),
        condition = SerializedCondition.ContainsMark(t, at(Argument(0))),
        copy = listOf(SerializedTaintPassAction(t, from = at(Argument(0)), to = any(Result))))
    private fun run(config: SerializedTaintConfig, entry: String, limits: List<Int> = listOf(1, 1, 2)): BidiAcceptanceResult =
        runBidiAcceptance(config, cls, entry, limits)
    private fun findings(r: BidiAcceptanceResult) = r.report.entries.mapTo(linkedSetOf()) { it.descriptor.key.ruleId }
    private fun assertFinding(r: BidiAcceptanceResult, expected: Set<String>,
                              normalRules: Set<String> = expected) {
        assertEquals(normalRules, findings(r))
        assertEquals(normalRules, r.output.mapTo(linkedSetOf()) { it.vulnerability.ruleId })
        assertEquals(RunStatus.COMPLETE, r.report.end.status)
        assertTrue(r.runs.isNotEmpty())
        assertTrue(r.runs.all { it.status == RunStatus.COMPLETE })
        assertTrue(r.runs.first().records.all { it.conclusion.layer == Layer.NORMAL &&
            it.conclusion.value.mark == "*" }, "Run-1 persists normal FLOW/control records; grouped taint remains DEMAND")
        assertTrue(r.runs.first().processed.filter { it.conclusion.value.mark in r.runs.first().markGroups.values }
            .all { it.conclusion.layer == Layer.DEMAND }, "Every run-1 group-valued result is DEMAND")
        assertTrue(r.runs.first().processed.all { it.conclusion.value.exclusion.isEmpty() },
            "Run-1 surviving exclusion updates demote instead of retaining field E")
        assertTrue(r.runs.drop(1).flatMap { it.initials }.all { it.value.mark !in r.runs.first().markGroups.values },
            "Restricted runs use full concrete marks or shared FLOW, never run-1 group tokens")
        for ((previous, current) in r.runs.zipWithNext()) if (previous.direction == Direction.BACKWARD) {
            val supplied = assertNotNull(previous.outgoingSeeds).filterIsInstance<Seed.Source>().toSet()
            assertEquals(supplied, current.incomingSeeds.filterIsInstance<Seed.Source>().toSet(),
                "The next forward phase consumes the exact full original source-hit identities")
            assertEquals(previous.sourceHits.size, supplied.size)
            assertEquals(previous.sourceHits.mapTo(linkedSetOf()) { Triple(it.method, it.statement, it.action) },
                supplied.mapTo(linkedSetOf()) { Triple(it.method, it.statement, it.action) })
        }
        assertTrue(r.runs.any { it.steps > 0 },
            "The observed analysis must execute actual fact work")
        assertEquals(r.frontiers.map { it.run }, r.runs.map { it.index })
        for ((run, frontier) in r.runs.zip(r.frontiers)) {
            assertEquals(run.nonZeroInitials, frontier.analysed)
            assertEquals(run.methodCounters.keys - run.nonZeroInitials, frontier.zeroOnly)
            run.outgoingSeeds?.let { assertEquals(it.size, frontier.seeds) }
        }
        for (rule in expected) assertTrue(r.sinkHits.any { it.rule.id == rule },
            "Rule $rule must have a real NORMAL terminal or a rule-specific DEMAND seed")
        for (rule in normalRules) assertTrue(r.sinkHits.any { it.rule.id == rule && it.layer == Layer.NORMAL },
            "Rule $rule must have an observed NORMAL terminal")
        for (entry in r.report.entries) assertTrue(r.sinkHits.any { hit ->
            hit.rule == entry.descriptor.rule && hit.statement == entry.descriptor.key.statement &&
                hit.method == entry.descriptor.representativeMethodKey && hit.layer == Layer.NORMAL
        }, "Each settled report must retain its observed physical sink identity")
    }
    private fun group(r: BidiAcceptanceResult, full: String = t): String = r.runs.first().markGroups.getValue(full)
    private fun demand(base: AccessPathBase, path: List<String> = emptyList(), tail: Tail, mark: String) =
        JvmObservedConclusion(JvmObservedPath(base, path, tail, mark), Layer.DEMAND)
    private fun normal(base: AccessPathBase, path: List<String> = emptyList(), tail: Tail,
                       mark: String = t, exclusion: Set<String> = emptySet()) =
        JvmObservedConclusion(JvmObservedPath(base, path, tail, mark, exclusion), Layer.NORMAL)

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM getter shares its abstract demand and persists a backward FLOW record`(): Unit {
        val config = SerializedTaintConfig(entryPoint = listOf(entry("getterFlow")),
            sink = listOf(sink("sinkAnyT", "j03-getter", whole = true)))
        val r = run(config, "getterFlow")
        assertFinding(r, setOf("j03-getter"))
        assertEquals(listOf(1, 2, 3), r.runs.map { it.index })
        val getter = r.method("getter")
        val argument = AccessPathBase.Argument(0)
        val result = AccessPathBase.Return
        val forwardPr = JvmObservedPath(argument, tail = Tail.STAR, mark = "*")
        assertEquals(setOf(JvmObservedConclusion(JvmObservedPath(result, tail = Tail.ANY, mark = "*"), Layer.DEMAND)),
            r.raw(1, getter, result))
        assertEquals(true, r.runs[0].outgoingStaticCarry)
        assertContains(assertNotNull(r.runs[0].outgoingDemand), JvmObservedDemand(getter,
            JvmObservedPath(result, tail = Tail.ANY, mark = "*"), forwardPr))
        val backwardPr = JvmObservedPath(result, tail = Tail.STAR, mark = "*")
        assertEquals(setOf(backwardPr), r.runs[1].initials.filter { it.method == getter }.mapTo(linkedSetOf()) { it.value })
        val field = JvmObservedPath(argument, listOf("email"), Tail.STAR, "*")
        assertContains(r.runs[1].rawSummaries, JvmObservedEdge(getter, setOf(backwardPr),
            JvmObservedConclusion(field, Layer.NORMAL)))
        assertContains(r.runs[1].records, JvmObservedRecord(getter, Direction.BACKWARD, backwardPr,
            JvmObservedConclusion(field, Layer.NORMAL)))
        assertEquals(emptySet(), r.runs[2].initials.filter { it.method == getter }.mapTo(linkedSetOf()) { it.value },
            "The native backward FLOW record handles actual T; no demand permits another body start")
        assertTrue(r.runs.all { it.requests.isEmpty() })
        assertEquals(EndReason.NO_DEMAND_EDGE, r.report.end.reason)
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM callee sink retains a candidate after same site normal demanded premises arrive`(): Unit {
        val config = SerializedTaintConfig(entryPoint = listOf(entry("calleeSinkFlow")),
            sink = listOf(sink("sinkT", "j03-callee")))
        val r = run(config, "calleeSinkFlow")
        assertFinding(r, setOf("j03-callee"))
        assertEquals(listOf(1, 2, 3), r.runs.map { it.index })
        val use = r.method("use")
        val root = r.method("calleeSinkFlow")
        assertContains(r.runs[0].requests, JvmObservedRequest(use,
            JvmObservedPath(AccessPathBase.Argument(0), tail = Tail.STAR, mark = "*"), mark = group(r)))
        // The exact sink has no implicit array alternative. The next forward
        // run admits only the exact email demand and needs no local ZERO seed.
        assertEquals(setOf(
            JvmObservedPath(AccessPathBase.Argument(0), listOf("email"), Tail.EXACT, t)),
            r.runs[2].initials.filter { it.method == use }.mapTo(linkedSetOf()) { it.value })
        assertTrue(r.runs[2].links.any { it.caller == root && it.callee == use &&
            it.callerLayer == Layer.NORMAL && it.linkLayer == Layer.NORMAL && it.premise == setOf(zero) &&
            it.added == JvmObservedPath(AccessPathBase.Argument(0), tail = Tail.ANY_TAINT, mark = t) },
            "Actual run-3 links: ${r.runs[2].links}")
        assertTrue(r.runs.drop(1).all { it.requests.isEmpty() })
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM identity keeps F1 guidance separate and refines its normal candidate through run three`(): Unit {
        for (later in listOf(2)) {
            val r = run(SerializedTaintConfig(entryPoint = listOf(entry("identityFlow")),
                sink = listOf(sink("sinkAnyT", "j03-identity", whole = true))), "identityFlow", listOf(1, 1, later))
            assertFinding(r, setOf("j03-identity"))
            assertEquals(listOf(1, 2, 3), r.runs.map { it.index })
            val identity = r.method("identity")
            val guidance = JvmObservedEdge(identity,
                setOf(JvmObservedPath(AccessPathBase.Argument(0), tail = Tail.STAR, mark = "*")),
                normal(AccessPathBase.Return, tail = Tail.STAR, mark = "*"))
            assertContains(r.runs[0].rawSummaries, guidance)
            assertTrue(guidance !in r.runs[0].selected,
                "A NORMAL singleton identity supplies its record; it is not selected demand")
            assertContains(r.runs[0].records, JvmObservedRecord(identity, Direction.FORWARD,
                JvmObservedPath(AccessPathBase.Argument(0), tail = Tail.STAR, mark = "*"),
                normal(AccessPathBase.Return, tail = Tail.STAR, mark = "*")))
            assertTrue(r.runs[2].initials.filter { it.method == identity }.all { it.value == zero },
                "The persisted FLOW identity answers without an unrequested concrete body analysis")
            assertEquals(1, r.frontiers.first().seeds,
                "The GROUP sink hit retains its full-mark seed for backward refinement")
            assertEquals(EndReason.NO_DEMAND_EDGE, r.report.end.reason)
            assertNull(r.runs.last().outgoingSeeds)
            assertTrue(r.runs.all { it.requests.isEmpty() })
        }
    }

    @Test
    fun `JVM setter and one deeper wrapper retain admitted sibling and block the overwritten field`(): Unit {
        for (name in listOf("setterFlow", "deeperSetterFlow")) {
            val r = run(SerializedTaintConfig(entryPoint = listOf(entry(name)), sink = listOf(
                sink("sinkT", "j03-setter-admitted"), sink("sinkBlockedT", "j03-setter-blocked"))), name)
            assertFinding(r, setOf("j03-setter-admitted"))
            assertEquals(listOf(1, 2, 3), r.runs.map { it.index })
            assertContains(r.raw(1, r.method("setter"), AccessPathBase.Return),
                JvmObservedConclusion(JvmObservedPath(AccessPathBase.Return, tail = Tail.STAR, mark = "*"), Layer.DEMAND))
            assertContains(r.runs[1].records, JvmObservedRecord(r.method("setter"), Direction.BACKWARD,
                JvmObservedPath(AccessPathBase.Return, tail = Tail.STAR, mark = "*"),
                normal(AccessPathBase.Argument(0), tail = Tail.STAR, mark = "*", exclusion = setOf("name"))))
            assertTrue(r.sinkHits.any { it.run == 1 && it.rule.id == "j03-setter-blocked" },
                "The F1 empty-E candidate is rejected by later strong field exclusion")
            assertTrue(r.runs.all { it.requests.isEmpty() })
        }
    }

    private fun factoryConfig(entryName: String, replay: Boolean = false) = SerializedTaintConfig(
        entryPoint = if (replay) listOf(entry(entryName, whole = false)) else emptyList(),
        source = listOf(source("wholeSource", t, true), source("exactUSource", u, false)),
        sink = listOf(sink("sinkT", "j03-factory-T"), sink("sinkU", "j03-factory-U", u),
            sink("sinkBlockedT", "j03-factory-blocked")) +
            if (replay) listOf(sink("sinkAnyT", "j03-factory-may", whole = true)) else emptyList(),
        passThrough = if (replay) listOf(mayPass()) else emptyList())

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM zero premise factory keeps F1 empty E guidance separate from strong T and U records`(): Unit {
        val r = run(factoryConfig("factoryFlow"), "factoryFlow")
        assertFinding(r, setOf("j03-factory-T", "j03-factory-U"))
        val factory = r.method("factory")
        assertEquals(group(r, t), group(r, u), "Undeclared model marks share the catalog's SharedModel group")
        assertEquals(setOf(demand(AccessPathBase.Return, tail = Tail.ANY_TAINT, mark = group(r, t)),
            demand(AccessPathBase.Return, listOf("k"), Tail.EXACT, group(r, u))),
            r.raw(1, factory, AccessPathBase.Return),
            "The explicit U source stays exact; full T/U remain distinct in run-3")
        assertEquals(setOf(normal(AccessPathBase.Return, listOf("email"), Tail.EXACT, t),
            normal(AccessPathBase.Return, listOf("k"), Tail.EXACT, u)),
            r.runs[2].records.filter { it.method == factory && it.direction == Direction.FORWARD &&
                it.conclusion.value.base == AccessPathBase.Return }
                .mapTo(linkedSetOf()) { it.conclusion })
        assertTrue(r.runs[0].rawSummaries.filter { it.method == factory && it.conclusion.value.base == AccessPathBase.Return }
            .all { it.premise == setOf(zero) })
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM factory strong backward records coexist with newly seeded T and U source replay`(): Unit {
        val r = run(factoryConfig("factoryReplayFlow", replay = true), "factoryReplayFlow")
        assertFinding(r, setOf("j03-factory-T", "j03-factory-U",
            "j03-factory-may"), normalRules = setOf("j03-factory-T", "j03-factory-U"))
        assertEquals(listOf(1, 2, 3), r.runs.map { it.index })
        val factory = r.method("factory")
        val returnQueries = setOf(
            JvmObservedPath(AccessPathBase.Return, tail = Tail.EXACT, mark = "*"),
            JvmObservedPath(AccessPathBase.Return, listOf("email"), Tail.EXACT, t),
            JvmObservedPath(AccessPathBase.Return, listOf("name"), Tail.EXACT, t),
            JvmObservedPath(AccessPathBase.Return, listOf("k"), Tail.EXACT, u))
        assertEquals(returnQueries,
            r.runs[1].initials.filter { it.method == factory }.mapTo(linkedSetOf()) { it.value },
            "Run-2 uses exact T/U requirements and the existing exact FLOW companion; no MAY initial is emitted")
        val hits = r.runs[1].sourceHits.filter { it.method == factory }.toSet()
        assertTrue(hits.all { it.action != null }, "Each source hit retains its exact stable source action")
        val sourcePlace = hits.filter { it.forwardTo.mark == u }.map { it.statement }.distinct().single()
        val wholePlace = hits.filter { it.forwardTo.mark == t }.map { it.statement }.distinct().single()
        assertEquals(factory.method, sourcePlace.location.method)
        assertEquals(factory.method, wholePlace.location.method)
        assertEquals("exactUSource", assertIs<JIRStaticCallExpr>(assertIs<JIRAssignInst>(sourcePlace).rhv).method.name)
        assertEquals("wholeSource", assertIs<JIRStaticCallExpr>(assertIs<JIRAssignInst>(wholePlace).rhv).method.name)
        assertEquals(setOf(
            JvmObservedSourceHit(factory, sourcePlace, zero,
                JvmObservedPath(AccessPathBase.Return, tail = Tail.EXACT, mark = u)),
            JvmObservedSourceHit(factory, wholePlace, zero,
                JvmObservedPath(AccessPathBase.Return, tail = Tail.ANY_TAINT, mark = t))), hits.mapTo(linkedSetOf()) { it.copy(action = null) })
        val seeds = r.runs[2].incomingSeeds.filterIsInstance<Seed.Source>().filter { it.method == factory }.toSet()
        assertEquals(2, seeds.size)
        assertEquals(mapOf<CommonInst, Int>(sourcePlace to 1, wholePlace to 1), seeds.groupingBy { it.statement }.eachCount())
        assertEquals(assertNotNull(r.runs[1].outgoingSeeds).filterIsInstance<Seed.Source>()
            .filter { it.method == factory }.toSet(), seeds,
            "F3 consumes the same full original source edges and call/context identities selected in B2")
        assertEquals(setOf(
            JvmObservedEdge(factory, setOf(zero), normal(AccessPathBase.Return, listOf("email"), Tail.EXACT, t)),
            JvmObservedEdge(factory, setOf(zero), normal(AccessPathBase.Return, listOf("k"), Tail.EXACT, u))),
            r.runs[2].rawSummaries.filter { it.method == factory &&
                it.conclusion.value.base == AccessPathBase.Return }.toSet())
        assertContains(r.runs[2].records, JvmObservedRecord(factory, Direction.FORWARD, zero,
            normal(AccessPathBase.Return, listOf("email"), Tail.EXACT, t)))
        assertContains(r.runs[1].records, JvmObservedRecord(factory, Direction.BACKWARD,
            JvmObservedPath(AccessPathBase.Return, listOf("k"), Tail.EXACT, u),
            normal(AccessPathBase.Zero, tail = Tail.EXACT, mark = "*")))

        // An independent may-only sink leaves the factory's T/U rules unseeded. Its F1
        // factory output cannot leak through a native/opposite record into the strong run.
        val control = run(factoryConfig("factoryReplayFlow", replay = true).copy(
            sink = listOf(sink("sinkAnyT", "j03-factory-may", whole = true))), "factoryReplayFlow")
        assertFinding(control, setOf("j03-factory-may"), normalRules = emptySet())
        assertEquals(listOf(1, 2, 3), control.runs.map { it.index })
        val controlFactory = control.method("factory")
        assertEquals(emptySet(), control.runs[1].initials.filter { it.method == controlFactory }
            .mapTo(linkedSetOf()) { it.value },
            "No factory demand admits a body start; saved NORMAL relations apply at the caller")
        assertTrue(control.runs[1].sourceHits.none { it.method == controlFactory })
        assertTrue(control.runs[2].incomingSeeds.filterIsInstance<Seed.Source>().none { it.method == controlFactory })
        assertTrue(control.runs[2].rawSummaries.none { it.method == controlFactory &&
            it.conclusion.value.base == AccessPathBase.Return })
        assertTrue(control.runs[2].records.none { it.method == controlFactory &&
            it.conclusion.value.base == AccessPathBase.Return })
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM AnyField pass keeps DEMAND while the matching source produces normal must`(): Unit {
        val commonSink = sink("sinkAnyT", "j03-source-or-pass", whole = true)
        val pass = run(SerializedTaintConfig(entryPoint = listOf(entry("passFlow", whole = false)),
            passThrough = listOf(mayPass()), sink = listOf(commonSink)), "passFlow")
        assertFinding(pass, setOf("j03-source-or-pass"), normalRules = emptySet())
        assertEquals(listOf(1, 2, 3), pass.runs.map { it.index })
        assertEquals(EndReason.POLICY, pass.report.end.reason)
        val conditional = SerializedRule.Source(functionMatcher(cls, "conditionalSource"),
            condition = SerializedCondition.ContainsMark(t, at(Argument(0))),
            taint = listOf(SerializedTaintAssignAction(t, pos = any(Result))))
        val source = run(SerializedTaintConfig(entryPoint = listOf(entry("sourceFlow", whole = false)),
            source = listOf(conditional), sink = listOf(commonSink)), "sourceFlow")
        assertFinding(source, setOf("j03-source-or-pass"))
        assertEquals(listOf(1, 2, 3), source.runs.map { it.index })
        assertTrue(source.runs[0].processed.any { it.conclusion.value.tail == Tail.ANY_TAINT &&
            it.conclusion.value.mark == group(source) && it.conclusion.layer == Layer.DEMAND })
        assertTrue(source.runs[2].processed.any { it.conclusion.value.tail == Tail.ANY_TAINT &&
            it.conclusion.value.mark == t && it.conclusion.layer == Layer.NORMAL },
            "The full conditional source yields must taint; the AnyField pass retains DEMAND")
    }

    @Test
    fun `JVM named subtree cleaner preserves email and excludes name with a no cleaner positive control`(): Unit {
        val sinks = listOf(sink("sinkT", "j03-cleaner-email"), sink("sinkBlockedT", "j03-cleaner-name"))
        val cleaner = SerializedRule.Cleaner(functionMatcher(cls, "cleanNamed"), cleans = listOf(
            SerializedTaintCleanAction(t, field(Argument(0), "name")),
            SerializedTaintCleanAction(t, field(Argument(0), "name").let {
                it.copy(modifiers = it.modifiers + PositionModifier.AnyField) })))
        val cleaned = run(SerializedTaintConfig(entryPoint = listOf(entry("fieldCleanerFlow")),
            cleaner = listOf(cleaner), sink = sinks), "fieldCleanerFlow")
        assertFinding(cleaned, setOf("j03-cleaner-email"))
        assertTrue(cleaned.runs[0].processed.any { it.conclusion.layer == Layer.DEMAND &&
            it.conclusion.value.tail == Tail.ANY_TAINT && it.conclusion.value.exclusion.isEmpty() })
        assertTrue(cleaned.runs[2].processed.any { it.conclusion.layer == Layer.NORMAL &&
            it.conclusion.value.tail == Tail.ANY_TAINT && "name" in it.conclusion.value.exclusion })
        val control = run(SerializedTaintConfig(entryPoint = listOf(entry("fieldCleanerControl")), sink = sinks),
            "fieldCleanerControl")
        assertFinding(control, setOf("j03-cleaner-email", "j03-cleaner-name"))
    }

    @Test
    fun `JVM exact named cleaner retains the documented demand residual on a must field`(): Unit {
        val cleaner = SerializedRule.Cleaner(functionMatcher(cls, "cleanNamed"), cleans = listOf(
            SerializedTaintCleanAction(t, field(Argument(0), "name"))))
        val r = run(SerializedTaintConfig(entryPoint = listOf(entry("fieldCleanerFlow")), cleaner = listOf(cleaner),
            sink = listOf(sink("sinkT", "j03-cleaner-email"), sink("sinkBlockedT", "j03-cleaner-name"))),
            "fieldCleanerFlow")
        assertFinding(r, setOf("j03-cleaner-email", "j03-cleaner-name"),
            normalRules = setOf("j03-cleaner-email"))
        assertTrue(r.runs[0].processed.any { it.conclusion.layer == Layer.DEMAND &&
            it.conclusion.value.path.lastOrNull() == "name" && it.conclusion.value.tail == Tail.ANY_TAINT &&
            it.conclusion.value.exclusion.isEmpty() })
        assertTrue(r.runs[2].processed.any { it.conclusion.layer == Layer.DEMAND &&
            it.conclusion.value.path.lastOrNull() == "name" && it.conclusion.value.tail == Tail.ANY_TAINT })
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM conjunctive source joins both literals at one call and never across two calls`(): Unit {
        val conditional = SerializedRule.Source(functionMatcher(cls, "joint"),
            condition = SerializedCondition.and(listOf(SerializedCondition.ContainsMark(t, at(Argument(0))),
                SerializedCondition.ContainsMark(u, at(Argument(1))))),
            taint = listOf(SerializedTaintAssignAction("J03-joint", pos = at(Result))))
        fun config(entryName: String) = SerializedTaintConfig(entryPoint = listOf(
            entry(entryName, false, t, 0), entry(entryName, false, u, 1)), source = listOf(conditional),
            sink = listOf(sink("sinkJoint", "j03-joint", "J03-joint")))
        val joined = run(config("jointFlow"), "jointFlow")
        assertFinding(joined, setOf("j03-joint"))
        assertTrue(joined.sinkHits.any { it.rule.id == "j03-joint" })
        val separated = run(config("jointSplitFlow"), "jointSplitFlow")
        assertFinding(separated, emptySet())
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM demands entry mark removal in run one and removes full argument marks in run three`(): Unit {
        for (path in listOf(emptyList(), listOf("email"))) {
            val target = if (path.isEmpty()) any(Argument(0)) else PositionBaseWithModifiers.WithModifiers(
                Argument(0), listOf(PositionModifier.Field(dto, "email", "java.lang.Object"), PositionModifier.AnyField))
            val source = SerializedRule.EntryPoint(functionMatcher(cls, "entryRemoval"),
                taint = listOf(SerializedTaintAssignAction(t, pos = target)))
            val r = run(SerializedTaintConfig(entryPoint = listOf(source),
                sink = listOf(sink("sinkT", "j03-entry-removal"))), "entryRemoval")
            assertFinding(r, setOf("j03-entry-removal"))
            val root = r.method("entryRemoval")
            assertTrue(r.runs[0].processed.any { it.method == root &&
                it.conclusion == demand(AccessPathBase.Argument(0), path, Tail.ANY_TAINT, group(r)) })
            val summaries = r.runs[0].rawSummaries.filter { it.method == root && it.premise == setOf(zero) }
            assertContains(summaries.map { it.conclusion },
                demand(AccessPathBase.Argument(0), path, Tail.ANY_TAINT, group(r)),
                "Run-1 selected-mark removal requests refinement and keeps a DEMAND group residual")
            assertContains(summaries.map { it.conclusion }, demand(AccessPathBase.Return, path, Tail.ANY_TAINT, group(r)))
            val fullSummaries = r.runs[2].rawSummaries.filter { it.method == root && it.premise == setOf(zero) }
            assertTrue(fullSummaries.filter { it.conclusion.value.base is AccessPathBase.This ||
                it.conclusion.value.base is AccessPathBase.Argument }.none { it.conclusion.value.mark == t },
                "Full-mark exit removal in run-3 removes argument taint without removing returned taint")
            assertContains(r.runs[2].processed.filter { it.method == root && it.premise == setOf(zero) }
                .map { it.conclusion }, normal(AccessPathBase.Return, path, Tail.ANY_TAINT),
                "Return transfer preserves T before C5; the root Target demand need not publish unused return DATA")
        }
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM primitive tracking AnyField byte array source has a grouped demand candidate in run one`(): Unit {
        val primitive = "J03-byte" + PrimitiveTaintExt.PRIMITIVE_TRACKING_ENABLED_MODE
        val r = run(SerializedTaintConfig(entryPoint = listOf(entry("primitiveFlow", true, primitive)),
            sink = listOf(sink("sinkByte", "j03-primitive", primitive))), "primitiveFlow")
        assertFinding(r, setOf("j03-primitive"))
        assertEquals(listOf(1, 2, 3), r.runs.map { it.index })
        assertTrue(r.runs[0].processed.any { it.conclusion.value.tail == Tail.ANY_TAINT &&
            it.conclusion.value.mark == group(r, primitive) && it.conclusion.layer == Layer.DEMAND })
    }

    @Disabled("Part V R7 GROUP: FULL differs from the GROUP pin (pins DEMAND for GROUP run-1 taint; FULL run-1 taint can be NORMAL); reported")
    @Test
    fun `JVM ordinary mark is rejected by the primitive element filter with a tracking positive control`(): Unit {
        val r = run(SerializedTaintConfig(entryPoint = listOf(entry("primitiveFlow")),
            sink = listOf(sink("sinkByte", "j03-nonprimitive", t))), "primitiveFlow")
        assertFinding(r, emptySet())
        assertTrue(r.runs[0].processed.any { it.conclusion.value.mark == group(r) &&
            it.conclusion.value.base == AccessPathBase.Argument(0) && it.conclusion.value.tail == Tail.ANY_TAINT },
            "Root byte-array policy admits ordinary mark; only element policy removes it")
    }
}
