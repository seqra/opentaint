package org.opentaint.dataflow.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.*
import org.opentaint.dataflow.bidi.fixtures.MethodAnalysisFixtures
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.bidi.driver.ReportBuilder
import org.opentaint.dataflow.bidi.driver.AnalysisEnd
import org.opentaint.dataflow.bidi.driver.EndReason
import org.opentaint.dataflow.bidi.driver.SeedIndex
import org.opentaint.dataflow.configuration.CommonTaintConfigurationSink
import org.opentaint.dataflow.configuration.CommonTaintConfigurationSinkMeta
import org.opentaint.dataflow.bidi.store.DemandStore
import kotlin.test.Test
import kotlin.test.assertEquals

class TreeInvariantCallTest {
    private enum class Offer { ROOT, SUFFIX, WHOLE }

    @Test
    fun `only the admitted root returns and no exact field sink is confirmed`() {
        val layouts = listOf(
            listOf(Offer.ROOT, Offer.SUFFIX),
            listOf(Offer.SUFFIX, Offer.ROOT),
            listOf(Offer.WHOLE),
            listOf(Offer.ROOT, Offer.WHOLE),
            listOf(Offer.SUFFIX, Offer.WHOLE),
            listOf(Offer.WHOLE, Offer.WHOLE)
        )
        for (layout in layouts) for (publishFirst in listOf(false, true)) for (drainEach in listOf(false, true)) {
            checkCall(layout, publishFirst, drainEach, report = false)
            checkCall(layout, publishFirst, drainEach, report = true)
        }
    }

    private fun checkCall(layout: List<Offer>, publishFirst: Boolean, drainEach: Boolean, report: Boolean) {
        MethodAnalysisFixtures().use { f ->
            val label = "$layout, publishFirst=$publishFirst, drainEach=$drainEach"
            val x = AccessPathBase.Argument(0)
            val ret = AccessPathBase.Return
            val field = listOf(f.field("f"))
            val callerKey = f.store.key("caller")
            val entry = f.pattern(x, tail = Tail.STAR, mark = MarkSlot.STAR)
            val exit = f.pattern(ret, tail = Tail.STAR, mark = MarkSlot.STAR)
            val demand = DemandStore.Builder(f.manager).apply {
                add(f.key, DemandPattern(entry, exit))
                add(callerKey, DemandPattern(f.pattern(x, tail = Tail.ANY), f.pattern(ret, tail = Tail.ANY)))
            }.build()
            val config = RunConfig(3, 2, demand, f.records, SeedIndex.EMPTY, listOf(callerKey))
            val root = f.fact(x)
            val suffix = f.fact(x, path = field)
            val whole = f.manager.mergeAddDelta(root, suffix).first
            val exactStart = f.manager.initial(f.pattern(x, mark = MarkSlot.STAR))
            val start = AdmittedInitial(exactStart, Layer.NORMAL)
            val original = if (report) f.manager.zero else f.manager.initial(f.pattern(x))

            f.statement(1, MicroEdgeBuilder().apply { move(ret, x) }.build())
            val callee = f.core(config)
            f.submitRestricted(callee, root)
            f.drain(callee)
            assertEquals(listOf(start), callee.initials.admissions(), label)
            val live = f.publications.flatten().single { it.conclusion.base == ret }
            assertEquals(f.manager.initial(entry), live.premise, label)
            assertEquals(exit, f.ops.leaves(live.conclusion).single(), label)
            assertEquals(Layer.NORMAL, live.layer, label)

            f.call(1, CallPlan(setOf(x), listOf(CallStage.Callees(CallPoint.ADDED, CallPoint.AFTER, listOf(f.key))),
                emptyList(), CallPoint.ADDED, CallPoint.AFTER))
            if (report) {
                val rule = object : CommonTaintConfigurationSink {
                    override val id = "exact-return-field"
                    override val meta = object : CommonTaintConfigurationSinkMeta {
                        override val message = id
                        override val severity = CommonTaintConfigurationSinkMeta.Severity.Warning
                    }
                }
                val sink = SinkRule(rule, listOf(f.pattern(ret, path = field)))
                f.exitRules[f.normalExit] = ExitRules(RuleStatement(StatementSummary.EMPTY, listOf(sink)), false, emptySet())
            }
            val caller = f.core(config,
                localFactory = if (report) MethodLocalServicesFactory(::RunMethodLocalServices) else null,
                callFactory = MethodCallServicesFactory(::RunMethodCallServices), key = callerKey)
            val storage = SummaryStorage(f.key, f.manager, f.ops, ProtocolSteps.Inline)
            val deliveries = ArrayList<RunEvent.Delivery>()
            val subscriptions = SubscriptionManager(object : SubscriptionPort {
                override val config = caller.config
                override val ops = f.ops
                override val steps = ProtocolSteps.Inline
                override fun summaryStorage(key: MethodKey): SummaryStorage = storage
                override fun applier(key: MethodKey): SummaryApplier = caller
                override fun post(event: RunEvent.Delivery): Boolean {
                    deliveries += event
                    return true
                }
            })
            f.onSubscribe = subscriptions::subscribe
            f.onInitials = { event -> event.initials.forEach(callee::addInitial) }
            val callerPublications = ArrayList<Publication>()
            f.onPublish = { key, rows -> if (key == callerKey) callerPublications.addAll(rows) }
            val processed = ArrayList<Facts>()
            f.onProcess = { key, delta ->
                if (key == callerKey && delta.node == f.inst(1)) processed += delta.facts
            }
            val offered = layout.map {
                when (it) {
                    Offer.ROOT -> root
                    Offer.SUFFIX -> suffix
                    Offer.WHOLE -> whole
                }
            }

            if (publishFirst) storage.publish(listOf(live))
            for (packet in offered) {
                caller.enqueueInput(f.inst(1), original, packet)
                if (drainEach) f.drain(caller)
            }
            f.drain(caller)
            if (!publishFirst) storage.publish(listOf(live))
            assertEquals(if (publishFirst) 0 else 1, deliveries.size, label)
            for (event in deliveries) subscriptions.onDelivery(event.callee, event.publications)
            f.drain(caller)

            assertEquals(if (drainEach) offered else offered.reversed(), processed, label)
            assertEquals(processed.filter { it != suffix }.map { root }, f.subscriptions.map { it.added }, label)
            assertEquals(setOf(start), f.sentInitials.flatMap { it.initials }.toSet(), label)
            val expected = setOf(f.pattern(ret) to Layer.NORMAL)
            fun leaves(facts: Facts) = f.ops.leaves(facts).map { it to facts.layer }
            assertEquals(expected, caller.edges.edgesAt(f.inst(1), original).flatMap { leaves(it.second) }.toSet(), label)
            if (report) {
                val finished = RunResult(RunStatus.COMPLETE, listOf(caller, callee), config.index, config.direction)
                val builder = ReportBuilder()
                builder.commit(builder.prepare(config, finished, f.shared))
                val output = builder.build(AnalysisEnd(RunStatus.COMPLETE, 3, Direction.FORWARD, EndReason.POLICY))
                val confirmed = output.entries.filterNot { it.provisional }.map { it.descriptor.rule.id }
                assertEquals(emptyList(), confirmed, label)
            } else assertEquals(expected, callerPublications.filter { it.premise == original }
                .flatMap { leaves(it.conclusion).toList() }.toSet(), label)
            subscriptions.freeze()
            storage.releaseStopped()
        }
    }
}
