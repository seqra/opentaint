package org.opentaint.dataflow.jvm.bidi

import org.opentaint.dataflow.ap.ifds.AccessPathBase
import org.opentaint.dataflow.ap.ifds.TaintMarkAccessor
import org.opentaint.dataflow.ap.ifds.access.InitialFactAp
import org.opentaint.dataflow.ap.ifds.access.FactAp
import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.interp.*
import org.opentaint.dataflow.configuration.CommonCondition
import org.opentaint.dataflow.configuration.jvm.*
import org.opentaint.dataflow.configuration.jvm.serialized.UserDefinedRuleInfo
import org.opentaint.dataflow.jvm.BasicTestUtils
import org.opentaint.dataflow.jvm.ap.ifds.taint.TaintRulesProvider
import org.opentaint.dataflow.jvm.ap.ifds.taint.forBidirectionalCore
import org.opentaint.dataflow.jvm.bidi.fixtures.JIRRuleTestFixtures
import org.opentaint.dataflow.jvm.bidi.fixtures.NoTaintRules
import org.opentaint.dataflow.jvm.bidi.fixtures.jvmTestDeclarations
import org.opentaint.dataflow.jvm.bidi.interp.EffectiveBidiRulesProvider
import org.opentaint.dataflow.util.Cancellation
import org.opentaint.dataflow.taint.PositionAccess
import org.opentaint.dataflow.taint.RuleConditionRewriter.ExprOrConstant
import org.opentaint.dataflow.taint.TaintMarkAwareConditionExpr.ContainsMarkLiteral
import org.opentaint.ir.api.common.CommonMethod
import org.opentaint.ir.api.common.cfg.CommonInst
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue
import org.opentaint.dataflow.configuration.jvm.TaintMark as RuleMark

class EffectiveBidiRulesProviderTest : BasicTestUtils() {
    @Test fun `every sink role keeps its full condition and ignores end actions in both directions`(): Unit {
        val fixture = JIRRuleTestFixtures(cp)
        val method = fixture.method("plain")
        val node = method.instList.first()
        val condition: Condition = CommonCondition.Atom(ContainsMark(Argument(0), RuleMark("ACTIVE")))
        val invalid = PositionWithAccess(ClassStatic("sample.bidi.BidiRuleSample"), PositionAccessor.ElementAccessor)
        val call = fixture.sink(listOf(AssignMark(RuleMark("END_ONLY"), ActionPosition.Exact(invalid))), condition)
        val entry = TaintMethodEntrySink(method, condition, call.trackFactsReachAnalysisEnd,
            "entry", call.meta, null)
        val exit = TaintMethodExitSink(method, condition, call.trackFactsReachAnalysisEnd,
            "exit", call.meta, null)
        val provider = object : TaintRulesProvider by NoTaintRules {
            override fun sinkRulesForMethod(method: CommonMethod, statement: CommonInst, fact: FactAp?, allRelevant: Boolean) = listOf(call)
            override fun sinkRulesForMethodEntry(method: CommonMethod, statement: CommonInst, fact: FactAp?, allRelevant: Boolean) = listOf(entry)
            override fun sinkRulesForMethodExit(method: CommonMethod, statement: CommonInst, fact: FactAp?, initialFacts: Set<InitialFactAp>?, allRelevant: Boolean) = listOf(exit)
        }
        val selected = EffectiveBidiRulesProvider(provider)
        val forms = fixture.forms(selected)
        val expr = ExprOrConstant(ContainsMarkLiteral(PositionAccess.Simple(AccessPathBase.Argument(0)),
            TaintMarkAccessor("ACTIVE"), false))
        val kinds = listOf(RuleKind.CALL_SINK, RuleKind.ENTRY_SINK, RuleKind.EXIT_SINK)
        for (all in listOf(false, true)) {
            val rules: List<TaintConfigurationSink> = listOf(selected.sinkRulesForMethod(method, node, null, all).single(),
                selected.sinkRulesForMethodEntry(method, node, null, all).single(),
                selected.sinkRulesForMethodExit(method, node, null, null, all).single())
            for ((rule, kind) in rules.zip(kinds)) {
                assertTrue(rule.trackFactsReachAnalysisEnd.isEmpty())
                assertSame(condition, rule.condition)
                assertTrue(forms.valid(rule))
                val occurrence = RuleOccurrenceId(FormKey(FormOwner(), method, null, node), kind, 0)
                val sinks = forms.sinks(rule, expr, occurrence)
                val statement = RuleStatement(StatementSummary.EMPTY, sinks)
                for (direction in listOf(statement, statement.reversed())) {
                    assertEquals(listOf("ACTIVE"), direction.sinks.single().seedPatterns().map {
                        fixture.manager.marks.name((it.fact.mark as MarkSlot.Concrete).mark)
                    })
                    assertEquals(occurrence, direction.sinks.single().occurrenceId)
                }
            }
        }
        assertTrue(listOf<TaintConfigurationSink>(call, entry, exit).all { it.trackFactsReachAnalysisEnd.isNotEmpty() })
    }

    @Test fun `ignored invalid end action remains declared but does not execute`(): Unit {
        val fixture = JIRRuleTestFixtures(cp)
        val method = fixture.method("plain")
        val node = method.instList.first()
        val info = object : UserDefinedRuleInfo {
            override val relevantTaintMarks = setOf("ACTIVE", "END_ONLY")
        }
        val invalidPosition = PositionWithAccess(ClassStatic("sample.bidi.BidiRuleSample"), PositionAccessor.ElementAccessor)
        val rule = fixture.sink(listOf(AssignMark(RuleMark("END_ONLY"), ActionPosition.Exact(invalidPosition))),
            CommonCondition.Atom(ContainsMark(Argument(0), RuleMark("ACTIVE")))).copy(info = info)
        val provider = object : TaintRulesProvider by NoTaintRules {
            override val markOwners = mapOf("ACTIVE" to "outer", "END_ONLY" to "outer")
            override fun sinkRulesForMethod(method: CommonMethod, statement: CommonInst, fact: FactAp?, allRelevant: Boolean) =
                listOf(rule)
        }
        val marks = MarkTable(jvmTestDeclarations(owners = mapOf("ACTIVE" to MarkGroupKey.Rule("outer"), "END_ONLY" to MarkGroupKey.Rule("outer"))))
        assertSame(provider, provider.forBidirectionalCore(), "A delegated provider retains overridden roles")
        val selected = EffectiveBidiRulesProvider(provider.forBidirectionalCore())
        val owned = selected.sinkRulesForMethod(method, node, null, false).single()
        assertTrue(owned.trackFactsReachAnalysisEnd.isEmpty())
        assertSame(info, owned.info)
        assertTrue(rule.trackFactsReachAnalysisEnd.isNotEmpty())
        val active = marks.mark("ACTIVE")
        assertEquals(marks.groupOf(active), marks.groupOf(marks.full("END_ONLY")))
        assertTrue(fixture.forms(selected).valid(owned))
    }
}
