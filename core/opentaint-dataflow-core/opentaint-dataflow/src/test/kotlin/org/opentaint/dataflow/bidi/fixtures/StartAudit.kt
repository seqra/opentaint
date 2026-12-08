package org.opentaint.dataflow.bidi.fixtures

import org.opentaint.dataflow.bidi.ap.*
import org.opentaint.dataflow.bidi.engine.EdgeDelta
import org.opentaint.dataflow.bidi.engine.RunActor
import org.opentaint.dataflow.bidi.engine.RunnerHandlerFactory
import org.opentaint.dataflow.bidi.engine.RunnerPort
import org.junit.jupiter.api.extension.AfterEachCallback
import org.junit.jupiter.api.extension.ExtensionContext
import java.util.concurrent.ConcurrentLinkedQueue
import java.util.concurrent.atomic.AtomicLong

/**
 * T-START of the `[any]` kinds implementation proposal: the assumption A-START (no start has an `[any]` tail).
 *
 * This is a test-side check. It is not a hook in the main code. The fixture ports of the engine tests send each start
 * and each processed premise through it:
 * - [initials]: the starts that a run sends to a callee (`RunnerPort.startInitials`, the C2 starts of runs 2 and later);
 * - [premise]: the members of the premise of each processed edge delta (`RunnerPort.onProcess`). Each start of a run,
 *   also a run-1 start that a link makes, is the premise of the deltas that it processes.
 *
 * A start with an `[any]` tail throws an [AssertionError]. The engine can catch an error in a worker and give the
 * status FAILED, so the audit also keeps each violation. [StartAuditExtension] (registered for all tests of the module
 * by the JUnit extension auto-detection) fails each test that made a violation. The counter [checked] shows that the
 * check saw starts (the check is not empty).
 */
object StartAudit {
    private val count = AtomicLong()
    private val violations = ConcurrentLinkedQueue<String>()

    /** The number of starts that the audit examined in this JVM. */
    val checked: Long get() = count.get()

    /** Remove and return the violations that the audit found since the last call. */
    fun takeViolations(): List<String> = generateSequence { violations.poll() }.toList()

    fun start(where: String, method: MethodKey, initial: InitialAp) {
        count.incrementAndGet()
        if (initial.tail == Tail.ANY) {
            val message = "A-START: $where has a start with an [any] tail: ${initial.toPattern()} in $method"
            violations += message
            throw AssertionError(message)
        }
    }

    fun initials(where: String, callee: MethodKey, initials: Collection<AdmittedInitial>) {
        for (initial in initials) start(where, callee, initial.initial)
    }

    fun premise(where: String, method: MethodKey, premise: PremiseKey) {
        for (member in premise.members) start(where, method, member)
    }

    fun delta(where: String, method: MethodKey, delta: EdgeDelta) = premise(where, method, delta.premise)

    /** A port that examines the starts and the processed premises, then gives them to [port]. */
    fun <A : RunActor> port(port: RunnerPort<A>): RunnerPort<A> = object : RunnerPort<A> by port {
        override fun startInitials(callee: MethodKey, initials: Collection<AdmittedInitial>) {
            StartAudit.initials("run ${port.config.index} startInitials", callee, initials)
            port.startInitials(callee, initials)
        }
        override val onProcess: (MethodKey, EdgeDelta) -> Unit = { key, edge ->
            StartAudit.delta("run ${port.config.index} processed premise", key, edge)
            port.onProcess?.invoke(key, edge)
        }
    }

    /** A handler factory whose ports are audited ([port]). */
    fun <A : RunActor> factory(factory: RunnerHandlerFactory<A>): RunnerHandlerFactory<A> =
        RunnerHandlerFactory { runner -> factory.create(StartAudit.port(runner)) }
}

/** Fails a test when the engine runs of the test made a start with an `[any]` tail ([StartAudit]). */
class StartAuditExtension : AfterEachCallback {
    override fun afterEach(context: ExtensionContext) {
        val found = StartAudit.takeViolations()
        if (found.isNotEmpty()) throw AssertionError("T-START (A-START) failed: ${found.distinct().joinToString("; ")}")
    }
}
