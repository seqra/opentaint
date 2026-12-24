# Tree invariance and conclusion grouping

## 23 December 2026

The [grouping status report](../../reports/bidirectional-grouping-status-20261223.md)
summarizes the B6 measurements, the reasons for withdrawal and the
open questions about publication and demand across runs. A, R and C
are active. G remains off.

The [JVM check](../../reports/bidirectional-grouping-jvm-20261223/README.md)
answers the question about generated demand. A compiled Java program
with legal rules loses a confirmed result with G. The cause is concrete
STAR admission after an exact cleaner, a known gap that also loses
results without G. The November cleaner repair does not close it.
The FLOW publication fix changed no report in the JVM search. The
prototype is on `proto/grouping-jvm-20261223`.

Rule RT1 for the entry and a change of the hand-off cover HZ1 were landed on
23 December without a spec and without approval. They are withdrawn
(`7678afb0f`). The defect is open. A new
[proposal for review](../../../spec/known-defect-fixes.md#4-mark-kinds) with a formal model
repairs the FLOW row and does not change C2.
The [trace document](../known-defects-trace-20261224.md) shows all known
defects. The [prototype report](../../reports/bidirectional-star-entry-region-20261223.md)
has the measurements. G remains off.

## 22 December 2026

The [tree investigation](../../reports/bidirectional-stirling-tree-invariance-20261221.md)
found three failures of the set-of-paths invariant. The
[grouping investigation](../../reports/bidirectional-stirling-pass-grouping-20261221.md)
found a large reduction in B6 work and a counterexample to using the
optimization on the current analyzer. The user selected independent
path delivery as the reference. The earlier packet boundary proposal
is superseded.

Use the [proof guide](../../../spec/guide/proof-guide.md). Model the fixes
before the optimization. Compare the fixes with independent path
delivery. Compare grouping with the corrected engine. Scope this
work to the specification, executable models and proof checks.

## Proposal and decisions

The [specification](../../../spec/tree-invariance-and-pass-grouping.md)
records the measurements, the changes relative to the current
runtime, and the unchanged behavior. The previous shadow run saw
three mixed offers among 1,020,283. None of the extra paths matched
a live row. Native reductions changed a confirmed entry, a row
kind and a cut kind. The previous grouping prototype reduced
controller steps from 2,172,916 to 17,472 but failed the sibling
call test. These are separate reasons to fix the consumers and
to test the producer.

| Rule | Selected scope | Status |
| --- | --- | --- |
| A | Keep complete saved replay and C2. Restrict live admission by original membership. | Local proof and collision witnesses |
| R | Compute row kinds per surviving contribution. | Local proof and excluded-mark witness |
| C | Compute cut kinds per contribution. Transport protection on overflow. | Local proof and disjoint-field witness |
| G | Group adjacent compatible data after alias, summary and rule application in every iteration. | Local equivalence and dispatch bounds |

The proof review distinguished an input cut without a premise from
a premise-relative result cut. It also checked both PJ cache keys,
the scalar normalized read, and partial protection masks. Preserve
the B2 inherited static link exception. Review block DATA separately.

## Extension to all iterations

The [producer review](../../../spec/tree-invariance-and-pass-grouping.md#where-work-can-multiply)
replaces the first B4-and-later restriction. Keep the same full
premise, native fact header and continuation within one producer
input. Preserve original effects, invocation boundaries and replay
order. In B2 exclude paths that can affect inherited static search.
In F1 check mark requests, origins, static routing and source hits.
Forward NORMAL FLOW and protected TAINT now have executable examples.

The reversed getter pass has measured savings. The other sites
need separate counts of compatible packets per input and avoided
dispatches. Separate callbacks and parallel identity and pass stages
remain separate. Local grouping cannot claim their terminal repeats
as savings. The Lean chain theorem requires each consumer to preserve
the same observations for the same annotated input membership.

## Verification

From `spec/lean`, `lake build ApSpec` passed (236 jobs).
`lake env lean tree-invariance-audit.lean` passed on 606 declarations
in the four new modules. The audit exposed classical choice in a
simplification. An explicit constructive rewrite removed that dependency.
The final audit permits only `propext` and `Quot.sound`.

The [native acceptance plan](../../../spec/tree-invariance-and-pass-grouping.md#8-acceptance-tests-and-withdrawal)
remains open. No production code, project measurements or native
test runs were added in this spec session. No rule is WI. The
remaining checks include native trie operations, coverage, replay,
target joins, stores, findings, wall time and peak RSS. Test G
against the corrected engine with G off. Exclude ThingsBoard.

## Implementation proposal, 22 December 2026

The [proposal](../../../spec/tree-invariance-and-pass-grouping-implementation.md)
gives the Kotlin changes, tests and acceptance gates. It keeps
the B2 fallback structural and leaves publication to the original
search. It separates protected and plain inputs before a many-to-one
transfer. The grouped TAINT root must keep the original header and
the protection class of all the merged paths.

The SA1 review found another representation dependency. The
saved-cover branch can rebuild an uncovered ANY sibling as RW.
The [reduction](../../../spec/lean/ApSpec/TreeCoverImpl.lean) checks
one saved match and a live read. The proposal keeps the same
covered singleton and cache key. The end-to-end fixture is pending.

The updated `lake build ApSpec` passed with 242 jobs. The base audit
passed on 606 declarations. The six additional implementation
modules passed the [implementation audit](../../../spec/lean/tree-invariance-implementation-audit.lean)
on 725 declarations. These checks cover the models. The Kotlin
adapters and project measurements remain open.
