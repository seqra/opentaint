# Can we group dataflow facts safely?

23 December 2026 · Updated on 24 December

**Keep grouping off in the current engine. It is now part of the
[proposal](../../spec/known-defect-fixes.md#6-grouping), and it lands last.** In a Stirling-PDF
replay, grouping cut the sixth run from 107.50 to 29.20 seconds. In the current engine it also
loses confirmed results. The [counterexample](bidirectional-grouping-jvm-20261223/README.md)
is a compiled Java program with legal rules, analyzed through the
real JVM interpreter.

**The answer to the title.** In the model, [grouping is one order of separate
delivery](../../spec/known-defect-fixes.md#64-grouping-is-one-order-of-separate-delivery): it does what separate
delivery does when the widest facts arrive first. So a flow that grouping loses is a flow that
the engine without grouping loses too, in some order. The counterexample shows it: with grouping off and
the results in the opposite order, it is lost as well.

**The cause of the known losses is known, and it is not fixed.** After
an exact cleaner, the FLOW row excludes the mark at all locations, not at one. Then only the
extra rows of one order carry it. The proposal [repairs the FLOW row](../../spec/known-defect-fixes.md#4-mark-kinds).
It must land together with [own answers](../../spec/known-defect-fixes.md#1-own-answers), because alone it makes
[more analyses endless](../../spec/known-defect-fixes.md#48-why-programs-did-not-end).

| Lost flows, run limit | Current engine: separate | Grouping | Proposal: separate | Grouping |
| --- | ---: | ---: | ---: | ---: |
| 13 compiled Java programs, F15 | 4 | 5 | 0 | 0 |
| 2,044 generated programs, F9 | 390 | 394 | 13 | 13, the same |

**The gain depends on the project.** With all rules of the proposal, the sixth run of Stirling-PDF went from
113.8 to 7.3 seconds in a whole launch, with the same findings. Conductor has [no clear
gain](../../spec/known-defect-fixes.md#124-suites-and-projects), and it does not complete in any mode.

With the proposal, grouping can still [delay a flow by one pair of
runs](../../spec/known-defect-fixes.md#66-limits): 2 of the 2,044 programs need F7 in place of F5.

> **Correction, 24 December.** An earlier version of this page said that grouping lost nothing in the 2,044 programs. That measurement was wrong:
> the test program switched grouping off before each run. The table has the new numbers, with a count that shows that trees were joined.

An earlier proposal, RT1, changed C2. It was in the branch for one
day, without approval, and is withdrawn. RT1 is also incomplete.
The [remaining steps](#next-steps) are open.

**Stirling-PDF has the same trigger.** The engine generates an exact cleaner
for each user rule that assigns a mark. Stirling-PDF itself lost no finding.

## 1. Why we need grouping

The goal is to **process several paths together and preserve the
result of sending each path separately**. A pass, an alias operation
or a summary can produce several facts for one input. When consecutive
results share the same premise, fact header and next operation, grouping
puts their annotated paths in one tree. The next operation can then
process the tree once. The [reference engine](../../spec/tree-invariance-and-pass-grouping.md)
uses the corrected path rules with grouping off. The [local proof](../../spec/tree-invariance-and-pass-grouping-implementation.md#7-proofs-and-implementation-obligations)
shows that the tree retains every annotated path. For the whole
analysis, each later operation must also preserve the effects of
separate delivery.

The largest measured opportunity is in Stirling-PDF. F and B denote
forward and backward runs. In [one trace](bidirectional-stirling-amplification-20261221.md#what-demand-restricts),
`SettingsController.updateConnectionsSettings` received two demand
rows in both B4 and B6. Work grew from **608 to 2,089,432 steps** as
the field limit grew from three to five. This method accounted for
78.8% of B6 steps.

The [getter trace](bidirectional-stirling-get-boundary-20261221.md#where-the-seven-fields-come-from)
explains why. In reverse, one `Map.get` can prepend seven different
fields to the same suffix. Aliases carry the alternatives to earlier
getters, which can each add seven more. Grouping at one getter
reduces repeated work along the rest of the chain.

The [paired B6 measurements](bidirectional-tree-invariance-20261222.md#stirling-pdf-replay)
used the same input from F5. The last column counts changes to the
demand rows for F7 relative to the first replay. A change to a row's
payload counts as a removal and an addition.

| B6 delivery | Controller steps | Total B6 steps | B6 seconds | F7 rows lost / gained |
| --- | ---: | ---: | ---: | ---: |
| Separate | 2,089,432 | 2,651,419 | 107.50 | 0 / 0 |
| Separate, repeated | 2,089,432 | 2,651,201 | 108.18 | 0 / 0 |
| Combine equal packets only | 2,089,432 | 2,651,696 | 108.04 | 0 / 0 |
| Group unresolved passes only | 2,930 | 300,159 | 31.44 | 43 / 2 |
| Group at all buffered sites | 2,604 | 283,079 | 29.20 | 37 / 2 |

Most of the saving came from grouping **distinct paths** at unresolved
passes. All 491 final controller cells and all 102 project targets
matched. The timers cover instrumented B6 replays in a shared JVM. Whole launches are in the
[proposal](../../spec/known-defect-fixes.md#124-suites-and-projects).
[F7 has a separate loop cost](bidirectional-tree-causes-20261222.md#stirling-pdf-has-two-different-late-workloads).

## 2. What blocks grouping

### A caller can miss a published FLOW result

FLOW rows carry all marks except those explicitly excluded.
During summary compaction, the engine can combine two trees and
change their mark exclusions. It discards pending updates with the
old exclusions. It can then send no update for the new row. In the
[sibling test](bidirectional-star-grouping-20261223.md#where-the-caller-loses-the-update),
both runs stored the same final summary. Only the direct run notified
the existing caller and confirmed the observation in F5.

The [FLOW publication prototype](../../spec/flow-publication-implementation.md#6-prototype-results-and-acceptance)
adds the newly eligible members missing from a batch. It restored
this observation and matched the reference on 5,040 batches.
Production integration and acceptance tests are pending. Publication
cannot recover a fact that never reached the summary store.

### The same paths can produce different work

At a program point, a parent fact can cover a child. If the child
arrives first, it can leave the point before the parent arrives.
If both arrive together, the store can keep and send only the parent.
Even [disjoint siblings](bidirectional-subsumption-across-runs-20261223.md#3-a-merge-of-disjoint-siblings-can-change-a-later-cover)
can become a parent and child at the next statement. In another
[FLOW test](bidirectional-tree-causes-20261222.md#whole-tree-equality-can-change-a-stored-header),
packet boundaries changed the stored exclusions even with fixed path order.

Two further Stirling-PDF experiments isolated the effect. Each
launch used a different F5 state, so the counts apply to that launch.

- [One grouped call](bidirectional-tree-causes-20261222.md#the-first-different-effect)
  to `String.getBytes` kept all three paths. The point sent only
  the receiver root to the next call. The separate run also sent
  the byte field. B6 lost 42 email demand rows. Reversing the
  separate deliveries also lost those rows.
- [Another launch](bidirectional-grouping-safety-20261222.md#what-changed-when-only-those-rows-were-removed)
  isolated 37 missing rows at that call. Removing only those rows
  from the F7 input removed eight starts, four summary facts and one
  B8 demand row in seven methods. Both inputs gave the same 33
  confirmed report IDs through F7. Only the full input ran through F11.

### A parent can cover the copy and still fail to start the next run

> **Open.** With the [proposed FLOW row](../../spec/known-defect-fixes.md#4-mark-kinds), the
> parent needs no start at `arg.value.$`: the FLOW record carries T there.
> The engine does not have this rule.

The [local subsumption proof](bidirectional-subsumption-across-runs-20261223.md#1-which-invariant-fails)
holds for the tested parent and child. The parent copies every suffix
the child copies, including `.value`. The [B4 caller](bidirectional-sibling-order-trace-20261223/pick-order.md#can-the-parent-replace-the-child-summary)
gets no extra fact from the child. The separate [obligation across runs, P8](../../spec/guide/subsumption-invariant.md#31-the-proof-obligations)
asks whether a later run can still complete the same match.

In the [five-run trace](bidirectional-sibling-order-trace-20261223/star-admission.md#where-the-suffix-goes),
`R` means `ret.outer.inner`, `$` means EXACT and `*` means STAR.
The table omits an exclusion that permits `value`. All facts carry T.

| B4 demand summary | Entry and exit sent to F5 | Can F5 start on `arg.value.$`? |
| --- | --- | --- |
| Parent `R.* → arg.*` | `arg.* → R.*` | No |
| Child `R.value.* → arg.value.*` | `arg.value.* → R.value.*` | Yes |

B4 received a request for the exact exit `arg.value.$`. The parent
passes that check. The handoff reverses the two STAR ends of the
summary, so the F5 entry no longer names `value`. After B2, a
STAR entry for a concrete mark rejects a strict descendant at
admission (C2). The publication check (C5) also rejects a result
with that starting premise. Neither demand
row supplies a saved NORMAL record. With only the parent, F5 stops
with no demand and an empty report. The FLOW prototype gives the
[same outcome](bidirectional-subsumption-across-runs-20261223.md#controls).

## 3. Where the investigation stands

**Production.** The [admission, row and field-cut fixes](bidirectional-tree-invariance-20261222.md#what-changed)
(A, R and C) are active. Commit `0679dcccf` withdrew the grouping
collector (G) from `85a03bf69`.
The [proposal to send covered children](../../spec/order-independent-propagation.md)
is deferred. Point subsumption is unchanged.

**What the controls established.** Swapping the arms of [`pick` and
negating the condition](bidirectional-sibling-order-trace-20261223/pick-order.md)
preserves the selected values. The final observation changes even
with grouping off. A [single call](bidirectional-sibling-order-trace-20261223/star-admission.md#one-copy-in-three-runs)
also loses the result with no branch or competing fact. In that case
the B2 caller reads the exact field. In the five-run case the incoming
B4 demand names it. [Adding the exact entry](bidirectional-sibling-order-trace-20261223/star-admission.md#which-end-of-the-pair-matters)
restored the five-run result. Adding only an exact exit failed.

**The JVM question is answered.** The earlier reductions used a synthetic
operation that copies a subtree for the single mark T. The question was
if the JVM interpreter can produce the failing pair without another
usable pair or saved record. [It can](bidirectional-grouping-jvm-20261223/README.md#1-the-smallest-case-with-grouping-off).
An exact cleaner removes T from the FLOW row. Then only the concrete
STAR row carries T in the fields of the cleaned value.

| Compiled Java program | Separate delivery | Grouped |
| --- | --- | --- |
| Clean a value, return it, observe a deeper field | **Lost**, F3 | **Lost**, F3 |
| Clean, wrap, copy child and parent in one rule | Confirmed, F7 | **Lost**, F7 |
| The same rule with the two copies in the other order | **Lost**, F7 | **Lost**, F7 |
| The last two programs without the cleaner | Confirmed, F5 | Confirmed, F5 |

The first row is the [root cleaner gap](bidirectional-cleaner-getter-soundness-gap-20261117.md)
of 17 November. An exact cleaner is the usual form of a converted
sanitizer. The second row needs an observer with only the `[*]` position.
The converter writes two positions. With both, I found no permanent
grouping loss in the current engine.

**How often.** In [generated programs around an exact cleaner](bidirectional-grouping-jvm-20261223/README.md#4-search-over-jvm-rule-forms),
the current engine missed 848 of 1,524 true flows with separate delivery
and 853 with grouping. The November repair reduced this to 625 with
separate delivery, but to only 690 with grouping. The programs are
artificial. These numbers are not a rate for real projects.

**Stirling-PDF was not a different class.** Two methods end with
`return html.toString();`. The XSS rule set has a propagator for this call,
and the engine [resets the mark at its result](bidirectional-star-entry-region-20261223.md#1-where-the-cleaner-comes-from).
That is an exact cleaner. A replay of runs 6 to 11 shows that each removed
row is [inside a row that stays](bidirectional-star-entry-region-20261223.md#4-why-stirling-pdf-lost-no-finding).
All chains end with the same 33 confirmed findings.

**The proposal.** The [new proposal](../../spec/known-defect-fixes.md#4-mark-kinds) repairs the
FLOW row, not the start rule. It adds no start and no hand-off cover.

**The withdrawn proposal.** RT1 gives a concrete STAR entry the starts of an `[any]` entry.
Alone it does not converge on OWASP Benchmark, so it needs a [second
rule](bidirectional-star-entry-region-20261223.md#rule-2-the-hand-off-cover-for-protected-rows)
at the hand-off. It covered all cases of the first search. A later search
found programs that it [still loses](../../spec/known-defect-fixes.md#102-new-starts-below-a-star-entry).

**The earlier experiments.** Allowing exact descendants
at C2 and C5 required [separate handoff keys for STAR and EXACT](bidirectional-star-grouping-20261223.md#can-the-parent-alone-serve-the-original-example).
With all three changes, both modes agreed on 240 synthetic cases.
The ungrouped control itself went from 80 to 208 confirmations.
In a [second set of 240 cases](bidirectional-star-grouping-20261223.md#a-field-limit-can-still-change-the-report),
C5 allowed fewer fields for the shorter parent exit. At F11, 12
results confirmed by separate delivery were still provisional with
grouping. A replacement must preserve enough output precision to
confirm the observation within the configured run limit.

The experiment covers only one of [three places](bidirectional-grouping-jvm-20261223/README.md#2-c2-narrows-the-same-entry-in-two-more-places)
where C2 narrows a concrete STAR entry. A change of all three confirmed
every true flow in the four measured families, in both modes, when the
last run was F21. Two programs of another family still miss a flow in
every mode, without a cleaner. They come from [another defect](bidirectional-star-entry-region-20261223.md#6-four-other-defects).
It is [not a fix](bidirectional-grouping-jvm-20261223/README.md#5-the-wide-rule-is-a-diagnosis-not-a-fix):
two small acyclic tests no longer converge.

**The FLOW publication fix is a [companion of grouping](../../spec/known-defect-fixes.md#63-publish-the-joined-row).** It restores its own sibling
test. It changed no report in the search, including 546 programs with the
shape of that test. I found no program with JVM rule forms that needs it.

### Next steps

1. **Decide on the [proposal](../../spec/known-defect-fixes.md).** It has the rules for six of the
   [eight known defects](../design/known-defects-trace-20261224.md), and grouping with the FLOW publication fix as the last landing.
   Until mark kinds and own answers are in the engine, grouping can lose a confirmed result.
2. Decide if a result that comes one pair of runs later is acceptable. If F11 is the last run, it can stay provisional.
3. After the other rules are in the engine, run the [gates for grouping](../../spec/known-defect-fixes.md#13-if-it-is-approved) on whole projects:
   the same results, time and peak memory of each run.

An [alternative experiment](../design/bidirectional-next-iteration-tree-20261222.md#4-share-pure-pass-work-and-preserve-delivery-order)
can share pure computations while keeping the original delivery order.
It does not depend on these steps.
