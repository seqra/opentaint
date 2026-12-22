# Next iteration for bidirectional analysis

22 December 2026. This is a proposal based on the
[measurements on `0679dcccf`](../reports/bidirectional-tree-invariance-20261222.md).
No change below is active. The order gives priority to missing locations
and to work that stops analysis. Sample percentages show where to
investigate. They are not estimates of the time a change will save.

## 1. Reduce live work in F1 on ThingsBoard

**Expected impact is high.** The memory guard stopped F1 before it could
commit any report. All 15 reference locations were absent. Unit runners
and subscription managers held 47.5% of the reachable heap in disjoint
top-level dominators. The event queues held about 4 MiB.

**Current behavior.** A unit retains actors and a directory of caller
inputs. `CallerInputValues` already packs some marks, but it still has
a slot and a native key for each caller and result header. At the guard
there were 72,175 method actors and 3.10 million slots. The same callee
can receive many caller references. A new publication must reach all
matching references.

**Proposed change.** First count inputs by callee, complete native
header and actual path and mark set. Count how often distinct callers
ask for the same match. Where this repeats, evaluate the pure candidate
search once for the identical input and the same publication index
version. Keep a list of the original recipients in subscription order.
Apply the result to each recipient with its own premise, scope, layer,
identity state and continuation. Store the shared search data once.
Keep per-caller fresh deltas, projected links, requests and target
delivery separate. Fall back to the current path for an unverified case.

**Decision test.** Compare every pending reply and request with the
direct path, including a late publication, a second caller while a reply
is pending, and a packed value that becomes scalar. Compare caller slots,
index postings, duplicate searches, live bytes after GC and the first
completed forward report at 12 GiB. If shared searches are rare, stop.
Measure smaller indexes for the existing slots separately. A smaller
queue cannot address the observed owners.

## 2. Report the return that supplied the sink

**Expected impact is high for location accuracy.** Eight Stirling-PDF
baseline locations moved to a different return in the same method.
Several current locations point to `return null`.

**Current behavior.** Multiple returns can reach one synthetic normal
exit. A simple trace has no previous return. SARIF then uses the last
return in the instruction list.

**Proposed change.** Keep the contributing return instruction with
the exit witness. Pass that evidence through report selection to SARIF.
Keep the existing report identity and multiplicity. For several valid
returns, define a stable choice from the supported instructions and
retain the alternatives for review. If the evidence is absent, mark
the location as unresolved. Do not select an arbitrary return.

**Decision test.** Use two branches with a tainted early return and
a clean final return. Reverse their order and add an exceptional exit.
Test two contributing returns, generated code and a method with no
source file. Check the underlying witness, line, instruction, fingerprint
and result count in all eight methods. Review the nine other new
locations. Do not change the comparison key to hide a line change.

## 3. Avoid repeated full loop observations

**Expected impact is high for late runs.** Loop restriction appeared
in 85.8% of Java samples in Stirling-PDF F7 and in 68.3% and 77.4% of
the first Conductor attempt in B4 and B6. Both projects timed out.

**Current behavior.** For a growing loop result, `LoopOutputRestriction`
observes the original scalar. It then tries shorter prefixes in order.
An admission probe can reject a candidate early. The full observer can
still repeat the same saved-record and target reads. `LoopQueryScratch`
already stores some admission results and prepared plans. The caller
tests for a fresh parent completion after restriction.

**Proposed change.** Count repeated complete observation queries within
one owner work quantum. Include the frozen record and demand views,
parent and child scopes, actual port, full original premise, mode,
bounded value, exclusions and protection. Where the complete input
repeats, reuse the exact observation within that quantum. Bound the
number and size of retained answers. Bypass large entries. Clear state
on cancellation and at the end of the quantum. Keep prefix order,
all three observation families, target tests, cover subtraction and
the real replay callbacks unchanged. A failed trial with one expected
answer cannot reject a later trial with a different expected answer.

**Decision test.** Compare every kept prefix, empty answer, labelled
admission, enclosing result and target with a direct query. Test two
ports with the same geometry, opposite-direction records, both mask
classes and a changed snapshot. Record distinct queries, record visits,
hits, allocation and retained bytes. Check F7 progress, B4 and B6 time,
and all handoff rows. Drop the change if the input does not repeat.

## 4. Avoid unnecessary call plan construction

**Expected impact is medium to high for early runs.** Call plan
construction appeared in 39.5% of OWASP F1 Java samples, 49.9% of B2
and 42.0% of Stirling-PDF F1. OWASP alias construction alone appeared
in 19.5% of F1 samples.

**Current behavior.** `JIRCallPlanBuilder.build` prepares aliases from
bind-back edges. A later memory-effect guard can reject a particular
input. The form cache can also release a plan under memory pressure.

**Proposed change.** Count builds, rebuilds and actual alias reads at
each instruction. Separate pure local alias enumeration from required
static effects and operation metadata. For a route where no earlier
effect needs the enumeration, defer that work until a qualifying input
arrives. Keep the stage ordinal, guard and all required static writers.
An unknown case keeps eager construction. Do not retain all plans to
avoid rebuilding them.

**Decision test.** Compare the lowered stages and effects for forward,
reverse, constructor, static, identity and pending calls. Include form
eviction and a late first qualifying input. Measure cold prescan, F1
and B2 separately. Reject a change that raises the live heap or loses
a source, static write or mark request.

## 5. Index root membership during the first transition

**Expected impact is smaller but measurable.** In OWASP, list lookup
appeared in 211 of 378 Java samples during a 9.38 s transition.
It also appeared in 74.1% of the transition samples in the first
Conductor attempt.

**Current behavior.** `ReportBuilder.prepare` checks the key of each
actor against `RunConfig.roots`, an immutable list. Each miss can scan
all roots and compare JVM instructions and methods.

**Proposed change.** Build a set of the existing method keys once for
membership tests. Keep the original list for iteration and preserve
the first representative and report order. Use the same equality.

**Decision test.** Compare all accepted keys with the list lookup,
including duplicate roots and different entry points for the same
method. Measure set construction, lookup, extra live bytes and total
transition time. Keep this separate from record persistence.

## Prerequisite for any new grouping trial

Keep grouping off. It reduced the measured B6 controller work, but
changed the input to F7. In a separate diagnostic build, record the
complete incoming calls and publication order for `decodeMimeHeader`.
Start with the first absent `ret.[1328].*` premise in the second replay.
Translate the field number to its accessor before another launch.
Compare the same caller event under separate and grouped delivery.
Trace backward from the first different start, saved read, live
subscription or block output. Include a repeated unchanged schedule
and a control with no merges. The decoder-only replay did not reproduce
the final decoder loss. Do not add a method-specific production filter.

For each proposal use a separate prototype. Require the same confirmed
sink identities with multiplicity, the same targets, local memberships,
summaries and demand payloads, and no increase in wall time or peak RSS.
Record provisional reports separately. Check a deliberate location
correction against the return evidence before changing any expectation.
Use the same project models, budgets and Gradle task as the report.
