# PROPOSED: an exact reset excludes the mark at the root of a FLOW leaf only

24 December 2026 · Status: **proposal for review. The engine does not have this rule.**
This text replaces the first version of the same day (rules RT1 and HZ1-P). [Section 8](#8-alternatives) compares them.

| Item | Where |
| --- | --- |
| Defect, with traces | [known-defects-trace-20261224.md](../docs/design/known-defects-trace-20261224.md), section 1 |
| Lean model | [`FlowRootExclusion.lean`](lean/ApSpec/FlowRootExclusion.lean): constructive, axioms `propext` and `Quot.sound` only |
| Prototype, for measurements only | `proto/flow-root-exclusion-20261224` (switch), `proto/flow-root-exclusion-gate-20261224` (always on) |
| First version, with the full text of RT1 and HZ1-P | `git show de1962cb1:spec/star-entry-region.md` |

**The problem.** The engine gives no start below a concrete STAR entry. The reason is good: a STAR row is precise, so the
FLOW row of the same route already carries each deeper field. One operation breaks this. After an exact reset of the
mark T, the FLOW row excludes T in **all** locations, but the code removes T from **one** location. A real flow is lost.

**The proposal.** A concrete FLOW leaf gets two mark exclusions: one for its root location, one for the locations below.
An exact reset adds T to the root only.

**What this gives.** The assumption behind the STAR entry becomes a theorem of the model (§4). The start rule C2 does not
change, and no start and no hand-off cover is added.

**The weak points.** The model has one route at a time. It does not prove that the FLOW record exists when a later run
needs it (§4), or that acyclic code converges (§7). Static fields keep the old rule (§9).

**Parts.** [Notation](#notation) · [1. The broken assumption](#1-the-broken-assumption) ·
[2. Semantic scope](#2-semantic-scope) · [3. The rule](#3-the-rule) · [4. Why C2 can stay](#4-why-c2-can-stay) ·
[5. Proofs](#5-proofs) · [6. Measurements](#6-measurements) · [7. Convergence and cost](#7-convergence-and-cost) ·
[8. Alternatives](#8-alternatives) · [9. What stays open](#9-what-stays-open) ·
[10. If the proposal is approved](#10-if-the-proposal-is-approved) · [11. Questions](#11-questions-for-the-review)

## Notation

> Names for all parts. No run behaviour.

| Term | Meaning |
| --- | --- |
| `$`, `*`, `[any]`, `[any-taint]` | EXACT, STAR, MAY and MUST tails |
| `(T)`, `(FLOW)` | a fact for the mark T, a fact for all marks |
| `(FLOW\T)` | for all marks except T, at each location of the leaf |
| `(FLOW\root T)` | NEW: for all marks, but not for T at the root location. Below the root it is also for T |
| root of the leaf `y.q.*` | the location `y.q`. The other locations of the leaf are below the root |
| `below`, `root` | the two mark exclusions of a leaf. `below ⊆ root` always holds |
| N, D | NORMAL and DEMAND layers |
| F1, B2, F3 | forward and backward runs |
| pair `entry → exit` | a demand row that a run receives |
| start | a fact that C2 selects at an entry. The method is analyzed for each start |
| record | an N row that is saved and applied at calls in later runs |
| exact reset | `RemoveMark(T, x)`: removes T from the value `x`, not from its fields |
| protected | a T fact that a cleaner of T touched. No FLOW row covers it (`nonSubsumable`) |
| CURRENT, NEW | the engine at `7678afb0f`, this proposal |

## 1. The broken assumption

> The assumption, where it is right, and the one operation that breaks it.

**The assumption.** An entry `x.f.* (T)` is precise: no field chain is hidden in an `[any]`. A deeper fact such as
`x.f.g.$ (T)` moves with the object, so a deeper start cannot find anything new.

This is right for the **value**. For the **mark** the engine needs a second fact: some row must carry T at `x.f.g`. That
row is the FLOW record of the same route.

```java
static Obj pass(Obj x) { return x; }     // RemoveMark(T, result)                                 the engine adds this reset
                                         // AssignMark(T, result) if ContainsMark(T, arg(0).[*])  the user rule
static Obj render(Obj x) { return pass(x); }

static void rendered() {
    Obj s = sourceFG();                  // T at s.f.g
    Obj r = render(s);
    observeBelow(r.f);                   // T at r.f or below: a real flow
}
```

| Run | CURRENT | NEW |
| --- | --- | --- |
| F1, record of `render` | `x.* (FLOW) → ret.* (FLOW\T)` | `x.* (FLOW) → ret.* (FLOW\root T)` |
| B2, pair for F3 | `x.f.* (T) → ret.f.* (T)` | same |
| F3, added fact | N `x.f.g.$ (T)` | same |
| F3, C2 | no start: the fact is below the STAR entry | same |
| F3, the F1 record | T is excluded: **no result** | N `ret.f.g.$ (T)` |
| End | F3, empty report. **The flow is lost** | F3, confirmed |

The wrong row is the F1 record. It says that T does not pass at `f.g`. The code does not touch `f.g`.

**Three controls on compiled Java** show that the reset at the root is the exact condition (source at `f.g`, CURRENT):

| Cleaner in the method | FLOW record | Result |
| --- | --- | --- |
| none | `x.* → ret.*` | confirmed in F3, without a start |
| at `x.g`, a sibling field | `x.* → ret.*/{g}` | confirmed in F3, without a start |
| at `x`, the root | `x.* → ret.* (FLOW\T)` | **lost** |

`ap.md` gives the reason for the CURRENT rule (F75): "The selected T flow therefore uses a concrete answer in run 1, then
a concrete demand or record." For a location below a STAR entry there is no concrete record, and C2 makes no demand for
one. Each of the two rules trusts the other.

## 2. Semantic scope

> What changes, what stays, and which hidden changes I looked for.

### Selected changes

| # | Change | CURRENT | NEW |
| --- | --- | --- | --- |
| S1 | the mark exclusion of a FLOW leaf with the tail `*` or `$` | one set | two sets, `below` and `root` |
| S2 | an exact reset of one mark at the root of a base that is not static | T out in each leaf, "before any path or reach test" | T out at the root of the leaf at that position. Deeper leaves do not change |
| S3 | a FLOW row applied to a fact strictly below its premise | reads the one set | reads `below` |
| S4 | a FLOW row applied to a T fact at its premise, with T in `root` only | no result | the table of the exact cleaner (§3.4) |

S2 is the change. S1, S3 and S4 are what S2 needs.

### Unchanged

- C2: the starts of all entries, in all runs. The hand-off, its covers and its service keys. SA.
- The cleaners with the reach `below` and `at and below`, the cleaners for all marks, and cleaners on static bases.
- A cleaner on a FLOW leaf with an `[any]` or `[any-taint]` tail, and on each T fact, with rule R2.
- The mark requests of run 1: the reset still asks for T.
- Protection. A T fact that the reset touches is protected, whatever the FLOW row says.
- Field limits, field exclusions, kinds, premises. A restricted start has no mark exclusion, as now.

### Hidden changes that I looked for

| Possible change | Result |
| --- | --- |
| Equality and hashing | `MarkExclusions` compares both sets. Two rows that differ in `root` only are two rows until rule LJ2 joins them. After a reset, one tree with a root leaf and deeper leaves becomes two trees |
| New covers of a FLOW row over a T row (LJ4) | possible in one case. A leaf `*` with T in `root` only can become `[any]` later (a field read, the field limit). The `[any]` row then no longer excludes T, so it can cover T rows. The T row of the same route passed the same reset, so it is protected and stays. The programs of §6.2 aim at this case: 0 flows lost against CURRENT |
| New confirmed results | yes, this is the purpose. All new results in the checks are true flows |
| Premise matching, layers | no change |
| Provisional results | no difference in the checks. Not proved |

## 3. The rule

> The two sets, and each operation that reads them. Forward and backward runs use the same tables: a cleaner is its own
> reverse.

### 3.1 The reset

FLOW leaf `y.q.*` with the exclusions `below`, `root`. The cleaner removes T at `y`.

| Reach | Leaf at `y` (q is empty) | Leaf below `y` |
| --- | --- | --- |
| exact, CURRENT | `below + T`, `root + T` | `below + T`, `root + T` |
| **exact, NEW** | **`below`, `root + T`** | **no change** |
| `below`, `at and below`: CURRENT and NEW | `below + T`, `root + T` | `below + T`, `root + T` |

A cleaner on a field `y.f` needs no other row. The engine lowers it to `tmp = y.f; clean(tmp); y.f = tmp` (F74).

The `below` row also excludes T at the root, where the code keeps it. This is not a loss: the root location of an entry has
its own `$` start in C2 (§4).

### 3.2 Join and covers

| Operation | NEW | Exact? |
| --- | --- | --- |
| two rows that differ in the mark exclusion only (LJ2, T2') | intersect `below` with `below`, and `root` with `root` | yes: `join_exact` |
| cover at the same location | `below ⊆ below` and `root ⊆ root` | yes: `sub_exact` |
| cover of a deeper leaf | the same test | sound (`sub_deeper`). It can keep a row that is redundant (`sub_stricter`). The exact test reads only `below` of the upper leaf (`subDeeper_exact`) |
| the leaf becomes `[any]` or `[any-taint]` | one set: `below` | the largest sound claim: `widen_sound`, `widen_least` |
| a FLOW row covers a row for T | T must not be in `root` | as CURRENT |

### 3.3 A FLOW fact at a call

The callee has the row `x.p.* (FLOW) → ret.r.*` with the exclusions `below'`, `root'`.

| Caller leaf | Result `below` | Result `root` |
| --- | --- | --- |
| at `x.p` | `below ∪ below'` | `root ∪ root'` |
| below `x.p` | `below ∪ below'` | **`root ∪ below'`** |
| above `x.p` | the result is `[any]` D, as CURRENT | — |

CURRENT adds the one set of the row in each case.

### 3.4 A fact for T at a call

The same row. T is in `root'` and not in `below'`: the callee resets T at the root only.

| Caller fact | CURRENT | NEW |
| --- | --- | --- |
| below `x.p`, each tail | nothing | the fact moves, in its layer |
| `x.p.$ (T)` | nothing | nothing: the reset removes it |
| `x.p.* (T)`, `x.p.[any] (T)` | nothing | `ret.r.[any] (T)` D |
| `x.p.[any-taint] (T)` | nothing | `ret.r.[any-taint] (T)`, in its layer (rule R2: an exact cleaner does not change a MUST fact) |

This is the table of the exact cleaner in `ap.md` §4.7. The row now gives the same result as the code of the callee.

## 4. Why C2 can stay

> The assumption of §1 as a theorem, and its two conditions.

**`star_entry_needs_no_start`.** Take an entry `x.p.* (T)` and a FLOW row of the same route, with its premise at the entry or
above it. For each location strictly below `x.p`, the row carries T exactly as the code does. A deeper start can add nothing.

Each part of the entry has a carrier:

| Location | Carrier |
| --- | --- |
| `x.p`, the root of the entry | the `$` start of C2, as now |
| below `x.p` | the FLOW record |

The theorem uses two conditions:

| Condition | Status |
| --- | --- |
| A STAR row for T comes from value moves only. So the FLOW leaf makes the same moves | `same_route` for the model. In the engine: no JVM rule form copies one mark as a region. A concrete mark has a `$` or an `[any]` tail (`JIRRuleForms.RulePos.fact`) |
| The FLOW row of this route is a saved record when the later run needs it | **ASSUMED**. Measured in §6 |

If a future rule form copies a whole region for one mark, the first condition is false and C2 needs a new check.

## 5. Proofs

> PROVED: a kernel theorem for all inputs of the model. ARGUED: a text argument. ASSUMED: neither.

The model has one route: a list of value moves and cleaners, each path and each mark, and calls to any depth.

| Claim | Status | Where |
| --- | --- | --- |
| Below its premise a FLOW row says what the code does, for each mark. Not more, not less | PROVED | `route_exact` |
| At its premise a FLOW row says nothing false | PROVED | `route_sound` |
| A FLOW leaf through a FLOW row is exact again (§3.3) | PROVED | `call_exact` |
| NEW keeps all that CURRENT keeps, and nothing that the cleaner removes | PROVED | `clean_extends`, `clean_sound` |
| `below ⊆ root` holds after each operation | PROVED | `clean_wf`, `join_wf`, `after_wf` |
| Join, covers and the change to `[any]` (§3.2) | PROVED | the names in §3.2 |
| A T fact through the row: no kept location is lost, and no N result is false except the MUST root of rule R2 (§3.4) | PROVED | `tails_cover`, `tails_normal_true` |
| The assumption of the STAR entry | PROVED for the model | `star_entry_needs_no_start` |
| Without a reset NEW and CURRENT are equal | PROVED | `no_reset_equal` |
| CURRENT loses `rendered`, NEW keeps it | PROVED | `rendered`, `cleanCur_gap` |
| Many routes in one tree, group marks, field limits, the record store | ASSUMED: not in the model | — |

**Obligations of the [subsumption guide](guide/subsumption-invariant.md).** The rule changes the relation "covers" for FLOW
rows, because it changes the exclusion that the relation reads.

| # | Obligation | Status |
| --- | --- | --- |
| P1 | a cover keeps the claims | PROVED: `sub_exact`, `sub_deeper` |
| P2, P3 | an insert keeps each claim; the order does not matter | PROVED for the join of two rows (`join_exact`: the join is the union of the claims). The full insert law was not checked again |
| P4 | a covered row adds nothing to a call | follows from P1 and `call_exact` for one route |
| P5 | one fact with its starts is sound | PROVED for one route: §4 |
| P6 | kinds are true | no kind is made |
| P7 | no call site is LOSS | **not run**: the census has no mark exclusion (assumption M3 of `any-kinds.md`) |
| P8 | no source and sink pair is lost across runs | ARGUED: §2, "New covers". Measured in §6.2 |

## 6. Measurements

> All on the prototype. RT1 is the first version of this proposal, always with its second rule HZ1-P.

### 6.1 Generated programs

"Lost" is the number of programs with a true flow that the engine does not confirm. No mode confirmed a false flow.
The programs are built around cleaners, so the numbers are not a rate for real projects.

| Set | Programs | CURRENT | RT1 | **NEW** | NEW with grouping |
| --- | ---: | ---: | ---: | ---: | ---: |
| 9 families, up to F21 | 1,527 | 349 | 2 | **2** | 2 |
| the same, up to F11 | 1,527 | 351 | 10 | **4** | 4 |
| — programs that still have demand at F11 | | 5 | 23 | **5** | 5 |

The 2 programs at F21 have the form of [defect 4](../docs/design/known-defects-trace-20261224.md#4-a-copy-of-one-mark): one more
copy of T beside a copy of the value. All modes lose them. The other 2 programs at F11 need more runs, as CURRENT.

NEW and CURRENT differ only in the 347 programs that NEW repairs. In each other program they have the same confirmed and
provisional results.

### 6.2 Programs that look for a new loss

Each program has a value copy, one or two more copies of T, and exact resets. This is the "New covers" case of §2.

| Set | Programs | CURRENT | RT1 | **NEW** | CURRENT finds, NEW loses |
| --- | ---: | ---: | ---: | ---: | ---: |
| each copy passes the first reset, F15 | 800 | 369 | 62 | **3** | **0** |
| one copy bypasses the reset, F11 | 750 | 265 | 39 | **1** | **0** |

I shrank the 4 programs that NEW loses. None of the small programs has a reset. They all have the form of defect 4.

### 6.3 Known defects and Java samples

The 13 compiled Java programs of the [grouping report](../docs/reports/bidirectional-grouping-jvm-20261223/README.md) include
`fields`, the counterexample to grouping:

| 13 Java programs | CURRENT | NEW |
| --- | ---: | ---: |
| lost with separate delivery | 4 | **0** |
| lost with grouping | 5 | **0** |

Grouping also ends in the same run as separate delivery in each of them.

| Program | CURRENT | NEW |
| --- | --- | --- |
| `rendered`; `scrubbed`, `getter` | lost | confirmed, F3 |
| `stored` | lost | confirmed, F5 (RT1: F7) |
| `wrapped`, the program that needed HZ1-P | confirmed, F5 | the same |
| `loop5`, `forever5`, `copied` (defects 2, 3, 4) | lost | lost |
| `twoSteps`, `twoInspects` (defects 5, 6) | run limit | run limit |

### 6.4 Suites and projects

| Check | Result |
| --- | --- |
| Rule suite, 786 tests | 0 failed. The end runs and the numbers of findings are the same as before |
| Dataflow, 3,062 tests | 5 failed. Each one pins the CURRENT rule (§10) |
| JVM dataflow, 460 tests | 2 failed. The same |
| Rule conversion, 276 tests | 0 failed |
| Root packages, 1,115 tests | 79 failed: 22 fail also without the rule. The other 57 are Go tests that could not start, because I did not build the Go server |
| OWASP Benchmark, one launch | ends in F7 with no demand, as CURRENT. The same 2,633 findings at the same places. RT1 without HZ1-P reached the run limit |
| Conductor, Stirling-PDF, ThingsBoard | not run |

The OWASP launch took 7m19s, and an earlier launch of CURRENT 5m59s. The host had a load of 60 on 20 cores, so this says
nothing about speed.

## 7. Convergence and cost

> The main acceptance criterion is that acyclic code reaches zero demand.

**No new start.** C2 and the hand-off are CURRENT. This is the main difference to RT1, which made new D starts and needed
HZ1-P to end.

**One new D result.** A saved row now gives `ret.r.[any] (T)` D for a fact `x.p.* (T)` or `x.p.[any] (T)` at its premise (§3.4). CURRENT
gives this result only when the callee has a start for T in the same run. The new D result can ask for the flow again.

**Convergence is measured, not proved.** 5 programs have demand at F11, as CURRENT; RT1 had 23. OWASP Benchmark ends in F7. Defects
5 and 6 stay.

| Part | Cost |
| --- | --- |
| an exact reset | up to two FLOW trees in place of one, if the tree has a root leaf and deeper leaves |
| a mark exclusion | one more reference. It is empty when the two sets are equal, which is always the case without an exact reset |
| join, cover, call | two set operations in place of one, only when a `root` set is present |
| a T fact at a call | more N results: the flows that are lost today |

Peak memory was not measured. The prototype changes about 90 lines in 10 files.

## 8. Alternatives

> Why the row is repaired, and not the starts.

| Alternative | Judgment |
| --- | --- |
| **RT1 and HZ1-P**: C2 gives starts below a STAR entry, and protected N rows cover protected D rows at the hand-off | **Incomplete and larger.** It treats the effect: C2 starts again what the FLOW row should carry. It needs a new hand-off cover outside SA, and more programs converge late (§6.1). It also has a hole, see below |
| **Apply the pair `x.f.* (T) → ret.f.* (T)` as a record** | The pair is precise, but it is D: a start for T with the tail `*` is always D. An N start would confirm wrong results. The row needs a separate bit "this row is exact". Not modeled, not measured |
| **Two independent sets**, so that a `below` cleaner keeps T at the root | Exact for all three cleaners. But §4 shows that the root has its own start, so it finds nothing new. The invariant `below ⊆ root` is then lost, and `[any]` needs an intersection |
| **An `[any]` leaf keeps `root`, not `below`** | Then `[any]` rows are the same as in CURRENT, and no new LJ4 cover is possible. It excludes more than the code removes. See question 2 |
| **No change** | loses real flows without a warning |

**The hole in RT1.** RT1 starts after run 2, so B2 keeps the CURRENT rule at the entry. RT1 with HZ1-P loses the flow of this
program:

```java
static Obj m(Obj a) {
    Obj v = ext(a);          // result.f = a
    reset(v);                // RemoveMark(T, v)
    return v;
}
// caller: T at s.f.g.f;  r = m(s);  observe(r.f.f.g.f)
```

| Run | RT1 |
| --- | --- |
| B2, pair | `ret.f.* (T) → a.* (T)` |
| B2, added fact | D `ret.f.[any] (T)` |
| B2, C2 | `ret.f.$ (T)` only. **The fields below `ret.f` get no start** |
| F3 | the only pair is `a.$ (T)`. The analysis ends with an empty report |

Lean: `region_misses_run2` in [`StarEntry.lean`](lean/ApSpec/StarEntry.lean). My earlier claim "RT1 is complete" was true only for the
programs that I had then.

I also wrote in the first version that a mark exclusion for each location is "a much larger change". That was a guess, and it
was wrong.

## 9. What stays open

> Limits of the rule. None of them is hidden by the rule.

1. **Static fields.** The prototype keeps the CURRENT rule for a reset on a static base. The same loss is possible there. I
   did not look for an example, and no generated program uses a static field.
2. **Defects 2 to 6** of the trace document. The rule does not change them.
3. **The record condition of §4.** It is measured, not proved.
4. **Grouping.** With this rule, grouping gives the same confirmed results as separate delivery in the 1,527 generated and the
   13 Java programs. This is evidence, not the proof that grouping is safe. The rule removes the known cause of a grouping loss.

## 10. If the proposal is approved

> What would change, and what must be shown before a landing. Nothing here is started.

**Spec.** `ap.md`: rule 2 of the primitive dispatch (F75), the sentence "The mark exclusion is not tied to a position", merge
rule 2 for marks and T2'. `any-kinds.md`: C2K names the FLOW record as the carrier, and the LJ2 row.

**Tests that pin the CURRENT rule.** They change with the spec, one case in each:

| Test | It pins | With NEW |
| --- | --- | --- |
| `CleanerTest`, `ReturnFullCleanupTest`, `ReturnFullCleanupEngineTest`, `JIRCallTransferTest`, `JIRLoweredCleanerEffectTest` | T is excluded in the whole leaf | T is excluded at the root |
| `CleanerGetterAdmissionSoundnessTest` | the missing result: "documents the unfixed gap, not correct concrete behavior" | confirmed, F3 |
| `SelectedStarCleanerRepairTest`, E31 | the finding is confirmed by a target in F3 | confirmed in F1. The analysis still ends in F3 |

An implementation proposal would come next, for its own review. The gates that I would put in it:

1. The operations of §3 against the Lean model as an oracle.
2. `rendered`, `scrubbed`, `stored`, `getter` and the three controls of §1 as tests.
3. A static example, before the scope is final.
4. All suites. OWASP Benchmark, Conductor, Stirling-PDF and ThingsBoard, one at a time, with peak memory.
5. The same confirmed **and** provisional results, except for the flows that are lost today.

## 11. Questions for the review

1. **Do you accept the repair of the FLOW row in place of RT1 and HZ1-P?** I recommend yes. It repairs the row that is wrong,
   your assumption about STAR entries holds again, and C2 and the hand-off stay as they are.
2. **`[any]` rows after a reset: `below` (as the prototype) or `root` (as CURRENT)?** I recommend `below`. It is the largest true claim, and
   1,550 programs that aim at a loss found none. `root` is the careful choice: it makes a new LJ4 cover impossible.
