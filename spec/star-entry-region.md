# PROPOSED: a mark exclusion of a FLOW leaf has a kind

24 December 2026 · Status: **proposal for review. The engine does not have this rule.** Third version of this day:
the first had the rules RT1 and HZ1-P, the second had one new kind only. [Section 8](#8-alternatives) compares them.

| Item | Where |
| --- | --- |
| Defect, with traces | [known-defects-trace-20261224.md](../docs/design/known-defects-trace-20261224.md), section 1 |
| Lean model | [`FlowRootExclusion.lean`](lean/ApSpec/FlowRootExclusion.lean): constructive, axioms `propext` and `Quot.sound` only |
| Prototype, for measurements only | `proto/defect-fixes-bounded-20261224`, switch `probe.rootx` |
| The other five known defects | [known-defect-fixes.md](known-defect-fixes.md) |

**The problem.** The engine gives no start below a concrete STAR entry. The reason is good: a STAR row is precise, so the
FLOW row of the same route already carries each deeper field. One operation breaks this. After an exact reset of the
mark T, the FLOW row excludes T in **all** locations, but the code removes T from **one** location. A real flow is lost.

**The proposal.** Each excluded mark of a FLOW leaf gets one of three kinds. They are the three reaches of a cleaner:

| Kind | T is out | Cleaner reach |
| --- | --- | --- |
| **this only** | at the location of the leaf | `exact` |
| **below only** | at each location below it | `below` |
| **this and below** | at both. This is the one kind of CURRENT | `at and below` |

**What this gives.** The FLOW row says exactly what the code does, for each reach and at each location. So the assumption
behind the STAR entry becomes a theorem of the model (§4). The start rule C2 does not change, and no start and no hand-off
cover is added.

**The main weak point: convergence.** The rule finds the lost flows, but more analyses do not end by themselves. **8 of 66 generated programs without a loop
end in CURRENT and do not end with this rule** ([§7](#7-convergence-and-cost)). Their findings are the same. The FLOW row is right, but the T facts that it now lets
through meet existing convergence problems: a method that cleans a value and then wraps it does not end in CURRENT either. I found this late, and an earlier version of this page said that the rule has no such cost.

**My recommendation.** Accept the three kinds as the meaning of the row. Do not land them before the problem of §7 has a rule, because code without loops must converge.

**Other weak points.** The model has one route at a time. It does not prove that the FLOW record exists when a later run
needs it (§4). `below only` needs three conditions that are easy to miss
(§3.5): my first prototype did not have them, and it confirmed false flows. Static fields keep the old rule (§9).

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
| `(FLOW\T)` | for all marks except T, at each location of the leaf: the kind *this and below* |
| `(FLOW\this T)` | NEW, *this only*: for all marks, but not for T at the location of the leaf. Below it, also for T |
| `(FLOW\below T)` | NEW, *below only*: for all marks, but not for T below the leaf. At its location, also for T |
| root of the leaf `y.q.*` | the location `y.q`. The other locations of the leaf are below the root |
| `root`, `below` | the kinds as data: the set of marks that are out at the root, and the set below it. The two sets are independent. *This and below* is a mark in both |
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
| F1, record of `render` | `x.* (FLOW) → ret.* (FLOW\T)` | `x.* (FLOW) → ret.* (FLOW\this T)` |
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
| S1 | the mark exclusion of a FLOW leaf with the tail `*` or `$` | a set of marks | a set of marks with a kind each |
| S2 | a cleaner of one mark at the root of a base that is not static | T out in each leaf, "before any path or reach test" | the leaf at that position gets the kind of the reach. For a deeper leaf see §3.1 |
| S3 | a FLOW row applied to a fact strictly below its premise | reads the one set | reads the marks that are out below |
| S4 | a FLOW row applied to a T fact, with T in *this only* or *below only* | no result | the table of the same cleaner for a T fact (§3.4) |

S2 is the change. S1, S3 and S4 are what S2 needs.

### Unchanged

- C2: the starts of all entries, in all runs. The hand-off, its covers and its service keys. SA.
- The cleaners with the reach `at and below`, the cleaners for all marks, and cleaners on static bases.
- A cleaner on a FLOW leaf with an `[any]` or `[any-taint]` tail, and on each T fact, with rule R2.
- The mark requests of run 1: the cleaner still asks for T.
- Protection. A T fact that the cleaner touches is protected, whatever the FLOW row says.
- Field limits, field exclusions, kinds, premises. A restricted start has no mark exclusion, as now.

### Hidden changes that I looked for

| Possible change | Result |
| --- | --- |
| Equality and hashing | `MarkExclusions` compares both sets. Two rows that differ in a kind only are two rows until rule LJ2 joins them. After a cleaner, one tree with a root leaf and deeper leaves becomes two trees |
| New covers of a FLOW row over a T row (LJ4) | possible in one case. A leaf `*` with T in *this only* or *below only* can become `[any]` later (a field read, the field limit). The `[any]` row then no longer excludes T, so it can cover T rows. The T row of the same route passed the same cleaner, so it is protected and stays. The programs of §6.2 aim at this case: 0 flows lost against CURRENT |
| New confirmed results | yes, this is the purpose. Most are real flows. **4 of 587 programs get a result that is not a real flow**: it follows from rule R2, which is CURRENT (§6.2) |
| `$` rows that the store publishes as `*` rows | **found by a test.** See §3.5, condition 1 |
| MUST leaves and MUST facts | **found by a test.** See §3.5, conditions 2 and 3 |
| Premise matching, layers | no change |
| Provisional results | no difference in the checks. Not proved |

## 3. The rule

> The kinds, and each operation that reads them. Forward and backward runs use the same tables: a cleaner is its own
> reverse.

### 3.1 The cleaner

FLOW leaf `y.q.*` or `y.q.$`. The cleaner removes T at `y`. The cell says what the leaf gets.

| Reach | CURRENT, each leaf | NEW, leaf at `y` (q is empty) | NEW, leaf below `y` |
| --- | --- | --- | --- |
| `exact` | this and below | **this only** | **no change** |
| `below` | this and below | **below only** | this and below |
| `at and below` | this and below | this and below | this and below |

A leaf below `y` has all its locations below `y`: an exact cleaner removes nothing there, and the two others remove all.
A cleaner on a field `y.f` needs no other row. The engine lowers it to `tmp = y.f; clean(tmp); y.f = tmp` (F74).

Two cleaners of T on one leaf add up: *this only* and *below only* give *this and below*.

### 3.2 Join and covers

The join of two rows excludes T only where **both** rows exclude it:

| Join | not excluded | this only | below only | this and below |
| --- | --- | --- | --- | --- |
| **this only** | — | this only | **—** | this only |
| **below only** | — | **—** | below only | below only |
| **this and below** | — | this only | below only | this and below |

"—" is "not excluded". As data this is the intersection of `root` with `root` and of `below` with `below`.

| Operation | NEW | Exact? |
| --- | --- | --- |
| two rows that differ in the mark exclusion only (LJ2, T2') | the table above | yes: `join_exact`, `join_kind` |
| a row covers a row at the same location | `root ⊆ root` and `below ⊆ below` | yes: `sub_exact` |
| a row covers a **deeper** leaf | `below` of the upper leaf ⊆ `root` **and** ⊆ `below` of the deeper leaf | yes: `subDeeper_exact`. The plain test is **wrong** here (`sub_deeper_wrong`) |
| a FLOW row covers a row for T | T has no kind at all | as CURRENT |

In the engine only an `[any]` or `[any-taint]` leaf covers a deeper leaf. It has one set (§3.5), so the wrong case cannot
occur there now. The table is the rule for a later change.

### 3.3 A FLOW fact at a call

The callee has the row `x.p.* (FLOW) → ret.r.*` with the sets `root'`, `below'`.

| Caller leaf | Result `root` | Result `below` |
| --- | --- | --- |
| at `x.p` | `root ∪ root'` | `below ∪ below'` |
| below `x.p` | **`root ∪ below'`** | `below ∪ below'` |
| above `x.p` (the result has an any tail, §3.5) | **`below ∪ root'`** | `below ∪ below'` |

CURRENT adds the one set of the row in each case.

### 3.4 A fact for T at a call

The same row, with T in one of the two new kinds. CURRENT gives **nothing** in each cell.

| Caller fact | T is *this only* (exact cleaner in the callee) | T is *below only* (below cleaner in the callee) |
| --- | --- | --- |
| below `x.p`, each tail | the fact moves, in its layer | nothing |
| `x.p.$ (T)` | nothing | `ret.r.$ (T)`, in its layer |
| `x.p.* (T)`, `x.p.[any] (T)` | `ret.r.[any] (T)` D | `ret.r.$ (T)`, in the layer of the fact |
| `x.p.[any-taint] (T)` | `ret.r.[any-taint] (T)`, in its layer (rule R2) | `ret.r.$ (T)`, in its layer |
| above `x.p`, `[any-taint] (T)` | as the row above | as the row above |
| above `x.p`, another any tail | `ret.r.[any] (T)` D | `ret.r.$ (T)` D |

This is the cleaner table for a T fact in `ap.md` §4.7. The row now gives the same result as the code of the callee.

### 3.5 Three conditions for *below only*

*This only* is safe without them. The tests found each of them as a false confirmed flow or as a wrong claim.

| # | Condition | Without it |
| --- | --- | --- |
| 1 | A `$` leaf keeps the kind, although it has no location below | The store publishes the FLOW row `x.$ → y.$` as `x.* → y.*`: a value takes its fields with it. If the cleaner writes nothing on `$`, the wide row says that T passes below (`point_needs_below`) |
| 2 | An `[any]` leaf excludes the marks of the kind *this and below*. An `[any-taint]` leaf excludes the marks of **each** kind | `[any]` says "at some location" and `[any-taint]` "at each location" (`widen_sound`, `widen_least`, `widenMust_exact`) |
| 3 | A MUST fact above the premise uses the same column as a MUST fact at the premise | The result is N `ret.r.[any-taint] (T)`, and a below cleaner removed T there (`tailsAbove_normal_true`) |

## 4. Why C2 can stay

> The assumption of §1 as a theorem, and its two conditions.

**`star_entry_needs_no_start`.** Take an entry `x.p.* (T)` and a FLOW row of the same route, with its premise at the entry or
above it. For **each** location of the entry, `x.p` too, the row carries T exactly as the code does. Another start can add
nothing.

With the kind *this only* alone (the second version) this was true only strictly below `x.p`: a below cleaner still put T out at
the root, and the `$` start of C2 at `x.p` had to carry it. Now the FLOW record carries both. The `$` start stays, because
C2 does not change. §9 has the question if it is still needed.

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
| A FLOW row says what the code does, for each mark, each reach and each location. Not more, not less | PROVED | `route_exact` |
| A FLOW leaf through a FLOW row is exact again (§3.3) | PROVED | `call_exact`, `afterAbove_exact` |
| The kind of a cleaned leaf is the reach, and the leaf loses exactly what the cleaner removes | PROVED | `clean_kind`, `clean_exact` |
| The three kinds are the same as two independent sets | PROVED | `kind_keeps`, `ofKind_kind`, `join_kind` |
| NEW keeps all that CURRENT keeps | PROVED | `clean_extends` |
| Join, covers and any tails (§3.2, §3.5) | PROVED | the names there |
| A T fact through the row: no kept location is lost, and no N result is false except the MUST root of rule R2 (§3.4) | PROVED | `tails_cover`, `tails_normal_true`, `tailsAbove_cover`, `tailsAbove_normal_true` |
| The assumption of the STAR entry | PROVED for the model | `star_entry_needs_no_start` |
| Without a cleaner NEW and CURRENT are equal | PROVED | `no_reset_equal` |
| CURRENT loses `rendered`, NEW keeps it | PROVED | `rendered`, `cleanCur_gap` |
| Many routes in one tree, group marks, field limits, the record store | ASSUMED: not in the model | — |

**Obligations of the [subsumption guide](guide/subsumption-invariant.md).** The rule changes the relation "covers" for FLOW
rows, because it changes the exclusion that the relation reads.

| # | Obligation | Status |
| --- | --- | --- |
| P1 | a cover keeps the claims | PROVED: `sub_exact`, `subDeeper_exact` |
| P2, P3 | an insert keeps each claim; the order does not matter | PROVED for the join of two rows (`join_exact`: the join is the union of the claims). The full insert law was not checked again |
| P4 | a covered row adds nothing to a call | follows from P1 and `call_exact` for one route |
| P5 | one fact with its starts is sound | PROVED for one route: §4 |
| P6 | kinds are true | no kind is made |
| P7 | no call site is LOSS | **not run**: the census has no mark exclusion (assumption M3 of `any-kinds.md`) |
| P8 | no source and sink pair is lost across runs | ARGUED: §2, "New covers". Measured in §6.2 |

## 6. Measurements

> All on the prototype. RT1 is the first version of this proposal, always with its second rule HZ1-P. "NEW" is the rule of §3 alone,
> without the rules for the other defects.

### 6.1 Generated programs

"Lost" is the number of programs with a true flow that the engine does not confirm. No mode confirmed a false flow here.
The programs are built around cleaners, so the numbers are not a rate for real projects.

| Set | Programs | CURRENT | RT1 | **NEW** | NEW with grouping |
| --- | ---: | ---: | ---: | ---: | ---: |
| 9 families, up to F21 | 1,527 | 349 | 2 | **2** | 2 |
| the same, up to F11 | 1,527 | 351 | 10 | **4** | 4 |
| — programs that still have demand at F11 | | 5 | 23 | **5** | 5 |

The 2 programs at F21 have the form of [defect 4](../docs/design/known-defects-trace-20261224.md#4-a-copy-of-one-mark): one more
copy of T beside a copy of the value. All modes lose them, and [rule P](known-defect-fixes.md#1-defect-4-a-copy-of-one-mark) repairs them. The
other 2 programs at F11 need more runs, as CURRENT.

NEW and CURRENT differ only in the 347 programs that NEW repairs. In each other program they have the same confirmed and
provisional results.

### 6.2 Programs that look for a new loss

| Set | Programs | CURRENT | **NEW** | CURRENT finds, NEW loses |
| --- | ---: | ---: | ---: | ---: |
| copies of one mark and exact resets, F9. This is the "New covers" case of §2 | 598 | 227 | **4** | **0** |
| cleaners of T with mixed reaches, F9. This is the test of §3.5 | 587 | 61 | **0** | **0** |

The 4 programs of the first row have the form of defect 4: rule P repairs all of them. An earlier version of this proposal was tested on
1,550 more programs, also without a new loss.

**The second set found two errors of my first prototype.** It confirmed flows that a `below` cleaner removes. The causes are the conditions
of §3.5, and they are repaired.

**Confirmed results that are not real flows.** In the second set CURRENT has 2 of them, and **NEW has 4 more**. All 6 come from rule R2,
which is CURRENT: an exact cleaner does not change a MUST fact. In the 4 new ones the caller has `x.[any-taint] (T)` and the callee cleans T
at `x`. CURRENT confirms the same thing when the callee gets a start for the MUST fact (the 2 programs above). Without this start it used the FLOW
row, and that row excluded T. If you do not want these results, R2 must change, not this rule.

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
| Dataflow, 3,062 tests | 5 failed: each one pins the CURRENT rule (§10). **One more, `protectedGlobalCutGrowth`, is at its limit of 60 s**: it passed in this run and failed in all later ones (§7) |
| JVM dataflow, 460 tests | 2 failed. The same |
| Rule conversion, 276 tests | 0 failed |
| Root packages, 1,115 tests | 79 failed: 22 fail also without the rule. The other 57 are Go tests that could not start, because I did not build the Go server |
| OWASP Benchmark, one launch | ends in F7 with no demand, as CURRENT. The same 2,633 findings at the same places. RT1 without HZ1-P reached the run limit |
| Conductor, Stirling-PDF, ThingsBoard | not run |

These runs used the first prototype, before the three conditions of §3.5. I repeated the rule suite, the two dataflow suites and OWASP Benchmark with the
final version, together with the rules of [known-defect-fixes.md](known-defect-fixes.md). The rule suite and OWASP Benchmark gave the same results. The dataflow
suites had the same 5 + 2 changed tests and the time-out of `protectedGlobalCutGrowth`.

The OWASP launch took 7m19s, and an earlier launch of CURRENT 5m59s. The host had a load of 60 on 20 cores, so this says
nothing about speed.

## 7. Convergence and cost

> The main acceptance criterion is that acyclic code reaches zero demand.

**No new start.** C2 and the hand-off are CURRENT. This is the main difference to RT1, which made new D starts and needed
HZ1-P to end.

**One new D result.** A saved row now gives `ret.r.[any] (T)` D for a fact `x.p.* (T)` or `x.p.[any] (T)` at its premise (§3.4). CURRENT
gives this result only when the callee has a start for T in the same run. The new D result can ask for the flow again.

**More programs do not end.** The families of §6.1 did not show this: there 5 programs have demand at F11 in both versions. A test with a time limit
showed it. So I made programs with a cleaner in a chain of calls, in a loop and in a recursion:

| Programs, last run F9 | | No cleaner | CURRENT | **NEW** |
| --- | --- | ---: | ---: | ---: |
| 66 chains of 2 or 3 calls, **no loop** | lost | 0 | 20 | **0** |
| | still have demand | 13 | 50 | **57** |
| | facts | 48,682 | 234,750 | 307,786 |
| 82 loops | lost | 5 | 15 | **5** |
| | still have demand | 28 | 12 | **31** |
| | facts | 136,492 | 90,844 | 188,262 |
| 98 recursions | still have demand | 49 | 40 | 39 |
| | facts | 1,985,230 | 1,389,142 | 1,614,625 |

"No cleaner" is the same program without its cleaners, in CURRENT. For recursions I have no exact list of flows, but NEW confirms each flow that CURRENT confirms.

- **One part is the price of the repair.** A flow that is not lost makes facts. In loops NEW is near the program without the cleaner, and CURRENT is far below it.
- **The other part is a real cost.** In 46 chains CURRENT finds each flow. **8 of them end in CURRENT and not in NEW**, with up to 15 times the facts in one run.
  In loops it is 13 of 67.
- **The work does not explode.** From F9 to F17 the largest runs of the 66 chains grow by 1.7 times in NEW and by 1.8 times in CURRENT. (One
  program reached the time limit of 20 s in NEW at F17.)

**The smallest program:**

```java
static Obj step(Obj x) {
    clean(x);                       // RemoveMark(T, x)
    if (b) return x.f;
    Obj r = new Obj(); r.f = x; return r;
}
void run() { observe(step(step(source()))); }       // source: T at the object and at each field
```

| Body of `step` | Cleaner | CURRENT | NEW |
| --- | --- | --- | --- |
| read or wrap | none | F3 | F3 |
| read or wrap | first, as above | F3 | **no end** |
| wrap only | first | **no end** | no end |
| read or wrap | last | **no end** | no end |
| read only | first or last | F3 | F3 |
| wrap only | last | F3, **flow lost** | F3, confirmed |

Each program is confirmed, except the one that is marked "lost". "No end" means demand in F15.

**The cause, as far as I know it.** After the cleaner, the FLOW row does not speak for T at `x`. So T needs its own starts and its own demand. In CURRENT the FLOW row
excludes T below `x` too, so no T fact reaches the second call by this row. The first program ends in CURRENT for this bad reason. In NEW the fact arrives, and two
CURRENT rules make a DEMAND copy of it:

| Rule | In the trace of the first program |
| --- | --- |
| C2, [defects 5 and 6](known-defect-fixes.md#4-defects-5-and-6-a-start-that-is-wider-than-the-fact) | F3: the fact `x.f.[any-taint] (T)` N at the entry `x.[any] (T)` starts as `x.f.* (T)` D |
| the exit cut of C5: a result ends one field below the exit of its pair | F5: the pair `x.f.[any] → ret.f.*` cuts `ret.f.f.f.$ (T)` N to `ret.f.f.[any] (T)` D |

Each DEMAND row asks for the flow again, one field deeper, in each run. With rule M **and** without the exit cut the first program ends in F3. One of the two is not
sufficient.

**This is not the full cause.** With both changes, 51 of the 66 chains still have demand in F9, and the program "wrap only" has no end in both versions. I did not find
the other cause. I also tried each other rule of [known-defect-fixes.md](known-defect-fixes.md) that has an effect without a loop, the rejected ones too, and NEW without
its new D result. In each case 8 programs that end in CURRENT had no end.

`protectedGlobalCutGrowth` is the program "read or wrap" with two fields. It has no end in both versions. CURRENT keeps 8 demand rows in each run. NEW has 10 in B4, 31 in
B10 and 380 in B76, so it needs more than 60 s for its 101 runs.

**A lead for the next round.** Without the exit cut, the 66 chains **without** a cleaner need half of the facts, and all of them end (with the cut, 13 have demand in F9). But
the cut is also a guard against long facts, as the first-field start is. I did not measure what happens in recursion without it.

**OWASP Benchmark** ends in F7, as CURRENT, with the same findings. So the new endless programs do not show there. For the times see §6.4.

| Part | Cost |
| --- | --- |
| an `exact` or `below` cleaner | up to two FLOW trees in place of one, if the tree has a root leaf and deeper leaves |
| a mark exclusion | two more references. Both are empty when no mark has a new kind, which is always the case without such a cleaner |
| join, cover, call | two set operations in place of one, only when a mark with a new kind is present |
| a T fact at a call | more N results: the flows that are lost today |

Peak memory was not measured.

## 8. Alternatives

> Why the row is repaired, and not the starts.

| Alternative | Judgment |
| --- | --- |
| **RT1 and HZ1-P**: C2 gives starts below a STAR entry, and protected N rows cover protected D rows at the hand-off | **Incomplete and larger.** It treats the effect: C2 starts again what the FLOW row should carry. It needs a new hand-off cover outside SA, and more programs converge late (§6.1). It also has a hole, see below |
| **Apply the pair `x.f.* (T) → ret.f.* (T)` as a record** | The pair is precise, but it is D: a start for T with the tail `*` is always D. An N start would confirm wrong results. The row needs a separate bit "this row is exact". Not modeled, not measured |
| **The kind *this only* alone** (the second version of this proposal: `below ⊆ root` always holds) | It repairs the same flows: equal results in the 1,527 programs of §6.1. It does not need the conditions of §3.5. But a below cleaner stays inexact, and the rule is not the same for each reach. **The smaller change, if you prefer it** |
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
2. **Convergence after a cleaner** (§7). It is the most important open point.
3. **Defects 2 to 8** of the trace document. The rule does not repair them.
4. **The record condition of §4.** It is measured, not proved.
5. **Grouping.** With this rule, grouping gives the same confirmed results as separate delivery in the 1,527 generated and the
   13 Java programs. This is evidence, not the proof that grouping is safe. The rule removes the known cause of a grouping loss.
6. **The `$` start of C2 at a STAR entry.** With three kinds the FLOW record also carries the location of the entry (§4). So this start
   could be redundant. I did not test it, and it is not part of the proposal.

## 10. If the proposal is approved

> What would change, and what must be shown before a landing. Nothing here is started.

**Spec.** `ap.md`: rule 2 of the primitive dispatch (F75), the sentence "The mark exclusion is not tied to a position", merge
rule 2 for marks and T2'. `any-kinds.md`: C2K names the FLOW record as the carrier, and the LJ2 row.

**Tests that pin the CURRENT rule.** They change with the spec, one case in each:

| Test | It pins | With NEW |
| --- | --- | --- |
| `CleanerTest`, `ReturnFullCleanupTest`, `ReturnFullCleanupEngineTest`, `JIRCallTransferTest`, `JIRLoweredCleanerEffectTest` | T is *this and below* after an exact cleaner | T is *this only* |
| `CleanerGetterAdmissionSoundnessTest` | the missing result: "documents the unfixed gap, not correct concrete behavior" | confirmed, F3 |
| `AcyclicTerminationBaselineTest`, `protectedGlobalCutGrowth` | no end, 101 runs in less than 60 s | the same finding, but a time-out (§7) |
| `SelectedStarCleanerRepairTest`, E31 | the finding is confirmed by a target in F3 | confirmed in F1. The analysis still ends in F3 |

An implementation proposal would come next, for its own review. The gates that I would put in it:

1. The operations of §3 against the Lean model as an oracle, with one test for each condition of §3.5.
2. `rendered`, `scrubbed`, `stored`, `getter` and the three controls of §1 as tests.
3. A static example, before the scope is final.
4. The programs of §7: each one that ends in CURRENT ends with the rule too.
5. All suites. OWASP Benchmark, Conductor, Stirling-PDF and ThingsBoard, one at a time, with peak memory.
6. The same confirmed **and** provisional results, except for the flows that are lost today.

## 11. Questions for the review

1. **Do you accept the repair of the FLOW row in place of RT1 and HZ1-P?** I recommend yes. It repairs the row that is wrong,
   your assumption about STAR entries holds again, and C2 and the hand-off stay as they are.
2. **Three kinds, or *this only* alone?** I recommend three. The rule is then one sentence: "the kind is the reach of the cleaner", and
   the FLOW row is exact for each of them. *This only* alone repairs the same known flows with less change, but a `below` cleaner then
   stays inexact.
3. **Is a lost flow or an analysis without an end the smaller problem?** This rule repairs the first and adds to the second. I recommend to find a rule for §7 first, and then
   to land both together.
