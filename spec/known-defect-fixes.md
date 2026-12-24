# PROPOSED: fixes for the known defects of the bidirectional engine, and grouping

24 December 2026, version 4: version 3 and [grouping](#6-grouping) · Status: **proposal. The engine has none of these rules.** This is the one spec file for all proposed changes of
this round.

| Item | Where |
| --- | --- |
| Defects, with traces run by run | [known-defects-trace-20261224.md](../docs/design/known-defects-trace-20261224.md) |
| Lean models | [`OwnAnswers.lean`](lean/ApSpec/OwnAnswers.lean) for §1, [`FlowRootExclusion.lean`](lean/ApSpec/FlowRootExclusion.lean) for §4, [`GroupingOrder.lean`](lean/ApSpec/GroupingOrder.lean) for §6, [`KnownDefectFixes.lean`](lean/ApSpec/KnownDefectFixes.lean) for the other rules. Constructive, axioms `propext` and `Quot.sound` only |
| Prototype, for measurements only | `proto/demand-renewal-20261224`. All rules: `-Dprobe.rootx=true -Dprobe.fix=XTPvdyoe`. `rootx`: mark kinds, X: exit rows, T: target ports, P: mark-copy protection, `v d o e y`: the five rules of §1. Grouping: `-Dprobe.group=true`, publish the joined row: `-Dprobe.flowFix=true` |

## What is new in version 4

- **Grouping is a rule of this proposal** ([§6](#6-grouping)). It is not a defect fix. It makes the engine faster, and it is safe only after mark kinds.
- **The main result: grouping is one order of separate delivery.** This is a theorem of the model. So grouping brings no new kind of loss: if it loses a flow, the engine without grouping loses it too in some order.
- **A correction.** Version 3 said that grouping and separate delivery agree in 2,044 generated programs. **That measurement was wrong**: the test program switched grouping off before each run. I measured again with
  a count of the merged trees. With all rules the result is the same, no flow is lost. In CURRENT it is not: grouping loses 4 flows more ([§11.2](#112-generated-programs)).

## What the review of version 2 changed

| Review | Version 3 and this version |
| --- | --- |
| **1. Precise start.** "`x.f` is already a valid refinement. The key issue is somewhere else" | **You are right. Precise start is withdrawn.** The fault is a demand edge too many: a precise fact also reads the DEMAND row of another fact. [§1](#1-own-answers) is new |
| **2. Exit rows.** OK | accepted, no change ([§2](#2-exit-rows)) |
| **3. Target ports.** Explain more. What does recursion do? | [§3](#3-target-ports) is written again. With recursion in place of the loop, **CURRENT finds the flow** ([§3.5](#35-the-same-program-with-recursion)) |
| **4. Mark kinds.** OK, but why do programs not end? | accepted. The cause is the same as in point 1. With §1, **no chain that ends in CURRENT becomes endless**: 0 in place of 8. One cause is open ([§4.8](#48-why-programs-did-not-end)) |
| **5. Mark-copy protection.** OK | accepted, no change ([§5](#5-mark-copy-protection)) |

## The proposal in one table

| Land | Rule | Repairs | Root cause | Change |
| --- | --- | --- | --- | --- |
| **first** | [Exit rows](#2-exit-rows) | defect 8: `loop4Throw` is lost | a saved row of the exceptional exit is searched at the wrong port | search at the logical exit too |
| **first** | [Target ports](#3-target-ports) | defect 3, one of the two causes of `forever5` | the demand of an observer is asked at the exits of a block, but an observer is inside the block | ask at each port |
| **together** | [Mark kinds](#4-mark-kinds) | defect 1: `rendered` is lost | after an exact cleaner a FLOW row excludes T at **all** locations. The code removes T from **one** | each excluded mark has a kind: this only, below only, this and below |
| **together** | [Own answers](#1-own-answers) | defects 5, 6, 7: `twoSteps`, `twoInspects`, `boxedTwice` never end | a precise fact gets a DEMAND copy of an answer that is known, or that belongs to another fact | five rules that do not make this copy |
| **together** | [Mark-copy protection](#5-mark-copy-protection) | defect 4: `copied` is lost | a FLOW row covers a T row that has one route more | a copy of one mark protects its result |
| **last** | [Grouping](#6-grouping) | none: it is for speed | one operation gives many results, and each goes on alone | results with the same header go on in one tree. A joined row is published |
| no | [Loop readers](#7-loop-readers-not-proposed) | defect 2: `loop5` is lost | a loop drops a fact that its own saved row can still use | not ready: the work explodes |

**My recommendation.** Land exit rows and target ports first: they need nothing else. Land the other three together:

- Mark kinds without own answers makes programs endless ([§4.8](#48-why-programs-did-not-end)).
- Own answers without mark kinds loses 2 flows in 66 programs with cleaners ([§1.9](#19-limits-and-hidden-changes)).
- Mark-copy protection without mark kinds loses flows too ([§5.3](#53-why-it-comes-after-mark-kinds)).

Land grouping last and alone. It needs mark kinds ([§6.5](#65-why-fields-was-lost-and-is-not-now)), and its gate is time and memory on whole projects, which the other rules change too.

**The decision that I need from you.** One of the five rules, [saved answer](#16-saved-answer), uses saved rows as a cover outside SA. You rejected such a cover before (DM1). §1.6 says why this one is different.

**Parts.** [Notation](#notation) · [Semantic scope](#semantic-scope) · Rules: [1. Own answers](#1-own-answers), [2. Exit rows](#2-exit-rows), [3. Target ports](#3-target-ports),
[4. Mark kinds](#4-mark-kinds), [5. Mark-copy protection](#5-mark-copy-protection), [6. Grouping](#6-grouping) · Not proposed: [7. Loop readers](#7-loop-readers-not-proposed), [8. Still open](#8-still-open),
[9. Rejected alternatives](#9-rejected-alternatives) · Evidence: [10. Proofs](#10-proofs), [11. Measurements](#11-measurements) ·
[12. If it is approved](#12-if-it-is-approved) · [13. Questions](#13-questions-for-the-review)

## Notation

> Names for all parts. No run behavior.

| Term | Meaning |
| --- | --- |
| T | a mark of the rules. `(T)`: a fact for T |
| `(FLOW)` | a fact for all marks |
| `(FLOW\T)` | for all marks except T, at each location of the leaf. The kind *this and below* |
| `(FLOW\this T)` | NEW. *This only*: T is out at the location of the leaf, and in below it |
| `(FLOW\below T)` | NEW. *Below only*: T is in at the location of the leaf, and out below it |
| `x.f.$` | EXACT: the location `x.f` only |
| `x.f.*` | STAR: `x.f` and all locations below it. `x.f.*/{h}`: not the field `h` |
| `x.f.[any]` | MAY: some location at or below `x.f` |
| `x.f.[any-taint]` | MUST: each location at and below `x.f` |
| N, D | the NORMAL and the DEMAND layer. Only N facts confirm a finding |
| F1, B2, F3 | forward and backward runs. Each run has a field limit, which grows |
| pair `entry → exit` | a demand row that a run receives, for a method or a block |
| added fact | a fact that a caller delivers to a callee |
| start | the fact that a method body starts with. The rule C2 selects it from the added fact and the entry |
| C5 | the check of a result against the pairs, before it is stored |
| row, record | a result `premise → conclusion`; a saved N row that later runs apply |
| target | an observer, or a source in a backward run, that a premise reaches |
| tree | facts that differ only in the path and the mark, as one object. One delivery carries one tree |
| cover | a point has a wider fact already, so it drops the new one. `x.[any] (T)` D covers `x.f.[any] (T)` D |
| hand off | a run gives its D rows to the next run, which reads them as pairs |
| SA | the cover at a call: a D result is dropped if a saved row gives the same fact an N result that contains it. Forward, ZERO premise of the caller |
| protected | a T row that no FLOW row covers |
| exact cleaner | `RemoveMark(T, x)`: removes T from the value `x`, not from its fields |
| rule R2 | CURRENT, `ap.md` §4.7: an exact cleaner does not change a MUST fact |
| endless | the analysis still has demand at the run limit. Each number says its limit |
| CURRENT, NEW | the engine at `7678afb0f`; the engine with the rule of the section |

`source()` and `observe(x)` have empty bodies. The comment gives their effect. The rules use the concrete paths `x.f` and `x.f.h`. For a longer path, read it in place
of `x`.

## Semantic scope

> What changes, what stays, and the hidden changes that I looked for.

### Selected changes

| § | Rule | CURRENT | NEW | Forward | Backward |
| --- | --- | --- | --- | --- | --- |
| 1 | Own starts | a T fact reads the rows of each start that it matches | … of the starts that it made. A fact without a start reads as in CURRENT | from F3 | no |
| 1 | Own records | a saved MUST row gives a DEMAND result for a fact smaller than its premise | no result for this fact | from F3 | no such row exists |
| 1 | One precise start | an N fact with a mark gets one start for each entry | a start is dropped if another N start of the same fact contains it. The start that stays gets the exits of both entries | from F3 | no |
| 1 | Saved answer | a result that is too long for its pair gives a DEMAND row, always | … only if no saved row of the method gives this result for the same start | from F3 | no |
| 1 | Protected cover | SA does not look at a protected D result | SA treats it like any other D result | from F3 | no: SA is forward only |
| 2 | Exit rows | ZERO enters a block from the exceptional exit: it reads the saved rows at the port of its edge | … and the saved rows at the logical exceptional exit | no | yes |
| 3 | Target ports | a target of a block is handed off if its premise has demand at a **real** port or at the method exit | … at **any** port of this block | yes | yes |
| 4 | Mark kinds: the row | the mark exclusion of a FLOW leaf `*` or `$` is a set of marks | a set of marks with a kind each | yes | yes |
| 4 | Mark kinds: the cleaner | T is out in each leaf | the leaf at the cleaned position gets the kind of the reach | yes | yes |
| 4 | Mark kinds: the call | a T fact gets no result from a row that excludes T | it gets the result of the cleaner in the callee | yes | yes |
| 5 | Mark-copy protection | only an assignment and a cleaner protect their result | also an edge with the **same concrete mark** on both sides, `CopyMark(T, …)` | yes | yes |

| 6 | Grouping | each result of an operation goes to the next operation alone | results of one operation for one input with the same header go on in one tree | yes, F1 too | yes. Not B2 with inherited entries |
| 6 | Publish the joined row | the updates of a batch are filtered by their old header, so a join in the batch can send nothing | … and the final rows that the batch did not send are sent | yes | yes |

### Unchanged

- **The C2 table.** `x.f.[any-taint] (T)` at the entry `x.[any] (T)` still starts as `x.f.* (T)` D.
- Tails, layers, field limits, field exclusions, the hand-off and its cover HZ, the order of runs, and the rule that ends the analysis.
- The conditions of SA: a ZERO premise of the caller, and the same input fact.
- What a FLOW row covers. Mark-copy protection changes only which rows are protected.
- The loop restriction. The rules of §1 do not change the exit cut of a loop block.
- Facts and starts for all marks (FLOW), static bases, runs F1 and B2, all backward runs: not in §1.
- Cleaners with the reach `at and below`, cleaners for all marks, cleaners on static bases, a cleaner on a leaf `[any]` or `[any-taint]`, and a cleaner on a T fact.
- The mark requests of run 1.
- Grouping changes no cover, no start, no cut and no layer. ZERO, targets, sources and rule steps with sources are never grouped. Trees that already exist in CURRENT stay as they are.

### Hidden changes that I looked for

| Rule | Possible hidden change | Result |
| --- | --- | --- |
| Own answers | a **provisional** result disappears | **possible.** A flow that has only a DEMAND copy as evidence is not reported any more. In 2,044 generated programs no true flow disappeared from a report ([§11.2](#112-generated-programs)) |
| Own answers | C5 must accept the start that stays, at the entry that lost its start | yes. The C5 image gets this case. A unit test found that the prototype did not do it for a `*` entry at the same path. It is repaired |
| Own answers | more demand in a loop with branches | **yes, in 1 loop of 103.** The removed edge was a brake by accident ([§11.3](#113-the-cost-in-one-run)) |
| Own answers | a new cover | **yes**: saved answer ([§1.6](#16-saved-answer)) |
| Target ports | a pair of another block matches | no. The question is asked in the demand of this block and this entry |
| Target ports | a loop without an exit runs longer | yes, as long as the same loop with an exit does in CURRENT ([§3.6](#36-the-price)) |
| Mark kinds | equality and hashing | two rows that differ in a kind only are two rows until the join. After a cleaner, a tree with a root leaf and deeper leaves becomes two trees |
| Mark kinds | a FLOW row covers more T rows | possible when a leaf `*` with a kind becomes `[any]` later. The T row of the same route passed the same cleaner, so it is protected. 1,188 programs aim at this: no flow of CURRENT is lost |
| Mark kinds | confirmed results that are not real | a few, with cleaners of mixed reaches. They follow from the CURRENT rule R2: an exact cleaner does not change a MUST fact. If you do not want them, R2 must change |
| Mark kinds | `$` rows, MUST leaves | found by tests: the conditions of [§4.6](#46-three-conditions-for-below-only) |
| Mark-copy protection | a flow of CURRENT is lost | **yes, without mark kinds** ([§5.3](#53-why-it-comes-after-mark-kinds)). With mark kinds: none |
| Grouping | the order of covers changes, so other pairs are handed off | **yes, this is the main effect.** Safe by [§6.4](#64-grouping-is-one-order-of-separate-delivery), and a flow can come two runs later ([§6.6](#66-limits)) |
| Grouping | a rule that decides for one fact decides for the tree | possible in own starts, one precise start, SA and saved answer. Each asks for one fact ([§6.6](#66-limits)) |
| Grouping | a rule form that copies a region of one mark | loses flows. No JVM rule form does it. It needs a check ([§6.6](#66-limits)) |
| Mark-copy protection | more rows | yes, one for each such copy. A copy of **all** marks is not changed |

# The rules

## 1. Own answers

> Defects 5, 6 and 7, and the programs without an end of the mark kinds. Five small rules with one idea. Forward runs from F3 on, facts with a mark only. It replaces "precise start".

### 1.1 What really goes wrong

**`x.f.*` is a sufficient refinement. You are right.** No demand edge is lost. There is one demand edge **too many**, and this edge can never make progress.

```java
void inspect(Obj a, boolean b) {
    Obj w = new Obj();
    w.h = a;
    if (b) deep(w);                 // deep: observer at w.h.f.f and below
    else   observe(w.h);            // and below
}
void twoInspects(boolean b) {
    Obj s = source();               // T at s and in every field below it:  s.[any-taint] (T) N
    inspect(s, b);                  // call 1
    Obj o = new Obj();
    o.f = s;                        // o.f.[any-taint] (T) N
    inspect(o, b);                  // call 2
}
```

F3. The demand of `inspect` is `a.[any] (T) → source`, the demand of `deep` is `w.h.[any] (T) → source`:

| Call | Added to `inspect` | Its start | Added to `deep` | Its start |
| --- | --- | --- | --- | --- |
| 1 | `a.[any-taint]` N | `a.[any-taint]` N | `w.h.[any-taint]` N | `w.h.[any-taint]` N |
| 2 | `a.f.[any-taint]` N | `a.f.*` D | `w.h.f.*` D | `w.h.f.*` D |

Call 1 is precise. It needs no other run. Call 2 asks one good question. But at the call of `deep` CURRENT mixes the two:

| Row of `deep` | Fact that reads it | Row of `inspect` that follows |
| --- | --- | --- |
| `w.h.f.* → observer`, D | `w.h.f.*` D, the fact that made this start | `a.f.* → observer`, D: **the good question** |
| `w.h.f.* → observer`, D | `w.h.[any-taint]` N, **from call 1** | `a.[any-taint] → observer`, D: **the edge too many** |

The second line exists because `w.h.[any-taint]` has all locations of `w.h.f.*`. But call 1 has its answer already, in N. And `a.[any-taint]` is as fine as this fact can get, so no later run can refine it:

| | CURRENT | NEW |
| --- | --- | --- |
| F3 hands off | `a.f.* → observer`, **`a.[any-taint] → observer`** | `a.f.* → observer` |
| B4 finds the source at | `a.f.[any]`, **`a.[any]`** | `a.f.[any]`, `a.f.f.[any]`: progress |
| F5, start of `a.f.[any-taint]` N | N, and at the entry `a.[any]` again `a.f.*` D | `a.f.[any-taint]` N |
| F5 hands off | the edges of F3 again, and so in each later run | nothing. **The analysis ends** |

Precise start did not repair this. It removed the good question, so the bad edge did not appear. With one more box (`twoInspectsDeep`) the bad edge came back.

### 1.2 The idea

**A precise fact gets its answer once, from its own starts. A DEMAND copy of an answer that is known, or that belongs to another fact, must not ask again.**

CURRENT makes such a copy in five places. Each needs one rule:

| Rule | CURRENT makes the copy when | Smallest program |
| --- | --- | --- |
| [Own starts](#13-own-starts) | a fact reads the row of a start that another fact made | `twoInspects2` |
| [Own records](#14-own-records) | a saved MUST row is applied to a fact that is smaller than its premise | `twoSteps` (defect 5), `boxedTwice` (defect 7) |
| [One precise start](#15-one-precise-start) | one fact makes two starts, one inside the other | `readBelow` |
| [Saved answer](#16-saved-answer) | the exit cut shortens a precise result that a saved row gives in full | `skipStep3` |
| [Protected cover](#17-protected-cover) | SA does not look at a protected D result | `twoWraps` |

In the first two the answer belongs to another fact. In the last three the answer is known.

### 1.3 Own starts

**A fact reads only the rows of the starts that it made.** This holds for data rows and target rows, N and D.

A callee has the demand `x.[any] (T)`. Two facts arrive: `x.[any-taint] (T)` N with the start `x.[any-taint]` N, and `x.f.[any-taint] (T)` N with the start `x.f.*` D.

| Reader | Row of the start | CURRENT | NEW |
| --- | --- | --- | --- |
| `x.[any-taint] (T)` N | `x.[any-taint] (T)` N, its own | read | same |
| `x.[any-taint] (T)` N | `x.f.* (T)` D, of the other fact | read, the result is D | **not read** |
| `x.f.[any-taint] (T)` N | `x.f.* (T)` D, its own | read | same |
| `x.f.g.$ (T)` N at the entry `x.f.* (T)`: it has no start | any row that it matches | read | same |
| any fact | a FLOW row | read | same: its premise is a common form, not a start |

No result is lost: C2 gives a fact a start for each location that leads to a demanded result (`own_starts_complete`). So the row of another start has nothing true to add
(`foreign_start_adds_nothing`).

### 1.4 Own records

**A saved MUST row answers only a fact that has all of its premise.**

```java
Obj step(Obj a, boolean b) {
    Obj v = null;
    if (b) v = a.g; else observe(a.g.f.h.h.h);
    return readF(v);                 // v.f
}
void twoSteps(boolean b) { step(step(sourceGF(), b), b); }      // source: T at s.g.f and in every field below it
```

The saved row of `step` is `a.g.[any-taint] (T) → ret.g.[any-taint] (T)`. It says: *if T is at `a.g` and at **each** location below it, then T is at `ret.g` and below.*

| Fact at the call | CURRENT | NEW |
| --- | --- | --- |
| `a.g.[any-taint] (T)` N | `ret.g.[any-taint] (T)` N | same |
| `a.g.f.[any-taint] (T)` N, smaller than the premise | `ret.g.[any-taint] (T)` **D** | **no result** |

The D result is not a question that a later run can answer. A saved row makes no demand pair for the callee, so the callee never gets a better start. And the result can be false
(`smaller_fact_wrong_result`). The true part comes from the own starts of the fact and from the other saved rows (`smaller_fact_adds_nothing`): here `ret.[any-taint] (T)` N.

```text
F5   twoSteps, after the first call:   r.[any-taint] (T) N              precise
     CURRENT also:                     r.g.[any-taint] (T) D            <-- the copy. The second call reads it: observer, D, handed off
B6   finds the source at the same place again. The later runs repeat this
```

`boxedTwice` (defect 7) is the same: the record `x.[any-taint] (T) → ret.f.f.[any-taint] (T)` meets the fact `x.f.f.[any-taint]`.

### 1.5 One precise start

**An N fact does not get two starts when one N start contains the other. The start that stays gets the exits of both entries.**

```java
Obj seen(Obj x) { observe(x); return x; }          // and below
Obj both(Obj a) { Obj v = seen(a); return seen(v.g); }
void readBelow() { both(source()); }               // T at each location
```

| Added to `both` | Entries of `both` | CURRENT: starts | NEW: starts |
| --- | --- | --- | --- |
| `a.[any-taint] (T)` N | `a.[any]`, `a.g.[any]` | `a.[any-taint]` N, `a.g.[any-taint]` N | **`a.[any-taint]` N**, with the exits of both entries |
| `a.f.[any-taint] (T)` N | `a.[any]`, `a.f.[any]` | `a.f.*` D, `a.f.[any-taint]` N | **`a.f.[any-taint]` N**, with the exits of both entries |
| `a.f.[any-taint] (T)` N | `a.[any]` only | `a.f.*` D | same: there is no N start |
| `a.[any] (T)` D | `a.[any]`, `a.g.[any]` | `a.*` D, `a.g.*` D | same: the fact is not precise |
| a FLOW start beside them | – | stays | same |

This rule is necessary because of own starts. The start `a.g.[any-taint]` asks a new question in `seen`, although `a.[any-taint]` answers everything. With own starts and without this rule `readBelow`,
which ends in F5 today, becomes endless.

**The exits are necessary too.** A first form dropped the second start and forgot its exits. It lost flows (`exits_of_both_needed`).

### 1.6 Saved answer

**A complete result that a saved row of the method gives for the same start is not cut into a question.**

The exit cut of C5: a result ends one field below the exit of its pair. The rest is cut, and the short form is D. This asks for a finer pair. The question is good if the answer is
not known.

```java
Obj step(Obj x, boolean b) {
    clean(x);                        // RemoveMark(T, x)
    if (b) return x.f.f;
    Obj r = new Obj(); r.f = x; return r;
}
void skipStep3() { observe(step(step(step(source())))); }     // source: T at each location. observer: at the object and below
```

F5 of `step`. The start is `x.f.f.$ (T)` N, the body gives `ret.f.f.f.$ (T)` N, and one pair has the exit `ret.* (T)`:

| What the saved rows give for `x.f.f.$ (T)` | CURRENT | NEW |
| --- | --- | --- |
| nothing | `ret.f.[any] (T)` D | same |
| `ret.f.f.f.$ (T)` N, by the saved row `x.* → ret.f.* (FLOW\this T)` | `ret.f.[any] (T)` D | **no D row** |

Each caller that reads the row applies the same saved row to its own fact, so it has the full answer in N (`saved_answer_not_cut`).

| Condition | Why |
| --- | --- |
| own starts must be there | a caller with a smaller fact would read the row and get neither the question nor the saved answer (`own_needed`) |
| for a FLOW result, only a saved FLOW row of the same route counts. An `[any-taint]` FLOW row does not say which route it is | the route decides where each field goes (`same_route_enough`) |
| only starts of methods, not of loop blocks | for loop blocks it changed nothing in 82 loops with cleaners |

> **Your decision.** This is a cover by saved rows **outside SA**. You rejected DM1 on 7 December because SA has that job, and covers outside SA can lose a pair. SA cannot do this job: it works at the call,
> under a ZERO premise. Here the D row leaves the callee by the hand-off, with the premise of the callee. The difference to DM1: the covering answer and the covered question have the **same start**, and only the
> facts that made this start read the row. Without the rule, 21 more of the 66 chains in §4.8 have demand after 9 runs.

### 1.7 Protected cover

**SA does not ask if a D result is protected.**

SA (`any-kinds.md`) drops a D result at a call when the saved rows give the same fact an N result that contains it. It does this under a ZERO premise only. CURRENT leaves out each D result that is protected.
Mark kinds let more T facts through cleaners, and each of them is protected.

```java
Obj step(Obj x, boolean b) {
    clean(x);
    if (b) return x.f;
    Obj r = new Obj(); r.g = new Obj(); r.g.g = x; return r;
}
void twoWraps() { observe(step(step(source()))); }            // source: T at each location
```

F3, second call, added fact `x.[any-taint] (T)` N:

| Result | From | SA, CURRENT | SA, NEW |
| --- | --- | --- | --- |
| `ret.[any-taint] (T)` N, protected | a saved row | delivered | same |
| `ret.g.[any] (T)` D, protected | this run | delivered, handed off | **dropped by SA** |

*Protected* means: a **FLOW** row must not cover this T row. SA compares T results with T results for the same fact, and no FLOW row has a ZERO premise. So the flag has no job there
(`protection_not_read`). This is not the withdrawn hand-off cover for protected rows.

### 1.8 Each rule is necessary

Mark kinds and all five rules, then without one of them. Run limit F25. A cell is the last run. Each program without a note is confirmed.

| Program | CURRENT | All five | without own starts | without own records | without one precise start | without saved answer | without protected cover |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `twoSteps` (defect 5) | endless | **F5** | F5 | **endless** | F5 | F5 | F5 |
| `twoInspects2` (two boxes) | endless | **F5** | **endless** | F5 | F7 | F5 | F5 |
| `twoInspectsIn` (the calls in one helper) | endless | **F5** | F5 | F5 | **endless** | F5 | F5 |
| `readBelow` | F5 | **F3** | F3 | F3 | **endless** | F3 | F3 |
| `twoWraps` | F7 | **F3** | F3 | F3 | F5 | F5 | F9 |
| `lastClean3` (§1.9) | endless | **F7** | F7 | F7 | **endless** | **endless** | **endless** |
| `skipStep3` | F3 | **F7** | **endless** | **endless** | **endless** | **endless** | **endless** |

`skipStep3` needs all five. `twoInspects` itself needs own starts **or** one precise start. The programs without a cleaner end in the same run without mark kinds.

The same for the 66 chains with a cleaner of [§4.8](#48-why-programs-did-not-end), run limit F9:

| 66 chains | CURRENT | All five | without own starts | without own records | without one precise start | without saved answer | without protected cover |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| still demand after F9 | 51 | **21** | 27 | 44 | 34 | 42 | 48 |

### 1.9 Limits and hidden changes

- **The assumption.** "The own starts and the saved rows have each true result" is a law of C2 in the model (`Started`). For the engine it is ASSUMED and measured, not proved.
- **Provisional results.** A D copy without an N answer can be the only evidence of a flow. It is dropped now, so such a flow is no longer reported as provisional.
- **Not before mark kinds.** Without mark kinds, 2 of the 66 chains with cleaners lose a flow that CURRENT confirms. The smallest one:
  `step(x) { r = b ? x.f : {f: {f: x}}; clean(r); return r; }`, three calls. The FLOW record excludes T after `clean(r)`. This is defect 1. CURRENT finds the flow only because the D start `x.f.*` beside the
  N start `x.f.f.$` makes one more, less precise pair. With mark kinds the record is right, and the flow is confirmed in F7.
- **More paths in some loops.** The edge too many also stops the refinement of other edges. Without it, one loop of 103 grows 12 times by F13 ([§11.3](#113-the-cost-in-one-run)).
- **Nothing new is started.** The rules add no start and no tail. Four of them only leave rows out. One precise start also stores the results of the dropped start under the start that stays.

## 2. Exit rows

> Defect 8. How ZERO passes the block between a loop and the exceptional exit. Backward only.

### 2.1 Root cause

```java
void loop4Throw(int n) {
    Obj x = new Obj();
    for (int i = 0; i < n; i++) {
        fill4(x);        // T at x.f.f.f.f
        x = x.f;
        observe(x);
    }
    throw new IllegalStateException();
}
```

With `return` in place of `throw` the flow is confirmed in F5. With `throw` the report is empty.

A backward run starts with ZERO at the exits. ZERO must pass the block after the loop. This block has no observer, so it has no demand. ZERO passes it only with the
**saved row** `ZERO → ZERO` from F1. The row is there, but the backward run searches it at another port:

```text
F1   block after the loop:   ZERO → ZERO, from port 8 to port -4.        -4 is the logical exceptional exit
B2   ZERO enters the block on the edge  exit → throw, port 18.
     saved rows at port 18:  none.   demand:  none      <-- ZERO stops. No observer of the loop starts
F3   no demand for the loop. The report is empty
```

At a normal exit both sides use port -2. Only the exceptional exit has two names. If one path after the loop returns normally, ZERO comes in on that path, and CURRENT
confirms the flow (`loop4Mixed`).

`method-owned-loop-blocks.md` §3.1 knows the problem for **demand**: ZERO at the exceptional exit also uses the demand of the normal exit. It says nothing about saved rows.

### 2.2 Rule

| Backward fact that enters a block from the exceptional exit, port 18 | Saved rows, CURRENT | Saved rows, NEW |
| --- | --- | --- |
| ZERO | the rows that end at port 18 | the rows that end at port 18 **or at port -4** |
| a fact about data | the rows that end at port 18 | same |

After the fix `loop4Throw` is confirmed in F5, like the loop with `return`.

## 3. Target ports

> Defect 3. Which demand a target inside a block needs. With the two questions of the review: what an artificial port is, and what recursion does.

```java
void loop5(int n) {                          void forever5() {
    Obj x = new Obj();                           Obj x = new Obj();
    for (int i = 0; i < n; i++) {                while (true) {
        fill5(x);     // T at x.f.f.f.f.f            fill5(x);
        x = x.f;                                     x = x.f;
        observe(x);                                  observe(x);
    }                                            }
}                                            }
```

### 3.1 What a port is

A loop is a block of its own. A **port** is one edge that goes into or out of a block. A row or a pair of a block has a port at each end, so the engine knows which edge the fact uses.

| Port | Edge | In the forward graph | In the backward graph |
| --- | --- | --- | --- |
| **real** | an edge of the control flow: into the loop, back to its head, out of the loop | yes | yes, reversed |
| method exit | the end of the method: normal or exceptional | yes | yes |
| **artificial** | exceptional exit → a statement from which **no path reaches an exit** | **no** | yes |

**Why the artificial edges exist.** A backward run starts with ZERO at the exits of the method and walks back. From `while (true)` no path reaches an exit. So ZERO never enters this loop, and no observer in it
starts. For this the engine adds one edge from the exceptional exit to each such statement (`JIRExitWiredGraph`). `forever5` has five of them, the ports 14 to 18. No execution uses these edges.
They only say: *the backward run can begin here*.

### 3.2 Why the row `x → observer` does not reach a normal exit

**Because an observer is not an exit.** It is a statement inside the block, and the row ends there:

| Row | Where it ends | Port at its end |
| --- | --- | --- |
| data, `x.f.$ → x.f.f.$` | the value goes on, over an edge out of the block or back to its head | the port of this edge |
| target, `x.f.$ → observer` | **at the statement `observe(x)`**. Nothing goes on | none |

But the engine stores each pair at a port. For a pair `x.f.$ → observer` it takes the port where the **backward ZERO came in** that found this observer. So this port says how the
backward run arrived. It says nothing about the observer.

F5, the same demand in both programs, `x.f.$ (T) → observer`:

| | `loop5` | `forever5` |
| --- | --- | --- |
| ZERO came in by | the edge back to the head of the loop: real | the artificial edges to `observe(x)` and to the two statements after it |
| the pair is stored at | port 15 | ports 16, 17 and 18 |
| CURRENT asks | the real ports and the method exit | the same |
| the pair is | found: the target is handed off | **not found: the target is dropped** |

In F3 `forever5` has the pair at its real port 8 too, because ZERO also went once around the loop. So F3 still hands it off. In B4 a saved row takes ZERO around the loop, and the pair stays only at the
artificial ports.

```text
F5   demand of the loop block:  x.f.$ (T) → observer, at the ports 16, 17, 18
     the loop finds the target: x.f.$ (T) → observer, D
     is x.f.$ → observer demanded at a real port or at the method exit?   no   <-- not handed off
F7   ends, empty report
```

### 3.3 Rule

The block found the target `x.f.$ (T) → observer`. One demand of this block in each row:

| Demand | CURRENT | NEW |
| --- | --- | --- |
| `x.f.$ (T) → observer`, at a real port | handed off | same |
| `x.f.$ (T) → observer`, at an artificial port | dropped | **handed off** |
| no pair with the premise `x.f.$ (T)`, at any port | dropped | same |

Data rows do not change: for them the port has a meaning.

### 3.4 What it repairs

It repairs 12 of the 14 generated loops without an exit that lose a flow ([§11.2](#112-generated-programs)). **`forever5` itself stays lost**: it also has defect 2, so it needs
[loop readers](#7-loop-readers-not-proposed) too. `forever4`, one field less, is confirmed in both engines.

`method-owned-loop-blocks.md` §3.1 has a "narrow compatibility hack" for ZERO in the backward direction. This rule does not replace it.

### 3.5 The same program with recursion

```java
void step5(Obj x) {                    // recursion in place of the loop
    fill5(x);                          // T at x.f.f.f.f.f
    x = x.f;
    observe(x);
    step5(x);
}
void recursion5() { step5(new Obj()); }
```

**CURRENT finds this flow, in F7.** So does the form with an exit, `if (n > 0) step5(x, n - 1)`. Neither defect 3 nor defect 2 can occur, because the next iteration is a **call** and not an edge of a loop:

| | `while (true)` | Recursion |
| --- | --- | --- |
| the next iteration | an edge back to the head, in the same method | a normal call of `step5` |
| how backward ZERO comes in | artificial edges: the loop has no exit | the method has a `return`, and ZERO comes in there. That the `return` never runs does not matter: the graph has the edge |
| a pair with a target | stored at a **port** of the block | a pair of the **method**. It has no port, so defect 3 cannot occur |
| a value that grows | the loop restriction: it goes to the head only if something there reads it. `loop5` loses the value here (defect 2) | the call adds the fact to the callee, and C2 selects the start from the demand. No restriction |
| result | lost | confirmed |

```text
     forward: the fact for the next call          its start       backward: T here reaches an observer later
F1   x.[any] D                                    x.* D
B2                                                                x.f.$ N ,  x.f.[any] D
F3   x.f.[any] D                                  x.f.* D
B4                                                                x.f.$ , x.f.f.$ N ,  x.f.f.[any] D
F5   x.f.f.f.[any] D                              x.f.f.f.* D
B6                                                                x.f.$ , x.f.f.$ , x.f.f.f.$ , x.f.f.f.f.$ N
F7   x.f.f.f.f.$ N,  and from call to call  x.f.f.f.$ , x.f.f.$ , x.f.$ N  → observer: confirmed, no demand left
```

Each pair of runs goes deeper, and each depth is a normal pair of the method ([raw trace](../docs/design/known-defects-trace-20261224/current/recursion5.txt)).

I also tested other depths:

| Fields between the source and the observer | 4 | 5 | 9 |
| --- | --- | --- | --- |
| loop with an exit | F5 | **lost** | **lost** |
| loop without an exit | F5 | **lost** | **lost** |
| recursion, CURRENT | F5 | F7 | F15 |
| recursion, all rules | F5 | F7 | F11 |

This gives a direction for defect 2: a loop needs what a call has already. The next iteration must see the demand that its value can reach, and not only the next reader.

### 3.6 The price

A loop without an exit can run longer now, because its demand is not lost any more. To see if this is normal, I ran 90 generated loops twice: with `while (true)`, and the **same body** in a loop that can end.

| 90 loop bodies, last run F9 | With an exit, CURRENT | Without an exit, CURRENT | Without an exit, all rules |
| --- | ---: | ---: | ---: |
| the flow is lost | 2 | **14** | 2 |
| still demand after F9 | 18 | **6** | 15 |

In 9 of the 90, CURRENT ends by F9 without an exit and the new engine does not. For these I raised the limit to F25: **with all rules, each of the 9 ends in the same run and with the same result as its body in a loop
with an exit.** 8 end in F11 to F17. One still has demand in F25, in both forms, and in CURRENT with an exit too. In 3 of the 9 CURRENT loses the flow, and now it is confirmed.

So the rule does not add a new kind of work. It removes the difference between the two loops.

## 4. Mark kinds

> Defect 1. The mark exclusion of a FLOW leaf says **where** the mark is out. Forward and backward runs use the same tables: a cleaner is its own reverse.

### 4.1 Root cause

**The assumption of the design.** An entry `x.f.* (T)` is precise: no field chain is hidden in an `[any]`. A deeper fact such as `x.f.g.$ (T)` moves with the object, so a
deeper start cannot find anything new. So C2 gives no start below a STAR entry.

This is right for the **value**. For the **mark** the engine needs a second fact: some row must carry T at `x.f.g`. That row is the FLOW record of the same route.
An exact cleaner makes this record wrong.

```java
static Obj pass(Obj x) { return x; }     // RemoveMark(T, result)                                 the engine adds this cleaner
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
| F3, added fact | `x.f.g.$ (T)` N | same |
| F3, C2 | no start: the fact is below the STAR entry | same |
| F3, the F1 record | T is excluded: **no result** | `ret.f.g.$ (T)` N |
| End | F3, empty report. **The flow is lost** | F3, confirmed |

The F1 record says that T does not pass at `f.g`. The code does not touch `f.g`.

`ap.md` gives the reason for the CURRENT rule (F75): "The selected T flow therefore uses a concrete answer in run 1, then a concrete demand or record." But below a STAR entry there is no
concrete record, and C2 makes no demand for one. Each of the two rules trusts the other.

Three controls show that the cleaner at the root is the exact condition:

| Cleaner in the method | FLOW record | Result in CURRENT |
| --- | --- | --- |
| none | `x.* → ret.*` | confirmed in F3, without a start |
| at `x.g`, a sibling field | `x.* → ret.*/{g}` | confirmed in F3, without a start |
| at `x` | `x.* → ret.* (FLOW\T)` | **lost** |

### 4.2 The cleaner

The kind is the reach of the cleaner. `RemoveMark(T, x)`, one FLOW leaf in each row:

| Leaf before | Reach | CURRENT | NEW |
| --- | --- | --- | --- |
| `x.*` | exact | `x.* (FLOW\T)` | **`x.* (FLOW\this T)`** |
| `x.*` | below | `x.* (FLOW\T)` | **`x.* (FLOW\below T)`** |
| `x.*` | at and below | `x.* (FLOW\T)` | same |
| `x.f.*` | exact | `x.f.* (FLOW\T)` | **`x.f.* (FLOW)`**: nothing is removed there |
| `x.f.*` | below, at and below | `x.f.* (FLOW\T)` | same |
| `x.* (FLOW\this T)` | below | – | `x.* (FLOW\T)` |
| `x.$` | exact; below | `x.$ (FLOW\T)` | **`x.$ (FLOW\this T)`; `x.$ (FLOW\below T)`** |

A cleaner on a field `x.f` needs no other row: the engine lowers it to `tmp = x.f; clean(tmp); x.f = tmp` (F74).

As data, a leaf has two independent sets: the marks that are out **here**, and the marks that are out **below**. *This and below* is a mark in both sets.

### 4.3 Join and covers

Two rows `x.* → ret.*` that differ in the mark exclusion only. The join excludes T only where both rows exclude it.

| Row 1 | Row 2 | Join, NEW |
| --- | --- | --- |
| `(FLOW\this T)` | `(FLOW)` | `(FLOW)` |
| `(FLOW\this T)` | `(FLOW\this T)` | `(FLOW\this T)` |
| `(FLOW\this T)` | `(FLOW\below T)` | **`(FLOW)`**: each location is in one of the rows |
| `(FLOW\this T)` | `(FLOW\T)` | `(FLOW\this T)` |
| `(FLOW\below T)` | `(FLOW\T)` | `(FLOW\below T)` |

| Cover | Test, NEW |
| --- | --- |
| a FLOW row over a FLOW row at the same location | here ⊆ here **and** below ⊆ below |
| a FLOW row over a **deeper** FLOW leaf | below of the upper leaf ⊆ here **and** ⊆ below of the deeper leaf. The first test is wrong here (`sub_deeper_wrong`). Today only `[any]` and `[any-taint]` leaves cover deeper leaves, and they have one set (§4.6) |
| a FLOW row over a T row | as CURRENT, if T has no kind in the row. Otherwise no cover |

### 4.4 A FLOW fact at a call

The callee cleans T at `x.f`. One caller leaf `(FLOW)` in each row:

| Caller leaf | Row, CURRENT: `x.f.* → ret.g.* (FLOW\T)` | Row, NEW: `x.f.* → ret.g.* (FLOW\this T)` | Row, NEW: `x.f.* → ret.g.* (FLOW\below T)` |
| --- | --- | --- | --- |
| `x.f.*` | `ret.g.* (FLOW\T)` | `ret.g.* (FLOW\this T)` | `ret.g.* (FLOW\below T)` |
| `x.f.h.*` | `ret.g.h.* (FLOW\T)` | **`ret.g.h.* (FLOW)`** | `ret.g.h.* (FLOW\T)` |
| `x.[any]` | `ret.g.[any] (FLOW\T)` | `ret.g.[any] (FLOW)` | `ret.g.[any] (FLOW)` |
| `x.[any-taint]` | `ret.g.[any-taint] (FLOW\T)` | same | same |

If the caller leaf has kinds too, the sets add up. For a leaf below `x.f`, only the set *below* of the row counts, and it counts for both sets of the result. For a leaf above `x.f`,
only the set *below* of the caller leaf counts.

### 4.5 A T fact at a call

The same rows. CURRENT gives **no result** in each line, because the row excludes T.

| Caller fact | Result, row `(FLOW\this T)` | Result, row `(FLOW\below T)` |
| --- | --- | --- |
| `x.f.h.$ (T)` N | **`ret.g.h.$ (T)` N** | no result |
| `x.f.$ (T)` N | no result | **`ret.g.$ (T)` N** |
| `x.f.* (T)` D | `ret.g.[any] (T)` D | `ret.g.$ (T)` D |
| `x.f.[any] (T)` D | `ret.g.[any] (T)` D | `ret.g.$ (T)` D |
| `x.f.[any-taint] (T)` N | `ret.g.[any-taint] (T)` N (rule R2) | `ret.g.$ (T)` N |
| `x.[any-taint] (T)` N | `ret.g.[any-taint] (T)` N (rule R2) | `ret.g.$ (T)` N |
| `x.[any] (T)` D | `ret.g.[any] (T)` D | `ret.g.$ (T)` D |

This is the cleaner table for a T fact in `ap.md` §4.7. The row now gives the same result as the code of the callee.

### 4.6 Three conditions for *below only*

*This only* is safe without them. Tests found each of them.

| # | Condition | Without it |
| --- | --- | --- |
| 1 | a `$` leaf keeps the kind, although it has no location below | the store publishes `x.$ → y.$` as `x.* → y.*`, because a value takes its fields with it. The wide row then says that T passes below (`point_needs_below`) |
| 2 | an `[any]` leaf excludes only the marks of the kind *this and below*. An `[any-taint]` leaf excludes the marks of each kind | `[any]` says "at some location", `[any-taint]` "at each location" (`widen_least`, `widenMust_exact`) |
| 3 | a MUST fact above the premise gives the same result as a MUST fact at the premise | N `ret.g.[any-taint] (T)`, although a below cleaner removed T there (`tailsAbove_normal_true`) |

### 4.7 Why a STAR entry needs no other start

**`star_entry_needs_no_start`: with mark kinds, the assumption of §4.1 is a theorem of the model.** Take an entry `x.f.* (T)` and a FLOW row of the same route with its premise at or
above the entry. At each location of the entry the row carries T exactly as the code does. So another start can add nothing, and C2 stays as it is.

| Condition of the theorem | Status |
| --- | --- |
| a STAR row for T comes from value moves only, so the FLOW leaf makes the same moves | PROVED for the model (`same_route`). In the engine: no JVM rule form copies one mark as a region (`JIRRuleForms.RulePos.fact`). A future rule form that does it needs a new check |
| the FLOW row of the route is a saved record when a later run needs it | **ASSUMED**, and measured |

### 4.8 Why programs did not end

> The main acceptance criterion is that code without loops reaches zero demand. Version 2 of this file could not say why some programs do not. Now the cause is known.

66 generated chains of 2 or 3 calls with a cleaner, **no loop**. Mark kinds alone, and with [own answers](#1-own-answers):

| | CURRENT | Mark kinds alone | Mark kinds and own answers |
| --- | ---: | ---: | ---: |
| have demand after F9 | 51 | 58 | **21** |
| have demand after F25 | 50 | 58 | **14** |
| end in CURRENT by F25, and not here | – | **8** | **0** |
| lose a flow, F9 | 19 | 0 | **0** |
| facts of all runs, F9 | 254,144 | +36% | −34% |

**Cause 1: DEMAND copies of known answers. Repaired by §1.** An exact cleaner excludes T everywhere in CURRENT, so many T facts do not arrive at the next call. CURRENT ends for a bad reason: it has lost
the fact. With mark kinds the fact arrives, precise and in N. Then CURRENT makes DEMAND copies of its answer, in the five places of [§1.2](#12-the-idea). `skipStep3` shows it: it ends in F3 in CURRENT, never with mark kinds
alone, and in F7 with own answers. A test of the present suite shows it too: `protectedGlobalCutGrowth` is endless in CURRENT, and ends now.

**Cause 2: open. A `*` fact loses its precision at an exact cleaner.** The smallest program, `deepStep2`:

```java
Obj step(Obj x, boolean b) {
    Obj r;
    if (b) r = x.f; else { r = new Obj(); r.f = x; }
    clean(r);                                     // RemoveMark(T, r)
    return r;
}
void deepStep2() { observe(step(step(source()))); }       // source: T at s.f.f and in every field below it
```

| T fact before `clean(r)` | T after it, in the code | Fact after it | Exact? |
| --- | --- | --- | --- |
| `r.$` | nowhere | none | yes |
| `r.f.*` | the same | `r.f.*` | yes |
| `r.*` D | each location of the fact, but not `r` | `r.[any]` D: *some* location at or below `r` | **no** |

```text
F5   start x.f.* D, a good refinement   →  r.* D   →  clean(r)   →  ret.[any] D       <-- the refinement is gone
     the second call gets x.[any] D     →  start x.* D  →  ret.[any] D  →  observer, D, handed off
B6   the pair ret.[any] (T) → x.f.* (T)   →   x.[any] again.    F7 is like F5, with longer paths beside it
```

This is defect 1 again, now on a T fact. A FLOW row can say *below only* since mark kinds. A T fact cannot. **A lead, not measured:** give the T leaf `*` the kind *below only* too. Then `r.*` stays
precise at the cleaner. Without the cleaner all 66 chains end, in CURRENT too. I traced this cause in `deepStep2` only, not in each of the 14 chains.

**Loops.** 16 of 82 loops with a cleaner end in CURRENT by F9 and not with all rules. This is not a defect of the rules:

| These 16 loops, run limit F15 | |
| --- | ---: |
| end with all rules | 7 |
| do not end, and do not end in CURRENT either when their cleaner is removed | 9 |

4 of the 9 stop at the time limit of 20 seconds and not at F15. The loops build a growing structure such as `v = {f: v}`. In CURRENT the wrong exclusion of T hides this growth.

### 4.9 Cost in one run

| Part | Cost |
| --- | --- |
| an `exact` or `below` cleaner | up to two FLOW trees in place of one |
| a mark exclusion | two more references, both empty when no mark has a kind |
| join, cover, call | two set operations in place of one, only when a mark with a kind is present |

Peak memory was not measured.

## 5. Mark-copy protection

> Defect 4. Which rows a FLOW row can cover.

### 5.1 Root cause

```java
Obj nest(Obj a) {
    Obj v = ext(a);      // rule: result.g   = a.h.f              (all marks)
                         //       result.h.g = a.h.f, mark T only (CopyMark)
    Obj r = new Obj();
    r.g = v;
    return r;            // T is at ret.g.g and at ret.g.h.g
}
```

A FLOW row covers a T row because it speaks for all marks: each route of T is a route of all marks. `CopyMark` breaks this. It makes a route for T only. In F1 the field limit
is 1, so both routes end at the same place:

```text
F1 of nest
  (FLOW)  a.*  →  D  ret.g.[any]            the route ret.g.g
  (T)     a.*  →  D  ret.g.[any]            the route ret.g.g
  (T)     a.*  →  D  ret.g.[any]            the route ret.g.h.g   <-- lost: the FLOW row covers it
```

So no pair for T leaves F1, and the route `ret.g.h.g` is never refined.

### 5.2 Rule

The result of an edge, with the mark of its source and of its target. T and U are marks.

| Edge | Protected, CURRENT | Protected, NEW |
| --- | --- | --- |
| an assignment of T, premise with T | yes | same |
| a cleaner of T | yes | same |
| `CopyMark(T, a.h.f, ret.h.g)`: T → T | no | **yes** |
| a copy of all marks: `*` → `*` | no | same: the FLOW row has this route |
| ZERO → ZERO | no | same |

```text
F1   nest: (T) a.* → D ret.g.[any]                              protected, stays
B2   nest: (T) ret.g.* → D a.h.[any]
F3   nest: (T) a.h.f.$ → N ret.g.g.$ ,  → D ret.g.h.[any]       the second route is now visible
B4   nest: (T) ret.g.h.g.$ → N a.h.f.$
F5   the observer is reached with N: confirmed, no demand left
```

`cover_safe`: a row without protection has only routes that the FLOW row has too. So the cover loses nothing.

### 5.3 Why it comes after mark kinds

`cover_safe` assumes that the FLOW row is right. An exact cleaner makes it wrong until mark kinds is there. Without mark kinds, 2 of 296 programs with cleaners lose a flow that CURRENT
confirms. The smallest one:

```text
m1(a):  v = a  (rule, all marks);  RemoveMark(T, v);  v.f.g = a.g.f  (CopyMark T);  return new Box(g = v)
source: T at a.g.f                                                          observer: T at ret.g.g.f

CURRENT          B4   pairs ret.g.g.[any] (T) → a.g.f.$   and   ret.g.g.* (T) → a.g.*       a start for ret.g.g.f.$: confirmed in F5
with protection  B4   pair                                      ret.g.g.* (T) → a.g.*       STAR entry, no start for ret.g.g.f.$: defect 1
```

CURRENT finds this flow only because it has one more, less precise pair.

## 6. Grouping

> Speed, not findings. Several results of one operation go on in one tree. All runs, both directions. It needs mark kinds.
> Background: [grouping report](../docs/reports/bidirectional-grouping-status-20261223.md).

### 6.1 Why

```java
void readChain(Map m) {              // source: T at m.a.a.a
    Obj x1 = get(m);                 // rule: result = arg.a, or arg.b, … or arg.g     (7 fields, as Map.get in Stirling-PDF)
    Obj x2 = get(x1);
    Obj x3 = get(x2);
    observe(x3);                     // T at x3
}
```

A backward run goes from `x3` to `m`. Each call puts one of 7 fields before the path. Deliveries to the next statement in B4:

| After, in B4 | Facts | CURRENT: deliveries | NEW: deliveries |
| --- | ---: | ---: | ---: |
| `x3 = get(x2)` | 7: `x2.a.$`, `x2.b.$`, … | 7 | **1** tree with 7 paths |
| `x2 = get(x1)` | 49 | 49 | **1** tree with 49 paths |
| `x1 = get(m)` | 343 | 343 | **1** tree with 343 paths |
| all steps of B4 | | 407 | **11** |

The facts are the same. Only the number of deliveries is not. In Stirling-PDF one controller method went from 2,089,432 steps to 2,604 in a replay of B6, and the run from 107.5 to 29.2 seconds (old
measurement, CURRENT rules). In a whole launch with all rules, B6 went from 113.8 to 7.3 seconds. **Conductor has no clear gain** ([§11.4](#114-suites-and-projects)).

### 6.2 The rule

**The results that one operation makes for one input go on in one tree if they have the same header.** The header is everything but the path and the mark: the premise, FLOW or T, the variable, the layer, the tail, the kind of
`[any]`, the field exclusion, the mark exclusion with its kinds, and the protection.

One operation gives these results, in this order, for a variable `x1`:

| Results | CURRENT delivers | NEW delivers | Why |
| --- | --- | --- | --- |
| `x1.a.$ (T)` N, `x1.b.$ (T)` N | two trees | **one tree** | same header |
| `x1.a.$ (T)` N, `x1.b.c.$ (U)` N | two trees | **one tree**. T stays at `a`, U at `b.c` | a mark belongs to its path |
| `x1.a.$ (T)` N, `x1.b.$ (T)` D | two trees | same | the layer |
| `x1.a.* (FLOW)` N, `x1.b.* (FLOW\this T)` N | two trees | same | the mark exclusion |
| `x1.a.$ (T)` N, `x1.b.$ (T)` N, protected | two trees | same | the protection |
| `x1.a.$ (T)` N, a target, `x1.b.$ (T)` N | in this order | same | nothing passes a target, a source or ZERO |

| Where | What is one operation |
| --- | --- |
| a rule or an alias step at a call | all copies of the step for one input. Not a step with sources |
| a cleaner step | the results of one cleaner for one input |
| a row at a call | the results of **one** row, of this run or saved, for one input |

Not in B2 at a caller that inherits entries (`hasStaticCompletion`): there the selection of starts depends on the size of a delivery.

The union of two trees is exact: no path and no mark is added or lost (`packed_membership`, `collect_refines` of the [grouping spec](tree-invariance-and-pass-grouping.md)).

### 6.3 Publish the joined row

Grouping makes larger batches of rows, and CURRENT can lose a notification in a batch. The store joins two FLOW rows with the same paths, and the joined row has a new header:

| Step of one batch, premise `x.*` | Stored | CURRENT: to send | NEW: to send |
| --- | --- | --- | --- |
| `x.f (FLOW\U)`, then `x.f, x.g (FLOW\T)`, then `x.g (FLOW\U)` | `x.f, x.g (FLOW\U)` and `x.f, x.g (FLOW\T)` | three updates | same |
| the store joins the two rows | `x.f, x.g (FLOW)` | the three updates have an old header: **nothing** | **`x.f, x.g (FLOW)`** |

So a caller that waits for the row never gets it. The rule and its proof are in [`flow-publication.md`](flow-publication.md). It becomes a part of this proposal:

| Test `PassGroupingSiblingTest` | Separate delivery | Grouping | Grouping and publish |
| --- | --- | --- | --- |
| CURRENT | confirmed | **lost** | confirmed |
| all rules | confirmed | **lost** | confirmed |

No generated program and no Java program needs this rule. I include it, because a lost notification is silent.

### 6.4 Grouping is one order of separate delivery

**This is the main argument.** A point drops a fact if it has a wider one already. So with separate delivery, the order decides what goes on:

| `x.v.[any]` and `x.[any]` arrive at one point | The point sends |
| --- | --- |
| separate, `x.v.[any]` first | both |
| separate, `x.[any]` first | `x.[any]` |
| in one tree | `x.[any]` |

**`grouped_is_separate`: each state that grouping can reach is a state that separate delivery reaches in some order.** The proof needs no assumption on the operations. In the model it follows that:

- Grouping cannot confirm a flow that separate delivery cannot confirm in any order.
- **If grouping loses a flow, separate delivery loses it too in some order.** So a grouping loss is always a defect that is there without grouping.

The order inside one operation comes from the order of the copies in a rule. So a different order is a legal program, not only a theoretical case.

The two programs of the [grouping report](../docs/reports/bidirectional-grouping-jvm-20261223/README.md) differ in the order of two copies in one rule. Reversed means: the results of each operation in the opposite order.

| Program | Engine | Separate | Separate, reversed | Grouping |
| --- | --- | --- | --- | --- |
| `fields` | CURRENT | confirmed | **lost** | **lost** |
| `fieldsSwapped` | CURRENT | **lost** | confirmed | **lost** |
| `fields`, `fieldsSwapped` | all rules | confirmed | confirmed | confirmed |

So "grouping is safe" is the same question as "the order has no effect on the findings":

| Step | Claim | Status |
| --- | --- | --- |
| in one run | all orders reach the same observers, if a wider fact makes wider results | PROVED: `finished_has_all`, `same_reports`. The condition for each store and call: `no_loss` of the [subsumption proof](subsumption-invariant-proof.md) |
| the next run, a dropped pair with a STAR entry | the pair is not necessary: the FLOW row at the wider entry gives each result | PROVED with mark kinds: `child_pair_not_needed`. **False in CURRENT**: `fields` |
| the next run, a dropped pair with an `[any]` entry | the wider pair asks for one field less. The flow comes, but later ([§6.6](#66-limits)) | the class is PROVED (`classification`), that it is only later is ASSUMED and measured |

### 6.5 Why `fields` was lost, and is not now

```java
Obj wrap(Obj a) {
    clean(a);                          // RemoveMark(T, a)
    Obj w = new Obj(); w.inner = a;
    Obj r = new Obj(); r.outer = w;
    return r;
}
void fields(boolean b) {
    Obj s = sourceVV();                // T at s.value.value
    Obj p = split(wrap(s));            // rule: result.left = arg.outer.inner.value.value,  result.right = arg.outer
    Obj q = b ? p.left : p.right;
    observe(q);                        // at a field of q, or below it
}
```

`i` is `ret.outer.inner` in this table. T facts of `wrap`:

| Run | CURRENT, separate | CURRENT, grouping | All rules, both |
| --- | --- | --- | --- |
| F3, saved FLOW row | `a.* → i.* (FLOW\T)` | same | `a.* → i.* (FLOW\this T)` |
| B4, added D | `ret.outer.[any]` and `i.value.[any]` | **`ret.outer.[any]`** | as in CURRENT |
| B4, pairs for F5 | `a.value.[any] → i.*` and `a.value.* → i.value.*` | **the first one** | as in CURRENT |
| F5, added N | `a.value.value.$` | same | same |
| F5, result | `i.value.[any]` D: one field below the exit | same | **`i.value.value.$` N, by the FLOW row. Confirmed** |
| F7, pairs | `a.value.* → i.value.*` and `a.value.value.* → i.value.value.*` | **the first one** | – |
| F7, start for `a.value.value.$` | `a.value.value.$` N. **Confirmed** | **none**: the fact is below the STAR entry | – |
| End | F7, confirmed | F7, empty report | F5, confirmed |

The FLOW row in CURRENT excludes T at each location, because of `clean(a)`. So only the second pair could bring T. Which pair is made depends on the order. With mark kinds the row brings T, and no pair is necessary.

### 6.6 Limits

**1. A flow can be confirmed two runs later.**

```java
Obj deep(Obj a) { … }                  // rule: result.h.f.f.f = arg.f.f, mark T only
void later() {
    Obj r = deep(sourceFF());          // T at s.f.f
    Obj v = pick(r);                   // rule: result = arg.h.f.f.f, or arg.h.f
    v.u = null;
    observe(v);                        // and below
}
```

| Run | Separate | Grouping |
| --- | --- | --- |
| B4, added D to `deep` | `ret.h.f.[any]` and `ret.h.f.f.[any]` | `ret.h.f.[any]` |
| F5, pairs | `a.f.f.$ → ret.h.f.*` and `a.f.f.$ → ret.h.f.f.*` | the first one |
| F5, result | `ret.h.f.f.f.$` N. **Confirmed in F5** | `ret.h.f.f.[any]` D: the exit cut allows one field below the exit |
| F7 | the end | the pair `a.f.f.$ → ret.h.f.f.*`. **Confirmed in F7** |

Separate delivery in the reversed order is also confirmed in F7 only. In the 2,044 programs of [§11.2](#112-generated-programs), 2 flows come in F7 and not in F5, and 8 programs end one pair of runs later. In F9 there is
no difference. In a real project the last run is F11. A flow that needs exactly F11 can then stay **provisional**.

**2. No operation may copy a region of one mark.** Two old engine tests lose a flow with grouping, also with all rules: `PassGroupingSiblingOrderTest` and `PassGroupingReportTest`. They use an edge
`a.* (T) → ret.outer.inner.* (T)`, for T only. No FLOW row exists beside it, so the pair of the dropped child was the only way.

| Edge | Can a JVM rule make it? |
| --- | --- |
| `$ (T) → $ (T)` and `$ (T) → [any] (T)`, `CopyMark` | yes. The premise is one location, not a region |
| `* → *` and `* → [any]` for all marks, `CopyAllMarks` | yes. This is a FLOW row |
| `* (T) → * (T)`, `[any] (T) → [any] (T)` | **no.** `JIRRuleForms.pass` stops with `check(!from.any)`, and `RulePos.fact` never makes `*` |

This is the same condition as in [§4.7](#47-why-a-star-entry-needs-no-other-start). The two tests must change with grouping: they describe a program that the JVM analyzer cannot get. **A new language or a new rule form
must keep this condition.**

**3. The rules of this file decide for one fact, not for one tree.** A tree must not mix answers:

| Rule | Two facts in one tree |
| --- | --- |
| Own starts | each fact reads the rows of its own starts only |
| One precise start | a start is dropped because of another start of the **same fact** |
| SA, protected cover | a D result is dropped because of a saved answer for the **same fact** |
| Saved answer | it compares results of one start. The facts of the caller have no part in it |

The prototype does this. At a call, own starts divides a tree again into its facts, so some of the gain is lost there.

**4. Joins and the scheduler.** The model of §6.4 has covers, no joins of rows. A join is where §6.3 is necessary. Grouping also does not make the engine independent of the order: it fixes the order in one operation only.

# Not proposed, open and rejected

## 7. Loop readers (not proposed)

> Defect 2. When a loop can drop a value. The rule finds the flow, but it costs too much. The cause and the rule are here as input for the work on loops.

### 7.1 Root cause

```java
void loop5(int n) {
    Obj x = new Obj();
    for (int i = 0; i < n; i++) {
        fill5(x);        // T at x.f.f.f.f.f
        x = x.f;
        observe(x);
    }
}
```

A loop can make a fact longer in each iteration. The loop restriction stops this: a grown value goes to the head of the loop only if something there **reads** it. CURRENT asks
three questions. Does a start of the next block read it? Does a record of the next block bring it to a demanded exit? Does the demand of the loop read it?

One reader is missing: the **records of the loop itself**. The engine does apply them to each value at the head, so they can bring the value to a reader one or two
iterations later.

```text
B6   demand of the loop:                          x.f^3.[any]
     record of the loop from B2, all marks:       x.* → x.f.*
     the body makes at the head of the loop:      x.f.$, then x.f.f.$ (T) N
     who reads x.f.f.$ ?  the demand x.f^3.[any]: no    the next block: no      <-- dropped
     but: x.f.f.$  —record→  x.f^3.$ , and this is in the demand
```

A shallower source (`loop4`) is found, because no value falls between two demanded depths.

### 7.2 Rule

The demand of the loop is `x.f^3.[any]`, the record of the loop is `x.* → x.f.*`. One grown value at the head in each row:

| Value at the head | A direct reader? | The records bring it to a reader? | CURRENT | With the rule |
| --- | --- | --- | --- | --- |
| `x.f^3.$ (T)` | yes | – | kept | same |
| `x.f.f.$ (T)` | no | yes: `x.f^3.$` | dropped | **kept** |
| `x.g.$ (T)` | no | no: `x.f.g.$`, `x.f.f.g.$` … | dropped | same |

The value is kept in the shape that its reader selects, as in CURRENT. The rule asks only for values that CURRENT drops (`keep_extends`), a kept value has a chain to a reader (`keep_reason`), and no
chain brings a dropped value to a reader (`drop_safe`). The field limit makes the set of values finite.

With the rule B6 keeps `x.f.f.$ (T)`, F7 starts with `x.f^5.$ (T)` N, and the flow is confirmed.

### 7.3 Why it is not ready

A chain that ends at a reader is a good reason to keep **one** value. But a loop that writes one of several fields makes many values, and each of them has such a chain when the demand
is wide.

- In 37 such loops, **8 do not end within 20 seconds.** CURRENT needs less than 7 seconds for each.
- 4 loops with an exit become endless. Of 31 loops without an exit, 12 still have demand in F19. Without loop readers 2 have.
- It repairs all 4 loops of [§11.2](#112-generated-programs) that have defect 2.

The first two points were measured with version 2.

It needs a bound that says how many values a reader can keep.

## 8. Still open

> What no rule of this file repairs.

- **A `*` fact at an exact cleaner.** Cause 2 of [§4.8](#48-why-programs-did-not-end). 14 of 66 chains with a cleaner do not end by F25. All of them have demand there in CURRENT too. It is my proposal for the next round.
- **Loop readers.** `loop5`, `forever5`, `thrown5` ([§7](#7-loop-readers-not-proposed)).
- **More programs without an end.** The [November catalogue](../docs/reports/bidirectional-termination-baseline-run101-20261118.md) has more programs without a loop. The ones that are unit tests are in
  [§11.5](#115-tests-that-change). I did not trace the others.
- **Slow convergence.** Some programs without a loop end only in F11 to F15. A method wraps its own result and calls the same method again, and each pair of runs refines one field.
- **Branches in a loop or a recursion.** With `k` branches the demand can refine `k` times more paths in each pair of runs. Both engines do this, and own answers in one more loop of 103 ([§11.3](#113-the-cost-in-one-run)). The field limit stops a
  single run, but nothing stops the growth from run to run.
- **Loops.** Many generated loops do not end within 9 runs in any mode. This is the known behavior of loops with a growing fact.
- **Static fields.** The mark kinds keep the CURRENT rule for a cleaner on a static base. The same loss is possible there. I did not look for an example, and no generated program uses a static field.
- **The order of delivery.** With all rules no order lost a flow in my tests, but there is no proof for all runs of the engine ([§6.4](#64-grouping-is-one-order-of-separate-delivery)). A test that runs the same program in random orders
  would check this without grouping.
- **The `$` start of C2 at a STAR entry.** With three kinds the FLOW record also carries the location of the entry. So this start could be redundant. I did not test it, and it is not part of the proposal.

## 9. Rejected alternatives

### 9.1 Precise start

> Withdrawn. Version 2 proposed it for defects 5 and 6: `x.f.[any-taint] (T)` starts as itself at the entry `x.[any] (T)`, and not as `x.f.* (T)` D.

It repaired the wrong place ([§1.1](#11-what-really-goes-wrong)). It worked for one box only, and it made 2 of 66 programs without a loop endless. The form for each depth ends `twoInspectsDeep`, but the first field is
also **a guard**:

```java
while (more) {
    Obj n = new Obj();
    if (b) n.f = x; else n.g = x;       // T moves one field down, by f or by g
    x = n;
    observe(x);                         // and below
}
```

```text
entry of the loop:   x.[any] (T)
facts, 4 fields deep:   x.f.f.f.f   x.f.f.f.g   x.f.f.g.f   …   x.g.g.g.g                16 paths
starts, CURRENT and own answers:   x.f.*   x.g.*                                          2
starts, at each depth:             one for each path                                      16, and 2^d for d fields
```

| Form | Loops: facts | Largest run of one program | Recursion: facts | `twoInspectsDeep` |
| --- | ---: | ---: | ---: | --- |
| **own answers** | **0%** | 3.4 times ([one loop](#113-the-cost-in-one-run)) | **−1%** | **F5** |
| precise start, one field | +5% | 1.4 times | +7% | endless |
| precise start, each depth | 6.5 times | 24 times | – | F5 |
| … and one field at the head of a loop | +4% | 4.6 times | **5.7 times** | F5 |

The lines for precise start are from version 2, with another baseline ([§11](#11-measurements)).

### 9.2 New starts below a STAR entry

> For defect 1. My first proposal of 23 December: RT1 gives starts below a STAR entry, and HZ1-P lets protected N rows cover protected D rows at the hand-off.

**Incomplete and larger.** It treats the effect: C2 starts again what the FLOW row should carry. It needs a new hand-off cover, and more programs converge late: 23 of 1,527 programs have demand at F11 (CURRENT and
mark kinds: 5). It also has a hole. RT1 starts after run 2, so B2 keeps the CURRENT rule at the entry. This program stays lost:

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
| B2, added fact | `ret.f.[any] (T)` D |
| B2, C2 | `ret.f.$ (T)` only. **The fields below `ret.f` get no start** |
| F3 | the only pair is `a.$ (T)`. The analysis ends with an empty report |

Lean: `region_misses_run2` in [`StarEntry.lean`](lean/ApSpec/StarEntry.lean).

### 9.3 Other forms

| Alternative | For | Judgment |
| --- | --- | --- |
| Own starts for N facts and D rows only | defect 6 | the first form. The general rule is simpler and repairs more |
| One precise start without the exits of the dropped entry | defect 6 | loses flows (`exits_of_both_needed`) |
| The demand cut once, at the deepest exit of all pairs | §4.8 | no effect on the endless chains |
| No exit cut at all | §4.8 | the cut is a guard against long facts |
| Saved answer for loop blocks too | §4.8 | no effect in 82 loops |
| Saved answer for T rows only | §4.8 | 13 chains without a cleaner stay as slow as in CURRENT |
| An N call result covers the equal D call result | defects 5, 7 | a new cover, and it repairs no program of defect 7 |
| The kind *this only* alone | defect 1 | It repairs the same 1,527 programs equally and does not need the conditions of §4.6. But a below cleaner stays inexact, and the rule is not the same for each reach. **The smaller change, if you prefer it** |
| Apply the pair `x.f.* (T) → ret.f.* (T)` as a record | defect 1 | The pair is precise, but it is D: a start for T with the tail `*` is always D. An N start would confirm wrong results. The row needs a separate bit "this row is exact". Not modeled, not measured |
| No change | defect 1 | loses real flows without a warning |
| Grouping, but the point sends the dropped child too | §6 | [covered children](order-independent-propagation.md) go on although they add nothing in the run. It brings back a part of the work, and it is not necessary with mark kinds |
| Grouping of equal results only | §6 | safe, but no gain: 108.0 seconds in place of 107.5 in the replay of Stirling-PDF B6 |
| Grouping with starts below a STAR entry | §6 | the experiment `star` of the grouping report. It is RT1 again ([§9.2](#92-new-starts-below-a-star-entry)) |
| Loop readers for each grown value | defect 2 | finds nothing more than §7, takes nearly twice the time, and 3 programs have fewer results at the time limit |
| Loop readers for concrete marks only | defect 2 | the same results as §7. An extra condition without a gain |
| Protect each T row | defect 4 | not built. It ends the cover of T rows by the FLOW row, so it costs rows for no reason |

# Evidence

## 10. Proofs

> PROVED: a kernel theorem for all inputs of the model. ARGUED: a text argument. ASSUMED: neither. No model has the runs of the engine, so **convergence is measured only.**

| Rule | Claim | Status | Where |
| --- | --- | --- | --- |
| Own answers | the own starts of a fact give each demanded result of the fact | PROVED, if C2 gives a start for each location that leads to a demanded result | `own_starts_complete`, `answer_mono` |
| | C2 does this | **ASSUMED**, measured in §11 | `Started` is the assumption |
| Own starts | the row of another start adds nothing true | PROVED under the same assumption | `foreign_start_adds_nothing` |
| Own records | a saved MUST row is right for a fact that has all of its premise | PROVED | `own_record_true` |
| | for a smaller fact the result can be false, and its true part is in the own answers | PROVED | `smaller_fact_wrong_result`, `smaller_fact_adds_nothing` |
| One precise start | the wider start gives all results of the start inside it, **with the exits of both entries**. Without them a result is lost | PROVED | `one_precise_start`, `exits_of_both_needed` |
| Saved answer | each caller that made the start still gets the answer | PROVED | `saved_answer_not_cut` |
| | own starts are necessary for this rule | PROVED by a counterexample | `own_needed` |
| | FLOW rows: the same route is sufficient | PROVED | `same_route_enough` |
| Protected cover | the flag does not change which locations a row has | PROVED | `protection_not_read` |
| Exit rows | all rows of CURRENT stay, and each row of the logical exit is read | PROVED | `exit_extends`, `exit_complete`, `thrown` |
| Target ports | a target is handed off exactly if its premise has demand at some port of the block | PROVED | `target_exact`, `target_extends` |
| Mark kinds | a FLOW row says what the code does: each mark, reach and location. Not more, not less | PROVED | `route_exact` |
| | a FLOW leaf through a FLOW row is exact again, for each call depth | PROVED | `call_exact`, `afterAbove_exact` |
| | the kind of a cleaned leaf is the reach, and the leaf loses exactly what the cleaner removes | PROVED | `clean_kind`, `clean_exact` |
| | three kinds are the same as two independent sets | PROVED | `kind_keeps`, `ofKind_kind`, `join_kind` |
| | NEW keeps all that CURRENT keeps. Without a cleaner they are equal | PROVED | `clean_extends`, `no_reset_equal` |
| | join, covers and any tails (§4.3, §4.6) | PROVED | `join_exact`, `sub_exact`, `subDeeper_exact`, `widen_sound`, `widen_least`, `widenMust_exact` |
| | a T fact through the row: no kept location is lost, and no N result is false except the MUST root of rule R2 | PROVED | `tails_cover`, `tails_normal_true`, `tailsAbove_cover`, `tailsAbove_normal_true` |
| | a STAR entry needs no other start | PROVED for the model | `star_entry_needs_no_start` |
| | the rows of the tables in §4.2 to §4.5 | PROVED, computed | `spec_cleaner`, `spec_join`, `spec_flow_at_call`, `spec_fact_at_call` |
| | many routes in one tree, group marks, field limits, the record store | ASSUMED: not in the model | – |
| Mark-copy protection | a row without protection has only routes that the FLOW row has too | PROVED, if the FLOW row is right (§5.3) | `cover_safe`, `copied` |
| Grouping | the union of two trees has the facts of both | PROVED (22 December) | `packed_membership`, `collect_refines` |
| | grouping reaches only states that separate delivery reaches in some order | PROVED, no assumption on the operations. Covers only, no joins of rows | `grouped_is_separate` |
| | in one run, a grouped and a separate run reach the same observers | PROVED, if a wider fact makes wider results | `finished_has_all`, `same_reports` |
| | with a STAR entry, the pair of a dropped fact is not necessary | PROVED with mark kinds, for a route of value moves and cleaners. A counterexample with the CURRENT row | `child_pair_not_needed`, `fields` |
| | with an `[any]` entry, the flow comes later | the class is PROVED, the end is **ASSUMED**, measured | `classification`, `StarGrouping.delay` |
| | a joined row is sent once to each caller | PROVED | `delivered`, `once` in `FlowPublication.lean` |
| Loop readers | the claims of §7.2 | PROVED | `keep_extends`, `keep_reason`, `drop_safe`, `closed_complete`, `loop5` |

**Obligations of the [subsumption guide](guide/subsumption-invariant.md).** Grouping changes no cover, only the order: P2, P3 and P8 are the obligations of §6.4. Three rules change what covers what: mark kinds (the relation), saved answer (a new application point), and protected cover (SA on more rows).

| # | Obligation | Mark kinds | Saved answer | Protected cover |
| --- | --- | --- | --- | --- |
| P1 | a cover keeps the claims | PROVED: `sub_exact`, `subDeeper_exact` | PROVED: `saved_answer_not_cut`, for the readers of own starts | PROVED: `protection_not_read`. The rest is the present law of SA |
| P2, P3 | an insert keeps each claim; the order does not matter | PROVED for the join of two rows (`join_exact`). The full insert law was not checked again | saved rows do not change in a run, so the order in a run has no effect: ARGUED | the same as SA |
| P4 | a covered row adds nothing to a call | from P1 and `call_exact`, for one route | the same theorem: the caller applies the saved row itself | the same as SA |
| P5 | one fact with its starts is sound | PROVED for one route: `star_entry_needs_no_start` | PROVED under `Started` | – |
| P6 | kinds are true | the rule makes no fact kind | no fact kind | no fact kind |
| P7 | no call site is LOSS | **not run**: the census has no mark exclusion (assumption M3 of `any-kinds.md`) | **not run** | **not run** |
| P8 | no source and sink pair is lost across runs | ARGUED: "a FLOW row covers more T rows". Measured in §11.2 | measured in §11.2 | measured in §11.2 |

## 11. Measurements

> All on the prototype. "Endless" is a program that still has demand in the last allowed run, so each number has its run limit. **All rules** is each rule of this file except loop readers.

> **A correction of version 2.** Its generated numbers for CURRENT were not CURRENT. They had the withdrawn hand-off cover for protected rows, by a mistake in the prototype jar. All tables here are measured again
> with the real CURRENT, except where a line says "version 2".

### 11.1 Known programs

Compiled Java in the normal analyzer, run limit F15.

| Program (defect) | CURRENT | All rules |
| --- | --- | --- |
| `twoSteps`, `twoInspects` (5, 6) | confirmed, run limit | **confirmed, F5** |
| `twoInspectsDeep` (6, one more box) | confirmed, run limit | **confirmed, F5** |
| `boxedTwice` (7) | confirmed, run limit | **confirmed, F7** |
| `loop4Throw` (8) | lost | **confirmed, F5** |
| `rendered`, `rootCleaned` (1) | lost | **confirmed, F3** |
| `copied` (4) | lost | **confirmed, F5** |
| `loop5`, `loop5Tail`, `forever5`, `thrown5`, `thrown5Branch` (2) | lost | lost: they need loop readers |
| `recursion5`, `recursionExit5` ([§3.5](#35-the-same-program-with-recursion)) | confirmed, F7 | confirmed, F7 |
| `wrapped` | confirmed, F5 | confirmed, F3 |
| 11 control programs | confirmed | confirmed, the same end |

**Each known program without a loop ends now, with its flows confirmed.** The exception in the model is `deepStep2` ([§4.8](#48-why-programs-did-not-end)).

**Grouping.** The 13 Java programs of the [grouping report](../docs/reports/bidirectional-grouping-jvm-20261223/README.md) include `fields`, the counterexample to grouping:

| Lost, 13 programs | CURRENT | All rules |
| --- | ---: | ---: |
| separate delivery | 4 | **0** |
| grouping | 5 | **0** |

Steps of B4 for the program of [§6.1](#61-why). CURRENT and all rules have the same numbers, and all programs are confirmed in F5:

| Fields × calls | Separate | Grouping |
| --- | ---: | ---: |
| 2 × 3 | 22 | 11 |
| 7 × 3 | 407 | **11** |
| 7 × 4 | 752 | **14** |

### 11.2 Generated programs

> Each family is built to hit one defect, so the numbers are not a rate for real projects. "Lost" is a program with a true flow that the engine does not confirm. Last run F9, 2,044 programs with a flow, new seeds.

**No program loses a flow that CURRENT confirms.**

| Family | Programs | Lost: CURRENT | Own answers alone | All rules | Endless: CURRENT | Own answers alone | All rules |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| copies of one mark | 239 | 12 | 12 | **0** | 0 | 0 | 0 |
| copies of one mark and exact cleaners | 239 | 98 | 97 | **0** | 0 | 0 | 0 |
| cleaners with mixed reaches | 133 | 15 | 15 | **0** | 0 | 0 | 0 |
| cleaners, no loop, 5 families | 1,152 | 243 | 243 | **3** | 23 | 16 | 6 |
| methods called twice, no loop | 90 | 3 | 3 | **3** | 10 | 7 | 7 |
| loops without an exit | 90 | 14 | 2 | **2** | 6 | 15 | 15 |
| loops with an exit | 101 | 5 | 5 | **5** | 25 | 23 | 23 |
| **all** | 2,044 | 390 | 377 | **13** | 64 | 61 | 51 |

*Own answers alone* has exit rows and target ports too.

- **The 13 lost programs.** 9 of them are only slow: F9 is too early for them, and they are confirmed in F11 to F15. The other 4 are loops with defect 2. CURRENT also loses all 13 in F9.
- **New endless programs.** 9, all loops without an exit, all from target ports ([§3.6](#36-the-price)).
- **Demand rows**: 18,062 in CURRENT, −2% with own answers alone, −3% with all rules.
- **Provisional results.** In CURRENT 371 programs have a true flow that is not even provisional. With all rules 4 have one, and the same 4 have it in CURRENT. So no true flow disappeared from a report
- **False flows.** I compared each result with an exact evaluator. 9 programs in CURRENT, 10 with all rules. The 9 are methods called twice: the evaluator samples 3 fields below a source. The new one has cleaners of mixed
  reaches and follows from rule R2.

**Grouping.** The same 2,044 programs, each with separate delivery and with grouping. *Merged* is a program where grouping joined at least one pair of trees. So the switch was on.

| | Last run | Merged | Lost: separate | Lost: grouping | Endless: separate | Endless: grouping |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| All rules | F3 | 830 | 1,459 | 1,459 | 1,587 | 1,587 |
| All rules | F5 | 937 | 578 | **580** | 744 | **747** |
| All rules | F7 | 938 | 83 | 83 | 175 | **180** |
| All rules | F9 | 938 | 13 | 13 | 51 | 51 |
| CURRENT | F9 | 1,199 | 390 | **394** | 64 | 64 |

- **All rules: no flow is lost, 2 flows and 8 ends come one pair of runs later.** This is limit 1 of [§6.6](#66-limits). The 13 lost programs are the same.
- **CURRENT: 4 flows more are lost**, each from confirmed to an empty report. All 4 have the form of `fields`.
- To publish the joined row changes no result here. Demand rows: less than 1% fewer with grouping.
- The programs of §11.3 say little about grouping: their rules copy one field, so only 34 of 411 programs with all rules had something to join. No
  finding differs there, and the 66 chains with a cleaner have the same 14 endless programs in F25. In 3 programs one of the two modes met the time limit, on the overloaded host.

### 11.3 The cost in one run

Programs that make many paths, last run F9.

| Programs | | CURRENT | Own answers alone | All rules |
| --- | --- | ---: | ---: | ---: |
| 103 loops, no cleaner | endless | 34 | 32 | 32 |
| | facts | 201,369 | 0% | 0% |
| | largest growth of one run | | 3.4 times | 3.4 times |
| 78 recursions, no cleaner | endless | 42 | 41 | 41 |
| | facts | 1,150,965 | −1% | −1% |
| 66 chains with a cleaner, **no loop** | lost | 19 | **21** | **0** |
| | endless | 51 | 38 | **21** |
| | ends in CURRENT, endless now | | 0 | **0** |
| | facts | 254,144 | −40% | −34% |
| | largest growth of one run | | none | 4.1 times |
| 82 loops with a cleaner | lost | 15 | 15 | **5** |
| | endless | 12 | 10 | **26** |
| | ends in CURRENT, endless now | | 1 | 16 |
| | facts | 92,613 | −9% | +85% |
| | largest growth of one run | | 1.4 times | 40 times |
| 78 recursions with a cleaner | endless | 33 | 33 | 33 |
| | facts | 1,015,877 | 0% | +13% |

- **Chains with a cleaner** are the subject of [§4.8](#48-why-programs-did-not-end). *Own answers alone* loses 2 flows more than CURRENT there, so it must not land alone.
- **Loops with a cleaner.** I ran the 6 loops with the largest growth again **without their cleaner in CURRENT**. 5 of them then have nearly the same size (within 1.5 times). So this growth is the price of the
  repair: in CURRENT the cleaner hides it. The sixth is the loop of the next table.

**One loop grows faster with own starts.** This is the one loop with 3.4 times in the table. In F13 it has 12 times more facts than CURRENT, the other 102 loops at most 1.24 times, and all 103 loops together +4%. I reduced it:

```java
Obj wrap(Obj x) { Obj n = new Obj(); if (a) n.f = x; else if (b) n.g = x; else n.h = x;   observe(x.g);   return n; }
while (more) { v = wrap(v);   observe(v.g); }          // source: T at v.g and below. Both observers: and below
```

| Facts in one run | F9 | F11 | F13 |
| --- | ---: | ---: | ---: |
| observer in the loop only: CURRENT | 1,248 | 3,792 | 11,472 |
| observer in the loop only: own answers | 1,086 | 3,306 | 10,014 |
| both observers: CURRENT | 1,222 | 1,810 | 3,058 |
| both observers: own answers | 4,128 | 12,432 | 37,392 |

- **The growth is not new.** Each pair of runs asks one field deeper, and with 3 branches this makes 3 times more paths. CURRENT does the same with **one** observer, and in most loops and recursions of this form.
- **Why CURRENT is small with two observers.** The edge too many, `v.g.[any-taint] → observer`, is so wide that it covers each finer demand edge at the hand-off. So it stops the refinement, and it also keeps the
  loop endless.
- The opposite occurs too: with the source at `v` and below, CURRENT is endless and the new engine ends in F9.

So own answers does not bring a new kind of explosion, but it removes a brake that worked by accident. The real brake for branches in a loop does not exist in either engine ([§8](#8-still-open)).

### 11.4 Suites and projects

| Check | All rules |
| --- | --- |
| Dataflow, 3,062 tests | 49 failed, all explained in [§11.5](#115-tests-that-change) |
| JVM dataflow, 460 tests | 2 failed: they describe the CURRENT cleaner |
| Rule conversion, 277 tests | 0 failed |
| Rule suite, 786 tests | 0 failed |
| OWASP Benchmark, one launch | the same 2,633 confirmed findings at the same places. No demand after **F5**, CURRENT needs F7 |
| Stirling-PDF, one launch | the same 33 confirmed findings. Table below |
| Conductor, one launch | the same 7 confirmed findings. Table below |
| ThingsBoard, Go tests | **not run** |

| Check | All rules and grouping |
| --- | --- |
| Dataflow, without the published join | 53 failed: the 49, and 4 that [§11.5](#115-tests-that-change) explains |
| JVM dataflow | 2 failed, the same 2 |
| Rule suite, 786 tests | 0 failed |
| OWASP Benchmark, one launch | the same 2,633 confirmed findings at the same places, no demand after F5. Highest heap after a collection 6.5 GiB, without grouping 6.1 GiB |
| Stirling-PDF, one launch | the same findings as without grouping. Table below |
| Conductor, one launch | the same 7 confirmed findings. Table below |

The host was overloaded, so I give times only for the two projects with pairs. One launch for each column:

| Stirling-PDF | CURRENT | All rules | All rules and grouping |
| --- | ---: | ---: | ---: |
| B6 | 133.1 s | 113.8 s | **7.3 s** |
| F7 | time limit after 786 s | 3.9 s | 5.0 s |
| B8 to F11 | not reached | 31.0 s | 45.9 s |
| all runs | 17 min 22 s, time limit | 4 min 55 s | **3 min 25 s** |
| highest heap after a collection | 4.2 GiB, up to F7 | 5.7 GiB | 5.3 GiB |
| confirmed | 33 | the same 33 | the same 33 |
| provisional | – | 3 | the same 3 |
| load of the host | 18 to 41 | 26 to 45 | 41 to 55 |

- **Grouping makes B6 15 times faster** in this pair. In the older replay of [§6.1](#61-why) it was 3.7 times. The launch with grouping had the most loaded host, so its other runs look slower.
- **F7 is not a gain that I can claim.** This run varies from launch to launch: an engine of 22 December without these rules finished it in 3.7 seconds once, and met the time limit in other launches.
- **CURRENT with grouping, one launch:** B6 took 24.9 seconds, and F7 met the time limit again, after 932 seconds. The same 33 confirmed findings. So grouping alone does not help F7. Both launches of today without
  the other rules stopped in F7, and both launches with them finished it in 5 seconds or less.
- The 3 provisional findings are not new. Four earlier launches that reached F11 have the same 36 findings. A launch that meets the time limit does not report provisional findings.

| Conductor | CURRENT | All rules | All rules and grouping |
| --- | ---: | ---: | ---: |
| F1, B2, F3 | 126 s | 131 s | 152 s |
| B4 | 442 s | **539 s** | 478 s |
| F5 | 92 s | 58 s | 65 s |
| B6 | time limit | time limit | time limit |
| highest heap after a collection | 6.4 GiB | 6.7 GiB | 6.4 GiB |
| confirmed | 7 | the same 7 | the same 7 |

- **Grouping has no clear gain on Conductor.** B4 is 11% faster and the other runs are 15% slower. One launch cannot separate this from the load of the host.
- **Conductor does not complete in any mode.** It reaches the time limit in B6, as on 22 December.
- **B4 can be slower with all rules.** It took 422 and 447 seconds in the CURRENT launches of 22 December, and 442 now. Both launches with all rules are above this. This can be noise, or a cost of the other
  rules. The landing gate must repeat it on a free host.

### 11.5 Tests that change

Each of these tests describes the CURRENT rule. They change together with the spec.

| Tests | Rule | What they say |
| ---: | --- | --- |
| 21 | Own answers | the program **ends earlier** than the test says. 12 `PjAcyclicEndVariantsTest`: F11 to F29 become F7 to F15. 3 `AcyclicTerminationBaselineTest`: for example `nestedSavedReplay` F19 becomes F9, and `protectedGlobalCutGrowth` ends for the first time. 3 programs of the [November catalogue](../docs/reports/bidirectional-termination-baseline-run101-20261118.md) end in F5 and not at the limit of 101 runs. 2 `LoopMarkOriginServiceTest`, and `HiddenRenameDemandGuideTest`, whose helper has no demand rows any more |
| 14 | Own records | a saved MUST row gives a D result for a smaller fact: 7 `RecordDemotionTest`, 2 `LocalRelationApplicationTest`, and 5 comparisons with a reference model that has this law |
| 1 | Own starts | `NaiveClosureFanoutTest`: in the reference model a caller with T at each location also reads the D rows of 17 other callers. The N answers are the same |
| 3 | One precise start | `ModesTest`, `RedesignedInitialEmissionTest`, `RestrictedInitialPolicyTest`: two starts for one fact, and the C5 image |
| 1 | Protected cover | `MustCoverApplyTest`: SA leaves out a protected D reply |
| 7 | Mark kinds | `CleanerTest`, `ReturnFullCleanupTest`, `ReturnFullCleanupEngineTest`, `JIRCallTransferTest`, `JIRLoweredCleanerEffectTest`: T is out *here and below* after an exact cleaner. `CleanerGetterAdmissionSoundnessTest`: a missing result, "documents the unfixed gap, not correct concrete behavior". `SelectedStarCleanerRepairTest`: the finding comes in F3, and with the rule in F1 |
| 4 | Mark-copy protection | an edge with one mark on both sides does not protect its result |
| 4 | Grouping | `PassGroupingSiblingTest`: passes with the published join ([§6.3](#63-publish-the-joined-row)). `PassGroupingSiblingOrderTest`, `PassGroupingReportTest`: an edge that no JVM rule makes ([§6.6](#66-limits)). `DemandRelativeWorkloadControlsTest`: it counts one delivery for each alias field, and now there is **one for all** |

A first form of *one precise start* also failed `HandoffCompactorTest`. That was a real gap: the start that stays did not get the exits of a `*` entry. It is repaired, and the test passes.

## 12. If it is approved

> A plan for a possible next iteration, not a decision. Nothing here is started.

| Land | Rule | Code | Spec text to change |
| --- | --- | --- | --- |
| first | Exit rows | `MethodBlockRuntime.replaySaved` | `method-owned-loop-blocks.md` §3.1: saved rows, not only demand |
| first | Target ports | `BlockBoundaryDemandView.acceptsTarget`, `DemandStore`: one question without a port | `method-owned-loop-blocks.md` §3.1 |
| together | Mark kinds | the mark exclusion of a FLOW leaf: cleaner, join, cover, call | `ap.md`: rule 2 of the primitive dispatch (F75), the sentence "The mark exclusion is not tied to a position", merge rule 2 for marks, T2'. `any-kinds.md`: C2K names the FLOW record as the carrier, and the LJ2 row |
| together | Own starts | `RunMethodCallServices.applySummary` and `bindTarget`: one question, "did this fact make this start?" | `any-kinds.md`: the delivery of rows at a call |
| together | Own records | `LocalRelationApplication.nativeRecordLanes`: the pending lane goes away for a T record | `any-kinds.md`, `pj-pr.md`: the pending demotion |
| together | One precise start | `RestrictedInitialPolicy.emit`, `canStoreInitial`, `canEmitInitial` | `any-kinds.md` §4: one sentence after the C2 table, and the C5 image |
| together | Saved answer | the exit cut of C5 for method results | `any-kinds.md`: C5, with the conditions of §1.6 |
| together | Protected cover | `CrossLayerCover`, one condition goes away | `any-kinds.md`: SA |
| together | Mark-copy protection | `ApOps.applyEdge`, one condition | `ap.md`: the protected results |
| **last** | Grouping | `ConclusionGrouping.kt`, called by `RunMethodCallServices` at the places of [§6.2](#62-the-rule) | `tree-invariance-and-pass-grouping.md`: §5 becomes the engine rule |
| **last** | Publish the joined row | the compaction of summaries, `PublicationIndex` | `flow-publication.md`: from proposed to landed |

No switch would stay in the code.

Gates for the first two landings:

| Gate | First | Together |
| --- | --- | --- |
| New tests | `loop4Throw`, `loop4Tail`, `loop4Mixed`; `forever4`, a generated loop that target ports alone repairs; `recursion5`, `recursionExit5` | each program of §1.8 with its last run; `boxedTwice`; `rendered`, `scrubbed`, `stored`, `getter`, the three controls of §4.1; one test for each condition of §4.6; `copied`, and a copy of all marks that keeps its cover; a static example |
| Against the model | – | the operations of §4 and the conditions of §1 with the Lean model as an oracle |
| Work in one run | – | the loop of [§9.1](#91-precise-start) keeps two starts |
| Convergence | no program without a loop in our suites gets endless | each program without a loop that ends in CURRENT ends, with a limit of F25 |
| Projects, one at a time, with peak memory | OWASP Benchmark, Conductor, Stirling-PDF, ThingsBoard | the same |
| Results | the same confirmed **and** provisional results, except for the flows that are lost or provisional today | the same. A provisional result can disappear ([§1.9](#19-limits-and-hidden-changes)): each one must be explained |

Gates for grouping, after the other rules are in the engine:

| Gate | Condition |
| --- | --- |
| New tests | `fields`, `fieldsSwapped` and the reversed delivery: confirmed in F5. `later`: confirmed by F7. `getters`: 11 steps in B4. `PassGroupingSiblingTest` |
| The order | the generated programs in three orders: separate, reversed, grouped. The same confirmed flows in F9 |
| Projects, one at a time, on a free host | Stirling-PDF, Conductor, OWASP Benchmark. Pairs with and without grouping: time, steps and peak memory of each run |
| Results | the same confirmed and provisional results. **Each confirmed result that becomes provisional in F11 must be shown to you** |
| Gain | Stirling-PDF B6 gets faster, and no other project gets slower. If not, I report it and do not land |

## 13. Questions for the review

1. **Own answers.** Do you agree with the principle of [§1.2](#12-the-idea) in place of precise start?
2. **Saved answer.** It is a cover by saved rows outside SA ([§1.6](#16-saved-answer)). Do you accept it with the condition "the same start, and only the facts that made it"? Without it the other rules still work, but
   more chains with cleaners stay endless.
3. **Target ports.** Is the explanation in [§3](#3-target-ports) sufficient, and do you accept the price of [§3.6](#36-the-price)?
4. **The order.** Exit rows and target ports first, the other three together, and grouping last?
5. **Grouping can delay a flow.** Do you accept that a confirmed result can come one pair of runs later, and can be provisional if F11 is the last run ([§6.6](#66-limits))? Separate delivery has the same delay in
   some orders.
6. **What is next?** I suggest the open cause of [§4.8](#48-why-programs-did-not-end): a T fact `*` that keeps its precision at an exact cleaner.
