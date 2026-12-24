# PROPOSED: fixes for the known defects of the bidirectional engine

24 December 2026 · Status: **proposal for review. The engine has none of these rules.** This is the one spec file for all proposed changes of
this round. It replaces `star-entry-region.md` and the first version of this file (both in commit `0ad994e07`).

| Item | Where |
| --- | --- |
| Defects, with traces run by run | [known-defects-trace-20261224.md](../docs/design/known-defects-trace-20261224.md) |
| Lean models | [`FlowRootExclusion.lean`](lean/ApSpec/FlowRootExclusion.lean) for §4, [`KnownDefectFixes.lean`](lean/ApSpec/KnownDefectFixes.lean) for the other rules. Constructive, axioms `propext` and `Quot.sound` only |
| Prototype, for measurements only | `proto/defect-fixes-bounded-20261224`. Step 1: `-Dprobe.fix=TSX`. Both steps: `-Dprobe.rootx=true -Dprobe.fix=PTSX`. S: precise start, X: exit rows, T: target ports, P: mark-copy protection, `rootx`: mark kinds |

## The proposal in one table

| Step | Rule | Repairs | Root cause | Change |
| --- | --- | --- | --- | --- |
| **1** | [Precise start](#1-precise-start) | defects 5, 6: `twoSteps`, `twoInspects` never end | the start of a precise fact is wider than the fact, so it is DEMAND, in each run again | a MUST fact one field below the entry starts as itself |
| **1** | [Exit rows](#2-exit-rows) | defect 8: `loop4Throw` is lost | a saved row of the exceptional exit is searched at the wrong port | search at the logical exit too |
| **1** | [Target ports](#3-target-ports) | defect 3, one of the two causes of `forever5` | the demand of an observer is asked at the exits of a block, but an observer is inside the block | ask at each port |
| **2** | [Mark kinds](#4-mark-kinds) | defect 1: `rendered` is lost | after an exact cleaner a FLOW row excludes T at **all** locations. The code removes T from **one** | each excluded mark has a kind: this only, below only, this and below |
| **2** | [Mark-copy protection](#5-mark-copy-protection) | defect 4: `copied` is lost | a FLOW row covers a T row that has one route more | a copy of one mark protects its result |
| no | [Loop readers](#6-loop-readers-not-proposed) | defect 2: `loop5` is lost | a loop drops a fact that its own saved row can still use | not ready: the work explodes |
| no | [Defect 7](#71-a-record-that-is-applied-to-a-smaller-fact) | `boxedTwice` never ends | a saved row with a wide premise gives a DEMAND copy of a precise answer | no rule yet |

**My recommendation.** Take step 1 now. Its three rules do not depend on each other and not on step 2. Accept the meaning of the mark kinds, but do not land step 2
before its [convergence problem](#48-the-open-problem-more-programs-do-not-end) has a rule.

**Why this order**

- **Mark kinds** repairs each known loss of defect 1. But 8 of 66 generated programs without a loop end in CURRENT and do not end with it. Code without loops must
  converge.
- **Mark-copy protection** is not safe before mark kinds. Alone it [loses flows](#53-why-it-comes-after-mark-kinds) that CURRENT finds.

**Weak points of step 1**

- Precise start works for one field only. `twoInspectsDeep`, with one more box, stays endless. The form for each depth [explodes](#81-precise-start-at-each-depth).
- Precise start can also leave a program without an end: 1 of 235 and 2 of 66 programs without a loop ([§10.2](#102-generated-programs)).
- Target ports makes more loops run longer ([§10.3](#103-the-cost-in-loops)), and `forever5` itself needs loop readers too.

**Parts.** [Notation](#notation) · [Semantic scope](#semantic-scope) · Step 1: [1](#1-precise-start), [2](#2-exit-rows), [3](#3-target-ports) ·
Step 2: [4](#4-mark-kinds), [5](#5-mark-copy-protection) · Not proposed: [6](#6-loop-readers-not-proposed), [7. Still open](#7-still-open),
[8. Rejected alternatives](#8-rejected-alternatives) · Evidence: [9. Proofs](#9-proofs), [10. Measurements](#10-measurements) ·
[11. If a step is approved](#11-if-a-step-is-approved) · [12. Questions](#12-questions-for-the-review)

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
| protected | a T row that no FLOW row covers |
| exact cleaner | `RemoveMark(T, x)`: removes T from the value `x`, not from its fields |
| rule R2 | CURRENT, `ap.md` §4.7: an exact cleaner does not change a MUST fact |
| endless | the analysis still has demand at the run limit |
| CURRENT, NEW | the engine at `7678afb0f`; the engine with the rule of the section |

`source()` and `observe(x)` have empty bodies. The comment gives their effect. The rules use the concrete paths `x.f` and `x.f.h`. For a longer path, read it in place
of `x`.

## Semantic scope

> What changes, what stays, and the hidden changes that I looked for.

### Selected changes

| Step | Rule | CURRENT | NEW | Forward | Backward |
| --- | --- | --- | --- | --- | --- |
| 1 | Precise start | entry `x.[any] (T)`, added `x.f.[any-taint] (T)` N: start `x.f.* (T)` D | start `x.f.[any-taint] (T)` N | yes | no such fact exists |
| 1 | Exit rows | ZERO enters a block from the exceptional exit: it reads the saved rows at the port of its edge | … and the saved rows at the logical exceptional exit | no | yes |
| 1 | Target ports | a target of a block is handed off if its premise has demand at a **normal** exit port | … at **any** port of this block | yes | yes |
| 2 | Mark kinds: the row | the mark exclusion of a FLOW leaf `*` or `$` is a set of marks | a set of marks with a kind each | yes | yes |
| 2 | Mark kinds: the cleaner | T is out in each leaf | the leaf at the cleaned position gets the kind of the reach | yes | yes |
| 2 | Mark kinds: the call | a T fact gets no result from a row that excludes T | it gets the result of the cleaner in the callee | yes | yes |
| 2 | Mark-copy protection | only an assignment and a cleaner protect their result | also an edge with the **same concrete mark** on both sides, `CopyMark(T, …)` | yes | yes |

### Unchanged

- Tails, layers, field limits, field exclusions, the hand-off and its covers, the order of runs, and the rule that ends the analysis.
- All starts of C2 that the first line does not name: `$`, `*` and `[any]` facts, FLOW facts, MUST facts deeper than one field, and each start at a STAR or EXACT entry.
- What a FLOW row covers. Mark-copy protection changes only which rows are protected.
- The loop restriction.
- Cleaners with the reach `at and below`, cleaners for all marks, cleaners on static bases, a cleaner on a leaf `[any]` or `[any-taint]`, and a cleaner on a T fact.
- The mark requests of run 1.

### Hidden changes that I looked for

| Rule | Possible hidden change | Result |
| --- | --- | --- |
| Precise start | C5 must accept the new start | yes. C5 accepts one field below an `[any]` entry already, but not with a MUST tail |
| Precise start | more start paths, so an explosion | no. The path is the entry and one field, as now (`start_path`) |
| Precise start | new confirmed results | **yes.** 2 test programs without a loop have a provisional finding in CURRENT, in each run. It is confirmed now ([§10.5](#105-tests-that-change)). I checked these flows by hand: they are real |
| Precise start | a D result disappears | yes. All its flows are also flows of the N start (`coarse_start_covers`, `must_start_exact`) |
| Target ports | a pair of another block matches | no. The question is asked in the demand of this block and this entry |
| Mark kinds | equality and hashing | two rows that differ in a kind only are two rows until the join. After a cleaner, a tree with a root leaf and deeper leaves becomes two trees |
| Mark kinds | a FLOW row covers more T rows | possible when a leaf `*` with a kind becomes `[any]` later. The T row of the same route passed the same cleaner, so it is protected. 1,188 programs aim at this: no flow of CURRENT is lost |
| Mark kinds | confirmed results that are not real | **2 more in 341 programs** with mixed cleaners (CURRENT has 2). They follow from the CURRENT rule R2: an exact cleaner does not change a MUST fact. If you do not want them, R2 must change |
| Mark kinds | `$` rows, MUST leaves | found by tests: the conditions of [§4.6](#46-three-conditions-for-below-only) |
| Mark-copy protection | a flow of CURRENT is lost | **yes, without mark kinds** ([§5.3](#53-why-it-comes-after-mark-kinds)). With mark kinds: none |
| Mark-copy protection | more rows | yes, one for each such copy: +5% demand rows in the programs built for it. A copy of **all** marks is not changed |

# Step 1

## 1. Precise start

> Defects 5 and 6. The start of a MUST fact one field below an `[any]` entry. One row of the C2 table in `any-kinds.md` §4. Forward only.

### 1.1 Root cause

```java
void inspect(Obj a, boolean b) {
    Obj w = new Obj();
    w.h = a;
    if (b) deep(w);                 // observer at w.h.f.f and below
    else   observe(w.h);            // and below
}
void twoInspects(boolean b) {
    Obj s = source();               // T at s and in every field below it:  s.[any-taint] (T) N
    inspect(s, b);
    Obj o = new Obj();
    o.f = s;                        // o.f.[any-taint] (T) N
    inspect(o, b);
}
```

Both flows are confirmed in F3. But the analysis never ends: each run hands off the same demand.

```text
F3   demand of inspect:   a.[any] (T) → source
     added  a.[any-taint]   N   →  start  a.[any-taint]  N       good
     added  a.f.[any-taint] N   →  start  a.f.*          D       <-- wider than the fact, so it is DEMAND
     a.f.* → observer, D        →  handed off
B4   the source matches at a.[any] again
F5   demand of inspect:   a.[any] (T) → source                   the same question as in F3
```

For a fact `a.f.g.$` the start `a.f.*` is a good first step: the next backward run finds the source location and gives a deeper entry. For a MUST fact it is not a step.
The source has T at **each** location, so the backward run finds `a.[any]` each time.

`twoSteps` (defect 5) is the same. There the D start is in the first call, and its D result arrives at the second call beside the precise N result.

This is not against the idea "an entry with `*` is precise". The entry here is `[any]`. The `*` is in the **start**: C2 made it from a narrower fact. That is why it has to be D.

### 1.2 Rule

Entry `x.[any] (T)`. One added fact in each row.

| Added fact | Start, CURRENT | Start, NEW |
| --- | --- | --- |
| `x.[any-taint] (T)` N | `x.[any-taint] (T)` N | same |
| `x.f.[any-taint] (T)` N | `x.f.* (T)` D | **`x.f.[any-taint] (T)` N** |
| `x.f.[any-taint] (T)` D | `x.f.* (T)` D | **`x.f.[any-taint] (T)` D** |
| `x.f.[any-taint]/{h} (T)` N | `x.f.* (T)` D | **`x.f.[any-taint]/{h} (T)` N** |
| `x.f.$ (T)` N | `x.f.$ (T)` N | same |
| `x.f.* (T)` D, `x.f.[any] (T)` D | `x.f.* (T)` D | same: the fact is not precise |
| `x.f.g.[any-taint] (T)` N, `x.f.g.$ (T)` N | `x.f.* (T)` D | same ([§8.1](#81-precise-start-at-each-depth)) |

C5 gets the same case:

| Start of the row | Entry of the pair | CURRENT | NEW |
| --- | --- | --- | --- |
| `x.f.[any-taint] (T)` | `x.[any] (T)` | no exits | **the exits of the pair** |

### 1.3 After the fix

```text
F3   added  a.[any-taint]   N   →  start  a.[any-taint]    N  →  observers, N
     added  a.f.[any-taint] N   →  start  a.f.[any-taint]  N  →  observers, N
     no D row is handed off: the analysis ends in F3
```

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

> Defect 3. Which demand a target inside a block needs.

### 3.1 Root cause

```java
void forever5() {
    Obj x = new Obj();
    while (true) {
        fill5(x);        // T at x.f.f.f.f.f
        x = x.f;
        observe(x);
    }
}
```

A pair of a block is stored at one exit port. For a pair with a target as its exit, this port has no meaning: the target is **inside** the block. CURRENT still reads
it, and it asks the **normal** exits only. This loop has none.

```text
F5   demand of the loop block:  x.f.$ (T) → observer, at the artificial ports 16, 17, 18
     the loop finds the target: x.f.$ (T) → observer, D
     is x.f.$ → observer demanded at a normal port?   no   <-- the target is not handed off
F7   ends, empty report
```

### 3.2 Rule

The loop block found the target `x.f.$ (T) → observer`. One demand in each row.

| Demand of this block | CURRENT | NEW |
| --- | --- | --- |
| `x.f.$ (T) → observer`, at a normal exit port | handed off | same |
| `x.f.$ (T) → observer`, at another port of the block | dropped | **handed off** |
| no pair with the premise `x.f.$ (T)`, at any port | dropped | same |

The rule repairs 24 of the 27 lost programs of this form ([§10.2](#102-generated-programs)). **`forever5` itself stays lost**: it also has defect 2, so it needs
[loop readers](#6-loop-readers-not-proposed) too.

`method-owned-loop-blocks.md` §3.1 has a "narrow compatibility hack" for ZERO in the backward direction. This rule does not replace it.

# Step 2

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

### 4.8 The open problem: more programs do not end

> The main acceptance criterion is that code without loops reaches zero demand.

| 66 generated chains of 2 or 3 calls with a cleaner, **no loop**, F9 | CURRENT | Mark kinds |
| --- | ---: | ---: |
| lost | 20 | **0** |
| endless | 50 | **57** |
| facts | 233,942 | 307,977 |

**8 chains end in CURRENT with the right result and do not end with mark kinds**, with up to 15 times the facts in one run. The work grows, but it does not explode: from
F9 to F17 the largest runs grow by 1.7 times (CURRENT: 1.8 times).

**The smallest program:**

```java
static Obj step(Obj x) {
    clean(x);                       // RemoveMark(T, x)
    if (b) return x.f;
    Obj r = new Obj(); r.f = x; return r;
}
void run() { observe(step(step(source()))); }       // source: T at the object and at each field
```

| Body of `step` | Cleaner | CURRENT | Mark kinds |
| --- | --- | --- | --- |
| read or wrap | none | F3 | F3 |
| read or wrap | first, as above | F3 | **endless** |
| wrap only | first | **endless** | endless |
| read or wrap | last | **endless** | endless |
| read only | first or last | F3 | F3 |
| wrap only | last | F3, **flow lost** | F3, confirmed |

So the problem is in CURRENT too. In the second line CURRENT ends for a bad reason: its row excludes T below `x`, so no T fact reaches the second call by this row. With mark kinds the fact
arrives, and two CURRENT rules make a DEMAND copy of it:

| CURRENT rule | In the trace of the second line |
| --- | --- |
| C2, the problem of [§1](#1-precise-start) | F3: `x.f.[any-taint] (T)` N at the entry `x.[any] (T)` starts as `x.f.* (T)` D |
| the exit cut of C5: a result ends one field below the exit of its pair | F5: the pair `x.f.[any] → ret.f.*` cuts `ret.f.f.f.$ (T)` N to `ret.f.f.[any] (T)` D |

Each DEMAND row asks for the flow again, one field deeper, in each run. With precise start **and** without the exit cut this program ends in F3. One of the two is not sufficient.

**This is not the full cause.** With both changes 51 of the 66 chains are still endless. I did not find the other cause. No rule of this file ends the 8 chains.

**A lead.** Without the exit cut, the same 66 chains **without** a cleaner need half of the facts, and all of them end. With the cut, 13 are endless in F9. But the cut is also a guard against
long facts. I did not measure recursion without it.

A test of the present suite shows the problem too: `protectedGlobalCutGrowth`. It is endless in both engines. CURRENT keeps 8 demand rows in each run. Mark kinds has 10 in B4, 31 in B10 and
380 in B76, so its 101 runs need more than the limit of 60 s.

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

# Not proposed, open and rejected

## 6. Loop readers (not proposed)

> Defect 2. When a loop can drop a value. The rule finds the flow, but it costs too much. The cause and the rule are here as input for the work on loops.

### 6.1 Root cause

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

### 6.2 Rule

The demand of the loop is `x.f^3.[any]`, the record of the loop is `x.* → x.f.*`. One grown value at the head in each row:

| Value at the head | A direct reader? | The records bring it to a reader? | CURRENT | With the rule |
| --- | --- | --- | --- | --- |
| `x.f^3.$ (T)` | yes | – | kept | same |
| `x.f.f.$ (T)` | no | yes: `x.f^3.$` | dropped | **kept** |
| `x.g.$ (T)` | no | no: `x.f.g.$`, `x.f.f.g.$` … | dropped | same |

The value is kept in the shape that its reader selects, as in CURRENT. The rule asks only for values that CURRENT drops (`keep_extends`), a kept value has a chain to a reader (`keep_reason`), and no
chain brings a dropped value to a reader (`drop_safe`). The field limit makes the set of values finite.

With the rule B6 keeps `x.f.f.$ (T)`, F7 starts with `x.f^5.$ (T)` N, and the flow is confirmed.

### 6.3 Why it is not ready

A chain that ends at a reader is a good reason to keep **one** value. But a loop that writes one of several fields makes many values, and each of them has such a chain when the demand
is wide.

- In 37 such loops, **8 do not end within 20 seconds.** CURRENT needs less than 7 seconds for each.
- 4 loops with an exit become endless. Of the 31 loops in [§10.3](#103-the-cost-in-loops), 12 still have demand in F19, and not 2.
- It repairs 4 more programs of the two loop families in [§10.2](#102-generated-programs) (11 → 9 and 3 → 1).

It needs a bound that says how many values a reader can keep.

## 7. Still open

> What no rule of this file repairs. The convergence problem of the mark kinds is in [§4.8](#48-the-open-problem-more-programs-do-not-end).

### 7.1 A record that is applied to a smaller fact

Defect 7, `boxedTwice`: [the trace](../docs/design/known-defects-trace-20261224.md#8-a-record-that-is-applied-to-a-smaller-fact).
**A program without a loop that repeats a demand, in CURRENT and with all rules.**

```text
records of boxSome:   x.* (FLOW) → N ret.f.f.* (FLOW)         x.[any-taint] (T) → N ret.f.f.[any-taint] (T)

F9   boxTwice: v.f.f.[any-taint] (T) N  goes to the second call
     the FLOW record gives   r.f.f.f.f.[any-taint]   N       precise
     the T record gives      r.f.f.[any-taint]       D       <-- its premise is wider than the fact
     r.f.f.[any-taint] D → observer, D → handed off
B10  the source matches at a.[any]
F11  the same as F9
```

The premise of the T record holds if T is at **each** location of `x`. The fact says this for `x.f.f` and below only. So the engine gives the result as D and wants a later run to
answer it. No later run can: a record makes no demand pair for the callee, so `boxSome` gets no better start.

A repair must say when the N results of the other records answer the D result. That is a cover question, and the November and December rounds show how easily a cover loses a
pair. The simple form, an N call result covers the equal D result, does not repair this program.

Precise start can uncover this defect. In one generated program (`twice 105`) CURRENT ends and precise start does not. It gives a precise start, so a precise fact arrives at a call where a DEMAND
fact arrived before, and a record with a wider premise is applied to it.

### 7.2 The common form

**Defect 6 with more boxes, defect 7 and the 8 chains of §4.8 have the same form: a DEMAND copy beside a precise NORMAL answer, in code without loops.** Each has another rule that makes the copy:

| Program | The DEMAND copy comes from |
| --- | --- |
| `twoInspectsDeep` | the first-field start for a fact two fields deep ([§8.1](#81-precise-start-at-each-depth)) |
| `boxedTwice` | a record with a premise wider than the fact |
| `step(step(source()))` with a cleaner | the first-field start and the exit cut of C5, and a cause that I did not find |

This is my proposal for the next design round: **when does a precise NORMAL answer make the DEMAND copy beside it unnecessary?**

### 7.3 Smaller points

- **More programs without an end.** The [November catalogue](../docs/reports/bidirectional-termination-baseline-run101-20261118.md) has more programs without a loop that no rule here ends. I did not trace them in this round.
- **Slow convergence.** Four generated programs without a loop end only in F11, in each mode. A method wraps its own result and calls the same method again, and each pair of runs refines one field.
- **Loops.** Many generated loops do not end within 9 runs in any mode. This is the known behavior of loops with a growing fact.
- **Static fields.** The mark kinds keep the CURRENT rule for a cleaner on a static base. The same loss is possible there. I did not look for an example, and no generated program uses a static field.
- **Grouping.** With mark kinds, grouping gives the same confirmed results as separate delivery in 1,527 generated and 13 Java programs. This is evidence, not the proof that grouping is safe. The
  rule removes the known cause of a grouping loss.
- **The `$` start of C2 at a STAR entry.** With three kinds the FLOW record also carries the location of the entry. So this start could be redundant. I did not test it, and it is not part of the proposal.

## 8. Rejected alternatives

### 8.1 Precise start at each depth

> For defects 5 and 6. Each `$` and each MUST fact starts as itself, at each depth. It is exact too, and it ends `twoInspectsDeep` in F5. But the first field is not only a coarse start: **it is a guard.**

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
starts, CURRENT and the proposed form:   x.f.*   x.g.*                                    2
starts, at each depth:                   one for each path                                16, and 2^d for d fields
```

The existing test `LoopOutputRestrictionTest`, "binary path family has two retained first-field images", states the guard. It failed with the deep form: 16 instead of 2. The rule suite (786 tests)
and OWASP Benchmark did **not** show the explosion. So I made programs for this case. All with the last run F9, against the engine with mark kinds:

| Form of the rule | Loops, 107 programs: facts | Largest run of one program | Recursion, 72 programs: facts | Largest run | `twoInspectsDeep` |
| --- | ---: | ---: | ---: | ---: | --- |
| **proposed: one field, MUST only** | **+5%** | **1.4 times** | **+7%** | **1.4 times** | endless |
| each depth, MUST only | 2.8 times | 9.8 times | – | – | endless: `$` facts |
| each depth, MUST and `$` (57 programs) | 6.5 times | 24 times | – | – | F5 |
| … at most half of the field limit below the entry | 3.2 times | 12.5 times | – | – | F5 |
| … and one field at the head of a loop | +4% | 4.6 times | **5.7 times** | **277 times** | F5 |
| one field, and only the start of the finest entry | 0% | 1.4 times | – | – | F5, but by luck |

- **The head of a loop.** An exception for loops is sufficient for loops. But a recursive method has no loop head, and the engine does not know which methods are recursive.
- **The finest entry.** The backward run gives the entries `a.[any]` and `a.f.[any]`. With the finer one only, one field for each entry is sufficient. But the store drops the finer entry when the wider
  one arrives first. For two boxes the order is good, for three boxes it is not. This is the better start for a next round: how can a finer demand stay beside a wider one, without the same explosion in the demand?

### 8.2 New starts below a STAR entry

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

### 8.3 Other forms

| Alternative | For | Judgment |
| --- | --- | --- |
| The kind *this only* alone | defect 1 | It repairs the same 1,527 programs equally and does not need the conditions of §4.6. But a below cleaner stays inexact, and the rule is not the same for each reach. **The smaller change, if you prefer it** |
| Apply the pair `x.f.* (T) → ret.f.* (T)` as a record | defect 1 | The pair is precise, but it is D: a start for T with the tail `*` is always D. An N start would confirm wrong results. The row needs a separate bit "this row is exact". Not modeled, not measured |
| No change | defect 1 | loses real flows without a warning |
| Loop readers for each grown value | defect 2 | finds nothing more than §6, takes nearly twice the time, and 3 programs have fewer results at the time limit |
| Loop readers for concrete marks only | defect 2 | the same results as §6. An extra condition without a gain |
| An N call result covers the equal D call result | defects 5, 7 | nothing on top of precise start, and it repairs no program of defect 7. It is also a new cover |
| Protect each T row | defect 4 | not built. It ends the cover of T rows by the FLOW row, so it costs rows for no reason |

# Evidence

## 9. Proofs

> PROVED: a kernel theorem for all inputs of the model. ARGUED: a text argument. ASSUMED: neither. No model has the runs of the engine, so **convergence is measured only.**

| Rule | Claim | Status | Where |
| --- | --- | --- | --- |
| Precise start | the N start has the locations of the fact, not more and not less | PROVED | `must_start_exact` |
| | it replaces the D start: all its locations are locations of the D start, and not the reverse | PROVED | `coarse_start_covers`, `coarse_start_more` |
| | the number of start paths does not grow; a deeper fact keeps its start | PROVED | `start_path`, `deeper_same` |
| | the rows of the table in §1.2 | PROVED, computed | `spec_starts` |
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
| Loop readers | the claims of §6.2 | PROVED | `keep_extends`, `keep_reason`, `drop_safe`, `closed_complete`, `loop5` |

**Obligations of the [subsumption guide](guide/subsumption-invariant.md).** Only the mark kinds change the relation "covers", because they change the exclusion that the relation reads.

| # | Obligation | Status |
| --- | --- | --- |
| P1 | a cover keeps the claims | PROVED: `sub_exact`, `subDeeper_exact` |
| P2, P3 | an insert keeps each claim; the order does not matter | PROVED for the join of two rows (`join_exact`). The full insert law was not checked again |
| P4 | a covered row adds nothing to a call | follows from P1 and `call_exact`, for one route |
| P5 | one fact with its starts is sound | PROVED for one route: `star_entry_needs_no_start` |
| P6 | kinds are true | the rule makes no fact kind |
| P7 | no call site is LOSS | **not run**: the census has no mark exclusion (assumption M3 of `any-kinds.md`) |
| P8 | no source and sink pair is lost across runs | ARGUED: the hidden change "a FLOW row covers more T rows". Measured in §10.2 |

## 10. Measurements

> All on the prototype. **Step 1**: precise start, exit rows and target ports only. **Both steps**: these three, mark kinds and mark-copy protection. "Endless" is a program that still has demand in the last allowed run.

### 10.1 Known programs

Compiled Java in the normal analyzer, run limit F15.

| Program (defect) | CURRENT | Step 1 | Both steps |
| --- | --- | --- | --- |
| `twoSteps`, `twoInspects` (5, 6) | confirmed, run limit | **confirmed, F3** | confirmed, F3 |
| `loop4Throw` (8) | lost | **confirmed, F5** | confirmed, F5 |
| `rendered`, `rootCleaned` (1) | lost | lost | **confirmed, F3** |
| `copied` (4) | lost | lost | **confirmed, F5** |
| `loop5`, `forever5`, `thrown5` (2) | lost | lost | lost: they need loop readers |
| `twoInspectsDeep` (6, one more box), `boxedTwice` (7) | confirmed, run limit | run limit | run limit |
| 11 control programs | confirmed | confirmed, the same end | confirmed, the same end |

The 13 Java programs of the [grouping report](../docs/reports/bidirectional-grouping-jvm-20261223/README.md) include `fields`, the counterexample to grouping. With mark kinds alone:

| Lost, 13 programs | CURRENT | Mark kinds |
| --- | ---: | ---: |
| separate delivery | 4 | **0** |
| grouping | 5 | **0** |

### 10.2 Generated programs

> Each family is built to hit one defect, so the numbers are not a rate for real projects. "Lost" is a program with a true flow that the engine does not confirm.

**No program of this section loses a flow that CURRENT finds**, in any column. All columns are one new launch with one baseline.

| Family, last run | Programs | Lost: CURRENT | Step 1 | Both steps | Endless: CURRENT | Step 1 | Both steps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| copies of one mark, F9 | 594 | 42 | 42 | **0** | 0 | 0 | 0 |
| copies of one mark and exact cleaners, F9 | 594 | 254 | 254 | **0** | 0 | 0 | 0 |
| cleaners with mixed reaches, F9 | 341 | 38 | 38 | **0** | 1 | 1 | 1 |
| 9 families with cleaners, no loop, F9 | 1,421 | 369 | 369 | **2** | 39 | 39 | 39 |
| methods called twice, no loop, F21 | 235 | 0 | 0 | 0 | 3 | **2** | 2 |
| loops without an exit, F9 | 232 | 27 | **3** | 3 | 16 | **47** | 47 |
| loops with an exit, F9 | 265 | 11 | 11 | 11 | 62 | 62 | 62 |

- **9 families.** An earlier launch had 1,527 programs of these families and the limit F21: 349 are lost in CURRENT, 2 with mark kinds, **0 with both steps**. So the 2 programs in the table need more runs. Grouping gave
  the same results.
- **Methods called twice.** Precise start ends 2 programs, and 1 program that ends in CURRENT gets no end ([§7.1](#71-a-record-that-is-applied-to-a-smaller-fact)).
- **Demand rows.** Step 1: −16% for the methods called twice. Both steps: +5% for the copies of one mark. In the other families between −5% and +1%.

**False flows.** I compared each result with an exact evaluator.

| Set | More than the evaluator finds: CURRENT | Step 1 | Both steps | Cause |
| --- | ---: | ---: | ---: | --- |
| cleaners with mixed reaches | 2 | 2 | **4** | rule R2 of CURRENT: an exact cleaner does not change a MUST fact. With R2 in the evaluator: 0 in each column |
| methods called twice | 24 | 24 | 24 | the evaluator samples 3 fields below a source. With 8 fields: 0 |
| loops, 2 programs | 2 | 2 | 2 | the same results in each column. I did not check them by hand. The evaluator stops at 7 fields |

### 10.3 The cost in loops

Programs that make many paths, last run F9. The first two lines write one of several fields.

| Programs | | CURRENT | Step 1 | Mark kinds | Both steps |
| --- | --- | ---: | ---: | ---: | ---: |
| 116 loops, no cleaner | endless | 36 | 34 | 36 | 34 |
| | facts | 236,144 | +6% | 0% | +6% |
| 71 recursions, no cleaner | endless | 39 | 39 | 39 | 39 |
| | facts | 649,380 | +9% | 0% | +9% |
| 66 chains with a cleaner, **no loop** | lost | 20 | 18 | **0** | 0 |
| | endless | 50 | 52 | **57** | 57 |
| | ends in CURRENT, endless now | | 2 | **8** | 8 |
| | facts | 233,942 | −4% | +32% | +28% |
| | largest growth of one run | | 1.8 times | 15 times | 16 times |
| 82 loops with a cleaner | lost | 15 | 15 | **5** | 5 |
| | endless | 13 | 14 | **30** | 33 |
| | ends in CURRENT, endless now | | 2 | 18 | 20 |
| | facts | 91,294 | +10% | 2.0 times | 2.3 times |
| | largest growth of one run | | 5.4 times | 46 times | 74 times |
| 99 recursions with a cleaner | endless | 41 | 41 | 41 | 41 |
| | facts | 1,333,185 | +11% | +28% | +40% |

- Two recursions are not in the table: both reach the time limit of 20 seconds in CURRENT.
- **One part of the cost of mark kinds is the price of the repair**: a flow that is not lost makes facts. Without its cleaners, the same set of loops had 28 endless programs in CURRENT. The other part is the
  problem of [§4.8](#48-the-open-problem-more-programs-do-not-end).
- **Target ports.** 31 of the 232 loops without an exit are endless in F9 only with this rule. CURRENT drops the target there, so it ends early. With the limit F19, **2 of the 31 still have demand.** In 27 of
  the 31 CURRENT had confirmed the flow already, so there the rule costs runs and gives nothing.

### 10.4 Suites and projects

| Check | Step 1 | Both steps |
| --- | --- | --- |
| Rule suite, 786 tests | 0 failed | 0 failed |
| Dataflow, 3,062 tests | 16 failed, all from precise start | 26 failed: 25 describe a CURRENT rule, 1 is the time-out of `protectedGlobalCutGrowth` (§4.8) |
| JVM dataflow, 460 tests | 0 failed | 2 failed: they describe the CURRENT cleaner |
| Rule conversion, 277 tests | 1 failed: `BidiPropagatorFieldsTest`. It exists on the prototype branch only and shows defect 1 | 0 failed |
| OWASP Benchmark, one launch | the same 2,633 findings at the same places, no demand after F7, as CURRENT | the same |
| Conductor, Stirling-PDF, ThingsBoard, Go tests | **not run** | **not run** |

The host was overloaded, so I give no times. The root package was run only with the first prototype of mark kinds: 22 of its 1,115 tests fail also without the rule, and 57 Go tests could not start.

### 10.5 Tests that change

Each of these tests describes the CURRENT rule. They change together with the spec.

| Rule | Tests that fail | What they say |
| --- | ---: | --- |
| Exit rows, target ports | 0 | |
| Precise start | 16 | 5 compare the C2 table with the Lean model of `any-kinds.md`; 5 check single starts or a reference closure with the present C2; 6 show a repeated demand |
| Mark kinds | 5 + 2 | `CleanerTest`, `ReturnFullCleanupTest`, `ReturnFullCleanupEngineTest`, `JIRCallTransferTest`, `JIRLoweredCleanerEffectTest`: T is out *here and below* after an exact cleaner. `CleanerGetterAdmissionSoundnessTest`: a missing result, "documents the unfixed gap, not correct concrete behavior". `SelectedStarCleanerRepairTest`: the finding comes in F3, and with the rule in F1 |
| Mark-copy protection | 4 | an edge with one mark on both sides does not protect its result |

**The 6 tests with a repeated demand** make three calls in a row, without a loop. Most of them are in the [November catalogue](../docs/reports/bidirectional-termination-baseline-run101-20261118.md) of programs without an end:

| Test | CURRENT | Precise start |
| --- | --- | --- |
| `AlternatingConditionalCycleTest`, `ExcludedGuardCycleTest` | run 101, the finding is provisional | **F3, confirmed** |
| `DifferentUniformReplyCycleTest`, `ProvisionalMustReplayCycleTest`, `ProvisionalUniformReplayCycleTest` | run 101 | **F3** |
| `ConditionalMarkMayCycleTest` | F5 | F3 |

## 11. If a step is approved

> A plan for a possible next iteration, not a decision. Nothing here is started.

| Step | Rule | Code | Spec text to change |
| --- | --- | --- | --- |
| 1 | Precise start | `RestrictedInitialPolicy.emit` and `canEmitInitial`, in forward runs only. The prototype has no condition on the direction, because a backward run has no MUST fact | `any-kinds.md` §4: one row of the C2 table, and the C5 image |
| 1 | Exit rows | `MethodBlockRuntime.replaySaved` | `method-owned-loop-blocks.md` §3.1: saved rows, not only demand |
| 1 | Target ports | `BlockBoundaryDemandView.acceptsTarget`, `DemandStore`: one question without a port | `method-owned-loop-blocks.md` §3.1 |
| 2 | Mark kinds | the mark exclusion of a FLOW leaf: cleaner, join, cover, call | `ap.md`: rule 2 of the primitive dispatch (F75), the sentence "The mark exclusion is not tied to a position", merge rule 2 for marks, T2'. `any-kinds.md`: C2K names the FLOW record as the carrier, and the LJ2 row |
| 2 | Mark-copy protection | `ApOps.applyEdge`, one condition | `ap.md`: the protected results |

No switch would stay in the code.

| Gate | Step 1 | Step 2 |
| --- | --- | --- |
| New tests | `twoSteps`, `twoInspects`; the loop of §8.1 keeps two starts; `loop4Throw`, `loop4Tail`, `loop4Mixed`; `forever4` and a generated loop that target ports alone repairs | `rendered`, `scrubbed`, `stored`, `getter`, the three controls of §4.1; one test for each condition of §4.6; `copied`, and a copy of all marks that keeps its cover; a static example |
| Against the model | – | the operations of §4 with the Lean model as an oracle |
| Work in one run | the programs of §8.1 as a permanent test. No other test or project showed the explosion | the same |
| Convergence | no program without a loop in our suites gets endless | **each program of §4.8 that ends in CURRENT ends** |
| Projects, one at a time, with peak memory | OWASP Benchmark, Conductor, Stirling-PDF, ThingsBoard | the same |
| Results | the same confirmed **and** provisional results, except for the flows that are lost or provisional today | the same |

## 12. Questions for the review

1. **The order.** Do you agree to take step 1 first, and to let step 2 wait for a rule for its convergence problem?
2. **Precise start.** Do you accept the small form? It repairs `twoSteps` and `twoInspects`, but not one more box, and 3 generated programs without a loop get no end.
3. **Target ports.** I recommend it, because a target without a row is a lost flow without a warning. The price is more runs for loops without an exit. Do you accept it?
4. **Mark kinds.** Three kinds, or *this only* alone? I recommend three: "the kind is the reach of the cleaner" is one sentence, and the FLOW row is exact for each of them.
5. **Loop readers.** I recommend not to take it in this form. Is `loop5` important enough for a design round of its own?
6. **What is next?** I suggest one design round for the question of [§7.2](#72-the-common-form). It decides step 2.
