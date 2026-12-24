# Ten known defects of the bidirectional engine: facts inside the code

Date: 24 December 2026. Engine: `saloed/bidirectional` at `7678afb0f` (the two rules of 23 December are withdrawn).
All programs are compiled Java, analyzed by the real JVM interpreter. No program uses pass grouping.
Field limits: `1, 1, 2, 3, …, 14` for F1, B2, F3, B4, …, F15.

**Result.** Seven defects lose a real flow. Three defects repeat a demand forever in code without loops.

| # | Program | The engine now | Correct | What fails |
| --- | --- | --- | --- | --- |
| [1](#1-a-star-entry-after-a-mark-reset) | `rendered` | ends in F3, empty report | confirmed | C2 gives no start below a concrete STAR entry |
| [2](#2-a-deep-source-in-a-loop) | `loop5` | ends in F7, empty report | confirmed | the loop restriction drops a fact one step before the entry that needs it |
| [3](#3-a-deep-source-in-a-loop-without-an-exit) | `forever5` | ends in F7, empty report | confirmed | the row to the observer is not handed off |
| [4](#4-a-copy-of-one-mark) | `copied` | ends in F3, empty report | confirmed | a FLOW row covers a row for T that has one more copy |
| [5](#5-an-acyclic-program-that-repeats-a-demand) | `twoSteps` | run limit, confirmed | confirmed, no demand left | a DEMAND copy of a NORMAL fact at a call |
| [6](#6-the-same-end-with-two-entries) | `twoInspects` | run limit, confirmed | confirmed, no demand left | a DEMAND start beside a NORMAL start |
| [7](#8-a-record-that-is-applied-to-a-smaller-fact) | `boxedTwice` | run limit, confirmed | confirmed, no demand left | a DEMAND result of a saved row beside a NORMAL result |
| [8](#9-a-loop-before-an-exception) | `loop4Throw` | ends in F3, empty report | confirmed | the backward run does not enter the loop |
| [9](#10-an-inner-loop-at-the-end-of-a-loop) | `nestedDirect` | ends in F3, empty report | confirmed | the backward run passes the empty region after the inner loop and leaves the outer loop |
| [10](#11-a-continue-before-an-inner-loop) | `continueBeforeLoop` | ends in F3, empty report | confirmed | the backward run does not take the edge of `continue` as an entry |

[Section 7](#7-what-rule-1-adds) traces `wrapped`. This program converges now. It repeats a demand only with rule 1,
the first idea for defect 1.

Defects 7 to 10 were found while the fixes for the others were tested.

**Proposed fixes.** None of them is approved to land or in the engine. All of them are in [one proposal](../../spec/known-defect-fixes.md). It repairs the defects 1 and 4 to 10 as traced here.
The rule for defect 2 (loop readers) finds the flow, but its cost explodes in some loops, so it is not proposed. `forever5` needs one graph and loop readers.
Exit rows, region boundaries and one graph land first. The next three belong together: mark kinds without own answers [makes programs endless](../../spec/known-defect-fixes.md#48-why-programs-did-not-end), and
own answers or mark-copy protection without mark kinds [loses other flows](../../spec/known-defect-fixes.md#53-why-it-comes-after-mark-kinds).
The traces with the proposed rules are in the [raw files](known-defects-trace-20261224/README.md), folder `fixed`.

| Defect | Proposal | Root cause in one sentence |
| --- | --- | --- |
| 1 | [mark kinds](../../spec/known-defect-fixes.md#4-mark-kinds): a kind for each excluded mark | a FLOW row excludes T in all locations, where the code removes T from one |
| 2 | [loop readers](../../spec/known-defect-fixes.md#8-loop-readers-not-proposed) | the loop does not see its own saved rows as readers of a fact. **Not ready** |
| 3 | [one graph](../../spec/known-defect-fixes.md#3-one-graph) | the backward graph has artificial edges from the loop to the exceptional exit, and the forward graph does not |
| 4 | [mark-copy protection](../../spec/known-defect-fixes.md#5-mark-copy-protection) | a rule that copies one mark makes a route that the FLOW row does not have |
| 5, 6, [7](#8-a-record-that-is-applied-to-a-smaller-fact) | [own answers](../../spec/known-defect-fixes.md#1-own-answers) | a precise fact gets a DEMAND copy of an answer that is known, or that belongs to another fact: from the start of another fact (6), or from a saved row with a wider premise (5, 7) |
| [8](#9-a-loop-before-an-exception) | [exit rows](../../spec/known-defect-fixes.md#2-exit-rows) | the saved row of the block after the loop is stored at one port of the exceptional exit and searched at another |
| [9](#10-an-inner-loop-at-the-end-of-a-loop), [10](#11-a-continue-before-an-inner-loop) | [region boundaries](../../spec/known-defect-fixes.md#7-region-boundaries) | the engine forgets that the repeat edge of a loop enters each region inside the loop |

Defects 5, 6 and 7 have one common form: **a DEMAND copy of a fact that a NORMAL fact covers stays alive and asks for the
same flow again.** In 6 a start makes the copy, in 5 and 7 a saved row. The program `wrapped` of
[section 7](#7-what-rule-1-adds) has this form too, but only with rule 1.

## Notation

```text
T                    the mark of the rules
(T) / (FLOW)         a fact for mark T / for all marks;  (FLOW\T): for all marks except T
N / D                NORMAL / DEMAND layer
$  *  [any]  [any-taint]    EXACT, STAR, MAY and MUST tails
f^5                  f.f.f.f.f
F1, B2, F3           forward and backward runs
Demand in            the pairs from the last run:  entry → exit
Added                the facts that the callers deliver
Emitted              the start facts that C2 selects from "Added" at the entries of "Demand in"
Record / Demand out  the published N rows / the published D rows:  premise → conclusion
target               the row "premise → observer", D: an observer was reached provisionally
protected            the row for T is beside a FLOW row that excludes T
<-- lost             the step that fails
```

"source" and "observer" in a pair are the ends of the flow: the engine writes them as `ZERO` or as a target.
The emitters and observers have empty bodies. The rule in the comment stands for the effect of the real method.

A forward listing reads from top to bottom. A backward listing reads **from bottom to top**: "Demand in", "Added"
and "Emitted" are below the block, and "Record" and "Demand out" are above it. A comment on a statement gives the
facts after this statement in the direction of the run. `ZERO → ZERO` and the identity rows `x.* → x.*` are not shown. The premise of a fact
in an entry method is ZERO.

Each fact was printed by the engine. The raw files are in
[known-defects-trace-20261224](known-defects-trace-20261224); the engine's local indices are replaced here by the Java
names.

```java
class Obj { Obj f, g, h, c; }
```

## 1. A STAR entry after a mark reset

```java
static Obj pass(Obj x) { return x; }
static Obj render(Obj x) { return pass(x); }
static void rendered() {
    Obj s = sourceFG();        // emitter: T at result.f.g
    Obj r = render(s);
    Obj part = r.f;
    observeBelow(part);        // observer: T at part or below
}
```

```text
pass(x):  RemoveMark(T, result)                                    the engine adds this reset
          AssignMark(T, result) if ContainsMark(T, arg(0).[*])     the user rule
```

This is the form of the shipped propagator `$RES = (Object $*OBJ).toString()`. The flow is real: `T` stays at `f.g`
of one object. The reset removes `T` from `result` only.

### F1 · forward · field limit 1

```java
// Demand in    none
static void rendered() {
    Obj s = sourceFG();        // T at s.f.g is cut:  D s.f.[any] (T)
    Obj r = render(s);         // D r.[any] (T) from the user rule: in the shape s.f.[any], T is somewhere below s
    Obj part = r.f;            // D part.[any] (T)
    observeBelow(part);        // target ZERO → observer
}

// Added        D x.f.[any] (T)
// Emitted      N x.* (FLOW),  D x.* (T)          the policy starts of run 1
static Obj render(Obj x) {
    return pass(x);            // N ret.* (FLOW\T)       the reset excludes T for the whole row
}                              // D ret.$ (T),  D ret.[any] (T)
// Record       x.* (FLOW) → ret.* (FLOW\T)
// Demand out   x.* (T) → ret.$ (T),   x.* (T) → ret.[any] (T)
```

### B2 · backward · field limit 1

```java
static void rendered() {
    Obj s = sourceFG();        // source hit at s.f.g
    Obj r = render(s);         // N s.f.$ (T),  D s.f.[any] (T)
    Obj part = r.f;            // N r.f.$ (T),  D r.f.[any] (T)
    observeBelow(part);        // N part.$ (T),  D part.[any] (T)
}

// Record       ret.f.$ (T) → x.f.$ (T)
// Demand out   ret.f.* (T) → x.f.* (T)
static Obj render(Obj x) {
    return pass(x);            // N x.f.$ (T),  D x.f.* (T)
}
// Emitted      N ret.f.$ (T),  D ret.f.* (T)
// Added        N ret.f.$ (T),  D ret.f.[any] (T)
// Demand in    ret.$ (T) → x.* (T),   ret.[any] (T) → x.* (T)
```

### F3 · forward · field limit 2

```java
static void rendered() {
    Obj s = sourceFG();        // N s.f.g.$ (T)          now it fits
    Obj r = render(s);         // nothing                <-- lost
    Obj part = r.f;            // nothing
    observeBelow(part);        // nothing: no target, no demand. The analysis ends with an empty report.
}

// Demand in    x.f.* (T) → ret.f.* (T)            the only pair for T
// Added        N x.f.g.$ (T)
// Emitted      none                               <-- lost: C2, x.f.g is below the STAR entry x.f.*
static Obj render(Obj x) { return pass(x); }
```

Two carriers are possible, and both fail:

| Carrier of `T` from `s.f.g` to `r.f.g` | Why it fails |
| --- | --- |
| the saved F1 record `x.* (FLOW) → ret.* (FLOW\T)` | it excludes `T`. The reset is exact, but a FLOW row has one mark exclusion for all its locations |
| a start of the pair `x.f.* (T)` | [`RestrictedInitialPolicy.kt:43`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt#L43) gives a start below a STAR entry in run 2 only. It assumes that the FLOW row carries the location |

With grouping this defect is the reason for the [`fields` counterexample](../reports/bidirectional-grouping-jvm-20261223/README.md):
separate delivery has one more entry that hides the defect.

## 2. A deep source in a loop

```java
static void loop5(int n) {
    Obj x = new Obj();
    for (int i = 0; i < n; i++) {
        fill5(x);              // emitter: T at x.f^5
        x = x.f;               // the old x is x, the new value is y
        observe(x);            // observer: T at y
    }
}
```

The flow is real: `T` is set at `f^5`, and after five steps `x = x.f` it is at `x`. With four fields (`loop4`) the
engine confirms the flow in F5. In the listings `y` is the value of `x` after `x = x.f`, and "head" is the start of
an iteration. The block "head → head" is one iteration.

### F1 · forward · field limit 1

```java
// Demand in    none
// Emitted      x.* (FLOW),  D x.* (T),  ZERO
{   fill5(x);                  // T at x.f^5 is cut:  ZERO → D x.f.[any] (T)
    x = x.f;                   // ZERO → D y.[any] (T);    x.* (T) → D y.[any] (T)
    observe(y);                // target ZERO,  target x.* (T)
}
// Demand out   ZERO → x.[any] (T);   x.* (T) → x.[any] (T);   target ZERO;   target x.* (T)
```

### B2 · backward · field limit 1

```java
// Record       observer → x.f.$ (T)                   one step back from the observer
//              x.* (FLOW) → x.f.* (FLOW)              one step back for every mark
// Demand out   x.f.$ (T) → source,   x.f.* (T) → source
{   fill5(x);                  // D x.f.[any] (T) reads the source at x.f^5
    x = x.f;                   // from the observer: N x.f.$ (T);   x.f.$ (T) → D x.f.[any] (T), cut
    observe(y);                // N y.$ (T)
}
// Emitted      x.f.$ (T),  x.f.* (T),  x.$ (FLOW)
// Demand in    x.[any] (T) → x.* (T),   x.[any] (T) → source,   observer → x.* (T),   observer → source
```

### F3 · forward · field limit 2

```java
// Demand in    x.f.[any] (T) → x.f.$ (T),   x.f.[any] (T) → x.f.* (T)
//              source → x.f.$ (T),   source → x.f.* (T),   x.f.$ (T) → observer
// Emitted      D x.f.$ (T),  D x.f.* (T),  ZERO
{   fill5(x);                  // cut:  ZERO → D x.f.f.[any] (T)
    x = x.f;                   // ZERO → D y.f.[any] (T);  x.f.$ (T) → D y.$ (T);  x.f.* (T) → D y.* (T)
    observe(y);                // target x.f.$ (T),  target x.f.* (T)
}
// Demand out   ZERO → x.f.[any] (T),   ZERO → x.f.$ (T),   x.f.* (T) → x.* (T),   target x.f.$ (T)
```

### B4 · backward · field limit 3

```java
// Record       observer → x.f.$ (T)
// Demand out   x.f.f.* (T) → source
{   fill5(x);                  // D x.f.f.f.* (T) reads the source at x.f^5
    x = x.f;                   // x.f.$ → N x.f.f.$;   x.f.f.$ → N x.f.f.f.$;   x.f.f.* → D x.f.f.f.*
    observe(y);                // N y.$ (T)
}
// Emitted      x.f.$ (T),  x.f.f.$ (T),  D x.f.f.* (T)
//              no x.f.* (T) from the STAR entry x.* (T): defect 1 is also here
// Demand in    x.f.[any] (T) → source,   x.f.$ (T) → source,   x.* (T) → x.f.* (T),   observer → x.f.$ (T)
```

The rows `x.f.$ → x.f.f.$` and `x.f.f.$ → x.f.f.f.$` are correct steps of the real flow. No exit of "Demand in" asks for
them, so they are not published.

### F5 · forward · field limit 4

```java
// Demand in    source → x.f.f.* (T),   x.f.$ (T) → observer
// Emitted      D x.f.$ (T),  ZERO
{   fill5(x);                  // cut:  ZERO → D x.f^4.[any] (T)
    x = x.f;                   // ZERO → D y.f^3.[any] (T);   x.f.$ (T) → D y.$ (T)
    observe(y);                // target x.f.$ (T)
}
// Demand out   ZERO → x.f^3.[any] (T),   target x.f.$ (T)
```

The source is now three fields from the observer entry `x.f.$`. Nothing connects the two.

### B6 · backward · field limit 5

```java
// Record       observer → x.f.$ (T)               no row reaches the source. F7 starts nothing: the report is empty.
{   fill5(x);
    x = x.f;                   // from the observer: N x.f.$ (T)
    observe(y);                // N y.$ (T)
}
// At the head: the fact x.f.$ (T), and the saved B2 record x.* (FLOW) → x.f.* (FLOW)
//   step 1     x.f.f.$ (T)                        <-- lost: the loop restriction drops it. No entry is at x.f.f
//   step 2     x.f.f.f.$ (T)                      not reached. Here the entry x.f^3.[any] (T) starts
// Emitted      none for T
// Demand in    x.f^3.[any] (T) → source,   observer → x.f.$ (T)
```

[`LoopOutputRestriction.restrictScalar`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LoopOutputRestriction.kt#L109)
drops a fact that has no visible effect at the head. It looks one step ahead. Here the effect is two steps ahead.

Two changes hide the loss, each for a different reason. With rule 1 alone B4 also has the start `x.f.* (T)`, more
entries stay near the observer, and F9 confirms the flow ([rule1/loop5.txt](known-defects-trace-20261224/rule1/loop5.txt)). This
works for 5 to 8 fields; 9 to 12 fields are still lost. With the restriction off, 5 to 12 fields are confirmed
(diagnosis of 23 December; the restriction limits the growth of facts in loops, so this is not a fix).

## 3. A deep source in a loop without an exit

```java
static void forever5() {
    Obj x = new Obj();
    while (true) {
        fill5(x);              // emitter: T at x.f^5
        x = x.f;
        observe(x);            // observer: T at y
    }
}
```

F1 to B4 make the same facts as `loop5`. The difference is where the demand rows are attached. The loop has no
normal exit, so the engine adds artificial exits (ports 16, 17, 18). The repeat port is 8.

### F3 · forward · field limit 2

```java
// Demand in    x.f.$ (T) → observer  at the ports 8, 16, 17, 18
{ fill5(x); x = x.f; observe(y); }   // target x.f.$ (T)
// Demand out   target x.f.$ (T)                       handed off: port 8 is a normal output
```

### F5 · forward · field limit 4

```java
// Demand in    x.f.$ (T) → observer  at the ports 16, 17, 18 only
//              source → x.f.f.* (T)  at port 8
// Emitted      D x.f.$ (T),  ZERO
{   fill5(x);                  // cut:  ZERO → D x.f^4.[any] (T)
    x = x.f;                   // ZERO → D y.f^3.[any] (T);   x.f.$ (T) → D y.$ (T)
    observe(y);                // target x.f.$ (T)  is found
}
// Demand out   ZERO → x.f^3.[any] (T)
//              the target x.f.$ (T) is NOT handed off   <-- lost
```

### B6 · backward · field limit 5

```java
// Demand in    x.f^3.[any] (T) → source               no "observer" entry
// Emitted      none.  No observer starts in this block. F7 has no demand; the report is empty.
{ fill5(x); x = x.f; observe(y); }
```

[`BlockBoundaryDemandView.acceptsTarget`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/BlockBoundaryDemandView.kt#L64)
asks the normal outputs only. In F5 the demand row for `x.f.$` is at the artificial exits only. `loop5` has a normal
exit and hands the same target off. This defect is before defect 2: rule 1 does not change the result
([rule1/forever5.txt](known-defects-trace-20261224/rule1/forever5.txt)).

## 4. A copy of one mark

```java
static native Obj ext(Obj a);
static Obj nest(Obj a) {
    Obj v = ext(a);
    Obj r = new Obj();
    r.g = v;
    return r;
}
static void copied() {
    Obj s = sourceHF();        // emitter: T at result.h.f
    Obj r = nest(s);
    Obj part = r.g;
    observeHG(part);           // observer: T at part.h.g
}
```

```text
ext(a):   result.g = arg(0).h.f                      a copy for every mark
          CopyMark(T, arg(0).h.f, result.h.g)        one more copy, for T only
```

The flow is real: `s.h.f` → `v.h.g` → `r.g.h.g` → `part.h.g`, by the second copy.

### F1 · forward · field limit 1

```java
// Added        D a.h.[any] (T)
// Emitted      N a.* (FLOW),  D a.* (T)
static Obj nest(Obj a) {
    Obj v = ext(a);            // a.* (FLOW) → v.g.[any] (FLOW)
                               // a.* (T)    → v.g.[any] (T)  and  v.h.[any] (T)
    Obj r = new Obj();
    r.g = v;                   // cut to one field:  r.g.[any] (FLOW);   r.g.[any] (T)
    return r;
}
// Demand out   a.* (FLOW) → ret.g.[any] (FLOW)
//              a.* (T) → ret.g.[any] (T)          <-- lost: the FLOW row covers it, so it is dropped
```

The two rows have the same locations after the cut. They do not have the same producer. The FLOW row came from the
first copy only. The row for `T` came from both copies.

### B2 · backward · field limit 1

```java
// Demand out   ret.g.* (FLOW) → a.h.[any] (FLOW)
static Obj nest(Obj a) {
    Obj v = ext(a);            // D a.h.[any] (FLOW) by the first copy. The second copy needs T: no fact
    Obj r = new Obj();
    r.g = v;                   // v.* (FLOW)
    return r;
}
// Emitted      ret.g.* (FLOW)                     no start for T
// Added        D ret.g.[any] (T)
// Demand in    ret.g.[any] (FLOW) → a.* (FLOW)    the only pair
```

### F3 · forward · field limit 2

```java
// Demand in    a.h.[any] (FLOW) → ret.g.* (FLOW)
// Added        N a.h.f.$ (T)
// Emitted      N a.h.f.* (FLOW),  N a.h.$ (FLOW)  no start for T
static Obj nest(Obj a) {
    Obj v = ext(a);            // v.g.* (FLOW).  v.h.g is not made: the second copy needs T
    Obj r = new Obj();
    r.g = v;                   // r.g.g.* (FLOW)
    return r;
}
// Record       a.h.f.* (FLOW) → ret.g.g.* (FLOW)

static void copied() {
    Obj s = sourceHF();        // N s.h.f.$ (T)
    Obj r = nest(s);           // N r.g.g.$ (T)
    Obj part = r.g;            // N part.g.$ (T)
    observeHG(part);           // needs part.h.g: nothing. No demand; the report is empty.
}
```

Control: without the first copy of the rule (`copiedMarkOnly`) there is no FLOW row at `ret.g`, and F5 confirms the
flow. No shipped rule uses a pass action for one mark, so this defect has no known case in a project.

## 5. An acyclic program that repeats a demand

```java
static Obj readF(Obj a) { return a.f; }
static Obj step(Obj a, boolean b) {
    Obj v = null;
    if (b) v = a.g;
    else observeGFHHH(a);      // observer: T at a.g.f.h.h.h
    return readF(v);
}
static void twoSteps(boolean b) {
    Obj s = sourceGFany();     // emitter: T at result.g.f and at each field below it
    Obj r = step(s, b);
    step(r, b);
}
```

No loop and no recursion. The finding is confirmed in F3. After that nothing new appears, but the demand does not end.

| Runs | Rows | Demand |
| --- | --- | --- |
| F1 to F3 | the records of `step`: `a.g.f.* (FLOW) → ret.* (FLOW)`, `a.g.[any-taint] (T) → ret.g.[any-taint] (T)`; the finding | |
| B4 to F7 | nothing new | the entry of `step` gets one field per round: `a.g.f.h.[any]`, … |
| B8, B10, B12, B14 | equal | `step: a.g.f.h.h.h.$ (T)`, the observer position |
| F11, F13, F15 | equal | the same target |

### F11 · forward · field limit 10. F13 and F15 are equal

```java
static void twoSteps(boolean b) {
    Obj s = sourceGFany();     // N s.g.f.$ (T),  N s.g.f.[any-taint] (T)
    Obj r = step(s, b);        // N r.$ (T),  N r.[any-taint] (T)      record a.g.f.* (FLOW) → ret.*
                               // D r.g.[any-taint] (T)                record a.g.[any-taint] (T) → ret.g.[any-taint]
                               //   <-- the copy: r.[any-taint] N contains it
    step(r, b);                // target ZERO → observer, D
}

// Demand in    a.g.f.h.h.h.$ (T)
// Added        N a.g.f.[any-taint] (T)   from the first call
//              N a.[any-taint] (T),  D a.g.[any-taint] (T)   from the second call
// Emitted      a.g.f.h.h.h.$ (T)  in N and in D        <-- the D start comes from the copy only
static Obj step(Obj a, boolean b) {
    Obj v = null;
    if (b) v = a.g;            // v.f.h.h.h.$ (T), N and D
    else observeGFHHH(a);      // N: the finding is known.   D: target a.g.f.h.h.h.$ (T) → observer
    return readF(v);
}
// Demand out   target a.g.f.h.h.h.$ (T)
```

### B12 · backward · field limit 11. B8, B10 and B14 are equal

```java
// Record       ZERO → a.g.f.h.h.h.$ (T)           handed off again: the same entry for the next F run
static Obj step(Obj a, boolean b) {
    Obj v = null;
    if (b) v = a.g;
    else observeGFHHH(a);      // N a.g.f.h.h.h.$ (T)
    return readF(v);
}
// Demand in    observer
```

Why the copy is D: the input `a.g.f.[any-taint]` is only a part of the premise `a.g.[any-taint]` of the record, so the
engine lowers the result to D ([`LocalRelationApplication.kt:165`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LocalRelationApplication.kt#L165)).

## 6. The same end with two entries

```java
static void deep(Obj w) { observeHFF(w); }     // observer: T below w.h.f.f
static void inspect(Obj a, boolean b) {
    Obj w = new Obj();
    w.h = a;
    if (b) deep(w);
    else observeH(w);                          // observer: T below w.h
}
static void twoInspects(boolean b) {
    Obj s = sourceAny();                       // emitter: T at result and at each field below it
    inspect(s, b);
    Obj o = new Obj();
    o.f = s;
    inspect(o, b);
}
```

Both findings are confirmed in F1 and F3. F7 to F15 are equal, and B4 to B14 are equal.

### F7 · forward · field limit 6. F9 to F15 are equal

```java
// Demand in    a.[any] (T),   a.f.[any] (T)              two entries, one below the other
// Added        N a.$ (T),  N a.[any-taint] (T)           from inspect(s)
//              N a.f.$ (T),  N a.f.[any-taint] (T)       from inspect(o)
// Emitted      N a.$,  N a.[any-taint],  N a.f.$
//              N a.f.[any-taint] (T)       the fact a.f.[any-taint] at the entry a.f.[any]
//              D a.f.* (T)                 the same fact below the entry a.[any]: the start of its first field
//                                          <-- the copy: a.f.[any-taint] N contains it
static void inspect(Obj a, boolean b) {
    Obj w = new Obj();
    w.h = a;                   // N w.h.[any-taint],  N w.h.f.[any-taint],  D w.h.f.* (T)
    if (b) deep(w);            // target from D w.h.f.* (T)
    else observeH(w);          // target a.f.* (T)
}
// Demand out   targets of a.[any-taint],  a.f.[any-taint],  a.f.* (T)

// Demand in    w.h.f.f.[any] (T)
// Added        N w.h.[any-taint] (T),  N w.h.f.[any-taint] (T),  D w.h.f.* (T)
// Emitted      N w.h.f.f.[any-taint] (T),  D w.h.f.f.* (T)
static void deep(Obj w) { observeHFF(w); }     // target w.h.f.f.* (T)
```

### B8 · backward · field limit 7. B4 to B14 are equal

```java
// Demand out   ZERO → a.[any] (T),   ZERO → a.f.[any] (T)      the same two entries
static void inspect(Obj a, boolean b) {
    Obj w = new Obj();
    w.h = a;                   // D a.[any] (T) from observeH;   D a.f.f.[any] (T) from deep, published as a.f.[any]
    if (b) deep(w);            // D w.h.f.f.[any] (T)
    else observeH(w);          // D w.h.[any] (T)
}
// Demand out   ZERO → w.h.f.f.[any] (T)
static void deep(Obj w) { observeHFF(w); }
// Demand in    observer
```

## 7. What rule 1 adds

> Rule 1 (RT1) is no longer proposed. It is an [alternative](../../spec/known-defect-fixes.md#102-new-starts-below-a-star-entry) in the spec.

Rule 1 gives a concrete STAR entry the starts of an `[any]` entry.
It confirms `rendered` in F3:

```java
// Demand in    x.f.* (T) → ret.f.* (T)
// Added        N x.f.g.$ (T)
// Emitted      N x.f.g.$ (T)                      rule 1: x.f.g is one field below x.f
static Obj render(Obj x) { return pass(x); }    // N ret.f.g.$ (T): the exact reset at ret does not remove it
// Record       x.f.g.$ (T) → ret.f.g.$ (T)
// In rendered:  N r.f.g.$ (T),  N part.g.$ (T),  the observer reads it. Confirmed.
```

But rule 1 alone breaks the convergence of a program that ends now:

```java
static native Obj hold(Obj x);                     // result = x,  result.c = x,  AssignMark(T, result) if T at x
static Obj wrap(Obj x) { return hold(x); }
static Obj mid(Obj x)  { return wrap(x); }
static void wrapped() {
    Obj s = sourceAny();       // emitter: T at result and at each field below it
    Obj r = mid(s);
    observeBelow(r);           // observer: T at r or below. Confirmed in F1
}
```

This is the form of `StringBuilder(i).toString()` in OWASP Benchmark, where 48 methods repeat in the same way.

| | Engine now | Rule 1 alone | Rule 1 and rule 2 |
| --- | --- | --- | --- |
| End | F5, no demand | run limit; F9, F11, F13 are equal | F5, no demand |

### F9 · forward · field limit 8, rule 1 alone. F11 and F13 are equal

```java
// Demand in    x.* (T) → ret.c.* (T),   x.c.* (T) → ret.c.* (T),   x.c.* (T) → ret.c.c.* (T),   and others
// Added        N x.$ (T),  N x.[any-taint] (T),  N x.c.[any-taint] (T)
// Emitted      N x.[any-taint] (T),  N x.c.[any-taint] (T)      rule 1, at the entries x.* and x.c.*
//              D x.c.* (T)                        rule 1: x.c.[any-taint] is below the entry x.*
static Obj wrap(Obj x) { return hold(x); }
// Record       x.[any-taint] (T) → ret.c.[any-taint] (T),   x.c.[any-taint] (T) → ret.c.[any-taint] (T)
// Demand out   x.c.* (T) → ret.c.* (T),   x.c.* (T) → ret.c.c.* (T)

// Demand in    x.[any] (T) → ret.c.* (T),   and others
// Added        N x.$ (T),  N x.[any-taint] (T)
// Emitted      N x.[any-taint] (T),  N x.$ (T),  N x.c.[any-taint] (T)
static Obj mid(Obj x) {
    return wrap(x);            // N ret.c.[any-taint] (T), protected     by the records of wrap
                               // D ret.c.[any-taint] (T), protected     by the D rows of wrap: the same fact
}
// Record       x.[any-taint] (T) → ret.c.[any-taint] (T)
// Demand out   x.[any-taint] (T) → ret.c.[any-taint] (T)     <-- the copy: same premise, same fact
```

### B10 · backward · field limit 9, rule 1 alone. B8 to B14 are equal

```java
// Demand out   ret.c.* (T) → x.* (T),   ret.c.* (T) → x.[any] (T),   and others      the same pairs for F11
static Obj mid(Obj x) { return wrap(x); }
// Emitted      D ret.c.* (T),  D ret.c.c.* (T),  D ret.c.$ (T)
// Added        D ret.[any] (T)
// Demand in    ret.c.[any] (T) → x.[any] (T),   and others
```

The hand-off removes a D row when an N row with the same premise covers it (rule HZ1). HZ1 skips protected rows. The
reset of `T` at `hold` protects both rows of `mid`, so the D row goes to the next run each time. Rule 2 lets a protected
N row cover a protected D row. In F3 the N row `x.[any-taint] (T) → ret.[any-taint] (T)` of `mid` then covers its D row
`x.[any-taint] (T) → ret.c.[any] (T)`. That row is not handed off, and F5 has no start for `T`.

Rule 2 compares summary rows. It does not act on defects 5 and 6, where the copy is a call result or a start.

## 8. A record that is applied to a smaller fact

```java
/** emitter: T at result and at each field below it */
static Obj sourceAny();

static Obj box(Obj a) { Obj v = new Obj(); v.f = a; return v; }

static Obj boxSome(Obj a, boolean b) {
    Obj v = new Obj();
    v.f = a;
    Obj r = null;
    if (b) r = box(v);
    else observeBelow(v);          // observer: T at v or below
    return r;
}
static Obj boxTwice(Obj a, boolean b) {
    Obj v = boxSome(a, b);
    Obj r = boxSome(v, b);
    observeBelow(r);               // observer: T at r or below
    return r;
}
static void boxedTwice(boolean b) { Obj s = sourceAny(); boxTwice(s, b); }
```

Both flows are confirmed. The engine repeats a demand until the run limit, with and without the proposed rules.

### F9 · forward · field limit 8. F11 and F13 are equal

```java
// Demand in    x.[any] (T) → source                                  for boxTwice
// Saved rows of boxSome    x.* (FLOW)           → ret.f.f.* (FLOW)
//                          x.[any-taint] (T)    → ret.f.f.[any-taint] (T)
// Added        N a.[any-taint] (T)
// Emitted      N a.[any-taint] (T)
static Obj boxTwice(Obj a, boolean b) {
    Obj v = boxSome(a, b);         // N v.f.f.[any-taint] (T)
    Obj r = boxSome(v, b);         // N r.f.f.f.f.[any-taint] (T)       the FLOW row: precise
                                   // D r.f.f.[any-taint] (T)           the T row   <-- the copy
    observeBelow(r);               // target N, and target D
    return r;
}
// Demand out   target a.[any-taint] (T), D
```

The T row says: *if T is at each location of `x`*. The fact `v.f.f.[any-taint]` says this for `v.f.f` and below only. So the engine gives
the result as DEMAND: a later run must show that the premise holds. No later run can. A saved row makes no demand pair for `boxSome`, so
this call gets no start that is closer to the fact.

### B10 · backward · field limit 9. B8 and B12 are equal

```java
// Demand out   x.[any] (T) → source                                  the same pair for F11
static Obj boxTwice(Obj a, boolean b) {
    Obj v = boxSome(a, b);         // D a.[any] (T)
    Obj r = boxSome(v, b);         // D v.f.f.[any] (T),  D v.[any] (T)
    observeBelow(r);               // D r.[any] (T)
    return r;
}
```

The DEMAND copy is not needed: `r.f.f.f.f.[any-taint]` is the full answer. But the engine has no rule that says so.

## 9. A loop before an exception

```java
static void loop4Throw(int n) {
    Obj x = new Obj();
    for (int i = 0; i < n; i++) {
        fill4(x);                  // emitter: T at x.f^4
        x = x.f;
        observe(x);                // observer: T at x
    }
    throw new IllegalStateException();
}
```

The same loop with `return` in place of `throw` (`loop4`, `loop4Tail`) is confirmed in F5. A method without a loop that throws after the observer
(`thrownNear`, `thrownFar`, `thrownBranch`) is confirmed too.

### F1 · forward · field limit 1

```java
{ loop }                           // target ZERO, target x.* (T): D
throw new IllegalStateException(); // the block after the loop, entered at port 8
// Record       block after the loop:   ZERO → ZERO   from port 8 to port -4, the exceptional exit
// Demand out   target ZERO,  target x.* (T)          of the loop block
```

### B2 · backward · field limit 1

```java
// ZERO starts at the exceptional exit. It must pass the block after the loop, then it is at the loop.
throw new IllegalStateException(); // entered at port 18 (the edge from the exit to "throw"), and at port -2 (the normal exit)
                                   //   saved rows at port 18, -2:   none. The record is at port -4    <-- lost
                                   //   demand at port 18, -2:       none. This block has no target
{ loop }                           // not reached: no start
// Record       none.  F3 has no demand for the loop. The report is empty.
```

For a normal exit the record is at port -2 and the backward run enters at port -2. So ZERO passes the block.

## 10. An inner loop at the end of a loop

```java
static void nestedDirect(int n) {
    Obj x = new Obj();
    fill4(x);                      // emitter: T at x.f^4
    while (other(n) > 5)
        while (other(n) > 3)
            observeBelow(x);       // observer: T at x or below
}
```

With a statement after the inner loop (`nested`, `nestedTail`) the flow is confirmed in F9. The outer loop has three regions: *before* (`other(n) > 5`), the inner loop, and *after*, which is empty here.

### F1 · forward · field limit 1

```java
while (other(n) > 5)
    { inner loop }                 // target x.* (T): D
// Demand out   target x.* (T)     of the outer and of the inner loop
```

### B2 · backward · field limit 1

```java
// ZERO starts at the exits. It is at the head of the outer loop, and goes back over the repeat edge (port 14).
{ after }                          // empty. ZERO passes it. Its edge is the repeat edge: the engine takes this as the end of the iteration   <-- lost
{ inner loop }                     // not reached: no start
// Record       none.  F3 has no demand. The report is empty.
```

The same run with [region boundaries](../../spec/known-defect-fixes.md#7-region-boundaries):

```java
{ after }                          // empty. ZERO passes it and goes on inside the loop
{ inner loop }                     // entered at port 17
    observeBelow(x);               // Emitted   x.$ (T) N,  x.[any] (T) D
fill4(x);                          // pair of the outer loop from F1:  x.f.* (T).  source hit at x.f^4
// Demand out   target x.f.* (T)   F9 confirms the flow
```

## 11. A continue before an inner loop

```java
static void continueBeforeLoop(int n) {
    while (other(n) > 5) {
        if (other(n) > 4) {
            Obj x = sourceHF();    // emitter: T at x.h.f
            observeH(x);           // observer: T at x.h or below
            continue;
        }
        while (other(n) > 3) other(n);
    }
}
```

Without the inner loop (`continueNoLoop`) the flow is confirmed in F3. With it, the lines from the head to `continue` are the region *before* the inner loop. The edge of `continue` (port 11) goes from this region to the head, which is in the
same region.

### F1 · forward · field limit 1

```java
x = sourceHF();
observeH(x);                       // added x.h.[any] (T) D, target ZERO: D
// Demand out   target ZERO        of the outer loop and of the region "before"
```

### B2 · backward · field limit 1

```java
// ZERO is at the head of the outer loop.
{ inner loop }                     // entered at ports 14 and 20. No observer in it
if (other(n) > 5)                  // reached from the inner loop
continue;                          // the edge port 11: both ends are in the region "before", so the engine says "not an entry"
                                   //   the demand "target ZERO" is not read                    <-- lost
observeH(x); x = sourceHF();       // not reached
// Record       ZERO → ZERO.  No target for F3. The report is empty.
```

The same run with region boundaries:

```java
continue;                          // port 11 is an entry: ZERO reads the demand "target ZERO"
observeH(x);                       // Emitted   x.h.[any] (T) D
x = sourceHF();                    // source hit at x.h.f
// Demand out   target ZERO        F3: x.h.f.$ (T) N → observer. Confirmed
```

## Validation

| Item | Value |
| --- | --- |
| Programs and rules | [`KnownDefectsSample.java`, `KnownDefectsTraceTest.kt`](known-defects-trace-20261224/README.md) on the branch `proto/known-defects-20261224` (`17db55f49`) |
| Defects 7 and 8 | the branch `proto/defect-fixes-bounded-20261224` (`d93c749c1`), without flags |
| The folder `fixed` | the branch `proto/demand-renewal-20261224`, flags `-Dprobe.rootx=true -Dprobe.fix=XTPvdyoe` (version 4 of the proposal) |
| Defects 9 and 10 | the same branch (`8a57623bf`): `current` without flags, `fixed` with the flags of version 5: `-Dprobe.rootx=true -Dprobe.fix=XPvdyoe123 -Dprobe.graph=one -Dprobe.deadExit=true -Dprobe.plainHandoff=true` |
| Rule 1 alone | the branch `proto/star-entry-region-trace-20261224` (`ff4d6174e`) with the old hand-off cover |
| Command | see the [README](known-defects-trace-20261224/README.md) of the raw files |
| Printed by the engine | each fact, start, row, pair, source hit, dropped row (`COVERED`), restriction drop (`LOOP_DROP`), application (`APPLY`) |
| Equal runs | the sorted `ADDED`, `START`, `ROW`, `HANDOFF`, `NEXT_PAIR`, `TARGET` lines of the runs have equal checksums. For `twoSteps` F11 = F13 = F15 and B8 = … = B14; for `twoInspects` F7 = … = F15 and B4 = … = B14; for `wrapped` with rule 1 F9 = F11 = F13 and B8 = … = B14 (without `ADDED`). F15 of `wrapped` differs because it is the last run |
| Not in the listings | FLOW facts that do not change the result, exits of pairs that are not used, and the facts of the loop value `y` at the head |
| By hand | the Java names, the word "copy", the selection of the shown facts |
| Repeated | a second run of the command gives the same lines in another order. One `NO_EXIT_DEMAND` line of `wrapped` differs |
| Equal runs of `boxedTwice` | the sorted `ADDED`, `START`, `ROW`, `HANDOFF`, `NEXT_PAIR`, `TARGET` lines of F9, F11 and F13 have equal checksums |
| Not checked here | defects 2 and 3 with grouping; the frequency of each defect in projects |

The branch has diagnostic hooks and is not for landing.
