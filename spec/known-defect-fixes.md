# PROPOSED: fixes for the known defects 2 to 6 and 8

24 December 2026 · Status: **proposal for review. The engine does not have these rules.**

| Item | Where |
| --- | --- |
| Defects, with traces | [known-defects-trace-20261224.md](../docs/design/known-defects-trace-20261224.md), sections 2 to 6, 8 and 9 |
| Defect 1 | [star-entry-region.md](star-entry-region.md). Its rule is on in the measurements here, if the text does not say something else |
| Lean model | [`KnownDefectFixes.lean`](lean/ApSpec/KnownDefectFixes.lean): constructive, axioms `propext` and `Quot.sound` only |
| Prototype, for measurements only | `proto/defect-fixes-bounded-20261224`, one switch for each rule: `-Dprobe.fix=TSX` is the first step (S is rule M), `-Dprobe.rootx=true -Dprobe.fix=PTSX` is everything that is proposed. Letters M, E, B, H, O, F: the rejected forms of M |

**Four rules are proposed, one is not ready.** M, X and T do not depend on another rule. **P needs the rule of defect 1.**

| Defect | Program | Root cause | Rule | Status |
| --- | --- | --- | --- | --- |
| [4](#1-defect-4-a-copy-of-one-mark) | `copied` | a FLOW row covers a T row that has one route more | **P**: a copy of one mark protects its result | proposed, **only together with the rule of defect 1** |
| [3](#2-defect-3-a-loop-without-an-exit) | `forever5` | the demand of an observer is asked at the exits of the block, but an observer is inside the block | **T**: ask at each port | proposed |
| [5 and 6](#4-defects-5-and-6-a-start-that-is-wider-than-the-fact) | `twoSteps`, `twoInspects` | the start of a precise fact is wider than the fact, so it is DEMAND, in each run again | **M**: a MUST fact one field below the entry starts as itself | proposed. `twoInspectsDeep` stays open |
| [8, new](#5-defect-8-a-loop-before-an-exception) | `loop4Throw` | the backward run searches a saved row at the wrong port of the exceptional exit, so it never enters the loop | **X**: search at the logical exit too | proposed |
| [2](#3-defect-2-a-deep-source-in-a-loop) | `loop5` | the loop drops a fact that a saved row of the same loop can still use | **L**: the saved rows of the loop are readers too | **not ready**: it finds the flow, but the work explodes |
| [7, new](#71-a-record-that-is-applied-to-a-smaller-fact) | `boxedTwice` | a saved row with a wide premise gives a DEMAND copy of a precise answer | none | open |

**My recommendation:** M, X and T as a first step, without the rule of defect 1. P waits for that rule, and that rule waits for a
[convergence problem](star-entry-region.md#7-convergence-and-cost). Do not take L in this form.

**The weak points.**

- M is the small form of the rule. The natural form, "each precise fact starts as itself, at each depth", also ends `twoInspectsDeep`. But it **explodes** in
  loops and recursions that write one of several fields ([§4.1](#41-why-not-at-each-depth)). The rule suite and OWASP Benchmark did not show this. A unit test did.
- P alone is **not safe**. It makes the demand more precise, so the backward run arrives at a concrete STAR entry, and there defect 1 loses the flow. 2 of 296 programs with
  cleaners lose a flow that CURRENT confirms ([§6.5](#65-without-the-rule-of-defect-1)).
- T lets more loops run longer ([§6.3](#63-the-cost-in-loops)).
- `forever5` has two causes. T removes one. The flow is found only with T and L.
- M can also leave a program without an end: 1 of 235 programs without a loop ([§7.1](#71-a-record-that-is-applied-to-a-smaller-fact)), and 2 of 66 chains of calls with a cleaner
  ([§6.5](#65-without-the-rule-of-defect-1)).

**Parts.** [Notation](#notation) · [Semantic scope](#semantic-scope) · [1. Defect 4](#1-defect-4-a-copy-of-one-mark) ·
[2. Defect 3](#2-defect-3-a-loop-without-an-exit) · [3. Defect 2](#3-defect-2-a-deep-source-in-a-loop) ·
[4. Defects 5 and 6](#4-defects-5-and-6-a-start-that-is-wider-than-the-fact) · [5. Defect 8](#5-defect-8-a-loop-before-an-exception) ·
[6. Measurements](#6-measurements) · [7. Still open](#7-still-open) · [8. Rejected rules](#8-rejected-rules) ·
[9. If a rule is approved](#9-if-a-rule-is-approved) · [10. Questions](#10-questions-for-the-review)

## Notation

| Term | Meaning |
| --- | --- |
| T | a mark of the rules. `(T)` is a fact for T, `(FLOW)` a fact for all marks |
| N, D | the NORMAL and the DEMAND layer. Only N facts confirm a finding |
| `$`, `*`, `[any]`, `[any-taint]` | the tails: this location only (EXACT); this location and all below (STAR); some location below (MAY); each location below (MUST) |
| F1, B2, F3 | forward and backward runs |
| entry, exit | the two ends of a demand pair `entry → exit` of a method or of a block |
| added fact | a fact that a caller delivers to a callee |
| start | the fact that a method body starts with. C2 selects it from the added fact and the entry |
| row | a result `premise → conclusion` of a method, of a block or of a loop |
| record | a saved N row. Later runs apply it |
| reader | something that can use a value at the head of a loop: a start, a record, an enclosing row |
| protected | a row for T that a FLOW row must not cover |
| CURRENT, NEW | the engine now; the engine with the proposed rule |

`observe(x)` is an observer (sink) for T at `x`, and `source()` is an emitter (source). Their bodies are empty: the comment gives the
effect.

## Semantic scope

### Selected changes

| Rule | CURRENT | NEW | Forward | Backward |
| --- | --- | --- | --- | --- |
| P | only an assignment or a cleaner protects its result | also an edge with the **same concrete mark** on both sides (`CopyMark(T, from, to)`) | yes | yes |
| T | a target of a block is handed off if its premise has demand at a **normal** exit port | … if its premise has demand at **any** port of this block | yes | yes |
| L, **not proposed now** | a loop drops a grown value if no start and no record of the **next** block reads it, and no enclosing pair accepts it | … and if **no chain of the records of this loop** makes a value that one of them reads | yes | yes |
| M | a fact `x.p.f.[any-taint] (T)`, at the entry `x.p.[any] (T)`, starts as `x.p.f.* (T)` D | it starts as itself, in its own layer | yes | no such fact exists |
| X | a ZERO at the exceptional exit reads the saved rows of the port of the edge that it follows | … and those of the logical exceptional exit | no | yes |

### Unchanged

- Facts, tails, layers, the field limit, the hand-off, the order of runs, and the rule that ends the analysis.
- The cover rules. P changes which rows are protected, not what a FLOW row covers.
- The starts of `$`, `*` and `[any]` facts, of FLOW facts, of MUST facts deeper than one field, and each start at a STAR or EXACT entry.
- The loop restriction in run 1, for rows with the premise ZERO, and for rows that do not grow.
- Equality and hashing of all keys. No rule adds data to a fact or a row.

### Hidden changes: checked

| Possible hidden change | Result |
| --- | --- |
| P: more rows in the store | yes, one row for each such copy. A protected row and the plain row of the same shape can both exist |
| P: a rule that copies all marks | not changed: its `from` has the mark `*`, so the FLOW row has the same route |
| P: a flow that CURRENT finds is lost | **yes, without the rule of defect 1** ([§6.5](#65-without-the-rule-of-defect-1)). With that rule: no case in 598 + 598 + 1,527 programs |
| T: a pair of another block can match | no. The question is asked in the demand of this block and this block entry |
| T: more targets are handed off | yes, this is the purpose. A target without demand at any port is still dropped |
| L: an identity record `x.* → x.*` keeps each value alive | no. A chain counts only if it ends at a reader (`identity_is_no_reader`). This was the condition of the [November report](subsumption-loop-saved-replay-root-cause-20261108.md) |
| L: C2 or the enclosing pair is changed | no. The same questions are asked, for more values |
| M: C5 must accept the new start | yes, a second place changes. C5 (the check of a pair before it is stored) accepts one field below an `[any]` entry already, but not with a MUST tail |
| M: more starts, so more work in loops | no new start path: the path is the entry and one field, as now (`start_path`). Measured in loops and recursions, with T and X: 4% to 11% more facts |
| M: new **confirmed** results | **yes, found by the tests.** A finding that CURRENT gives as provisional in each run can become confirmed: the flow goes through a precise N start now. This happens in 2 test programs without loops ([§6.4](#64-suites-and-projects)). I checked the flows by hand: they are real |
| M: a D result disappears | yes. The D start existed beside precise N starts. All its flows are also flows of the N start (`coarse_start_covers`, `must_start_exact`) |

## 1. Defect 4: a copy of one mark

> Rule P. Which rows a FLOW row can cover.

### Root cause

```java
Obj nest(Obj a) {
    Obj v = ext(a);      // rule: result.g   = a.h.f              (all marks)
                         //       result.h.g = a.h.f, mark T only (CopyMark)
    Obj r = new Obj();
    r.g = v;
    return r;            // T is at ret.g.g and at ret.g.h.g
}
```

The FLOW row covers a T row because it speaks for all marks: each route of T is a route of all marks. `CopyMark` breaks this.
It makes a route for T only. In F1 the field limit is 1, so both routes end at the same place:

```text
F1 of nest
  (FLOW)  a.*  →  D  r.g.[any]            the route r.g.g
  (T)     a.*  →  D  r.g.[any]            the route r.g.g
  (T)     a.*  →  D  r.g.[any]            the route r.g.h.g   <-- lost: the FLOW row covers it
```

So no pair for T leaves F1, and the route `r.g.h.g` is never refined.

The engine has the right tool: it protects the result of an assignment and of a cleaner. But a rule copy is a plain
edge, and only an edge with the flag `ruleAssignment` is protected (`ApOps.applyEdge`).

### Rule

```text
protect(edge) :=
    CURRENT   edge.ruleAssignment ∧ (edge.from.mark = edge.to.mark ∨ the premise has edge.to.mark)
    NEW       CURRENT ∨ (edge.from.mark = edge.to.mark ∧ edge.from.mark is a concrete mark ∧ it is not ZERO)
```

`cover_safe`: a row without protection has only routes that the FLOW row has too. So the cover loses nothing.

The theorem speaks about the cover only. It assumes that the FLOW row is right, and an exact cleaner makes it wrong today: this is defect 1. So P comes after
that rule.

### After the fix

```text
F1   nest: (T) a.* → D ret.g.[any]                              protected, stays
B2   nest: (T) ret.g.* → D a.h.[any]
F3   nest: (T) a.h.f.$ → N ret.g.g.$ ,  → D ret.g.h.[any]       the second route is now visible
B4   nest: (T) ret.g.h.g.$ → N a.h.f.$
F5   the observer is reached with N: confirmed, no demand left
```

## 2. Defect 3: a loop without an exit

> Rule T. Which demand a target inside a block needs.

### Root cause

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

A demand pair of a block is stored at one exit port. For a pair with a target as its exit, this port has no meaning: the target is
**inside** the block. CURRENT still reads it, and it asks the **normal** exits only. This loop has none. Its pair is
at the artificial exits that the backward run uses to enter the loop.

```text
F5   demand of the loop block:  x.f.$ (T) → observer, at the artificial ports 16, 17, 18
     the loop finds the target: x.f.$ (T) → observer, D
     is x.f.$ → observer demanded at a normal port?   no   <-- the target is not handed off
F7   ends, empty report
```

A loop that leaves only by an exception has [defect 8](#5-defect-8-a-loop-before-an-exception) in addition.

### Rule

```text
acceptsTarget(block entry, premise) :=
    CURRENT   ∃ port ∈ normal outputs of the block:  the demand has  premise → observer  at the port
    NEW       ∃ port:                                the demand has  premise → observer  at the port
```

`target_exact`: NEW accepts a target if and only if its premise is demanded. The test on the premise stays the same.

`method-owned-loop-blocks.md` §3.1 has a "narrow compatibility hack" for the same problem in the backward direction, for
ZERO. T does not replace it. That can be a later cleanup.

Rule T is not sufficient for `forever5`: the loop also has defect 2. With T and L the program is confirmed in F7. With T alone it stays lost. T alone repairs
24 of 27 generated programs of this form (§6.2). It also makes more loops endless (§6.3).

## 3. Defect 2: a deep source in a loop

> Rule L. When a loop can drop a value. **Not proposed in this form**: it finds the flow, but it costs too much. The root cause and the rule are here as
> input for the work on loops.

### Root cause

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

A loop can make a fact longer in each iteration. The loop restriction stops this: a grown value goes to the head of the loop only
if something there **reads** it. CURRENT asks three questions: does a start of the next block read it, does a record of the next
block bring it to a demanded exit, and does the demand of the loop read it?

One reader is missing: the **records of the loop itself**. The engine does apply them to each value at the head, so they
can bring the value to a reader one or two iterations later.

```text
B6   demand of the loop:                          x.f^3.[any]
     record of the loop from B2, all marks:       x.* → x.f.*
     the body makes at the head of the loop:      x.f.$, then x.f.f.$ (T) N
     who reads x.f.f.$ ?  the demand x.f^3.[any]: no    the next block: no      <-- dropped
     but: x.f.f.$  —record→  x.f^3.$ , and this is in the demand
```

A shallower source (`loop4`) is found, because no value falls between two demanded depths.

### Rule

For a grown value `v` at the head of loop `L`:

```text
CURRENT   keep v        if reads(v)                       otherwise drop v
NEW       keep v        if reads(v)                       otherwise
          keep v'       if v' ∈ closure(v) and reads(v')  otherwise drop v

reads(v)      the three questions of CURRENT, unchanged
closure(v)    all values that the records of L make from v, from repeat port to repeat port,
              each value cut by the field limit
```

"Keep v'" means: `v` is kept in the shape that the reader of `v'` selects, as in CURRENT.

Three properties make this the narrow repair that the November report asked for:

- **It asks only for values that CURRENT drops.** All other values take the same path as now (`keep_extends`).
- **A chain needs a reader at its end.** An identity record is no reason to keep a value.
- **It ends.** The field limit makes the set of values finite, and each value is visited once. Records of one run do not change.

`drop_safe`: no chain of loop records brings a dropped value to a reader. `keep_reason`: each kept value has such a chain.

### After the fix

```text
B6   x.f.f.$ (T) N stays, the record gives x.f^3.$ → the start x.f^3.$ and x.f^4.$
F7   the source gives x.f^5.$ (T) N → the observer is reached with N: confirmed, no demand left
```

### Why it is not ready

A chain that ends at a reader is a good reason to keep **one** value. But a loop that writes one of several fields makes many values, and each of them has such a
chain when the demand is wide. In the 107 programs of [§4.1](#41-why-not-at-each-depth) I ran 37 with L alone: **8 of them do not end within 20 seconds.** CURRENT needs less
than 7 seconds for each. L also makes loops endless that end without it ([§6.3](#63-the-cost-in-loops)). It needs a bound that says how many values a reader can keep.

## 4. Defects 5 and 6: a start that is wider than the fact

> Rule M, forward only. The start of a MUST fact one field below an `[any]` entry. One row of the C2 table in `any-kinds.md` §4.

### Root cause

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
B4   the source matches at a.[any] again                         the backward run cannot refine: T is at each location
F5   demand of inspect:   a.[any] (T) → source                   the same question as in F3
```

C2 answers an `[any]` entry with the first field below it: `a.f.*`. For a fact `a.f.g.$` this is a good first step. The next
backward run finds the source location and gives a deeper entry. For a MUST fact it is not a step. The source has T at
**each** location, so the backward run finds `a.[any]` each time. The coarse start never goes away.

`twoSteps` (defect 5) is the same. There the D start is in the first call, and its D result `ret.g.*` arrives at the second call beside
the precise N result. The report said "a DEMAND copy of a NORMAL fact at a call". This is the effect. The start is the cause: with M there is no such copy.

Is this against the idea "an entry with `*` is precise"? No. The entry here is `[any]`, not `*`. The `*` is in the
**start**, and it is not precise: C2 made it from a narrower fact. That is why it has to be D.

### Rule

Entry `x.p.[any] (T)`, T a concrete mark. The added fact is below the entry and the entry admits it.

| Added fact | Start, CURRENT | Start, NEW |
| --- | --- | --- |
| `x.p.f.[any-taint]/E (T)` | `x.p.f.* (T)` D | **`x.p.f.[any-taint]/E (T)`, layer of the fact** |
| `x.p.f.$ (T)` | `x.p.f.$ (T)`, layer of the fact | no change |
| `x.p.f.* (T)`, `x.p.f.[any] (T)` | `x.p.f.* (T)` D | no change: the fact is not precise |
| each fact deeper than `x.p.f` | `x.p.f.* (T)` D | no change ([§4.1](#41-why-not-at-each-depth)) |

`E` is the field exclusion of the fact. It stays. C2 already gives a MUST start to a MUST fact **at** or **above** the entry, and an EXACT start to an EXACT fact
one field below it. M closes the gap between these rows.

C5 gets the same case: a start `x.p.f.[any-taint]/E (T)` gets the exits of the entry `x.p.[any] (T)`.

| Claim | Lean |
| --- | --- |
| The new start has exactly the locations of the fact, so N is right | `must_start_exact` |
| The current start has a location that a deeper fact does not have. So it cannot be N | `coarse_start_more` |
| No location of the fact is lost | `coarse_start_covers`, `must_start_exact` |
| The path of a start is the entry and one field, as now. So the number of start paths does not grow | `start_path` |
| M changes no start of a deeper fact | `deeper_same` |

### After the fix

```text
F3   demand of inspect:   a.[any] (T) → source
     added  a.[any-taint]   N   →  start  a.[any-taint]    N  →  observers, N
     added  a.f.[any-taint] N   →  start  a.f.[any-taint]  N  →  observers, N
     no D row is handed off: the analysis ends in F3
```

**Not repaired: `twoInspectsDeep`.** With one more box the fact is `a.f.f.[any-taint]`, two fields below the entry. It still gets the start `a.f.*` D
in each run.

### 4.1 Why not at each depth

My first version of M had no limit: each `$` and each MUST fact of T starts as itself, at each depth. It is exact too, and it ends `twoInspectsDeep` in F5. But the
first field is not only a coarse start. **It is a guard.**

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
starts, CURRENT and M:   x.f.*   x.g.*                                                    2
starts, deep form:       one for each path                                               16, and 2^d for d fields
```

`burst` is this case in Lean. The existing test `LoopOutputRestrictionTest`, "binary path family has two retained first-field images", states the guard. It failed with the
deep form: 16 instead of 2. The rule RT1 of 23 December exploded in the same way, and then only the rule suite showed it. This time the rule suite passed (786 tests),
and OWASP Benchmark had the same 2,633 findings in the same run and the same time. So I made programs for this case:

| Form of M, with P, T, X | Loops, 107 programs: facts | Largest run of one program, against the base | Recursion, 72 programs: facts | Largest run | `twoInspectsDeep` |
| --- | ---: | ---: | ---: | ---: | --- |
| **the proposed form: one field, MUST only** | **+5%** | **1.4 times** | **+7%** | **1.4 times** | endless |
| each depth, MUST only | 2.8 times | 9.8 times | – | – | endless: `$` facts |
| each depth, MUST and `$` (57 programs) | 6.5 times | 24 times | – | – | F5 |
| … at most half of the field limit below the entry | 3.2 times | 12.5 times | – | – | F5 |
| … and one field at the head of a loop | +4% | 4.6 times | **5.7 times** | **277 times** | F5 |
| one field, and only the start of the finest entry | 0% | 1.4 times | – | – | F5, but by luck |

All with the last run F9. The field limit grows with each run, so I expect a larger difference in later runs.

- **The head of a loop.** An exception for loops is sufficient for loops. But a recursive method has no loop head, and the engine does not know which methods are recursive.
- **The finest entry.** The backward run gives the entries `a.[any]` and `a.f.[any]`. With the finer one only, one field for each entry is sufficient. But the store drops the finer
  entry when the wider one arrives first, because the wider one covers it. For two boxes the order is good, for three boxes it is not, and the program does not end.

The second idea is the better start for a next round. Its open question is: how can a finer demand stay beside a wider one, without the same explosion in the demand?

## 5. Defect 8: a loop before an exception

> Rule X, backward only. How ZERO passes the block between a loop and the exceptional exit.

### Root cause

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

A backward run starts with ZERO at the exits. To reach the loop, ZERO must pass the block after the loop. This block has no observer, so it has no demand. ZERO
passes it only with the **saved row** `ZERO → ZERO` from F1. The row is there, but the backward run searches it at another port:

```text
F1   block after the loop:   ZERO → ZERO, from port 8 to port -4.        -4 is the logical exceptional exit
B2   ZERO enters the block on the edge  exit → throw, port 18.
     saved rows at port 18:  none.   demand:  none      <-- ZERO stops. No observer of the loop starts
F3   no demand for the loop. The report is empty
```

At a normal exit both sides use port -2. Only the exceptional exit has two names.

`method-owned-loop-blocks.md` §3.1 knows the problem for **demand**: a ZERO at the exceptional exit also uses the demand of the normal exit. This is sufficient
when the loop itself is next to the exit (`forever5`). It says nothing about **saved rows**, so a block between the loop and the exit stops ZERO.

The defect needs a loop, an observer in it, and a way out that **always** throws. If one path after the loop returns normally, ZERO
comes in on that path (`loop4Mixed`: CURRENT confirms it).

### Rule

```text
saved rows for a backward ZERO that enters a block from the exceptional exit, on the edge e :=
    CURRENT   the rows that end at port(e)
    NEW       the rows that end at port(e), and the rows that end at the logical exceptional exit
```

`exit_complete`: each row that a forward run saved at this exit is found. The rule is for ZERO only, like the present rule that gives ZERO the demand
of the normal exit there. A fact about data gets no row from it.

### After the fix

`loop4Throw` is confirmed in F5, like the loop with `return`. `thrown5` (a `while (true)` that ends only with `throw`, source 5 fields deep) has defect 2 too:
it stays lost with X alone.

## 6. Measurements

> All on the prototype, with the rule of defect 1. "Base" is CURRENT with that rule. "Endless" is a program that still has demand
> in the last allowed run. "Proposed" is P, T, M and X together, without L. No program lost a flow that the base confirms, and no program got a false flow.

### 6.1 The known programs

Compiled Java, in the normal analyzer.

| Program (defect) | CURRENT | M, X, T alone | P, M, X, T and the rule of defect 1 |
| --- | --- | --- | --- |
| `twoSteps`, `twoInspects` (5, 6) | confirmed, run limit | **confirmed, F3** | confirmed, F3 |
| `twoInspectsDeep` (6, one more box) | confirmed, run limit | run limit | run limit |
| `loop4Throw` (8) | lost | **confirmed, F5** | confirmed, F5 |
| `copied` (4) | lost | lost | **confirmed, F5** |
| `rendered`, `rootCleaned` (1) | lost | lost | **confirmed, F3** |
| `loop5`, `forever5`, `thrown5` (2) | lost | lost | lost: they need L |
| `boxedTwice` (7) | confirmed, run limit | run limit | run limit |
| 11 control programs | confirmed | confirmed, the same end | confirmed, the same end |

"Run limit" is F15 here. T repairs no program of this table, because `forever5` needs L too. It repairs 24 of the 27 lost programs in the family "loops without an exit" below.

### 6.2 Generated programs

Each family is built to hit one defect, so the numbers are not a rate for real projects. The sources give `$` and `[any-taint]`, as the Java rules do.

| Family, last run | Programs | Lost: base | Lost: proposed | Endless: base | Endless: proposed |
| --- | ---: | ---: | ---: | ---: | ---: |
| copies of one mark, F9 | 598 | 34 | **0** | 0 | 0 |
| copies of one mark and cleaners, F9 | 598 | 4 | **0** | 0 | 0 |
| loops without an exit, F9 | 232 | 27 | **3** | 16 | **47** |
| loops with an exit, F9 | 265 | 11 | 11 | 62 | 62 |
| methods called twice, no loop, F21 | 235 | 0 | 0 | 3 | **2** |
| cleaners and mark kinds, F9 | 341 | 0 | 0 | 1 | 1 |
| 9 families with cleaners, no loop, F21 | 1,527 | 2 | **0** | 0 | 0 |
| loops that write one of several fields, F9 | 107 | 9 | 9 | 39 | 37 |
| recursion that writes one of several fields, F9 | 72 | – | – | 36 | 35 |

- With grouping, the 1,527 programs have the same results as without it.
- "–": the exact evaluator cannot run a recursion. The confirmed results are equal to the base.
- Demand rows: P +5% in the first family, M −16% in the family of methods called twice. Processed facts: +5% and +7% in the last two families.
  Times are not given: the host was overloaded.

### 6.3 The cost in loops

**T.** 31 of the 232 loops without an exit have demand in F9 with T and not without it. CURRENT drops the target there, so it ends early. I ran the 31 programs
again with a limit of F19: **2 still have demand.** In 27 of the 31 the base had confirmed the flow already, so there T costs runs and gives nothing.

**L.** With L in addition, 12 of these 31 still have demand in F19, not 2, and 4 loops with an exit become endless. L repairs 4 more programs of the two
families (11 → 9 and 3 → 1). See [section 3](#why-it-is-not-ready).

### 6.4 Suites and projects

With all four rules and the rule of defect 1:

| Check | Result |
| --- | --- |
| Rule suite, 786 tests | 0 failed |
| Dataflow, 3,062 tests | 26 failed. 25 describe a CURRENT rule (next table). One, `protectedGlobalCutGrowth`, is a time-out from the rule of [defect 1](star-entry-region.md#7-convergence-and-cost) |
| JVM dataflow, 460 tests | 2 failed. They describe the CURRENT cleaner |
| Rule conversion, 277 tests | 0 failed |
| OWASP Benchmark, one launch | the same 2,633 findings at the same places, no demand after F7, as CURRENT |
| Conductor, Stirling-PDF, ThingsBoard, the root and Go tests | not run |

**Existing tests that change.** I ran the test classes that react to a rule with one rule at a time. Each changed test describes the CURRENT rule.

| Rule | Tests that fail | What they say |
| --- | ---: | --- |
| the rule of defect 1 | 5 + 2 | see [star-entry-region.md](star-entry-region.md) |
| P | 4 | an edge with one mark on both sides does not protect its result |
| T, X | 0 | |
| M | 16 | 5 compare the C2 table with the Lean model of `any-kinds.md`; 5 check single starts or a reference closure with the present C2; 6 show a repeated demand |

**M and the November catalogue.** The 6 tests are programs that make three calls in a row, without a loop. Most of them are in the
[catalogue of programs that do not terminate](../docs/reports/bidirectional-termination-baseline-run101-20261118.md).

| Test | CURRENT | With M |
| --- | --- | --- |
| `AlternatingConditionalCycleTest`, `ExcludedGuardCycleTest` | run 101, the finding is provisional | **F3, confirmed** |
| `DifferentUniformReplyCycleTest`, `ProvisionalMustReplayCycleTest`, `ProvisionalUniformReplayCycleTest` | run 101 | **F3** |
| `ConditionalMarkMayCycleTest` | F5 | F3 |

So M also **adds confirmed results**. I followed the rules of the first two programs by hand: the mark goes through the three calls to the observer, so the new
results are real flows.

### 6.5 Without the rule of defect 1

The rule of defect 1 must wait. So I also measured the rules alone, against CURRENT.

**P loses flows then.** In 2 of 296 programs with cleaners CURRENT confirms a flow, and CURRENT with P does not. The smallest one:

```text
m1(a):  v = a  (rule, all marks);  RemoveMark(T, v);  v.f.g = a.g.f  (CopyMark T);  return new Box(g = v)
source: T at a.g.f                                                          observer: T at ret.g.g.f

CURRENT   B4   pairs ret.g.g.[any] (T) → a.g.f.$   and   ret.g.g.* (T) → a.g.*       a start for ret.g.g.f.$: confirmed in F5
with P    B4   pair                                      ret.g.g.* (T) → a.g.*       STAR entry: no start for ret.g.g.f.$. This is defect 1
```

CURRENT finds this flow only because it has one more, less precise pair. With P the pair is gone.

**M, X and T alone lose nothing:**

| Programs | | CURRENT | CURRENT with M, X, T |
| --- | --- | ---: | ---: |
| 15 families, 1,468 programs, F9 (methods called twice: F21) | a flow of CURRENT is lost | | **0** |
| — loops without an exit, 82 | lost | 11 | **2** |
| | endless | 6 | 16 |
| 66 chains of calls with a cleaner, no loop | lost | 20 | **18** |
| | endless | 50 | **52** |
| | facts | 233,888 | 225,190 |
| 201 loops and recursions that write one of several fields, with and without cleaners | endless | 70 | 70 |
| | facts | 1,062,679 | 1,161,305 |

The 2 new endless chains come from M: T and X change nothing without a loop or an exception. M also confirms the flow in 2 other chains, which CURRENT loses. The known programs are in [§6.1](#61-the-known-programs).

| Check, with M, X and T only | Result |
| --- | --- |
| Rule suite, 786 tests | 0 failed |
| Dataflow, 3,062 tests | 16 failed: the 16 tests of M in [§6.4](#64-suites-and-projects) |
| JVM dataflow, 460 tests | 0 failed |
| Rule conversion, 277 tests | 1 failed: `BidiPropagatorFieldsTest`. It exists on the prototype branch only and shows defect 1 |
| OWASP Benchmark, one launch | the same 2,633 findings at the same places, no demand after F7, as CURRENT |

## 7. Still open

### 7.1 A record that is applied to a smaller fact

Defect 7, `boxedTwice`: [the trace](../docs/design/known-defects-trace-20261224.md#8-a-record-that-is-applied-to-a-smaller-fact).
**An acyclic program that repeats a demand in all modes, also in CURRENT and with all rules.** So it breaks the requirement that acyclic code converges.

```text
records of boxSome:   x.* (FLOW) → N ret.f.f.* (FLOW)         x.[any-taint] (T) → N ret.f.f.[any-taint] (T)

F9   boxTwice: v.f.f.[any-taint] (T) N  goes to the second call
     the FLOW record gives   r.f.f.f.f.[any-taint]   N       precise
     the T record gives      r.f.f.[any-taint]       D       <-- its premise is wider than the fact
     r.f.f.[any-taint] D → observer, D → handed off
B10  the source matches at a.[any]
F11  the same as F9
```

The premise of the T record holds if T is at **each** location of `x`. The fact says this for `x.f.f` and below only. So the engine gives the
result as D and wants a later run to answer it. No later run can: a record makes no demand pair for the callee, so `boxSome` gets no better start.

It is the same family as the defects 5 and 6: **a DEMAND copy beside a precise NORMAL answer.** But no start makes it, so M does not help.

**M can uncover it.** In one generated program (`twice 105`) the base ends and M does not. M gives a precise start, so a precise fact arrives at a call where a DEMAND fact arrived
before, and a record with a wider premise is applied to it. I followed it to this step with the deep form: `a0.f.[any-taint]` is the premise,
`v0.f.g.[any-taint]` the fact.

A repair must say when the N results of the other records answer the D result. That is a cover question, and the November and
December rounds show how easily a cover loses a pair. The simple form, an N call result covers the equal D result, repairs neither
program. I do not propose a rule now.

### 7.2 Defect 6 with more boxes

`twoInspectsDeep`: see [§4.1](#41-why-not-at-each-depth). The [November catalogue](../docs/reports/bidirectional-termination-baseline-run101-20261118.md) has more acyclic programs that M does not end. I did not trace them in this round.

### 7.3 Slow convergence

Four generated acyclic programs end only in F11. A method wraps its own result and calls the same method again, and each F/B pair
of runs refines one field. They end in each mode, and the rules do not change this. This is not a defect of correctness.

### 7.4 Loops

Many generated loops do not end within 9 runs in any mode. This is the known behavior of loops with a growing fact.

## 8. Rejected rules

| Rule | For | Result |
| --- | --- | --- |
| M at each depth, and four forms with a bound | 5, 6 | They explode, or they depend on the order: [§4.1](#41-why-not-at-each-depth) |
| L in a wide form: use the closure for each grown value | 2 | An earlier prototype: it finds nothing more than the narrow form, takes nearly twice the time in the loop families, and 3 programs have fewer results at the time limit |
| L for concrete marks only | 2 | The same results as L. An extra condition without a gain |
| An N call result covers the equal D call result (more SA) | 5, 7 | Nothing on top of M, and it repairs no program of defect 7. It is also a new cover |
| Protect each T row | 4 | Not built. It ends the LJ4 cover for all rows, so it costs rows for no reason |

## 9. If a rule is approved

This section is a plan for a possible next iteration, not a decision.

| Rule | Code | Spec text to change | Tests |
| --- | --- | --- | --- |
| P | `ApOps.applyEdge`, one condition | `ap.md`: the protected results | `copied`; a copy of all marks keeps its cover |
| M | `RestrictedInitialPolicy.emit` and `canEmitInitial`, in forward runs only. The prototype has no condition on the direction, because a backward run has no MUST fact | `any-kinds.md` §4: one row of the C2 table, and the C5 image | `twoSteps`, `twoInspects`; the loop of [§4.1](#41-why-not-at-each-depth) keeps two starts |
| X | `MethodBlockRuntime.replaySaved` | `method-owned-loop-blocks.md` §3.1: saved rows, not only demand | `loop4Throw`, `loop4Tail`, `loop4Mixed` |
| T | `BlockBoundaryDemandView.acceptsTarget`, `DemandStore`: one question without a port | `method-owned-loop-blocks.md` §3.1 | `forever4`, and a generated loop that T alone repairs |

Order: M, X, T. Then the rule of defect 1, when its convergence problem has a rule. P last. Each one is one condition or one table row. No switch would stay in the code. M and P also change tests that describe CURRENT
([§6.4](#64-suites-and-projects)). The programs of [§4.1](#41-why-not-at-each-depth) should become a permanent test of the work in one run: no other test
or project showed the explosion.

## 10. Questions for the review

1. **The order.** Do you agree to take M, X and T first, and to let P and the rule of defect 1 wait for the convergence problem?
2. **M.** Do you accept the small form, which repairs `twoSteps` and `twoInspects` but not one more box?
3. **T.** I recommend it, because a target without a row is a lost flow without a warning. The price is more runs for loops without an exit. Do you accept it? X repairs a real loss too, and I found no cost.
4. **L.** I recommend not to take it in this form. Is `loop5` important enough for a design round of its own?
5. **What is next?** I suggest one design round for one question: **when does a precise NORMAL answer make a DEMAND copy beside it unnecessary?** Defect 6 with more boxes,
   defect 7 and the convergence problem of defect 1 all have this form, all in code without loops. It decides the rule of defect 1 and P too.
