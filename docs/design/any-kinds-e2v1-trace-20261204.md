# E2V1 under NF1 + ES2, next to CURRENT: facts inside the code

Date: 4 December 2026. Spec: `spec/any-kinds.md` round 28 (`43fc42075`): kinds (K, §1-§3, §7.3), C2 (§4), ES2
(§4.2), E2V1 and PO-E2-4 (§4.2.2), U-K26 (§10.1). Field limits: `1,1,2,3,4` (REPEAT_RUN1).

Two configurations, traced side by side:

**NEW: the NF1 + ES2 rules.**
- C2 gives no FLOW form (NF1).
- A TAINT `[ro-any]` entry gives the ES2 starts.
- ES1, ES3, the key rule and the static carry are also in force. In this program they give no start other than
  CURRENT (the C2 table below).
- Engine arm: `-Dopentaint.protoTwin=off -Dopentaint.protoEs2=h`. The engine computes no kinds. The kinds were
  applied by hand, with the rule named at each fact. The C2 table shows that the arm is the NEW run here.

**CUR: the engine as it is.**
- C2 gives the FLOW form.
- No ES rule applies.
- No kinds: the MAY tail is `[any]`.
- Engine arm: `-Dopentaint.protoTwin=census`, which only counts.

Both arms: `proto/flow-twin-20261204` at `7c4884e04`. Every fact, start, link, row, pair, record and hit below was
printed by the engine.

**Result.** The route `a.h.q` → `x.f.f.q` is real.

| Configuration | Result |
| --- | --- |
| CUR | confirms the route in run 5 |
| NEW | stops after run 3 with `NO_DEMAND_EDGE`, and the report is empty |

## Why CURRENT keeps the route

CURRENT does not carry the route on a FLOW pair of `k`: `k` has none in either configuration. It carries the route
on the companion start of `k`'s TAINT entry. That companion passes through `m` only because the FLOW form gave `m`
a FLOW pair. Five things are needed:

| # | Need | CUR | NEW |
| --- | --- | --- | --- |
| 1 | A FLOW pair of `m` at `y.h`, so that a FLOW start of `k` can call `m` in run 3 | Run 2: the FLOW form `ret.*/∅` N of `m`'s TAINT start gives the row `ret.*/∅ → y.h.[any]` D, hence the pair `(y.h.[any]; ret.*/∅)` | Missing. `m`'s pair at `y.h` is TAINT, `(y.h.[ro-any](T); ret.*(T)/∅)`, and a FLOW fact does not meet mark `T` |
| 2 | A start of `k` for the added fact `a.h.q.$(T)`, which lies below `k`'s entry `a.h` | Run 3: the primary `a.h.q.$(T)` N and the companion `a.h.$` N | Missing: ES2f gives none |
| 3 | The N record `k: a.h.*/∅ → ret.f.f.*/∅` | Run 3: the companion `a.h.$` passes `m` through need 1, and NZ1 stores its row | Missing (needs 1 and 2) |
| 4 | Demand after run 3: `x.f.f.q` is three fields and fits only at limit ≥ 3 | The primary's D row gives `x.f.f.[any](T)` D, a D sink hit and run-4 pairs | Missing (needs 2): no D row, so the analysis stops at run 3 |
| 5 | A fact that serves `a.h.q` at limit 4 | Run 5: the record of need 3 gives `x.f.f.q.$(T)` N, an N hit | — |

Both configurations cut `k`'s FLOW side in run 2. `k`'s FLOW fact `r.*/∅` lies above `m`'s FLOW entry `ret.f`, and
C2 gives no start for a STAR added fact above an entry. So PO-E2-4 is false at `k` in CURRENT too. CURRENT does not
need it, because it keeps `k`'s TAINT-entry starts.

## Notation

```text
T                  the concrete mark of the rules
(T) / no mark      TAINT fact / FLOW fact (mark *)
N / D              NORMAL / DEMAND layer
* / $              STAR / EXACT tail
[ro-any], [wo-any], [rw-any]   the kinds of a MAY leaf (K.1): NEW lines
[any]              the MAY tail of CURRENT, which has no kinds: CUR lines only
[any-taint]        MUST tail
/∅, /{f}           the exclusion of a STAR fact
ret                return coordinate. In m, before `return ret`, `ret` is the local of that name
(entry X; exit Y)  a demand pair handed to the next run; the kind on its entry is the pair kind (§7.3)
entryKind          the join of the pair kinds of one entry pattern, read by C2 (PD5)
record             an N summary row kept at the run barrier and applied at calls in later runs
both: / NEW: / CUR:  a line for both configurations (NEW kinds; CUR has the same fact with [any]) / NEW only / CUR only
<-- need k         the line that gives need k of the table above
```

Each run has one listing. Above a method:
- **Previous demand:** the pairs handed to it.
- **Submitted:** the added facts at its calls (engine `LINK`).
- **Emitted initials:** the C2 starts.

After its closing brace:
- the rows, split by layer;
- the records;
- the next run's pairs.

A forward comment gives the facts after the statement. A backward comment gives the backward step of the statement,
so read a backward listing from bottom to top. The rows `ZERO → ZERO` and `x.*/∅ → x.*/∅` are not shown. The
engine's local indices are replaced by Java names:
- `entry2`: v1 `a`, v3 `g`, v4 `%4`, v6 `h`, v7 `%7`, v9 `x`.
- `k`: arg0 `a`, v1 `r`, v3 `w`.
- `m`: arg0 `y`, v1 local `ret`, v3 `t`.

## Program and rules

```java
public static class Obj { public Object g; public Object h; public Object f; }
public static class Inner { public Object p; public Object q; }
public static Object src() { return new Object(); }
public static Obj cond(Obj y) { return null; }
public static void sink(Object o) { }
```

```text
src():   true                    -> AssignMark(T, result)
cond(y): ContainsMark(T, arg0.g) -> AssignMark(T, result.<any>)   a conditional source: a TAINT-only edge, same mark
sink(o): ContainsMark(T, arg0.<any>)                               rule e2v1-sink
```

The real route:
- `entry2` puts `T` at `a.h.q`.
- `m` copies `y.h` into `ret.f`.
- `k` stores `r` in `w.f`.
- So `x.f.f.q` holds `T`, and `sink(x)` reads it.

The `cond` rule needs `T` at the root of `a.g`, and no real value has it: `src()` marks `a.g.p`. The rule fires
only on the run-1 abstract TAINT start `y.*(T)/∅`. There it makes `m`'s TAINT leaf at `ret`, above `m`'s FLOW leaf
at `ret.f`. A FLOW premise takes no conditional-source edge (PO4-2).

## C2 offers and their cells

Run 1 has no C2: its starts are the policy starts and the answers to the REQUEST for `T`.

| Run | Call | Added fact | Callee entry; NEW `entryKind` | NEW start | CUR start |
| --- | --- | --- | --- | --- | --- |
| 2 | `entry2` → `k` | `ret.f.[ro-any](T)` D | `ret.f.[rw-any](T)`, `rw` | `ret.f.*(T)/∅` D (NF1) | the same and its FLOW form `ret.f.*/∅` N |
| 2 | `entry2` → `k` | the same | `ret.f.[rw-any]`, `rw` | `ret.f.*/∅` N | the same (one start with the FLOW form above) |
| 2 | `k` → `m` | `ret.*(T)/∅` D | `ret.[rw-any](T)`, `rw` | `ret.*(T)/∅` D (NF1) | the same and its FLOW form `ret.*/∅` N <-- need 1 |
| 2 | `k` → `m` | `ret.*(T)/∅` D; `ret.*/∅` N | `ret.f.[ro-any]`, `ro` | none: above, added tail `*` (`:53-62`) | none |
| 2 | `k` → `m` | `ret.*/∅` N | `ret.[rw-any](T)` | none: mark `*` does not admit `T` | none |
| 3 | `entry2` → `k` | `a.h.q.$(T)` N | `a.h.[ro-any](T)`, `ro` | **none (ES2f)** | `a.h.q.$(T)` N and the companion `a.h.$` N <-- need 2 |
| 3 | `entry2` → `k` | the same | `a.g.$(T)` | none: apart | none |
| 3 | `k` → `m` | `a.h.q.$(T)` N | CUR entry `y.h.[any]` (FLOW) | — (no call) | `y.h.q.*/∅` N (the first field end) and the companion `y.h.$` N |
| 3 | `k` → `m` | `a.h.$` N | CUR entry `y.h.[any]` (FLOW) | — | `y.h.$` N (a `$` added fact at the entry) <-- need 3 |
| 4 | `entry2` → `k` | `ret.f.f.[any](T)` D | CUR entry `ret.f.f.[any](T)` | — | `ret.f.f.*(T)/∅` D and its FLOW form `ret.f.f.*/∅` N |
| 4 | `k` → `m` | `ret.f.*(T)/∅` D; `ret.f.*/∅` N | CUR entry `ret.f.[any]` (FLOW) | — | `ret.f.*/∅` N |

In the NEW column only one cell differs from CURRENT's C2, ES2f in run 3. NEW also has no FLOW form (NF1); that is
the other difference in the table.

## Run-1: forward, field limit 1 (both equal)

Run 1 has no C2, so NF1 and ES2 do not act. CUR has every fact below, with `[any]` in place of the kind.

```java
// Previous demand: none; this is the unrestricted first run.
// Initial: ZERO.
public static void entry2() {
    Obj a = new Obj();
    Inner g = new Inner();
    g.p = src();          // ZERO -> g.p.$(T) [N] (SR1).
    a.g = g;
    // Limit 1: ZERO -> a.g.[wo-any](T) [D]. The cut of a $ fact (CT6, the ZERO start
    //   as the $ start; INFERENCE: §1 has no ZERO row). The kind is not read.
    Inner h = new Inner();
    h.q = src();          // ZERO -> h.q.$(T) [N].
    a.h = h;              // Limit 1: ZERO -> a.h.[wo-any](T) [D] (as a.g).

    Obj x = k(a);
    // Submitted to k: a.g.[wo-any](T) [D], a.h.[wo-any](T) [D]. They read k's run-1 rows.
    // k's row a.*(T)/∅ -> ret.f.[rw-any](T) [D] gives ZERO -> x.f.[rw-any](T) [D]
    //   (callKind: an rw row gives rw).

    sink(x);              // D hit (run 1). The sink literal is a pattern with no kind (SK1).
}


// Previous demand: none.
// Submitted: a.g.[wo-any](T) [D], a.h.[wo-any](T) [D], from entry2.
// Emitted initials: a.*/∅ [N], the FLOW policy start; a.*(T)/∅ [D], the answer to the REQUEST for T
//   (REQUEST lines in m and k; m's cond rule needs the mark). A run-1 D STAR fact claims nothing (K.2).
static Obj k(Obj a) {
    Obj r = m(a);
    // Submit a.*/∅ [N] and a.*(T)/∅ [D] to m.
    // FLOW:  m's row y.*/∅ -> ret.f.[ro-any] [D] on the N caller fact a.*/∅ at its premise:
    //        r.f.[ro-any] [D] (CA1, cover_at; K6).
    // TAINT: m's row y.*(T)/∅ -> ret.[rw-any](T) [D] on a run-1 D STAR caller fact:
    //        r.[rw-any](T) [D] and r.f.[rw-any](T) [D] (CA14, run 1: rw).

    Obj w = new Obj();
    w.f = r;
    // FLOW:  w.f.f exceeds limit 1, so r.f.[ro-any] is cut to w.f.[rw-any] [D] (CT3).
    // TAINT: w.f.[rw-any](T) [D] (TR6 for r.[rw-any](T); CT5 for r.f.[rw-any](T)).

    return w;
}
// Produced DEMAND:
//   a.*/∅ -> ret.f.[rw-any].
//   a.*(T)/∅ -> ret.f.[rw-any](T).
// Run-2 demand:
//   (entry ret.f.[rw-any]; exit a.*/∅)         pair kind rw (DC1, k0)
//   (entry ret.f.[rw-any](T); exit a.*(T)/∅)   pair kind rw.


// Previous demand: none.
// Submitted: a.*/∅ [N] and a.*(T)/∅ [D], from k.
// Emitted initials: y.*/∅ [N], the FLOW policy start; y.*(T)/∅ [D], the answer to the REQUEST for T.
static Obj m(Obj y) {
    Obj ret = cond(y);
    // The cond rule reads ContainsMark(T, y.g).
    // TAINT y.*(T)/∅ satisfies it: ret.[rw-any](T) [D].
    //   MD1: the target result.<any> gives a conditional must fact (D), which claims nothing (K.2).
    //   The engine stores this fact with no must tail; it is rw either way.
    // FLOW y.*/∅ cannot satisfy it: it raises the REQUEST for T and gets no ret fact.  <-- the TAINT-only edge
    // cond's record y.*/∅ -> y.*/∅ [N] passes y (CA11).

    Object t = y.h;
    // FLOW:  t.[ro-any] [D] (TR1: y.*/∅ is N).
    // TAINT: t.[rw-any](T) [D] (TR3a': a read below a run-1 D STAR fact).

    ret.f = t;
    // FLOW:  ret.f.[ro-any] [D] (TR6': the whole value moves).
    // TAINT: ret.f.[rw-any](T) [D] (TR6); ret.[rw-any](T) stays.

    return ret;
}
// Produced DEMAND:
//   y.*/∅ -> ret.f.[ro-any].
//   y.*(T)/∅ -> ret.[rw-any](T). The leaf ret.f.[rw-any](T) lies under it and joins it (LJ3).
// Run-2 demand:
//   (entry ret.f.[ro-any]; exit y.*/∅)         pair kind ro (DC1)
//   (entry ret.[rw-any](T); exit y.*(T)/∅)     pair kind rw (HN1, DC9). No FLOW pair at ret or above.
```

## Run-2: backward, field limit 1

`entry2` and `k` are equal in both configurations. `m` differs by the FLOW form (CUR).

```java
// Seed: the run-1 D hit. Its tree leaf is x.f.[ro-any](T) [D] (S3: the seed is its own premise; premise ZERO, B10).
public static void entry2() {
    Obj a = new Obj();
    Inner g = new Inner();
    g.p = src();
    // both: g.$(T) is the root of g, not g.p: no source hit. src() at g.p is off in run 3.
    a.g = g;              // both: backward: a.g.$(T) -> g.$(T) [D].
    Inner h = new Inner();
    // both: backward: h.[rw-any](T) ends at the allocation.
    h.q = src();
    // both: backward: h.[ro-any](T) lies above the reversed edge h.q.* -> %7.*:
    //   %7.[ro-any](T) [D] (BR5), which meets src(): SOURCE_HIT. src() at h.q is on in run 3.
    //   The keep gives h.[rw-any](T) [D] (BR6).
    a.h = h;
    // both: backward: the reversed move a.h.* -> h.* gives h.[ro-any](T) [D] (the kind is kept, as BR4).
    // both: a.g.$(T) passes.

    Obj x = k(a);
    // both: submitted to k: ret.f.[ro-any](T) [D].
    // both: k's rows on the caller fact x.f.[ro-any](T) at their premise:
    //   a.h.[ro-any](T) [D] (CA4, cover_may) and a.g.$(T) [D].

    sink(x);
}


// Previous demand from run-1:
//   (entry ret.f.[rw-any]; exit a.*/∅) rw, (entry ret.f.[rw-any](T); exit a.*(T)/∅) rw.
// Submitted: ret.f.[ro-any](T) [D], from entry2.
// Emitted initials:
//   both: ret.f.*(T)/∅ [D] and ret.f.*/∅ [N].
//   CUR:  ret.f.*/∅ is also the FLOW form of the TAINT start (one start).
static Obj k(Obj a) {
    Obj r = m(a);
    // both TAINT: submit ret.*(T)/∅ [D] to m. m's TAINT rows on r.*(T)/∅ [D], a restricted TAINT STAR fact
    //   at the row premise (K.2):
    //     ret.*(T)/∅ -> y.h.[ro-any](T) gives a.h.[ro-any](T) [D] (CA1, cover_at).
    //     ret.*(T)/∅ -> y.g.$(T)        gives a.g.$(T) [D].
    //   CUR: k gets this TAINT row too, although m's store then drops it under the FLOW-form row (LJ4, below).
    // both FLOW: submit ret.*/∅ [N]. m's FLOW entry ret.f lies below a STAR added fact: no start, no LINK.
    //   This FLOW row ends here. CUR: it is not linked to m's FLOW-form start ret.*/∅ either;
    //   that start belongs to the TAINT link.

    Obj w = new Obj();
    w.f = r;              // both: backward: w.f.*(T)/∅ -> r.*(T)/∅ [D]; w.f.*/∅ -> r.*/∅ [N] (identity).
    return w;             // both: backward: ret.f.*(T)/∅ -> w.f.*(T)/∅ [D]; ret.f.*/∅ -> w.f.*/∅ [N].
}
// both: Produced DEMAND:
//   ret.f.*(T)/∅ -> a.h.[ro-any](T).
//   ret.f.*(T)/∅ -> a.g.$(T).
// both: Produced NORMAL at the entry: none. The FLOW start reaches no entry fact.
// both: Records: k a.*/∅ -> a.*/∅ [N] only (run 1).
// both: Run-3 demand:
//   (entry a.h.[ro-any](T); exit ret.f.*(T)/∅)   pair kind ro. No FLOW pair at a.h or above,
//       and no FLOW record of k for a.h: PO-E2-4 fails here, in CUR too.
//   (entry a.g.$(T); exit ret.f.*(T)/∅)          no kind ($ entry).


// Previous demand from run-1:
//   (entry ret.f.[ro-any]; exit y.*/∅) ro, (entry ret.[rw-any](T); exit y.*(T)/∅) rw.
// Submitted: ret.*(T)/∅ [D] and ret.*/∅ [N], from k (STAR).
// Emitted initials:
//   both: ret.*(T)/∅ [D].
//   CUR:  its FLOW form ret.*/∅ [N].                                          <-- need 1
//   both: the FLOW entry ret.f gets no start: it lies below a STAR added fact.
static Obj m(Obj y) {
    Obj ret = cond(y);
    // both TAINT: local ret.*(T)/{f} reaches the reversed cond rule: SOURCE_HIT, requirement y.g.$(T) [D].
    //   y.h.[ro-any](T) passes; cond's identity record keeps its kind.
    // CUR FLOW form: local ret.*/{f} [N] ends (cond's result is no y value); y.h.[any] [D] passes.

    Object t = y.h;
    // both TAINT: t.[ro-any](T) -> y.h.[ro-any](T) [D] (BR4').
    // CUR FLOW form: t.[any] -> y.h.[any] [D].

    ret.f = t;
    // both TAINT: local ret.*(T)/∅ gives t.[ro-any](T) [D] (BR7) and, by the keep, local ret.*(T)/{f} [D] (BR2).
    // CUR FLOW form: local ret.*/∅ gives t.[any] [D] and local ret.*/{f} [N].

    return ret;
    // both: ret.*(T)/∅ -> local ret.*(T)/∅ [D].
    // CUR:  ret.*/∅ -> local ret.*/∅ [N].
}
// Produced DEMAND:
//   both: ret.*(T)/∅ -> y.g.$(T).
//   NEW:  ret.*(T)/∅ -> y.h.[ro-any](T).
//   CUR:  ret.*/∅ -> y.h.[any]. The TAINT leaf y.h.[any](T) is dropped from m's store under it
//         (LJ4: a FLOW-form row covers the TAINT leaves of its TAINT start).
// Run-3 demand:
//   NEW:  (entry y.h.[ro-any](T); exit ret.*(T)/∅)   TAINT, pair kind ro
//   CUR:  (entry y.h.[any]; exit ret.*/∅)            FLOW                 <-- need 1
//   both: (entry y.g.$(T); exit ret.*(T)/∅)
```

## Run-3: forward, field limit 2

The configurations split here. NEW ends with this run.

```java
// Previous guidance: SOURCE_HIT at h.q = src() (run 2). g.p = src() is off.
// Initial: ZERO.
public static void entry2() {
    Obj a = new Obj();
    Inner g = new Inner();
    g.p = src();          // both: off, no fact.
    a.g = g;
    Inner h = new Inner();
    h.q = src();          // both: ZERO -> h.q.$(T) [N].
    a.h = h;              // both: ZERO -> a.h.q.$(T) [N]. Two fields fit limit 2.

    Obj x = k(a);
    // both: submitted to k: a.h.q.$(T) [N], below k's entry a.h.
    // NEW: ES2f gives k no start (the engine prints ES2_SKIP for run 3, entry arg0.h, added fact arg0.h.q.$(T)).
    //   k's only record is a.*/∅ -> a.*/∅ [N]. x gets no fact.
    // CUR: k's D row a.h.q.$(T) -> ret.f.f.[any](T) gives x.f.f.[any](T) [D].                    <-- need 4
    //   k's N row from the companion carries the route, but x.f.f.q is three fields, over limit 2:
    //   no N fact can reach the sink in this run. The row is kept as a record.

    sink(x);
    // NEW: no fact, no hit.
    // CUR: D hit (run 3), x.f.f.[any](T). It seeds run 4.                                         <-- need 4
}


// Previous demand from run-2:
//   both: (entry a.h.[ro-any](T); exit ret.f.*(T)/∅)   (CUR: the entry a.h.[any](T))
//   both: (entry a.g.$(T); exit ret.f.*(T)/∅)
// Submitted: a.h.q.$(T) [N], from entry2.
// Emitted initials:
//   NEW: none (ES2f).
//   CUR: a.h.q.$(T) [N] (the first field end; the $ added fact's path ends there) and the companion a.h.$ [N].
//                                                                                                  <-- need 2
static Obj k(Obj a) {
    Obj r = m(a);
    // NEW: not analyzed.
    // CUR: two LINKs to m: added a.h.q.$(T) [N] and a.h.$ [N].
    //   m's h pair is FLOW, (y.h.[any]; ret.*/∅) (need 1), so the FLOW companion a.h.$ meets it.   <-- need 3
    //   m's rows: a.h.q.$(T) -> r.f.q.$(T) [N] and r.f.[any](T) [D]; a.h.$ -> r.f.$ [N].
    Obj w = new Obj();
    w.f = r;
    // CUR: a.h.q.$(T) -> w.f.f.[any](T) [D]: w.f.f.q is three fields, over limit 2.
    // CUR: a.h.$ -> w.f.f.$ [N].
    return w;
}
// NEW: nothing produced; no run-4 demand.
// CUR: Produced DEMAND: a.h.q.$(T) -> ret.f.f.[any](T).
// CUR: Produced NORMAL: a.h.$ -> ret.f.f.$, stored (NZ1) as a.h.*/∅ -> ret.f.f.*/∅.
// CUR: Record kept: k  a.h.*/∅ -> ret.f.f.*/∅ [N].                                               <-- need 3
// CUR: Run-4 demand: (entry ret.f.f.[any](T); exit a.h.q.$(T)).                                  <-- need 4


// Previous demand from run-2:
//   NEW:  (entry y.h.[ro-any](T); exit ret.*(T)/∅)
//   CUR:  (entry y.h.[any]; exit ret.*/∅)
//   both: (entry y.g.$(T); exit ret.*(T)/∅)
// Submitted: NEW nothing (k makes no call). CUR: a.h.q.$(T) [N] and a.h.$ [N], from k.
// Emitted initials (CUR): y.h.q.*/∅ [N] (the first field end below a FLOW entry) and y.h.$ [N]
//   (the companion; also the start of the added a.h.$ at the entry).
static Obj m(Obj y) {
    Obj ret = cond(y);    // CUR: y.h.q.*/∅ and y.h.$ pass (cond's record y.*/∅ -> y.*/∅).
    Object t = y.h;       // CUR: t.q.*/∅ [N]; t.$ [N].
    ret.f = t;            // CUR: ret.f.q.*/∅ [N]; ret.f.$ [N].
    return ret;
}
// NEW: not analyzed.
// CUR: Produced DEMAND, as stored: y.h.q.*/∅ -> ret.f.[any]. The exit fact is ret.f.q.*/∅ [N].
// CUR: Produced NORMAL: y.h.$ -> ret.f.$, stored (NZ1) as y.h.*/∅ -> ret.f.*/∅.
// CUR: Record kept: m  y.h.*/∅ -> ret.f.*/∅ [N].
// CUR: Run-4 demand: (entry ret.f.[any]; exit y.h.q.*/∅).
```

NEW: run 3 makes no D row, so the store of run 4 is empty. The driver stops with `NO_DEMAND_EDGE` at run 3. The
run-1 D hit is never confirmed, and the report is empty.

## Run-4: backward, field limit 3 (CUR only)

```java
// Seed: the run-3 D hit, x.f.f.[any](T) [D].
public static void entry2() {
    ...
    h.q = src();          // Backward: h.[any](T) reaches src() at h.q: SOURCE_HIT; src() is on for run 5.
    a.h = h;              // Backward: a.h.[any](T) -> h.[any](T) [D].

    Obj x = k(a);
    // Submitted to k: ret.f.f.[any](T) [D]. k's rows return a.h.[any](T) [D].

    sink(x);
}


// Previous demand from run-3: (entry ret.f.f.[any](T); exit a.h.q.$(T)).
// Submitted: ret.f.f.[any](T) [D], from entry2.
// Emitted initials: ret.f.f.*(T)/∅ [D] and its FLOW form ret.f.f.*/∅ [N].
static Obj k(Obj a) {
    Obj r = m(a);
    // Submit ret.f.*(T)/∅ [D] and ret.f.*/∅ [N]. Both meet m's FLOW entry ret.f.[any] at the same path.
    // m's row ret.f.*/∅ -> y.h.*/∅ [N] gives a.h.*(T)/∅ [D] and a.h.*/∅ [N].
    Obj w = new Obj();
    w.f = r;              // Backward: w.f.f.* -> r.f.*, for both marks.
    return w;             // Backward: ret.f.f.* -> w.f.f.*, for both marks.
}
// Produced NORMAL: ret.f.f.*/∅ -> a.h.*/∅.
//   The TAINT D row to a.h.*(T)/∅ is dropped under the FLOW-form row (LJ4; for a STAR leaf
//   `removeFlowCovered` compares equal paths, `FlowBackedCoverage.kt:39-56`).
// Record kept: k (backward) ret.f.f.*/∅ -> a.h.*/∅ [N].
// Run-5 demand: none.


// Previous demand from run-3: (entry ret.f.[any]; exit y.h.q.*/∅).
// Submitted: ret.f.*(T)/∅ [D] and ret.f.*/∅ [N], from k.
// Emitted initial: ret.f.*/∅ [N].
static Obj m(Obj y) {
    Obj ret = cond(y);    // y.h.*/∅ passes.
    Object t = y.h;       // Backward: t.*/∅ -> y.h.*/∅ [N].
    ret.f = t;            // Backward: local ret.f.*/∅ -> t.*/∅ [N].
    return ret;           // Backward: ret.f.*/∅ -> local ret.f.*/∅ [N].
}
// Produced NORMAL: ret.f.*/∅ -> y.h.*/∅.
// Record kept: m (backward) ret.f.*/∅ -> y.h.*/∅ [N].
// Run-5 demand: none.
```

## Run-5: forward, field limit 4 (CUR only)

```java
// Previous demand: none. Run 4 handed off no pair, so k and m get no starts.
// Initial: ZERO.
public static void entry2() {
    ...
    h.q = src();          // ZERO -> h.q.$(T) [N].
    a.h = h;              // ZERO -> a.h.q.$(T) [N].

    Obj x = k(a);
    // k has no start. The k record a.h.*/∅ -> ret.f.f.*/∅ [N] applies (kept in run 3; run 4 keeps the
    //   same row backward): a.h.q lies inside a.h.*, giving ZERO -> x.f.f.q.$(T) [N].
    //   Three fields fit limit 4.                                                                <-- need 5

    sink(x);              // N hit: the finding is confirmed.
}
// End: NO_DEMAND_EDGE at run 5. Report: e2v1-sink confirmed.
```

## The kinds that decide the NEW trace

| Entry | Pair kind | Rule chain | Effect in NEW |
| --- | --- | --- | --- |
| `k`, run 3: `a.h.[ro-any](T)` | `ro` | `m`: BR7 at `ret.f = t`, BR4' at `t = y.h`; `k`: CA1 at `r = m(a)` | ES2f: no start (need 2) |
| `m`, run 3: `y.h.[ro-any](T)` | `ro` | BR7, BR4' | TAINT: the FLOW companion of `k` could not meet it (need 1), but `k` makes no call |
| `m`, run 2: `ret.[rw-any](T)` | `rw` | MD1 (the `cond` rule), HN1/DC9 | the STAR start `ret.*(T)/∅` D, whose `ro` row gives the `k` leaf |
| `k`, run 2: `ret.f.[rw-any](T)`, `ret.f.[rw-any]` | `rw` | run-1 TAINT rows (CA14); FLOW: CT3 | CURRENT starts at the same path |
| `m`, run 2: `ret.f.[ro-any]` | `ro` | TR1, TR6', CA1 | ES1 column; a STAR added fact above it gets no start in any column |

## Other configurations (engine, not traced here)

| Arm | Wrapped result | Needs missing |
| --- | --- | --- |
| CURRENT + ES2 toggle | empty; equal to CUR through run 2, then the ES2f skip at `k` in run 3 | 2, then 3 and 4 |
| NF1 alone (`protoTwin=off`, and `offE`) | empty, run 5. The run continues (need 4 holds). In run 3, `k`'s companion `a.h.$` does not meet `m`'s TAINT entry `y.h`, so there is no `k` record. In run 5 the pairs are TAINT STAR, and C2 `:43` gives no start below a STAR entry after run 2 | 1, then 3 and 5 |

These arms apply no kinds. U-K26 (a1) would join `k`'s uncovered `ro` pair as `rw` and give the CURRENT starts below
it. In the engine that is the NF1 arm, which also loses the route.

The direct shape (`entry` calls `m`, and the sink reads `r`) keeps the route in every arm. The added fact at `m` is
then a MAY fact, not STAR, so C2 gives the FLOW start `ret.f.*/∅` and its record `m: ret.f.*/∅ → y.h.*/∅` N in run
2. E2V1 needs the STAR added fact that `k`'s `w.f = r` produces.

## A shape that CURRENT loses: E2V1 without the `cond` rule

CURRENT keeps the wrapped route only through need 1, and need 1 comes from the TAINT-only `cond` edge. Without it,
CURRENT loses the route. The sample is `entry3` → `k3` → `m3`: the same code with `Obj ret = new Obj();` in place
of `cond(y)` (proto `401e9f1e6`, test `e2v1Plain`, output `e2v1/current-plain.txt`).

```text
run 1 F, limit 1  m3: y.*/∅ -> ret.f.[any] D; k3: a.*/∅ -> ret.f.[any] D; sink: x.f.[any](T) D hit.
                  No REQUEST for T: m3 and k3 get no TAINT start, so both pairs are FLOW only:
                  k3 (ret.f.[any]; a.*/∅), m3 (ret.f.[any]; y.*/∅).
run 2 B, limit 1  k3 start ret.f.*/∅ N (the [any] added fact ret.f.[any](T) at the entry).
                  w.f = r reversed: r.*/∅ N at r = m3(a). The added fact ret.*/∅ is above m3's entry ret.f
                  and has tail *: C2 gives no start, and the engine prints no LINK k3 -> m3.
                  k3 produces no row at a; entry3 gets no fact at a.h, and there is no SOURCE_HIT.
run 3 F, limit 2  src() is off: no fact, no D row. End NO_DEMAND_EDGE, report empty.
```

The real route `a.h.q` → `x.f.f.q` holds `T` at the sink. CURRENT drops a true finding here. Its run-1 D hit
is never confirmed. The cut is the cell "a STAR added fact above an entry: none" (`RestrictedInitialPolicy.kt:53-62`),
together with the rule that a STAR caller fact does not read a deeper premise (`satisfies`, `Reference.kt:189-190`).
NF1 + ES2 lose it at the same cell: there is no TAINT start, so neither the FLOW form nor ES2 acts.

## The above-entry rule (proto, the user's proposal)

Rule: at a demand entry `x.p`, an added STAR fact `x.q.*/E`, where `q` is a strict prefix of `p` and the first
accessor of `p` after `q` is not in `E`, gives the start `x.q.*/∅`, at the added fact's own path. The caller then
reads the rows at its own premise, so `satisfies` does not change.

The proto `AboveProto` (`-Dopentaint.protoAbove=1`, proto `96a8a7cbb`) needed four changes:

| # | Place | Change |
| --- | --- | --- |
| A1 | emission, `emit` | the new cell |
| A2 | emission, the entry trie (`FrozenDemandTrie.kt:129-133`) | a STAR added fact visits entries below it; CURRENT stops at its own path |
| A3 | intersection, the C5 image (`canStoreInitial` → `insideDemand`) | it accepts a STAR `/∅` start strictly above the entry |
| A4 | intersection, the pair lookup by start path (`DemandStore.kt:79`, `:251`, `lookupPrefixes`) | entries below the start are found too (`around`) |

Without A3 and A4, `m3` gets the start `ret.*/∅` and derives `y.h.[any]` D, but no row is stored. The rows of the
new start keep their premise (`x.q.*`) and are restricted by the pair exit only. A D row of the new start hands off
the pair `(conclusion; x.q.*/∅)`, whose exit is wider than the old entry: `m: (y.h.[any]; ret.*/∅)`.

| Arm | direct | wrapped | plain |
| --- | --- | --- | --- |
| CURRENT + rule | confirmed | confirmed, run 5 | confirmed, run 5 (was empty) |
| NF1 + rule | confirmed | confirmed, run 5 (was empty) | confirmed, run 5 |
| NF1 + ES2 + rule | confirmed | confirmed, run 5 (was empty) | confirmed, run 5 |

NF1 + ES2, wrapped:
- In run 2, `k`'s FLOW fact `r.*/∅` gets the start `m: ret.*/∅` N, and `k` stores `ret.f.*/∅ → a.h.[any]` D. `k` now
  has the FLOW pair `(a.h.[any]; ret.f.*/∅)`, so PO-E2-4 holds at `k`.
- The TAINT leaf `a.h.[any](T)` joins the FLOW row (LJ4: a FLOW start of the same path runs).
- In run 3, `k`'s entry `a.h` is FLOW only, so ES2f does not act at `k`. The route goes through the record
  `k: a.h.*/∅ → ret.f.f.*/∅` N, as in CURRENT.

The proto has no ES1. ES1f, at the `ro` FLOW entry `a.h`, would keep only the companion `a.h.$`. That would drop
the run-3 D row `a.h.q.*/∅ → ret.f.f.[any]`, the source of the run-4 pair. Whether the cut of the record read at
the sink still hands off demand is not traced.

## Validation

**Source.**
- Worktree `/drive-testcomp/opentaint-go-rules/flow-twin-20261204/wt`, branch `proto/flow-twin-20261204`, commit
  `7c4884e04`.
- Its engine code equals `saloed/bidirectional` (`git diff 9b7934531 saloed/bidirectional -- core` is empty).
- Program: `core/samples/src/main/java/test/samples/bidi/E2V1Sample.java`.
- Test: `core/src/test/kotlin/org/opentaint/jvm/sast/dataflow/E2V1TraceDiagTest.kt`. It uses `runBidiAcceptance`
  and prints, per run: LINK, REQUEST, START, the facts per statement, SUMMARY, HANDOFF, NEXT_PAIR, RECORD,
  SOURCE_HIT and SINK_HIT.
- ES2 toggle: `Es2Proto.kt`, called first in `InitialDemandResults.offer` (`DemandResultCoverage.kt`).
  - It acts in a forward run, at a TAINT entry with a MAY tail whose last field is `h`, for an added fact strictly
    below it.
  - It drops the primary start and the companion (ES2f, DK1).
  - The loop path `DemandStore.kt:146` is not hooked. The program has no loops.

**Commands.** The data are in `/drive-testcomp/opentaint-go-rules/flow-twin-20261204/e2v1`.

```text
ARMS="es2 current" ./run.sh
  es2:     -Dopentaint.protoTwin=off -Dopentaint.protoEs2=h   (NEW)
  current: -Dopentaint.protoTwin=census                        (CUR)
output: e2v1/es2-wrapped.txt, e2v1/current-wrapped.txt; ES2_SKIP lines in e2v1/es2.xml
```

**Checks.**
- NEW: one ES2_SKIP in the wrapped test (`es2.xml` holds one per test), in run 3, with the entry `arg0.h` (TAINT, MAY tail) and the added fact `arg0.h.q.$(T)`. End:
  `NO_DEMAND_EDGE` at run 3, with an empty report.
- CUR: end `NO_DEMAND_EDGE` at run 5; `e2v1-sink` confirmed.
- Run 1 is equal in both. Run 2 differs only in `m`, by the FLOW-form lines; the other differing lines are
  reorderings.

**By hand.**
- The kinds of the NEW lines, by the rule named at each fact.
- The C2 table, against the §4 matrices.

The run-1 kinds in `entry2` (CT6 with the ZERO start) are an INFERENCE, and no rule reads them.
