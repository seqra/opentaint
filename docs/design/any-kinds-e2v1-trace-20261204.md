# E2V1: how ES2 loses a route, facts inside the code

Date: 4 December 2026. Spec: `spec/any-kinds.md` round 28 (`43fc42075`): ES2 (§4.2), E2V1 and PO-E2-4 (§4.2.2),
U-K26 (§10.1). Engine: `proto/flow-twin-20261204` at `7c4884e04`; its engine code equals `saloed/bidirectional`,
plus proto toggles that the CURRENT arm does not switch on. Field limits: `1,1,2,3,4` (REPEAT_RUN1).

This is an engine trace, not a model. Every fact, start, link, summary, record, pair and hit below was printed by
the engine (`E2V1TraceDiagTest`, Validation). Two things are applied by hand. First, the kinds: the engine computes
none, so the `[ro-any]` labels come from the §1-§3 rules (Run-2). Second, ES2: a proto toggle applies ES2f at the
TAINT `[any]` entries that end at field `h`. In this program those are exactly the entries that the rules make
`[ro-any]`.

## Result

The same program has two shapes, and five arms run on each:

| Arm | Properties | direct: `entry` → `m` | wrapped: `entry2` → `k` → `m` |
| --- | --- | --- | --- |
| CURRENT | `protoTwin=census` (counts only) | confirmed, run 3 | confirmed, run 5 |
| CURRENT+ES2 | `protoTwin=census`, `protoEs2=h` | confirmed, run 3 (no skip) | **empty**, ends at run 3 (`NO_DEMAND_EDGE`); 1 skip, at `k` |
| NF1 | `protoTwin=off` | confirmed, run 3 | **empty**, ends at run 5 |
| NF1, C5 CURRENT | `protoTwin=offE` | confirmed, run 3 | **empty**, ends at run 5 |
| NF1+ES2 | `protoTwin=off`, `protoEs2=h` | confirmed, run 3 (1 skip, at `m`) | **empty**, ends at run 3; 1 skip, at `k` |

In the wrapped shape, CURRENT and CURRENT+ES2 are line-for-line equal through run 2. In run 3 the only
difference is the ES2f skip at `k`, and the route is lost. This isolates ES2 with the FLOW form still present.

The mechanism, in four steps (details in the listings):

1. **Run 1.** The `cond` rule is a TAINT-only edge. It puts `m`'s TAINT entry at `ret`, above `m`'s FLOW entry
   `ret.f`.
2. **Run 2.** `k`'s backward STAR fact `r.*` reaches `m`:
   - The TAINT copy meets `m`'s TAINT entry, which returns the `ro` leaf `y.h`.
   - The FLOW copy meets only the FLOW entry `ret.f`, which lies below a STAR added fact. C2 gives no start, so
     `k`'s FLOW start gets no row.
   - `k`'s run-3 pair `(a.h.[ro-any](T); ret.f.*(T)/∅)` therefore has no FLOW pair at `a.h` or above, and no FLOW
     record. The FLOW form does not help: it gives `m` a FLOW start of its own, but `k`'s FLOW fact is not linked
     to it.
3. **Run 3, CURRENT.** C2 below an `[any]` entry gives `k` the primary start `a.h.q.$(T)` and the companion
   `a.h.$` N. The companion's N row becomes the FLOW record `k: a.h.*/∅ → ret.f.f.*/∅` N, which carries the
   route to the N hit in run 5.
4. **Run 3, ES2.** ES2f gives `k` no start below its `ro` entry: no record and no D row. With no D row there is no
   run-4 demand. The analysis stops, and the run-1 D hit is never confirmed.

So PO-E2-4 ("a FLOW pair at the entry path or above, or a FLOW summary record") is false at `k` in CURRENT too.
The cover breaks one call below `k`, at `m`, where the TAINT-only edge sits. "Every TAINT STAR start has its FLOW
form" does not discharge it: `k`'s TAINT start had its FLOW start, and that FLOW start's route was cut at the call.

**NF1 alone loses the wrapped route too, for another reason (last section).** U-K26 (a1) gives an uncovered `ro`
entry the CURRENT starts. On this program that is exactly the NF1 arm, which loses.

## Notation

```text
T                  the concrete mark of the rules
(T) / no mark      TAINT fact / FLOW fact (mark *)
N / D              NORMAL / DEMAND layer
* / $              STAR / EXACT tail
[any]              MAY tail; [ro-any] is its kind from the §1-§3 rules (the engine has no kinds)
/∅, /{f}           the exclusion of a STAR fact
ret                return coordinate. In m, before `return ret`, `ret` is the local of that name
(entry X; exit Y)  a demand pair handed to the next run
record             an N summary row kept at the run barrier and applied at calls in later runs
ES2_SKIP           the proto toggle dropped every C2 start of an added fact below the entry (ES2f)
```

Each run has one listing. Above a method:
- **Previous demand:** the pairs handed to it.
- **Submitted:** the added facts at its calls (engine `LINK`).
- **Emitted initials:** its starts (engine `START`).

After its closing brace:
- the summaries, split by layer;
- the records kept at the barrier;
- the next run's pairs.

A forward comment gives the facts after the statement. A backward comment gives the backward step of the statement,
so read a backward listing from bottom to top. The rows `ZERO → ZERO` and `x.*/∅ → x.*/∅` are not shown. The
engine's local indices are replaced by Java names:
- `entry2`: v1 `a`, v3 `g`, v6 `h`, v9 `x`.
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
only on the run-1 abstract TAINT start `y.*(T)/∅`. Its one role in this trace is the run-1 TAINT leaf `ret.[any](T)`
of `m`. It is a TAINT-only edge: a FLOW premise takes no conditional-source edge (PO4-2).

## Run-1: forward, field limit 1 (all arms equal)

```java
// Previous demand: none; this is the unrestricted first run.
// Initial: ZERO.
public static void entry2() {
    Obj a = new Obj();
    Inner g = new Inner();
    g.p = src();          // ZERO -> g.p.$(T) [N].
    a.g = g;              // Limit 1: ZERO -> a.g.[any](T) [D].
    Inner h = new Inner();
    h.q = src();          // ZERO -> h.q.$(T) [N].
    a.h = h;              // Limit 1: ZERO -> a.h.[any](T) [D].

    Obj x = k(a);
    // Submitted to k: a.g.[any](T) [D], a.h.[any](T) [D].
    // k's row a.*(T)/∅ -> ret.f.[any](T) gives ZERO -> x.f.[any](T) [D].

    sink(x);              // D hit (run 1), requirement x.[any](T).
}


// Previous demand: none.
// Submitted: a.g.[any](T) [D], a.h.[any](T) [D], from entry2.
// Emitted initials: a.*/∅ [N], the FLOW policy start; a.*(T)/∅ [D], the concrete answer
//   to the REQUEST for T (REQUEST lines in m and k; m's cond rule needs the mark).
static Obj k(Obj a) {
    Obj r = m(a);
    // Submit a.*/∅ [N] and a.*(T)/∅ [D] to m.
    // FLOW:  a.*/∅ -> r.f.[any] [D].
    // TAINT: a.*(T)/∅ -> r.[any](T) [D] and r.f.[any](T) [D].

    Obj w = new Obj();
    w.f = r;
    // Limit 1: FLOW a.*/∅ -> w.f.[any] [D]; TAINT a.*(T)/∅ -> w.f.[any](T) [D].

    return w;
}
// Produced DEMAND:
//   a.*/∅ -> ret.f.[any].
//   a.*(T)/∅ -> ret.f.[any](T).
// Run-2 demand:
//   (entry ret.f.[any]; exit a.*/∅)         FLOW
//   (entry ret.f.[any](T); exit a.*(T)/∅)   TAINT, covered by the FLOW pair at the same entry.


// Previous demand: none.
// Submitted: a.*/∅ [N] and a.*(T)/∅ [D], from k.
// Emitted initials: y.*/∅ [N], the FLOW policy start; y.*(T)/∅ [D], the answer to the REQUEST for T.
static Obj m(Obj y) {
    Obj ret = cond(y);
    // The cond rule reads ContainsMark(T, y.g).
    // TAINT y.*(T)/∅ satisfies it: y.*(T)/∅ -> ret.[any](T) [D].
    // FLOW y.*/∅ cannot: it raises the REQUEST for T and gets no ret fact.  <-- the TAINT-only edge
    // cond's record y.*/∅ -> y.*/∅ [N] passes y.

    Object t = y.h;
    // FLOW y.*/∅ -> t.[any] [D]; TAINT y.*(T)/∅ -> t.[any](T) [D].

    ret.f = t;
    // FLOW:  y.*/∅ -> ret.f.[any] [D].
    // TAINT: y.*(T)/∅ -> ret.[any](T) [D] and ret.f.[any](T) [D].

    return ret;
}
// Produced DEMAND:
//   y.*/∅ -> ret.f.[any].
//   y.*(T)/∅ -> ret.[any](T)              (ret.f.[any](T) lies under it).
// Run-2 demand:
//   (entry ret.f.[any]; exit y.*/∅)       FLOW
//   (entry ret.[any](T); exit y.*(T)/∅)   TAINT. No FLOW pair at ret or above: not covered.
```

## Run-2: backward, field limit 1

CURRENT and CURRENT+ES2 are equal in this run. NF1 differs only in `m`: no FLOW form. The NF1 lines are marked.

```java
// Seed: the run-1 D hit, x.f.[any](T) [D] at sink(x).
public static void entry2() {
    Obj a = new Obj();
    Inner g = new Inner();
    g.p = src();
    // g.$(T) is the root of g, not g.p: no source hit. src() at g.p stays off in run 3.
    a.g = g;              // Backward: a.g.$(T) -> g.$(T) [D].
    Inner h = new Inner();
    h.q = src();          // Backward: h.[any](T) reaches src() at h.q: SOURCE_HIT. src() at h.q is on for run 3.
    a.h = h;              // Backward: a.h.[any](T) -> h.[any](T) [D]; a.g.$(T) passes.

    Obj x = k(a);
    // Submitted to k: ret.f.[any](T) [D].
    // k's rows return a.g.$(T) [D] and a.h.[any](T) [D].

    sink(x);
}


// Previous demand from run-1:
//   (entry ret.f.[any]; exit a.*/∅), (entry ret.f.[any](T); exit a.*(T)/∅).
// Submitted: ret.f.[any](T) [D], from entry2.
// Emitted initials (all arms):
//   ret.f.*(T)/∅ [D], from the TAINT entry at the same path.
//   ret.f.*/∅ [N], from the FLOW entry ret.f.[any]: a concrete mark meets *.
static Obj k(Obj a) {
    Obj r = m(a);
    // TAINT: submit ret.*(T)/∅ [D] to m, a STAR added fact (engine LINK).
    //   m's TAINT rows return a.g.$(T) [D] and a.h.[any](T) [D].
    // FLOW: r.*/∅ [N] meets m's FLOW entry ret.f.[any], which lies below a STAR added fact.
    //   C2 gives no start (RestrictedInitialPolicy.kt:53-62): no LINK, and this FLOW row ends here.
    //   It does not reach m's FLOW-form start ret.*/∅ (CURRENT): that start belongs to the TAINT link.

    Obj w = new Obj();
    w.f = r;              // Backward: w.f.*(T)/∅ -> r.*(T)/∅ [D]; w.f.*/∅ -> r.*/∅ [N].
    return w;             // Backward: ret.f.*(T)/∅ -> w.f.*(T)/∅ [D]; ret.f.*/∅ -> w.f.*/∅ [N].
}
// Produced DEMAND:
//   ret.f.*(T)/∅ -> a.g.$(T).
//   ret.f.*(T)/∅ -> a.h.[any](T).   Kind by the rules: a.h.[ro-any](T). In m, ret.f = t gives
//     t.[ro-any] (BR7) and t = y.h gives y.h.[ro-any] (BR4'). At this call the caller fact
//     r.*(T)/∅ covers the row instance (CA1).
// Produced NORMAL at the entry: none. The FLOW start reaches no entry fact.
// Run-3 demand:
//   (entry a.h.[any](T); exit ret.f.*(T)/∅)  TAINT ro. No FLOW pair at a.h or above,
//                                             and no FLOW record of k: not covered.
//   (entry a.g.$(T); exit ret.f.*(T)/∅).


// Previous demand from run-1:
//   (entry ret.f.[any]; exit y.*/∅), (entry ret.[any](T); exit y.*(T)/∅).
// Submitted: ret.*(T)/∅ [D], from k (STAR).
// Emitted initials:
//   ret.*(T)/∅ [D], from the TAINT entry ret.[any](T) at the same path.
//   ret.*/∅ [N]: CURRENT only, the FLOW form of that TAINT start.  NF1: none.
//   From the FLOW entry ret.f.[any]: none, because it lies below a STAR added fact.
static Obj m(Obj y) {
    Obj ret = cond(y);
    // Backward TAINT: local ret.*(T)/{f} reaches the reversed cond rule: SOURCE_HIT,
    //   requirement y.g.$(T) [D]. y.h.[any](T) passes.
    // Backward FLOW (CURRENT): local ret.*/{f} [N] ends (cond's result is no y value); y.h.[any] passes.

    Object t = y.h;       // Backward: t.[any](T) -> y.h.[any](T) [D]; FLOW t.[any] -> y.h.[any] [D].

    ret.f = t;
    // Backward: local ret.*(T)/∅ -> t.[any](T) [D] and local ret.*(T)/{f} [D].
    //           FLOW: t.[any] [D] and local ret.*/{f} [N].

    return ret;           // Backward: ret.*(T)/∅ -> local ret.*(T)/∅ [D]; FLOW ret.*/∅ -> local ret.*/∅ [N].
}
// Produced DEMAND, TAINT:
//   ret.*(T)/∅ -> y.g.$(T).
//   ret.*(T)/∅ -> y.h.[any](T)   applied at k above; kind by the rules: ro.
// Produced DEMAND, FLOW (CURRENT): ret.*/∅ -> y.h.[any].
//   The store keeps this FLOW row and drops the TAINT h leaf under it (LJ4).
// Run-3 demand:
//   CURRENT: (entry y.h.[any]; exit ret.*/∅)         FLOW
//            (entry y.g.$(T); exit ret.*(T)/∅)
//   NF1:     (entry y.h.[any](T); exit ret.*(T)/∅)   TAINT ro, not covered
//            (entry y.g.$(T); exit ret.*(T)/∅)
```

## Run-3: forward, field limit 2

This is where CURRENT and CURRENT+ES2 diverge. Each ES2 line is marked `ES2:`.

```java
// Previous guidance: SOURCE_HIT at h.q = src() (run 2). g.p = src() is off.
// Initial: ZERO.
public static void entry2() {
    Obj a = new Obj();
    Inner g = new Inner();
    g.p = src();          // Off: no fact.
    a.g = g;
    Inner h = new Inner();
    h.q = src();          // ZERO -> h.q.$(T) [N].
    a.h = h;              // ZERO -> a.h.q.$(T) [N]. Two fields fit limit 2.

    Obj x = k(a);
    // Submitted to k: a.h.q.$(T) [N], below k's TAINT entry a.h.[ro-any](T).
    // k's D row a.h.q.$(T) -> ret.f.f.[any](T) gives ZERO -> x.f.f.[any](T) [D].
    // k's N row a.h.$ -> ret.f.f.$ does not apply here: its premise is the root of a.h, not a.h.q.
    //   It is kept as a record (below).
    // ES2: k has no start. x gets no fact.

    sink(x);
    // D hit (run 3), x.f.f.[any](T).
    // ES2: no fact, no hit.
}


// Previous demand from run-2:
//   (entry a.h.[any](T); exit ret.f.*(T)/∅)   TAINT ro, not covered
//   (entry a.g.$(T); exit ret.f.*(T)/∅)
// Submitted: a.h.q.$(T) [N], from entry2. It lies below the entry a.h.
// Emitted initials, C2 below an [any] entry (RestrictedInitialPolicy.kt:40-52):
//   a.h.q.$(T) [N]: the first field end; the $ added fact's path ends there.
//   a.h.$ [N]: the companion.
// ES2: none. ES2f, "below the entry: every start goes".
//   Logged: ES2_SKIP run=3 entry=arg0.h.[any](T) actual=arg0.h.q.$(T).
//   k is not analyzed for this input. The lines below are CURRENT only.
static Obj k(Obj a) {
    Obj r = m(a);
    // Submit a.h.q.$(T) [N] and a.h.$ [N] to m (two LINKs; m's entry is FLOW, y.h.[any]).
    // m's rows:
    //   a.h.q.$(T) -> r.f.q.$(T) [N] and r.f.[any](T) [D].
    //   a.h.$ -> r.f.$ [N].

    Obj w = new Obj();
    w.f = r;
    // a.h.q.$(T) -> w.f.f.[any](T) [D]: three fields exceed limit 2.
    // a.h.$ -> w.f.f.$ [N].

    return w;
}
// Produced DEMAND: a.h.q.$(T) -> ret.f.f.[any](T).
// Produced NORMAL: a.h.$ -> ret.f.f.$, stored as a.h.*/∅ -> ret.f.f.*/∅.
// Record kept: k  a.h.*/∅ -> ret.f.f.*/∅ [N].   <-- carries the route; it serves run 5.
// Run-4 demand: (entry ret.f.f.[any](T); exit a.h.q.$(T)).
// ES2: no summary, no record, no run-4 demand.


// Previous demand from run-2 (CURRENT): (entry y.h.[any]; exit ret.*/∅) FLOW, ...
// Submitted: a.h.q.$(T) [N] and a.h.$ [N], from k.
// Emitted initials: y.h.q.*/∅ [N] (the first field end of a FLOW entry) and the companion y.h.$ [N].
//   The toggle does not touch this entry: it is FLOW (mark *). ES2 is for TAINT entries.
// ES2: k makes no call, so m gets no start.
static Obj m(Obj y) {
    Obj ret = cond(y);    // y.h.q.*/∅ and y.h.$ pass: cond's record y.*/∅ -> y.*/∅ [N].
    Object t = y.h;       // y.h.q.*/∅ -> t.q.*/∅ [N]; y.h.$ -> t.$ [N].
    ret.f = t;            // -> ret.f.q.*/∅ [N]; -> ret.f.$ [N].
    return ret;
}
// Produced DEMAND, as stored: y.h.q.*/∅ -> ret.f.[any]. The exit fact is ret.f.q.*/∅ [N].
// Produced NORMAL: y.h.$ -> ret.f.$, stored as y.h.*/∅ -> ret.f.*/∅.
// Record kept: m  y.h.*/∅ -> ret.f.*/∅ [N].
// Run-4 demand: (entry ret.f.[any]; exit y.h.q.*/∅).
```

CURRENT+ES2 ends here. Run 3 hands off no D row, so run 4 has no demand. The driver stops with `NO_DEMAND_EDGE` at
run 3, and the report is empty.

## Run-4: backward, field limit 3 (CURRENT)

```java
// Seed: the run-3 D hit, x.f.f.[any](T) [D].
public static void entry2() {
    ...
    h.q = src();          // Backward: SOURCE_HIT at h.q again; src() is on for run 5.
    a.h = h;              // Backward: a.h.[any](T) -> h.[any](T) [D].

    Obj x = k(a);
    // Submitted to k: ret.f.f.[any](T) [D].
    // k's rows return a.h.[any](T) [D].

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
// Produced NORMAL: ret.f.f.*/∅ -> a.h.*/∅. The TAINT D row to a.h.*(T)/∅ lies under it
//   and is not kept as a summary.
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

## Run-5: forward, field limit 4 (CURRENT)

```java
// Previous demand: none. Run 4 handed off no pair, so k and m get no starts.
// Initial: ZERO.
public static void entry2() {
    ...
    h.q = src();          // ZERO -> h.q.$(T) [N].
    a.h = h;              // ZERO -> a.h.q.$(T) [N].

    Obj x = k(a);
    // k has no pair, so it gets no start. The k record a.h.*/∅ -> ret.f.f.*/∅ [N] applies
    //   (kept in run 3; run 4 keeps the same row backward):
    //   a.h.q lies inside a.h.*, giving ZERO -> x.f.f.q.$(T) [N]. Three fields fit limit 4.

    sink(x);              // N hit: the finding is confirmed.
}
// End: NO_DEMAND_EDGE at run 5. Report: e2v1-sink confirmed.
```

## NF1 without ES2: the wrapped route is lost too

Runs 1-2 are as above, with the NF1 lines. Under NF1 both TAINT `h` pairs, at `k` and at `m`, are TAINT and
uncovered. No ES2 skip occurs in this arm, so these are the CURRENT C2 starts. U-K26 (a1) would give the same
starts here.

```java
// Run 3, forward, limit 2.
// k, previous demand: (entry a.h.[any](T); exit ret.f.*(T)/∅).
// Submitted: a.h.q.$(T) [N]. Initials: a.h.q.$(T) [N] and the companion a.h.$ [N], as in CURRENT.
static Obj k(Obj a) {
    Obj r = m(a);
    // a.h.q.$(T): LINK to m. m's TAINT entry y.h.[any](T) lies above it: m starts y.h.q.$(T) and y.h.$.
    // a.h.$ [N] is FLOW, and m's only h entry is TAINT, y.h.[any](T). A FLOW added fact does not meet mark T.
    //   No LINK: the companion's row ends at this call.
    //   (In CURRENT, m's entry is FLOW, y.h.[any], and the row goes on to the k record.)
    Obj w = new Obj();
    w.f = r;              // a.h.q.$(T) -> w.f.f.[any](T) [D].
    return w;
}
// Produced DEMAND: a.h.q.$(T) -> ret.f.f.[any](T). Produced NORMAL: none. No k record.
// m produced DEMAND: y.h.q.$(T) -> ret.f.[any](T).
// m's own companion row y.h.$ -> ret.f.$ [N] reaches the exit:
//   NF1 (off):          not stored.
//   NF1, C5 CURRENT:    stored as the record m y.h.*/∅ -> ret.f.*/∅ [N]. k does not read it in this run.
// Run-4 demand: k (entry ret.f.f.[any](T); exit a.h.q.$(T)), m (entry ret.f.[any](T); exit y.h.q.$(T)).

// Run 4, backward, limit 3. TAINT starts only: k ret.f.f.*(T)/∅ [D], m ret.f.*(T)/∅ [D].
//   m: ret.f.*(T)/∅ -> y.h.*(T)/∅ [D]. k: ret.f.f.*(T)/∅ -> a.h.*(T)/∅ [D].
// Run-5 demand: k (entry a.h.*(T)/∅; exit ret.f.f.*(T)/∅), m (entry y.h.*(T)/∅; exit ret.f.*(T)/∅).
//   Both entries are STAR.

// Run 5, forward, limit 4. In entry2, x = k(a) submits a.h.q.$(T) [N], below the STAR entry a.h.*(T)/∅.
//   C2 gives a start below a STAR entry only in run 2 (RestrictedInitialPolicy.kt:43): none.
//   No k record covers a.h. x gets no fact, and there is no hit. End: NO_DEMAND_EDGE at run 5, report empty.
```

In CURRENT, the FLOW form gave `m` the FLOW pair `(y.h.[any]; ret.*/∅)`. That pair is what let `k`'s FLOW companion
`a.h.$` through the call to `m` and made the `k` record. NF1 removes the pair, and the `:43` rule then closes run 5.

## The direct shape: no loss

`entry` calls `m` directly, and the sink seed at `r` is `r.[any](T)`. In run 2 the added fact at `m` is
`ret.[any](T)`, an `[any]` fact. It lies above the FLOW entry `ret.f.[any]`, so C2 gives the FLOW start `ret.f.*/∅`
(`:53-62`) next to the TAINT start `ret.*(T)/∅`. The FLOW start's row `ret.f.*/∅ → y.h.*/∅` N is kept as the record
`m (backward) ret.f.*/∅ → y.h.*/∅` N.

In run 3, NF1+ES2 drops `m`'s starts below its TAINT entry `y.h` (one ES2_SKIP). The record still applies at
`entry`: `a.h.q.$(T)` gives `r.f.q.$(T)` N, an N hit, and the finding is confirmed. All five arms confirm.

Here E2-S2 holds through a FLOW summary record. E2V1 needs a STAR added fact at `m`. §4.2.2 takes it from the B
start of `k` at its exit (`return r`); in this program it comes from `k`'s `w.f = r`. When the sink seed reaches `m`
directly, the added fact is `[any]`, C2 gives the FLOW start, and the route is kept.

## Validation

**Source.**
- Worktree `/drive-testcomp/opentaint-go-rules/flow-twin-20261204/wt`, branch `proto/flow-twin-20261204`, commit
  `7c4884e04`.
- Its engine code equals `saloed/bidirectional` (`git diff 9b7934531 saloed/bidirectional -- core` is empty).
- Program: `core/samples/src/main/java/test/samples/bidi/E2V1Sample.java`.
- Test: `core/src/test/kotlin/org/opentaint/jvm/sast/dataflow/E2V1TraceDiagTest.kt`. It uses the observed driver
  bridge `runBidiAcceptance` and prints, per run: LINK, REQUEST, START, the facts per statement, SUMMARY,
  HANDOFF, NEXT_PAIR, RECORD, SOURCE_HIT and SINK_HIT, for `entry`, `entry2`, `k`, `m` and `cond`.
- ES2 toggle: `Es2Proto.kt`, called first in `InitialDemandResults.offer` (`DemandResultCoverage.kt`).
  - It acts in a forward run only, at a TAINT `[any]` entry whose last field is in `-Dopentaint.protoEs2`, for an
    added fact strictly below the entry.
  - It drops the whole offer: the primary start and the companion (ES2f, DK1).
  - It does not model ES2a-ES2e (an added fact at or above the entry). No such fact meets these entries in this
    trace.
  - The loop path `DemandStore.kt:146` is not hooked. The program has no loops.

**Commands.** The data are in `/drive-testcomp/opentaint-go-rules/flow-twin-20261204/e2v1`.

```text
ARMS="current cures2 nf1 nf1e es2" ./run.sh
  current: -Dopentaint.protoTwin=census
  cures2:  -Dopentaint.protoTwin=census -Dopentaint.protoEs2=h
  nf1:     -Dopentaint.protoTwin=off
  nf1e:    -Dopentaint.protoTwin=offE
  es2:     -Dopentaint.protoTwin=off -Dopentaint.protoEs2=h
gradle: core/gradlew -p core --offline :cleanTest :test --tests 'org.opentaint.jvm.sast.dataflow.E2V1TraceDiagTest'
output: e2v1/<arm>-direct.txt, e2v1/<arm>-wrapped.txt; ES2_SKIP lines in e2v1/<arm>.xml
```

**Checks.**
- CURRENT and CURRENT+ES2, wrapped: runs 1 and 2 have 0 differing lines; run 3 differs.
- ES2_SKIP count per test:

  | Arm | direct | wrapped |
  | --- | --- | --- |
  | CURRENT+ES2 | 0 | 1 |
  | NF1+ES2 | 1 | 1 |
  | NF1 (`offE`)+ES2 | 1 | 1 |

  Every skip has the entry `arg0.h.[any](T)` and the added fact `arg0.h.q.$(T)`.
- The RUN_INDEX schedule was not run: the test's fixed limits are checked against REPEAT_RUN1.

**Applied by hand, not by the engine.** The kinds (`[ro-any]` at `k`'s and NF1 `m`'s `h` entries, by BR7, BR4' and
CA1 as in §4.2.2) and the choice of the toggled field `h`.

**Not checked.** No other program. No ES2 at or above an entry. No U-K26 (a1) run; on this program it equals the
NF1 arm (both `h` pairs are uncovered, so (a1) gives the CURRENT starts).
