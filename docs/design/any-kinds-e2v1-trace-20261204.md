# E2V1 under NF1 + ES2: facts inside the code

Date: 4 December 2026. Spec: `spec/any-kinds.md` round 28 (`43fc42075`): kinds (K, §1-§3, §7.3), C2 (§4), ES2
(§4.2), E2V1 and PO-E2-4 (§4.2.2), U-K26 (§10.1). Field limits: `1,1,2,3,4` (REPEAT_RUN1).

**Configuration: the NEW rules.**
- C2 gives no FLOW form (NF1).
- A TAINT `[ro-any]` entry gives the ES2 starts.
- ES1, ES3, the key rule and the static carry are also in force. In this program they give no start other than
  CURRENT (the C2 table below).

**Engine run.** `proto/flow-twin-20261204` at `7c4884e04`, arm `-Dopentaint.protoTwin=off -Dopentaint.protoEs2=h`.
The engine computes no kinds. The arm runs NF1 and applies ES2f at the TAINT entries that end at field `h`.

**What is applied by hand.** Every fact, start, link, row, pair, record and hit below was printed by the engine.
The kinds were applied by hand, with the rule named at each fact. The C2 table checks each C2 offer of the run
against the NEW matrix: exactly one offer hits a changed cell, ES2f at `k` in run 3, the cell the arm applies. So for
this program the engine arm is the NEW run.

**Result.** The route `a.h.q` → `x.f.f.q` is real. The engine's CURRENT arm confirms it in run 5. Under NF1 + ES2
the analysis stops after run 3 with `NO_DEMAND_EDGE`, and the report is empty.

## Notation

```text
T                  the concrete mark of the rules
(T) / no mark      TAINT fact / FLOW fact (mark *)
N / D              NORMAL / DEMAND layer
* / $              STAR / EXACT tail
[ro-any], [wo-any], [rw-any]   the kinds of a MAY leaf (K.1); every MAY leaf below has one
[any-taint]        MUST tail
/∅, /{f}           the exclusion of a STAR fact
ret                return coordinate. In m, before `return ret`, `ret` is the local of that name
(entry X; exit Y)  a demand pair handed to the next run; the kind on its entry is the pair kind (§7.3)
entryKind          the join of the pair kinds of one entry pattern, read by C2 (PD5)
record             an N summary row kept at the run barrier and applied at calls in later runs
```

Each run has one listing. Above a method:
- **Previous demand:** the pairs handed to it, with their pair kinds.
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
only on the run-1 abstract TAINT start `y.*(T)/∅`. There it makes `m`'s TAINT leaf `ret.[rw-any](T)`, above `m`'s
FLOW leaf `ret.f.[ro-any]`. A FLOW premise takes no conditional-source edge (PO4-2).

## C2 offers and their cells

Run 1 has no C2: its starts are the policy starts and the answers to the REQUEST for `T`.

| Run | Call | Added fact | Callee entry, `entryKind` | Cell (§4) | Start |
| --- | --- | --- | --- | --- | --- |
| 2 | `entry2` → `k` | `ret.f.[ro-any](T)` D | `ret.f.[rw-any](T)`, `rw` | TAINT, at: a kinded added fact at `x.[rw-any](markT)` gives `x.*(markT)/∅` D (NF1) | `ret.f.*(T)/∅` D |
| 2 | `entry2` → `k` | the same | `ret.f.[rw-any]`, `rw` | FLOW, at (`markSub(*, T)`): `x.*/∅` | `ret.f.*/∅` N |
| 2 | `k` → `m` | `ret.*(T)/∅` D | `ret.[rw-any](T)`, `rw` | TAINT, at, STAR added fact: `x.*(markT)/∅` D (NF1) | `ret.*(T)/∅` D |
| 2 | `k` → `m` | `ret.*(T)/∅` D; `ret.*/∅` N | `ret.f.[ro-any]`, `ro` (the ES1 column) | FLOW, above, added tail `*`: none in every column (`:53-62`) | none |
| 2 | `k` → `m` | `ret.*/∅` N | `ret.[rw-any](T)` | mark `*` does not admit `T` | none |
| 3 | `entry2` → `k` | `a.h.q.$(T)` N | `a.h.[ro-any](T)`, `ro` | TAINT, below: **ES2f, none**. CURRENT gives `a.h.q.$(T)` and the companion `a.h.$` N | none (ES2_SKIP) |
| 3 | `entry2` → `k` | `a.h.q.$(T)` N | `a.g.$(T)` | apart | none |

## Run-1: forward, field limit 1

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
    // FLOW:  w.f.f exceeds limit 1, so r.f.[ro-any] is cut to w.f.[rw-any] [D]
    //        (CT3: the cut adds parts with no source).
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

```java
// Seed: the run-1 D hit. Its tree leaf is x.f.[ro-any](T) [D] (S3: the seed is its own premise; premise ZERO, B10).
public static void entry2() {
    Obj a = new Obj();
    Inner g = new Inner();
    g.p = src();
    // g.$(T) is the root of g, not g.p: no source hit. src() at g.p is off in run 3.
    a.g = g;              // Backward: a.g.$(T) -> g.$(T) [D].
    Inner h = new Inner();
    // Backward: h.[rw-any](T) ends at the allocation.
    h.q = src();
    // Backward: h.[ro-any](T) lies above the reversed edge h.q.* -> %7.*:
    //   %7.[ro-any](T) [D] (BR5), which meets src(): SOURCE_HIT. src() at h.q is on in run 3.
    //   The keep gives h.[rw-any](T) [D] (BR6: the old h.q does not flow into the premise).
    a.h = h;
    // Backward: the reversed move a.h.* -> h.* gives h.[ro-any](T) [D] (the kind is kept, as BR4).
    // a.g.$(T) passes.

    Obj x = k(a);
    // Submitted to k: ret.f.[ro-any](T) [D].
    // k's rows: ret.f.*(T)/∅ -> a.h.[ro-any](T) on the caller fact x.f.[ro-any](T) at its premise:
    //   a.h.[ro-any](T) [D] (CA4, cover_may).
    //   ret.f.*(T)/∅ -> a.g.$(T): a.g.$(T) [D].

    sink(x);
}


// Previous demand from run-1:
//   (entry ret.f.[rw-any]; exit a.*/∅) rw, (entry ret.f.[rw-any](T); exit a.*(T)/∅) rw.
// Submitted: ret.f.[ro-any](T) [D], from entry2.
// Emitted initials, by C2 (table above): ret.f.*(T)/∅ [D] and ret.f.*/∅ [N]. Both are CURRENT cells (rw).
static Obj k(Obj a) {
    Obj r = m(a);
    // TAINT: submit ret.*(T)/∅ [D] to m. m's rows (below) on r.*(T)/∅ [D]:
    //   a restricted TAINT STAR fact keeps its identity (K.2), and it lies at the row premise.
    //   ret.*(T)/∅ -> y.h.[ro-any](T) gives a.h.[ro-any](T) [D] (CA1, cover_at).
    //   ret.*(T)/∅ -> y.g.$(T)        gives a.g.$(T) [D].
    // FLOW: submit ret.*/∅ [N]. m's FLOW entry ret.f.[ro-any] lies below a STAR added fact:
    //   no start (table above), so this FLOW row ends here.

    Obj w = new Obj();
    w.f = r;              // Backward: w.f.*(T)/∅ -> r.*(T)/∅ [D]; w.f.*/∅ -> r.*/∅ [N] (identity).
    return w;             // Backward: ret.f.*(T)/∅ -> w.f.*(T)/∅ [D]; ret.f.*/∅ -> w.f.*/∅ [N].
}
// Produced DEMAND:
//   ret.f.*(T)/∅ -> a.h.[ro-any](T).
//   ret.f.*(T)/∅ -> a.g.$(T).
// Produced NORMAL at the entry: none. The FLOW start reaches no entry fact.
// Records: k a.*/∅ -> a.*/∅ [N] only (run 1).
// Run-3 demand:
//   (entry a.h.[ro-any](T); exit ret.f.*(T)/∅)   pair kind ro (k0: one premise, STAR exit, no HN widening).
//       No FLOW pair at a.h or above, and no FLOW record of k for a.h: PO-E2-4 fails here.
//   (entry a.g.$(T); exit ret.f.*(T)/∅)          no kind ($ entry).


// Previous demand from run-1:
//   (entry ret.f.[ro-any]; exit y.*/∅) ro, (entry ret.[rw-any](T); exit y.*(T)/∅) rw.
// Submitted: ret.*(T)/∅ [D] and ret.*/∅ [N], from k (STAR).
// Emitted initial, by C2 (table above): ret.*(T)/∅ [D] only.
//   The FLOW entry ret.f.[ro-any] gets no start: it lies below a STAR added fact.
static Obj m(Obj y) {
    Obj ret = cond(y);
    // Backward: local ret.*(T)/{f} reaches the reversed cond rule: SOURCE_HIT,
    //   requirement y.g.$(T) [D] (a $ literal: no kind).
    // y.h.[ro-any](T) passes; cond's identity record keeps its kind.

    Object t = y.h;       // Backward: t.[ro-any](T) -> y.h.[ro-any](T) [D] (BR4').

    ret.f = t;
    // Backward: local ret.*(T)/∅ gives t.[ro-any](T) [D] (BR7: a restricted TAINT STAR fact,
    //   f not excluded), and the keep gives local ret.*(T)/{f} [D] (BR2).

    return ret;           // Backward: ret.*(T)/∅ -> local ret.*(T)/∅ [D].
}
// Produced DEMAND:
//   ret.*(T)/∅ -> y.h.[ro-any](T).
//   ret.*(T)/∅ -> y.g.$(T).
// Run-3 demand:
//   (entry y.h.[ro-any](T); exit ret.*(T)/∅)   pair kind ro
//   (entry y.g.$(T); exit ret.*(T)/∅)
```

## Run-3: forward, field limit 2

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
    // Submitted to k: a.h.q.$(T) [N], below k's entry a.h.[ro-any](T), entryKind ro.
    // C2: ES2f gives no start (ES2_SKIP run=3 entry=arg0.h actual=arg0.h.q.$(T)).
    //   CURRENT would give a.h.q.$(T) [N] and the companion a.h.$ [N].
    // k's only record is a.*/∅ -> a.*/∅ [N]. x gets no fact.

    sink(x);              // No fact, no hit.
}


// Previous demand from run-2:
//   (entry a.h.[ro-any](T); exit ret.f.*(T)/∅) ro
//   (entry a.g.$(T); exit ret.f.*(T)/∅)
// Submitted: a.h.q.$(T) [N], from entry2.
// Emitted initials: none (ES2f).
static Obj k(Obj a) {
    // Not analyzed in run 3.
    Obj r = m(a);
    Obj w = new Obj();
    w.f = r;
    return w;
}
// Produced: nothing. Run-4 demand: none.


// Previous demand from run-2:
//   (entry y.h.[ro-any](T); exit ret.*(T)/∅) ro
//   (entry y.g.$(T); exit ret.*(T)/∅)
// Submitted: nothing. k makes no call.
static Obj m(Obj y) {
    // Not analyzed in run 3.
}
// Produced: nothing. Run-4 demand: none.
```

Run 3 makes no D row, so the store of run 4 is empty. The driver stops with `NO_DEMAND_EDGE` at run 3. The run-1 D
hit is never confirmed, and the report is empty.

## Why ES2 loses the route here

ES2f gives an `ro` TAINT entry no start below it. It relies on E2-S2 and PO-E2-4: the flow below the entry is served
by a FLOW pair at the entry path or above, or by a FLOW summary record. At `k` after run 2 there is neither.

1. **Run 1.** The `cond` rule is a TAINT-only edge. It makes `m`'s TAINT pair `(ret.[rw-any](T); y.*(T)/∅)`, with
   no FLOW pair at `ret` or above. `m`'s FLOW pair is `(ret.f.[ro-any]; y.*/∅)`, which is lower.
2. **Run 2.** `k`'s backward STAR fact `r.*` reaches `m` in both marks:
   - The TAINT copy meets the TAINT entry at `ret`, and `m` returns the `ro` leaf `y.h` (BR7, BR4').
   - The FLOW copy meets only the FLOW entry `ret.f`, which lies below a STAR added fact, so it gets no start.
   - `k`'s TAINT start was covered: its FLOW start `ret.f.*/∅` comes from the `rw` FLOW pair at the same entry. The
     cover is lost at the call to `m`. `m`'s TAINT pair is not covered, so its TAINT row reaches `k` and no FLOW
     row does. This is the PO4-2 call step breaking at `m`.
3. **Run 3.** `k`'s pair `(a.h.[ro-any](T); ret.f.*(T)/∅)` is TAINT `ro` with no cover. ES2f drops its only starts,
   including the companion `a.h.$` N. In CURRENT, that companion makes the FLOW record
   `k: a.h.*/∅ → ret.f.f.*/∅` N, which confirms the route in run 5.

The kinds that decide the trace:

| Entry | Pair kind | Rule chain | Effect |
| --- | --- | --- | --- |
| `k`, run 3: `a.h.[ro-any](T)` | `ro` | `m`: BR7 at `ret.f = t`, BR4' at `t = y.h`; `k`: CA1 at `r = m(a)` (a restricted TAINT STAR caller fact at the row premise) | ES2f applies: no start |
| `m`, run 2: `ret.[rw-any](T)` | `rw` | MD1 (the `cond` rule), HN1/DC9 | C2 gives the STAR start `ret.*(T)/∅` D, whose `ro` row makes the `k` leaf |
| `k`, run 2: `ret.f.[rw-any](T)`, `ret.f.[rw-any]` | `rw` | run-1 TAINT rows (CA14); FLOW: CT3, the cut at `w.f = r` | CURRENT starts at the same path |
| `m`, run 2: `ret.f.[ro-any]` | `ro` | TR1, TR6', CA1 | ES1 column; a STAR added fact above it gets no start in any column |

## Other configurations (engine, not traced here)

| Arm | Wrapped result |
| --- | --- |
| CURRENT (`protoTwin=census`) | confirmed in run 5, through the record from `k`'s run-3 companion `a.h.$` |
| CURRENT + ES2 toggle | empty; equal to CURRENT through run 2, then the same ES2f skip at `k` |
| NF1 alone (`protoTwin=off`, and `offE`) | empty, run 5. `k`'s companion `a.h.$` (FLOW) does not meet `m`'s TAINT entry `y.h`, and C2 `:43` gives no run-5 start below a STAR entry |

These arms apply no kinds. U-K26 (a1) would join `k`'s uncovered `ro` pair as `rw` and give the CURRENT starts below
it. In the engine that is the NF1 arm, which also loses the route.

The direct shape (`entry` calls `m`, and the sink reads `r`) keeps the route in every arm. The added fact at `m` is
then a kinded MAY fact, not STAR, so C2 gives the FLOW start `ret.f.*/∅` and its record
`m: ret.f.*/∅ → y.h.*/∅` N. E2V1 needs the STAR added fact that `k`'s `w.f = r` produces.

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

**Command.** The data are in `/drive-testcomp/opentaint-go-rules/flow-twin-20261204/e2v1`.

```text
ARMS="es2" ./run.sh        # -Dopentaint.protoTwin=off -Dopentaint.protoEs2=h
output: e2v1/es2-wrapped.txt (this trace), e2v1/es2-direct.txt; ES2_SKIP lines in e2v1/es2.xml
```

**Checks.**
- The wrapped test logs one ES2_SKIP, in run 3, with the entry `arg0.h` (TAINT, MAY tail) and the added fact
  `arg0.h.q.$(T)`.
- The end is `NO_DEMAND_EDGE` at run 3, with an empty report.

**By hand.**
- Every kind, by the rule named at the fact.
- The C2 table, against the §4 matrices.
- The equality of this arm with the NEW run, which follows from the C2 table.

The run-1 kinds in `entry2` (CT6 with the ZERO start) are an INFERENCE, and no rule reads them.
