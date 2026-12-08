# A STAR added fact above a demand entry: handle it at the call (an alternative to EA1)

Date: 8 December 2026. Base: `saloed/bidirectional` at `fe98b2c76` (engine `74d6b63a0`). Spec: `spec/any-kinds.md`
rounds 0-43: the read (§2), C2 (§4), EA1 (§4.4), IA1-IA4 (§5.2). Status: a design for review. This note changes no
code on the main branch. The spec round comes after the answers in §9.

Data: `/drive-testcomp/opentaint-go-rules/anykinds-landing-20261207/ea1-alt/` (`run.sh`, `extract.py`; one folder
per engine, `m6-*` for the second M6 launch). Diagnostic branches (not for landing):

| Branch | Engine |
| --- | --- |
| `proto/ea1-alt-diag-20261208` | the head, a row dump at each run barrier (`Ea1AltDiag.kt`), the examples (`AltEa1Sample.java`, `AltEa1ExamplesTest.kt`) and the E2V1 recall test (`Ea1RecallE2V1Test`) |
| `proto/ea1-alt-noea1-20261208` | the same, without the EA1 start (IA1-IA4 stay): the CURRENT C2 cell |
| `proto/ea1-alt-carrier-20261208` | the same, with candidate C of `ea1-cycle/design.md`: the EA1 start (the *reader*) serves the caller read; a second start inside the entry (the *carrier*) serves the hand-off; the rows of the reader hand off no pair |

## 0. Summary

1. **The situation.** At a call, the added fact is a STAR fact `x.q.*/E`. The callee has a demand entry `x.p.[kind]`
   strictly below it (`q` is a strict prefix of `p`). CURRENT gives no start: C2 has no cell for it, and a STAR caller
   fact does not read a callee premise below its own path (§2, CA13). So the route through the entry goes (EAE1).
2. **EA1** starts the callee at the path of the caller fact, `x.q.*/∅`, so that the caller reads at its own path.
   IA1-IA4 let C5 keep the rows of a start that lies above its entry. The K2 ablation puts one of the two slow lanes on
   EA1 with IA1 and IA3 (Stirling-PDF forward run 7; Conductor barriers 3-5 and runs 3-5).
3. **The observation (user).** The entry is `x.p`, not `x.q`. So the previous run, in the other direction, gave no MAY
   conclusion in the region of `x.q` outside the region of `x.p`. A start at `x.q` analyzes that outside part again.
   It gives no needed precision, but it gives rows and pairs.
4. **Six examples and E2V1, on three engines** (§4; confirmed findings, the end run in parentheses):

   | # | Shape | head (EA1) | no EA1 | carrier |
   | --- | --- | --- | --- | --- |
   | M1 | the callee moves `y.h` into `ret.f` (EAE1) | 1 (5) | **0** (3) | 1 (5) |
   | M2 | the callee writes below `ret.n` (an `rw` entry) | 1 (5) | **0** (3) | 1 (5) |
   | M3 | two entries `ret.f`, `ret.g` below one added fact | 1 (5) | **0** (3) | 1 (5) |
   | M4 | the caller overwrites `r.g`: the added fact is `r.*/{g}` | 1 (5) | **0** (3) | 1 (5) |
   | M5 | the caller overwrites `r.f` (no true route) | 0 (3) | 0 (3) | 0 (3) |
   | M6 | a source inside the callee, outside its entry | 1 (3) | 1 (3) | 1 (3) |
   | E2V1 plain / wrapped / direct | spec EAE1 / EAE2 / EAE3 | 1 / 1 / 1 | **0 / 0** / 1 | 1 / 1 / 1 |

5. **What the traces show** (§4).
   - The part of the added fact inside the entry needs a callee start in the same run. Without it, the caller reads
     no row, its own row goes, and the route goes (the no-EA1 arm).
   - A start at the entry path is enough for the next run (the carrier arm, every example). In M1, M3 and E2V1 its row
     is N: the callee gives a record and needs no pair. The next forward run reads the record at the call. In M2 its
     row is D, and the pair exit is the start itself, inside the entry.
   - The part outside the entry needs no start (M6): the run-1 record of the callee carries the route in every arm.
   - EA1 costs work in two examples. In M2 the wide exit makes the next forward run cut at depth 1, so the callee runs
     again in runs 4 and 5 (carrier: complete in run 3). In M4 the EA1 start drops the exclusion `{g}`, so the callee
     and the caller hand off a pair for a route that the caller overwrites.
6. **Proposal** (§5.3): replace EA1 and IA1-IA4 by two rules.
   - **PJ (C2, the projected start).** The added fact `x.q.*/E` gives each entry `x.p` below it (with `E` that admits
     the first accessor of `p` after `q`) the start that C2 gives now to the added fact `x.p.*/∅` at that entry: the
     CURRENT at-entry cell (`x.p.$` at an `ro` FLOW entry, `x.p.*/∅` at an `rw` or `wo` entry, `x.p.$` at a STAR or
     `$` entry). This is the carrier start.
   - **PR (the projected read).** The STAR caller fact reads the rows of its PJ starts. It reads from above, so the
     result is a MAY leaf, with the kind that `callKind` gives above for a saved record read now.
   - No IA rule. Each PJ start lies inside its entry (a CURRENT image), so C5, the hand-off and NZ5c stay CURRENT, and
     the restriction is an intersection again (F70).
7. **The demand edge** (§5.1, §5.2, §5.4). The concern is right for a handling at the caller only. If the callee gets
   no start, it has no row in this run: no D row, so no pair, and no N row, so no record. The next run cannot pass the
   callee (the no-EA1 arm shows it). PJ keeps a callee start, so the next run gets what it needs. A D row gives a pair
   inside the entry. An N row gives a record, which the next run reads without a pair. The caller row (a MAY result of
   PR) gives the caller pair. The carrier arm measures the first two parts. PR is not measured.
8. **Next** (§8): a proto of PJ + PR, the recall and suite gates, then Stirling-PDF, Conductor and OWASP against the
   head. Decisions: §9.

## 1. Notation

The notation of `spec/any-kinds.md` applies. The terms below are the ones that this note uses most.

| Term | Meaning |
| --- | --- |
| B run, F run | a backward run, a forward run. Run 1 is F. The restricted runs alternate B (even) and F (odd) |
| `L` | the field limit of a run; the examples use `1, 1, 2, 3, 4, 5, 6, 7` for runs 1-8 |
| `x.p` | the base `x` (`ret`, an argument, a local) with the field path `p` |
| `x.p.*/E`, `x.p.$`, `x.p.[kind]` | a STAR fact with the exclusion `E` (`/∅`: none), an exact fact, a MAY fact (`[ro-any]`, `[wo-any]`, `[rw-any]`) |
| above, below | `x.q` is above `x.p` when `q` is a strict prefix of `p` |
| region | `region(x.p)`: every location at or below `x.p` |
| added fact | the caller fact at a call, mapped to the callee formals; C2 reads it against the callee entries |
| entry, pair | a demand pair (entry, exit) of the callee, from a D row of the previous run (the producer, the other direction) |
| start | an initial fact that C2 gives the callee for an added fact and an entry |
| row | `[premise] → conclusion LAYER`, a summary edge of a start; `N` NORMAL, `D` DEMAND |
| record | an N row, saved at the run barrier; a later run reads it at a call (the same direction: as a row; the other direction: through a view, `SAVED_OPPOSITE`) |
| hand-off | the barrier step that gives the pairs of the next run from the D rows of this run (§7.3) |
| C2, C5 | the start rule (`RestrictedInitialPolicy.emitAdmissions`); the intersection of a row with the pairs (`Reference.restrict`, `canStoreInitial`) |
| read at, above | the caller fact reads a callee row at the premise path (`cover_at`) or from above it (the caller fact is above the premise) |
| NZ5c budget | the exit-depth cut of a D conclusion: `min(L, depth(exit) + 1)` |
| reader, carrier | the two starts of the carrier arm: the EA1 start, and the start inside the entry |
| C0, EA1, PJ, PR | a handling at the caller only (§5.2); the head rule; the proposed start rule and read rule (§5.3) |

The engine prints a field as a number. Each trace below gives the field names; the numbers change between examples.

## 2. The situation and EA1

### 2.1 Where the situation comes from

Backward. A whole object is stored, and the B run reverses the store:

```java
static Obj k1(Obj a) { Obj r = m1(a); Obj w = new Obj(); w.f = r; return w; }
```

The B fact `w.f.*` at `w.f = r` gives `r.*/∅`, the whole value of `r`. At `r = m1(a)` this STAR fact is the added fact
`ret.*/∅` of `m1`. The F run 1 gave `m1` the D row `y.* → ret.f.[ro-any]`, so the B run-2 entry of `m1` is `ret.f`,
below the added fact.

Forward. A STAR start at an `rw` or `wo` entry `a.n` passes `t = a.n` and gives the added fact `z.*/∅` at a call
`n(t)` whose entry is `z.g` (spec EAC1). The rules of this note are the same in both directions.

### 2.2 CURRENT: two gaps

| # | Gap | Code | Spec |
| --- | --- | --- | --- |
| G1 | C2 gives no start. `emit` has a cell above the entry only for a MAY added fact | `RestrictedInitialPolicy.emit`, the `p.startsWith(q)` branch | §4.4 blurb, EA-S5 |
| G2 | The read. A STAR caller fact reads only premises at or above its path. A STAR leaf above the premise is read only by a saved record of the other direction (`SAVED_OPPOSITE`, `allowStarInside`) | `Summary.kt` `satisfyingPart`, `insidePart` | §2, CA13 |

A start at the entry does not help alone, because of G2: the caller does not read it (spec §5.2, "Why the premise is
kept").

### 2.3 EA1 and IA1-IA4

| Rule | Content |
| --- | --- |
| EA1 (C2) | the start `x.q.*(boundMark)/∅` at the path of the added fact; one start serves every entry below it; the exclusion of the added fact is dropped |
| IA1 (C5) | `aboveImage` admits a start above its entry |
| IA2 (C5) | the premise of the row stays `x.q.*/∅`; only the exit restricts the conclusion |
| IA3 (C5) | the pairs of a start are found at, above and below its path (`byEntry.around`) |
| IA4 (hand-off) | the pair of a D row has the exit `x.q.*/∅`, wider than the old entry |

### 2.4 What EA1 costs (measured before this note)

- Stirling-PDF: step 1 with only EA1 + IA1 + IA3 makes forward run 7 slow (206-228 s; parent 1.1 s). Step 1 with every
  other rule on and EA1 + IA off: 74.6 s, the 34 parent results. A1 (the meet exit) cuts run 7 to 67.5 s, not to the
  parent (report §7.3, K2, K7).
- Conductor: EA1 + IA make the hand-offs at barriers 3-5 3-8 times larger and runs 3-5 slower (K3).
- Recursion: IA4 makes the demand store repeat every 4-6 runs (`ea1-cycle/design.md` §2).
- Results: `InviteLinkController:285` (an EAE1 route that the parent lost) comes from EA1;
  `AdminLicenseController:337` (not a true positive) comes from EA1 + IA on step 1 and from the cleaner kinds (D-5).

## 3. The observation

Let the added fact be `x.q.*/E` and the entry `x.p`. The entry comes from a D row of the producer (the previous run,
the other direction). Split the region of the added fact:

| Part of `region(x.q)` that `E` admits | Producer rows there | What serves the part now |
| --- | --- | --- |
| inside `region(x.p)` | a MAY conclusion: the entry | nothing in CURRENT (G1, G2): this is the gap |
| outside `region(x.p)`, complete flows | N rows, saved as records | the caller reads the records from above (CURRENT, `SAVED_OPPOSITE`): M6 |
| outside `region(x.p)`, MAY flows | none: a MAY conclusion there gives an entry too, unless C5 cut it because it lies outside the producer's own demand | nothing is needed |
| outside `region(x.p)`, no flow | none | nothing is needed |

EA1 starts at `x.q` and analyzes all four parts again. The second part repeats the records. The third and the fourth
part give rows where IA2 keeps a conclusion outside the entry (EA-S3), and where the start is wider than the added
fact (EA1 drops `E`: M4). So EA1 gives no needed precision outside the entry, but it gives rows, pairs and the wide
exit.

Only the first part needs a new rule. The rule must give the callee a start inside the entry (rows in this run, and
pairs or records for the next run), and it must give the caller a read of that start.

## 4. Motivation examples

Rules (`AltEa1ExamplesTest`): `src()` gives the mark `T` to its result; `srcU()` gives `U`; `sink(o)` needs `T` on any
field of `o`. In each `k` method the B added fact at the callee is the STAR fact `r.*` of §2.1, unless the example says
otherwise. Each launch ends with `NO_DEMAND_EDGE`. The sink gives one report entry for each sink statement, so M3 has
one entry for its two routes. In the traces, `y` is the formal of `m`, `a` is the formal of `k`, and the
`x.* → x.*` identity rows are not shown.

### 4.1 M1: a move into a field of the result (EAE1)

```java
static Obj m1(Obj y) { Obj ret = new Obj(); Object t = y.h; ret.f = t; return ret; }
static Obj k1(Obj a) { Obj r = m1(a); Obj w = new Obj(); w.f = r; return w; }
public static void entryM1() {
    Obj a = new Obj(); Inner h = new Inner(); h.q = src(); a.h = h;
    Obj x = k1(a);
    sink(x);                       // true route a.h.q -> x.f.f.q
}
```

Rows (fields `8` = `f`, `4` = `h`):

| Run | head (EA1) | carrier | no EA1 |
| --- | --- | --- | --- |
| 1 F | `m1: y.* → ret.f.[ro-any]` D; `k1: a.* → ret.f.[rw-any]` D | the same | the same |
| 2 B | `m1` start `ret.*` (EA1): `ret.* → y.h.[ro-any]` D. `k1: ret.f.* → a.h.[ro-any]` D | `m1` starts `ret.*` (reader) and `ret.f.$` (carrier; NZ1 stores it as `ret.f.*`): `ret.* → y.h.[ro-any]` D and `ret.f.* → y.h.*` **N**. `k1` as at the head | no `m1` start. `k1` has no row: `r` gets its value from the call, and no callee row carries `r.*` |
| 3 F, pairs | `m1: (y.h.[any], ret.*)`: the exit is the EA1 start (IA4). `k1: (a.h.[any], ret.f.*)` | `k1: (a.h.[any], ret.f.*)` only. `m1` has no pair: its carrier row is N, and the reader hands off nothing | none: the analysis ends |
| 3 F, rows | `m1: y.h.* → ret.f.*` N; `k1: a.h.* → ret.f.f.*` N | `m1` does not run. `k1: a.h.* → ret.f.f.*` N: `k1` passes the call through the B-run record of `m1` | — |
| 5 F | N hit: confirmed | N hit: confirmed | — |

What the call must do: give `m1` a start inside `ret.f` in B run 2, and let `k1` read that start. The carrier start
does the first part. Its row is N, so `m1` needs no pair for run 3: the record carries the flow.

### 4.2 M2: a write below the result (an `rw` entry)

```java
static Obj m2(Obj y) { Obj ret = new Obj(); Obj mid = new Obj(); mid.h = y.h; ret.n = mid; return ret; }
static Obj k2(Obj a) { Obj r = m2(a); Obj w = new Obj(); w.f = r; return w; }
// entryM2 as entryM1, with k2; true route a.h.q -> x.f.n.h.q (4 fields: an N hit needs L = 4)
```

F run 1 cuts `ret.n.h` at `L = 1`, so the entry of `m2` is `ret.n.[rw-any]`. Rows (fields: `f` in `k2`; `12` = `n`,
`4` = `h` in `m2`):

| Run | head (EA1) | carrier |
| --- | --- | --- |
| 2 B | `m2` start `ret.*`: `ret.* → y.h.[ro-any]` D | `m2` starts `ret.*` (reader) and `ret.n.*` (carrier: an `rw` entry gives a STAR start): both rows `→ y.h.[ro-any]` D |
| 3 F, pairs | `m2: (y.h.[any], ret.*)` | `m2: (y.h.[any], ret.n.*)`: the exit is inside the entry |
| 3 F, rows | `m2: y.h.* → ret.n.[wo-any]` D. The exit `ret.*` gives the NZ5c budget `depth(ret) + 1 = 1`, so the conclusion is cut at `ret.n` | `m2: y.h.* → ret.n.h.*` **N**. The exit `ret.n.*` gives the budget 2 |
| 4 B | `m2` runs again: `ret.n.* → y.h.[ro-any]` D | `m2` does not run: its run-3 row is a record |
| 5 F | `m2: y.h.* → ret.n.h.*` N; `k2: a.h.* → ret.f.n.h.*` N: confirmed | `k2: a.h.* → ret.f.n.h.*` N: confirmed |

`k2` is the same in both arms: run 3 `a.h.* → ret.f.n.[wo-any]` D, run 4 `ret.f.n.* → a.h.[ro-any]` D, run 5 N.

What the call must do: as M1. Here the start inside the entry has a D row. Its pair has the exit `ret.n.*`, inside the
entry, so the next run cuts at the entry depth + 1 (F70, NZ5c). The EA1 exit `ret.*` makes `m2` run two more times.
This is the IA4 effect of the recursive cycle (§4.7) in code with no recursion.

### 4.3 M3: two entries below one added fact (EA1g)

```java
static Obj m3(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = y.k; return ret; }
// k3 as k1; entryM3 puts src() at a.h.q and at a.k.q; true routes a.h.q -> x.f.f.q and a.k.q -> x.f.g.q
```

| Run | head (EA1) | carrier |
| --- | --- | --- |
| 2 B | one start `ret.*`: `ret.* → y.h.[ro-any]` D and `ret.* → y.k.[ro-any]` D | the reader as at the head, and two carriers `ret.f.$`, `ret.g.$`: `ret.f.* → y.h.*` N, `ret.g.* → y.k.*` N |
| 3 F, pairs | `m3: (y.h.[any], ret.*)`, `(y.k.[any], ret.*)` | `m3`: none |
| 3 F, rows | `m3: y.h.* → ret.f.*` N, `y.k.* → ret.g.*` N | `m3` does not run. `k3` passes the call through the two records |

What the call must do: one start for each entry. Each start is smaller than the EA1 start, and together they hold the
locations of the two entries.

### 4.4 M4 and M5: the exclusion of the added fact

```java
static Obj m4(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = y.k; return ret; }
static Obj k4(Obj a) { Obj r = m4(a); r.g = new Object(); Obj w = new Obj(); w.f = r; return w; }
// entryM4: src() at a.h.q and at a.k.q. True route a.h.q -> x.f.f.q; the route a.k.q -> r.g.q ends at r.g = ...
static Obj k5(Obj a) { Obj r = m4(a); r.f = new Object(); Obj w = new Obj(); w.f = r; return w; }
// entryM5: src() at a.h.q only. No true route: r.f is overwritten.
```

In M4 the B fact at `r.g = new Object()` keeps `r.*/{g}`, so the added fact at `m4` is `r.*/{g}`.

| Run | head (EA1) | carrier |
| --- | --- | --- |
| 2 B | EA1 start `ret.*/∅`: the exclusion `{g}` is dropped. `m4: ret.* → y.h.[ro-any]` D and `ret.* → y.k.[ro-any]` D. `k4` reads both rows: `ret.f.* → a.h.[rw-any]` D and `ret.f.* → a.k.[rw-any]` D | a carrier only at `ret.f` (`{g}` does not admit `g`): `ret.f.* → y.h.*` N. The reader still gives `k4` the `a.k` row |
| 3 F | `m4` runs from `y.h` and from `y.k`: `y.k.* → ret.g.*` N is work for an overwritten route. `k4` gets the pair `(a.k.[any], ret.f.*)`; that start gives no row | `m4` does not run. `k4` gets the same `a.k` pair (from its read of the reader) |

The kinds: the caller exclusion `{g}` is not inside the row exclusion `∅`, so `callKind` at the premise gives `rw`
(`a.h.[rw-any]`), not `ro`.

What the call must do: give starts only to the entries that the exclusion admits (`ret.f`, not `ret.g`), and read only
their rows. Then `k4` gets no `a.k` demand.

M5: the added fact `r.*/{f}` holds no location of the entry `ret.f`. EA1 gives no start (EA1e), and every arm ends at
run 3 with no finding. PJ gives no start too.

### 4.5 E2V1 wrapped (EAE2): a TAINT entry next to the FLOW entry

`m` has the TAINT entry `ret.[rw-any](T)` (from the `cond` rule) and the FLOW entry `ret.f.[ro-any]`. The TAINT fact
`r.*(T)` of `k` is at the TAINT entry: CURRENT gives the start `ret.*(T)`. The FLOW fact `r.*` of `k` is above the
FLOW entry: EA1 gives `ret.*`, the carrier arm adds `ret.f.$` (row `ret.f.* → y.h.*` N). In run 3 the carrier arm
gives `m` no FLOW pair, and `m` does not run; `k` passes the call through the FLOW record. Both arms confirm in run 5.
Without EA1 the route goes at run 3.

### 4.6 M6: a callee source outside its entry

```java
static Obj m6(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = src(); return ret; }
// k6 as k1; entryM6 puts srcU() (mark U) at a.h.q, so that m6 has the F run-1 entry ret.f.
// True route: src() in m6 -> x.f.g (mark T).
```

| Run | Every arm | head only |
| --- | --- | --- |
| 1 F | `m6: ZERO → ret.g.$(T)` N, a record; `m6: y.* → ret.f.[ro-any]` D, the entry | — |
| 2 B | — | EA1 start `ret.*` (the added fact `r.*` is above `ret.f`): the D row `ret.* → y.h.[ro-any]`, for the `U` region only |
| 3 F | `k6: ZERO → ret.f.g.$(T)` N through the run-1 record of `m6`: confirmed | — |

The route lies outside the entry, and the record carries it with no start in any run. The EA1 start adds nothing to it.
This is the second row of the table in §3.

### 4.7 Recursion (from `ea1-cycle/design.md`, measured on 7 December)

The writer fixture (`WordChunkWriteReadTerminationTest`, "two sided recursive writer diagnostic"):
`next = writer(target)` has the added fact `ret.*` above the entry `ret.4`. IA4 hands off the exit `ret.*/∅`. NZ5c
then cuts at depth 1 and gives the old entry again, so the demand store repeats every 4-6 runs. With an exit inside
the entry (candidate A, the meet; candidate C, the carrier) the cycle goes. The demand then grows by one field per B/F
pair of runs: this is the designed progress, and the 4 recursive tests reach no natural end before the run limit. The
no-EA1 arm ends them at run 5 only through the EAE1 gap.

## 5. How to handle the situation at the call

### 5.1 What the next run needs from the call

The next run goes in the other direction. Three items can carry the route through the call:

| # | Item | Made by | Read by the next run |
| --- | --- | --- | --- |
| N1 | a callee pair | a D row of a callee start | the next run starts the callee at the pair |
| N2 | a callee record | an N row of a callee start | the caller reads it at the call; the callee needs no pair |
| N3 | a caller pair | a D row of the caller start | the next run starts the caller |

N1 and N2 need a callee start in this run. N3 needs a caller read of a callee row: the call gives `r` its value, so a
caller fact on `r` continues only through a callee row (M1, no-EA1 arm: `k1` has no row).

### 5.2 A handling at the caller only (C0): the demand edge goes

C0 handles the added fact at the caller and gives the callee no start.

- **C0a: the caller reads only what is there.** No callee row has a premise in `region(x.p)` for this added fact, so
  the caller fact ends at the call. The no-EA1 arm is C0a. M1-M4 and E2V1 plain and wrapped lose their finding at run 3:
  there is no N1, no N2 and no N3 (MEASURED).
- **C0b: the caller makes a MAY fact for the call** (for example `a.[rw-any]`) with no callee row. N3 is there, N1 and
  N2 are not. In the next F run the caller runs, but nothing starts the callee (no pair), and no record has the flow
  `y.h → ret.f` (the run-1 row is D, and a D row is not a record). The fact passes the callee only through its identity
  records, so `x.f.f.q` does not form (INFERENCE). C0b also widens the caller demand to every argument.

So the concern holds for C0: the demand edge of the callee (N1) goes, and nothing takes its place. A callee start in
this run is necessary.

### 5.3 The rules PJ and PR

**PJ, C2 (replaces EA1):**

```
added fact  a = x.q.*(markA)/E          a STAR fact
entry       e = x.p.tail(markE)          q is a strict prefix of p; tail ≠ [any-taint]
condition   E admits first(p after q); the guards of emit before the position test (EX1, EX3)
project(a, p) := x.p.*(markA)/∅          the locations of a inside region(x.p) (EA-S1)
PJ(e, a)      := emitAdmissions(e, project(a, p), layer(a), entryInfo(e))     the CURRENT at-entry cell
layer of a PJ start := admissionLayer(start, a, layer(a))                     as EA1
```

| Entry | PJ start | Same as |
| --- | --- | --- |
| FLOW `x.p.[ro-any]` | `x.p.$` N; NZ1 stores its rows as `x.p.*/∅` | ES1 at the entry; the carrier |
| `x.p.[rw-any]`, `x.p.[wo-any]` | `x.p.*/∅` | the CURRENT cell `q = p`; the carrier |
| STAR `x.p.*/E'`, `x.p.$` | `x.p.$` | the CURRENT cell `q = p`; the carrier |
| TAINT `x.p.[ro-any](markT)` | `x.p.$(markT)` (ES2) | ES2 at the entry; the carrier |
| `x.p.[any-taint]` | none | as EA1 |

The carrier arm computes its start as the CURRENT cell for the MAY widening `x.q.[any]/∅` above the entry. On each cell
above, that gives the same start as `project` at the entry (code read of `emit` and `emitAdmissions`; a unit test in
the proto checks it). One cell differs: at a FLOW `$` entry the carrier gives none (the guard of `emit`: only a
concrete MAY witness gives an exact start), and PJ gives `x.p.$`. By INV-F$ (§4.6) a FLOW `$` entry meets only its own
`$` leaf as the added fact, so this cell does not occur in a run.

**PR, the read (changes G2 for the PJ starts only):**

```
a STAR caller leaf  x.q.*(markA)/E  reads the rows of a callee start j  when  j ∈ PJ(e, a) for an entry e
part read     := the caller leaf on region(x.p): all of it, since E admits first(p after q)
result kind   := callKind / moveKind at KindAt.ABOVE, with the clause that a saved record read has now
                 (EdgeApplication.kt:323, :360): ro when the leaf is a STAR identity and E admits first(p after q)
                 and the row kind is ro; else rw
result layer  := D: the read is from above, so the caller premise and the callee premise have different paths,
                 and the caller cannot claim an aligned N flow (as TR1, BR7 and a record view read from above)
```

Every other STAR caller leaf keeps the CURRENT read: CA13 holds for each premise that is not a PJ start of the added
fact (for example a deeper first-field-end start of another caller).

**No IA rule.**

- Each PJ start is a C2 image inside its entry (`canEmitInitial ∧ insideDemand`). C5 binds it with the CURRENT test,
  and `lookupPrefixes` finds its pairs: IA1 and IA3 are not needed.
- The rows are restricted as every row (IA2 is the CURRENT rule).
- The hand-off pair of a D row has the exit = the start, inside the entry: IA4 is not needed. F70 holds, and the NZ5c
  budget is `min(L, depth(p) + 1)`.

### 5.4 The demand edge for the next run

| Example | Callee row of the PJ start (carrier arm) | N1 | N2 | N3 (PR) | EA1 at the head |
| --- | --- | --- | --- | --- | --- |
| M1 | `ret.f.* → y.h.*` N | none needed | a record | `k1: ret.f.* → a.h.[ro-any]` D | N1 `(y.h, ret.*)`; N3 the same |
| M2 | `ret.n.* → y.h.[ro-any]` D | `(y.h.[any], ret.n.*)` | — | `k2: ret.f.* → a.h.[ro-any]` D | N1 `(y.h, ret.*)`: budget 1, two more runs of `m2` |
| M3 | `ret.f.* → y.h.*` N, `ret.g.* → y.k.*` N | none needed | two records | `k3`: `a.h.[ro-any]`, `a.k.[ro-any]` D | two N1 pairs with the exit `ret.*` |
| M4 | `ret.f.* → y.h.*` N | none needed | a record | `k4: ret.f.* → a.h.[ro-any]` D; no `a.k` row | N1 for `y.h` and `y.k`; N3 `a.h.[rw-any]`, `a.k.[rw-any]` |
| E2V1 wrapped | FLOW `ret.f.* → y.h.*` N | TAINT pairs as CURRENT | the FLOW record | as the head | FLOW N1 `(y.h, ret.*)` |
| M6 | (the entry `ret.f`: `ret.f.* → y.h.*` N; the route is outside it) | — | the run-1 record of `ret.g` (CURRENT) | — | a D row for the `U` region only |

The N1 and N2 columns are MEASURED (carrier arm). The N3 column is INFERENCE: the carrier arm reads the reader, not the
PJ start. In M1-M3 the reader rows are D rows of the kind `ro` at the premise `ret.*`, so the caller result is
`[ro-any]` at the head. PR reads the PJ rows from above and gives `[ro-any]` by the ABOVE clause. In M4 PR gives `ro`
where the head gives `rw` (the head reads at `ret.*/∅` with the caller exclusion `{g}`), and PR gives no `a.k` row.

Why PJ loses no demand edge that the next run needs (INFERENCE, checked on the examples):

1. Every route through the entry in the next run passes `region(x.p)` (the added fact holds no other location of the
   entry). The PJ start holds all of `region(x.p)` (a STAR start literally; a `$` start at an `ro` entry through the
   moved region, ES-S3).
2. Each row of the PJ start is a D row or an N row. A D row gives a pair (N1), and its exit is the start, so the next
   run cuts at the entry depth + 1, not at `depth(q) + 1`. An N row gives a record (N2), which the next run reads at
   the call with no callee pair (M1, M3, E2V1: MEASURED).
3. A row of the EA1 start that PJ does not give has its premise route outside `region(x.p)`. By §3 such a route is a
   record already (M6), or it lies outside the producer's demand, or it is excluded by the caller (M4).
4. The caller row (N3) comes from PR. PR gives a MAY result, so the caller row is D and the caller gets its pair, as at
   the head.

### 5.5 Other cases

| Case | EA1 (head) | PJ + PR |
| --- | --- | --- |
| an exclusion that admits the entry (M4; EAC2 `z.*/{h}`, entry `z.g`) | the start `x.q.*/∅`: the exclusion goes | the start at the entry only; the rest of `x.q` gets no start |
| an exclusion that excludes the entry (M5; EAC3) | none | none |
| a `$` added fact above the entry (EAC4, EAC5) | none: a `$` fact holds only the root | none (`project` needs a STAR fact) |
| a MAY added fact above the entry (EAC6) | the CURRENT start `z.g.*/∅` | unchanged (CURRENT) |
| a TAINT added fact at a FLOW entry (EAC7) | `z.*/∅` N | `z.g.*/∅` N (the FLOW entry binds the mark `*`) |
| a TAINT added fact at a TAINT entry (EAC8) | `z.*(markT)/∅` D | `z.g.*(markT)/∅` D (or `z.g.$(markT)` at an `ro` entry, ES2) |
| two entries below (M3; EA1g, EAC9) | one start for both | one start for each entry |
| an entry at `x` and one at `x.p` below (EA1h) | the start at `x` and the EA1 start `x.*/∅` (one more at an `ro` entry) | the start at `x` and the PJ start at `x.p`; no skip (the rows of the two starts meet in the store; SA decides, memory rule "no cover beyond SA") |
| the static base | EA1 with the static legality (`legalInitial`) | PJ with the same legality, at the entry path |
| F direction | the same rules | the same rules |
| recursion (§4.7) | IA4 cycle (period 4-6) | no cycle; growth by one field per B/F pair, as A and C (INFERENCE) |

### 5.6 EA1 and PJ + PR side by side

| Item | EA1 + IA1-IA4 | PJ + PR |
| --- | --- | --- |
| callee start | `x.q.*/∅`, above the entry, the exclusion dropped | the CURRENT at-entry cell at `x.p`, inside the entry |
| locations analyzed | all of `region(x.q)` | `region(x.p)` only |
| C5 | IA1 (`aboveImage`), IA2, IA3 (`byEntry.around`) | CURRENT |
| hand-off exit | `x.q.*/∅` (wider than the entry; NZ5c budget `depth(q) + 1`) | the start (inside the entry; budget `depth(p) + 1`); F70 holds |
| caller read | at the premise (`cover_at`): VERIFIED read | from above (PR): a new read clause, limited to PJ starts |
| caller result | `callKind` at the premise; `rw` with a caller exclusion | `callKind` above; `ro` where the moved region allows |
| extra work | rows of `region(x.q)` outside the entry (EA-S3), pairs for them, the wide exit | none outside the entry; one start for each entry |
| recursion | a cycle (period 4-6) | growth only (as A and C) |
| proof debt | `c2_contract_new`, `image_new_around`, IA lemmas (done) | the PR read (new): a Lean extension of `satisfies` for a PJ premise |

### 5.7 Risks

- **Caller precision.** A PR result is always MAY. Where the EA1 row of the entry part is N, the head gives the caller
  an N fact, and PR gives a D fact: more demand and more runs, but no lost route (a D fact over-approximates). In the
  examples the EA1 rows of the entry part are D (BR7: a STAR fact above a store gives `[ro-any]`), so PR loses nothing
  there. A producer entry `x.p` below `x.q` comes from a read below a STAR fact or from a cut, so the EA1 row of the
  entry part is D in the usual case (INFERENCE).
- **A new read clause.** PR is the first CURRENT-role read of a STAR leaf above a premise. It needs a Lean extension of
  the read model and its own tests (CA13 must hold for every premise that is not a PJ start).
- **N3 is not measured.** The carrier arm reads the reader, not the PJ start. The proto must show the `[ro-any]` caller
  rows of §5.4.
- **Recursion.** PJ removes the IA4 cycle, but the growth of the demand by one field per B/F pair stays (as A and C).
- **More starts in EA1g.** One start for each entry, in place of one start for all. Each start is smaller; the total
  rows are not larger in M3 (two N rows in place of two D rows).

## 6. Soundness argument

| # | Step | Content | Label |
| --- | --- | --- | --- |
| PJ-S1 | the start holds the shared locations | the added fact holds `x.p·rest` for every `rest` (`E` admits `first(p after q)`, EA-S1). `project` holds the same locations, so the PJ start is the CURRENT at-entry start of an added fact with the same locations inside `region(x.p)` | INFERENCE from EA-S1 (PROVED `c2_contract_new` for the EA1 cell) and the CURRENT at-entry cells |
| PJ-S2 | C5 keeps the rows | the PJ start is a CURRENT image (`canEmitInitial` at `q = p`, `insideDemand`) | VERIFIED (code read of `canEmitInitial`) |
| PR-S1 | the read is sound | a row of the PJ start is a flow of locations in `region(x.p)`; the caller leaf holds them, so the conclusion is a flow of the caller fact | INFERENCE; needs a Lean extension of `satisfies` |
| PR-S2 | the result claims no aligned flow | the caller premise path and the callee premise path differ, so the result is MAY (D), as each read from above (TR1, BR7, the record view) | INFERENCE |
| PR-S3 | no change outside the situation | PR reads only PJ starts of the added fact; CA13 holds for every other premise | INFERENCE |
| HO-S1 | the next pair lies inside the reverse of a pair of this run | the start is inside its entry (`emitM_inside`, `restrictI_someM`) | as CURRENT (PROVED for CURRENT images) |
| R-S1 | the outside part is served | records (CURRENT) or nothing (§3) | INFERENCE; M6 MEASURED |

## 7. Spec changes (after the answers in §9)

- §4.4: EA1 → PJ (rule, steps EA-S1..S5, the cells EA1a-EA1h of the §4 matrices, EAC1-EAC10, EAE1-EAE3 with the new
  arms). EAV1 stays: it shows why the PJ start of an `ro` entry is `x.p.$` at the entry, not `x.q.$`.
- §5.2: IA1-IA4 go; the restriction of a PJ start is CURRENT.
- §2: a PR row next to CA13; the ABOVE clause of `callKind` and `moveKind` names the PJ read with the saved record
  read.
- Lean: `Policy.ea1` → `Policy.pj` (the projection and the at-entry cell); `aboveImage` and the `around` lemmas go;
  the read model gets the PR clause and a soundness lemma.
- Tests that pin EA1 starts: `AnyKindEmissionTest` (EA1a-c, EE1), `EmissionTest` (canonical emission),
  `RedesignedInitialEmissionTest`, `RestrictedDemandBoundaryTest` (2), `AbstractDemandExclusionTest` (the group that the
  carrier and no-EA1 arms changed); the 4 recursive tests (D-1 pins).

## 8. Prototype and gate plan

1. Proto `proto/ea1-pj-20261209` from the head: PJ in `emitAdmissions` in place of `ea1`; `aboveImage` out of
   `canStoreInitial`; `lookupPrefixes` in place of `byEntry.around`; PR in `satisfyingPart` (`allowStarInside` for a
   PJ premise of the added fact) and in the ABOVE clause of `callKind` and `moveKind`.
2. A unit check: the PJ start equals the carrier start on every EA1 cell.
3. Recall: `AltEa1ExamplesTest` (M1-M6) and `Ea1RecallE2V1Test` must give the carrier results; the traces must show
   N3 as §5.4 says (the PR result `[ro-any]`; no `a.k` row in M4).
4. The dataflow and jvm suites: list each changed test and its reason.
5. Projects, paired with the head, one launch at a time: Stirling-PDF (expected: forward run 7 near the step-1 arm
   without EA1 + IA; `InviteLinkController:285` stays; `AdminLicenseController:337` goes or is explained), Conductor
   (barriers 3-5 and runs 3-5 near the arm without EA1 + IA), OWASP (the end and 2,633 results).
6. The 4 recursive tests: compare with candidates A and C.

## 9. Decisions for the user

| # | Question | Options (recommendation first) |
| --- | --- | --- |
| D-E1 | Replace EA1 + IA1-IA4? | (a) PJ + PR, proto first (recommended: no IA rule, F70 holds, no work outside the entry); (b) keep EA1 with A1 (the meet exit); (c) the carrier (two starts) |
| D-E2 | How wide is PR? | (a) only the PJ starts of the added fact (recommended: CA13 holds elsewhere, so no result changes outside the situation); (b) every premise below a STAR caller fact (the general read below: it changes CA13 results) |
| D-E3 | EA1h: a PJ start below an entry that already has a start for the same added fact | (a) no skip; SA decides (recommended, memory rule "no cover beyond SA"); (b) skip when the higher start is a STAR start |
| D-E4 | The 4 recursive tests (D-1 pins) | (a) pin them again to the PJ behaviour after the proto (expected as A and C); (b) keep the EA1 pins until the gate |
| D-E5 | The gate for the two extra Stirling-PDF results | (a) `InviteLinkController:285` must stay (an EAE1 route), `AdminLicenseController:337` must go or be traced (recommended, D-5); (b) both as the parent |
