# OWASP non-termination and Stirling-PDF fast/slow split: root causes and four rules

Status: REVISED, 28 November 2026 (user decisions):

- **M1 is withdrawn** (§3). It stops the cycle only when the MUST actual
  fits the relative cap, and the plain-Java fixture has a case where M1
  makes a converging analysis run to the limit (§2.7). **F1 is dropped**
  with M1. So the landing set M1 + F1 + H1 of D1 is not landed.
- **H2 is postponed** (§6.10).
- **H1 stays.** It is WI alone (§11) and can land alone (D2). §5.6 gives
  its formal definition: it adds no subsumption relation; it is a normal
  form of each lane that does not depend on the arrival order.
- **OWASP is open again.** §2.7 reproduces the cycle in plain Java,
  without a library model. §2.8 gives the key obstacle (a DEMAND answer
  that loses its address at the call) and three candidate directions.

The text after this list is the 27 November state, with status notes in
§3, §3.8, §6.10, §11 and §14.

Original status: PROPOSAL, 27 November 2026 (gate of H2 and §6.11 added 28 November). Four rules: the landing set
**M1 + F1 + H1** (OWASP: M1 stops the cycle, F1 removes the cost that M1
exposes on Conductor; Stirling-PDF: H1 removes the slow form) and **H2**
on top of it (Stirling-PDF: H2 removes the costly sub-form of the fast
form). All four are native prototypes behind flags on proto branches.
Verdict (§11): **H1 is WI. The landing set M1 + F1 + H1 is WI with a
price** (decision D1, §14), **and H2 on top of it is WI** (decision D4):
OWASP ends with NO_DEMAND_EDGE in run 7 with equal results, routes and
time; Stirling-PDF has the fast form in every launch (9 of 9 to run 11); and in
3,000 s Conductor ends run 8 in 2 of 3 launches, where native ends it in
0 of 2. Every result stays. The price: Conductor backward run 6 is +24%
to +47% slower (root cause traced with and without H1 in §6.8: the
shallow backward answers of FLOW MUST records), Conductor run 8 goes above the 90% memory threshold once in
each launch, and the fast form of Stirling-PDF takes up to 8% more wall
time in 8 of 20 launches (a run-5 sub-form; root cause in §6.10: the
replay order of two saved records of one getter, which is the slot order
of their identity hashes). H2 removes this part of the price: with H2
the cheap sub-form comes in 5 of 5 launches, at the native fast time, and
Conductor is not worse. The native fast/slow choice of Stirling-PDF has
the same kind of source: the identity-hash order of the premise groups of
the summary stores, which an intervention test isolates (§6.11).
**M1 alone, M1 + F1 without H1 and H2 alone are not WI** (M1 alone runs out
of memory in Conductor run 6; M1 + F1 without H1 has run 6 +55% to +62%
and ran out of memory in run 8 in its one 3,000 s launch; H2 alone keeps
the native slow form of Stirling-PDF, and the gate cannot exclude a
higher rate of it).
Design rules: [design-guide.md](../../spec/design-guide.md),
[proof-guide.md](../../spec/proof-guide.md).

Data paths are relative to the campaign directory
`/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/`. Code paths
are relative to
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`.

Labels: **VERIFIED** means measured in a launch or read in the code.
**INFERENCE** means a conclusion from VERIFIED facts that no launch
tested directly.

## 0. Summary

| # | Problem | Root cause (one line) | Rule | Gate | WI |
| --- | --- | --- | --- | --- | --- |
| A | OWASP reaches the hard run limit (run 11, or run 21 with a higher limit). The reports are final at run 3. | C2 cuts a MUST actual that fits the relative cap to a STAR start. A STAR start with a concrete mark is DEMAND. Its DEMAND witness at the sink makes the same DEMAND rows in each backward run: an exact period-2 cycle from hand-off 7 (§2). | **M1**: in a forward restricted run, a NORMAL MUST actual that fits the cap below a concrete ANY entry starts as itself (NORMAL must-premise), the start row of ap.md §6.5 (§3). | OWASP: NO_DEMAND_EDGE in run 7 in every M1 launch, results equal, every route served. M1 alone: Conductor OOM in run 6. | **Not WI alone** |
| A1 | Cost of M1 on Conductor: H4 +125%, OOM in run 6 | M1 lets NORMAL MUST facts into blocks and callees. CURRENT C2 starts them as FLOW MUST premises at abstract entries, and the C5 companion clause takes a FLOW STAR member but not a FLOW MUST member. So a FLOW MUST premise keeps only depth-1 pieces, and the loop of `ParametersUtils#replace` makes a loop-carried relation over its iterator aliases that the backward run crosses two fields deep (§6.5). | **F1**: the C5 companion clause also takes a FLOW MUST member whose concrete instance is a legal start (the instance law, §3.8). | M1 + F1: no OOM to run 7, results equal, H4 +6% to +11% instead of +125% (§6.6, §6.7). F1 alone: no change. | with M1 and H1 |
| A2 | The rest of the M1 + F1 cost on Conductor: backward run 6 +55% to +62% (+24% to +47% with H1) | A must-premise has end-exact edges (ap.md §6.5), so a backward read of its record answers at the premise path. With M1 a getter gets a FLOW MUST premise next to its FLOW STAR premise, and its shallow answer covers the deep one. The task mapper entries stay one field shallower than native and admit more DEMAND actuals, which reach the loop of `replace` (§6.8, traced with and without H1). | No rule. The precise form (FLOW STAR, ablations A5 and A5c) costs more than the depth it saves (§6.8). | In 3,000 s the landing set ends run 8 in 2 of 3 launches and native in 0 of 2 (§6.9). M1 + F1 without H1 ran out of memory in run 8 in its one launch. | the price of D1 |
| B | Stirling-PDF has fast launches (run 7 in 2-3 s) and slow launches (run 7 in 18-123 s, run 9 can time out). | The root summary store keeps an exact demand row next to a MAY row that covers it, if the exact value arrives first in run 6. The hand-off projects both rows. The exact row gives an EXACT NORMAL start that a loop wraps up to the field limit (§4). Which value arrives first is the identity-hash slot order of the premise groups of the summary stores (`IdentityHashMap`), so it is random per launch (§6.11). | **H1**: the hand-off normalizes each TAINT lane of a store with the removal half of the store's own TaintGroup law (§5). | Results equal on all projects, Stirling-PDF route census equal, suites pass; fewer rows; the fast form in every H1 launch. | **WI** |
| B1 | The landing-set fast form of Stirling-PDF has a costly sub-form: runs 6 to 11 take 6 to 7 s more in 8 of 20 launches. | Two saved records of a getter answer one call, and the result of one covers the result of the other. A statement sends only the fresh part of a fact, so the covered result goes on if its record replays first. The replay order is the slot order of the identity hashes of the two premise keys in an `IdentityHashMap` (`FlowBackedSummaries.groups`), so it is random per launch. With M1 + F1 the covered result gives `safeMimeDecode` and `decodeMimeHeader` an extra deeper MUST start (§6.10). | **H2**: one replay of saved records is one batch; its TAINT and FLOW results arrive at one scratch statement store in a launch-independent general-first order before the caller resumes (§6.10). | Ablation of the replay order: the order alone decides the sub-form (3 of 3 each way). H2: the cheap sub-form in 5 of 5 launches to run 11 and in 7 of 7 to run 7, also under the forced costly order; results, SARIF and routes equal; suites equal; Conductor not worse (3 launches). | **WI** with the landing set (D4) |

28 November: rows A, A1 and A2 have no rule after the withdrawal of M1
and F1; row A is open (§2.8). 29 November: direction O2 for row A is
gated as rule MC ([must-cover-reply-20261128.md](must-cover-reply-20261128.md)). Row B1 needs no rule without M1 (H2
postponed). Row B stays with H1.

The landing set is **M1 + F1 + H1**, and H2 goes on top of it (D4). No rule relaxes a cap, stops on
reports, cuts work by a number or switches a rule off in a scope. The
open decisions for the user are in §14.

## 1. Notation

- **Run N.** Odd runs are forward. Even runs are backward. Field limit
  schedule `REPEAT_RUN1`: run N has the field limit K = N-1 (N ≥ 2).
- **HN.** The hand-off rows that run N gives to run N+1 (the
  `BIDI_HANDOFF_DIGEST run=N rows=...` line).
- **Fact text.** `base.path.TAIL/MARK,LAYER`. `N` is NORMAL, `D` is
  DEMAND, `P` is protected (`nonSubsumable`). Tails: `*` STAR, `$`
  EXACT, `MAY` ANY (some location below carries the mark), `MUST`
  ANY_TAINT (every location below carries the mark, except below the
  first accessors in the exclusion `E`). `FLOW` is the abstract mark.
- **Accessors.** `SB` = `String#<string-bytes>`, `BY` = `String#bytes`,
  `CT` = `CharSequence#content`, `[]` = array element.
- **T.** A concrete rule mark, for example `sqli.yaml:sql-injection#source`.
- **C2.** The start policy of a restricted run
  (`ap/RestrictedInitialPolicy.kt`): for a demand entry `Dc` and an
  actual fact at a call or block entry, it gives the initial facts
  (starts) of the callee or block. **Relative cap**: a start has at most
  `min(K, FL(Dc)+1)` counted fields, where `FL` counts fields.
- **C5.** The publication cut at a block or method exit.
- **DT / NT.** `DemandTarget` / `NormalTarget`: a target row that a
  backward run makes for a DEMAND / NORMAL witness at a sink.
- **Fits the cap.** The actual is below the entry `Dc`, and its first
  counted accessor below `Dc` is its last accessor
  (`firstFieldEnd(...) == q.size`).
- **Lane.** The TAINT rows of one store and one premise with the same
  base, layer and protection class.
- **CURRENT / NEW.** Every rule row has one of these labels. CURRENT is
  the code at `eb36f401d` (branch `saloed/bidirectional`). NEW is the
  proposed rule.

## Part A. OWASP

## 2. Root cause of the OWASP non-termination

This section gives the real trace, the cycle step by step, and the
evidence that the cycle does not depend on K.

### 2.1 Real trace and counts

Launch `owasp/full-a` (native, run limit 21), VERIFIED:

| Run | Direction | HN rows | Methods with demand rows | Test classes | Engine time |
| ---: | --- | ---: | ---: | ---: | ---: |
| 2 | backward | 19,292 | 4,296 | 1,914 | 26.1 s |
| 3 | forward | 303 | 163 | 76 | 9.6 s |
| 4 | backward | 579 | 163 | 76 | 1.2 s |
| 5 | forward | 108 | 27 | 11 | 1.1 s |
| 6 | backward | 242 | 27 | 11 | 0.21 s |
| 7 | forward | 157 | 21 | 8 | 0.32 s |
| 8 | backward | 254 | 21 | 8 | 0.23 s |
| 9, 11, ..., 21 | forward | 157 (same digest as H7) | 21 | 8 | ≤ 0.33 s |
| 10, 12, ..., 20 | backward | 254 (same digest as H8) | 21 | 8 | ≤ 0.23 s |

- The reports are final at run 3: 2,633 confirmed, 0 provisional, the
  same at runs 3, 11 and 21. VERIFIED.
- From H7 the hand-off is an exact period-2 repeat: H7 = H9 = ... = H21
  and H8 = H10 = ... = H20 (same row count and digest). VERIFIED.
- The 21 methods: `doPost`, the helper `doSomething` and (for 4 of
  them) `doGet` of BenchmarkTest00996, 01000, 01009, 01117, 01446, 01474,
  01985 and 01988. VERIFIED (frontier lines, runs 9 and 10).
- Other launches have a different native H5 (108 in `full-a`, 79 in
  `routes-native`; different diagnostic builds). Each native launch
  reaches the exact period-2 repeat. VERIFIED.

### 2.2 The program shape

BenchmarkTest01009 (`OWASP/src/main/java/.../BenchmarkTest01009.java`):

```java
for (Cookie theCookie : theCookies) {                 // loop block
    if (theCookie.getName().equals("BenchmarkTest01009")) {
        param = URLDecoder.decode(theCookie.getValue(), "UTF-8"); // source
        break;
    }
}
String bar = new Test().doSomething(request, param);   // post-loop block B3
String sql = "SELECT ... PASSWORD='" + bar + "'";
JDBCtemplate.queryForRowSet(sql);                     // sink
...
String doSomething(HttpServletRequest request, String param) {
    return new String(Base64.decodeBase64(Base64.encodeBase64(param.getBytes())));
}
```

`param` is `var(27)` in `doPost`. The sink literal reads the String
content of its argument.

### 2.3 The cycle, step by step

Forward part (VERIFIED by the owner trace `owasp/full-trace-native`
and `owasp/v3-routes`, run 5, `BenchmarkTest01009#doPost`, block B3,
entry port 88):

1. The source makes the NORMAL fact `var(27).MUST/T` before the loop.
2. C5 at the loop exit intersects `var(27).MUST/T` with the String
   content shapes of the sink literal. The result is a set of NORMAL MUST
   actuals one counted field below `var(27)`: `var(27).SB.MUST/T`,
   `var(27).BY.MUST/T`, `var(27).CT.MUST/T`, `var(27).[].MUST/T` and
   `Enumeration#elements.MUST` in other tests.
3. The demand entry of B3 is `var(27).MAY/T` (the DT of §2.3 step 7). Each
   actual of step 2 is one counted field below it, so it fits the
   relative cap `FL(Dc)+1`.
4. CURRENT C2 for the actual `var(27).CT.MUST/T,N`:

   ```
   initials=[var(27).CT.*/T,D ; var(27).CT.*/FLOW,N ; var(27).$/FLOW,N ; var(27).CT.$/T,N]
   ```

   The MUST tail becomes STAR. A STAR start with a concrete mark is
   DEMAND by itself (ap.md §6.5, Lean `startFact`). The cut is not a cap
   cut: the actual already fits the cap. It is the tail abstraction of
   the `ANY` branch of `RestrictedInitialPolicy.emit`, which keeps EXACT
   for an EXACT actual but not MUST for a MUST actual.
5. The DEMAND start `var(27).CT.*/T,D` flows through `doSomething` and
   the concatenation to the sink. The sink sees a DEMAND fact, so the run
   records a DEMAND witness.

Backward part (VERIFIED by the owner trace, runs 6 and 8):

6. The DEMAND witness gives a DT at the sink. The backward run carries
   it to B3 as `TARGET => var(27).MAY/T` and hands off the DEMAND row
   `ZERO -> {var(27).MAY/T}` and the helper rows (for example
   `$Test#doSomething arg(1).SB.*/FLOW -> {ret.MAY/FLOW},D`, the inside
   read of the FLOW companion of step 4).
7. The next forward run meets the same entry `var(27).MAY/T` and the
   same actuals. Step 4 gives the same DEMAND start again.

Why NORMAL work does not close the cycle:

8. The EXACT companion `var(27).CT.$/T,N` and other NORMAL starts reach
   the sink. They give NORMAL witnesses and the confirmed findings (run
   3). But layers never subsume each other: a NORMAL witness does not
   remove a DEMAND row. So the DEMAND rows of step 6 stay.

**Correction (28 November).** Steps 4 and 5 do not give the witness that
keeps the cycle. The owner trace of `owasp/single-01000-a` and the
plain-Java fixture (§2.7) show it: the repeated target is on the NORMAL
start `var(27).MUST/T`, not on the STAR start `var(27).CT.*/T,D`. The
helper premise `arg(1).BY.*/FLOW` answers with the DEMAND row
`{ret.MAY/FLOW},D` (the inside read), B3 applies this answer to the start
`var(27).MUST/T` next to its NORMAL answer `ret.MUST/T`, and every
forward run from run 3 hands off
`var(27).MUST/T -> DemandTarget rows=(TARGET => var(27).MAY/T)`.
VERIFIED. In run 3 the helper STAR premise comes from the coarse helper
entry `ret.*/FLOW -> {arg(1).MAY/FLOW},D` of run 2 and the EXACT actual
`arg(1).BY.$/T` (C2 gives a STAR start for an abstract-mark entry), not
from the cut of step 4. From run 5 the FLOW STAR companions of step 4 make
it too. §2.8 gives the corrected chain.

### 2.4 Why the cycle does not depend on K

- The start of step 4 is fixed by the tail rule, not by K: the actual
  fits the relative cap in every run, so a larger K gives the same
  start. VERIFIED: H7 to H21 are identical while K grows from 6 to 20.
- A K-dependent chain rides on the cycle: in native runs 7 to 21, exact
  NORMAL leaves below `arg(0)` of the sinks grow with K
  (`arg(0).CT.SB.SB.[].$` and similar, 26 leaves). They do not change
  the hand-off rows. VERIFIED (§3.4).
- The driver cannot stop on an exact repeat: K changes the run state in
  each run, so no state repeats although the hand-off repeats.
  VERIFIED (records change until run 9; NT rows until run 7).

### 2.5 Controls

- **EXACT actual converges.** The single-entry launch of 01474
  (`owasp/single-01474-a`) has EXACT actuals at depth 1 at the same
  block. CURRENT C2 keeps EXACT for them: an EXACT NORMAL start. The
  launch ends with NO_DEMAND_EDGE at run 5. In the full launch the same
  block has MUST actuals, and it cycles. VERIFIED.
- **One entry point is enough.** The single-entry launch of 01000
  (`owasp/single-01000-a`, native) reaches the run limit (run 21) in
  3.2 s. The same entry with M1 (`owasp/single-01000-mp`) ends with
  NO_DEMAND_EDGE at run 5. VERIFIED. This is the smallest real reduction
  of the failure.
- **A MUST start with a FLOW companion does not converge (v2).** The
  probe v2 started only concrete-mark MUST actuals as themselves and kept
  a FLOW STAR companion. OWASP still reached the run limit (run 21,
  70 firings per forward run). The FLOW STAR companion gives the helper
  inside-read DEMAND rows of step 6. VERIFIED (`owasp/v2-trace`,
  `owasp/routes-mp`).

### 2.6 Ablation

Bypass of the cut (probe v1, `owasp/full-mp`): a MUST actual that fits
the cap starts as itself; no STAR start, no FLOW STAR companion. OWASP
ends with NO_DEMAND_EDGE at run 7: H5 = 18, H6 = 31, H7 = 0 rows.
2,633 confirmed, 0 provisional, SARIF identical. VERIFIED. One
mechanism in, the cycle; the same mechanism out, convergence.

### 2.7 Plain-Java reproduction (28 November)

The cycle does not need a library model. The fixture
`InsideCaseCycleSample#arrayLoopDoSome2` reproduces it with plain Java
code. Branch `proto/inside-case-ablation-20261128` (`5bcf01adf`),
print-only test `InsideCaseCycleDiagTest`, run limit 13, `REPEAT_RUN1`,
run-1 mark mode FULL.

```java
Node[] items = sourceArray();               // source: every field of the result
Node param = null;
for (int i = 0; i < items.length; i++) {    // loop block B2 (the cookie loop)
    Node it = items[i];
    if (pick(i)) { param = it; break; }
}
Object bar = doSome2(param, k);             // block B3; param is var(16) (var(27) in OWASP)
sinkShapesB(bar);                           // sink: arg0.$, arg0.b.$ or any field of arg0

Object doSome2(Node p, boolean k) {         // the role of doSomething
    Node r = new Node();
    r.a = p;                                // the whole argument, one field down
    r.b = p.b;                              // the sink shape arg0.b.$ reaches param.b.$
    if (k) return r;
    return inner(p.b);                      // inner(x) returns ((Node) x).b: a read two fields below p
}
```

Short names: `A` = `Node#a`, `B` = `Node#b`.

**Result.** VERIFIED (test output and owner traces):

- The report is `inside-case-sink` confirmed from run 3, in every arm of
  this section.
- The analysis ends with POLICY (the run limit) in run 13. The hand-off
  is an exact period-2 repeat from H7: the sorted rows of H7, H9, H11 and
  H13 are equal (9 rows), and the rows of H8, H10 and H12 are equal (8
  rows). From run 7 each forward run hands off 10 demand edges (5 in
  `arrayLoopDoSome2`, 5 in `doSome2`), each backward run 9.
- The chain is the OWASP chain (run 9 and H9, H10):

  ```
  B3 C2   var(16).B.MUST/T,N -> [var(16).B.*/T,D ; var(16).B.*/FLOW,N ; var(16).$/FLOW,N ; var(16).B.$/T,N ; var(16).B.B.$/T,N]
  doSome2 arg(0).B.*/FLOW    -> {ret.MAY/FLOW},D       (the inside read inner(p.b))
  REPLY   callerPremise=var(16).MUST/T  pub=arg(0).B.*/FLOW->{ret.MAY/FLOW},D     results=[{ret.MAY/T},D]
  REPLY   callerPremise=var(16).MUST/T  pub=arg(0).B.MUST/FLOW->{ret.MUST/FLOW},N results=[{ret.MUST/T},N]
  H9      var(16).MUST/T -> DemandTarget rows=(TARGET => var(16).MAY/T)
  H10     ZERO -> {var(16).MAY/T},D      (the B3 entry; the same row in H2, H4, H6 and H8)
  ```

**Ablation of each link.** One arm per link, the same sink rules.
VERIFIED:

| Entry | Change against `arrayLoopDoSome2` | End | Run |
| --- | --- | --- | ---: |
| `arrayLoopDoSome2` | none | POLICY | 13 |
| `arrayLoopDoSome2NoRead` | `doSome2` without `inner(p.b)` | NO_DEMAND_EDGE | 3 |
| `arrayLoopDoSome2NoWrite` | `doSome2` without `r.a = p` | NO_DEMAND_EDGE | 3 |
| `arrayLoopDoSome2AnyOnly` | the sink has the any-field position only | NO_DEMAND_EDGE | 3 |
| `ifDoSome2` | `c ? items[0] : null` in place of the loop | NO_DEMAND_EDGE | 3 |
| `arrayLoopDoSome` | helper `r.a = p; return inner(p.a)` and sink shape `arg0.a`: the exact shape lands at `param.$` | NO_DEMAND_EDGE | 3 |
| `arrayLoopDoSome2` + `mustCoveredReply` | drop a DEMAND reply that a NORMAL MUST reply under the same caller start covers (acyclic-convergence-proposal §5.4, without a scope) | NO_DEMAND_EDGE | 11 |
| `arrayLoopDoSome2` + `mustProbe` | M1 (§3) | POLICY | 13 |
| `ifDoSome2` + `mustProbe` | M1 (§3) | POLICY | 13 |

So each of the six parts is necessary in this fixture: the loop before
the call, the any-field sink position, an exact sink shape one field
below the argument, the whole-argument write, the same-depth copy (the
`arrayLoopDoSome` arm) and the read below the copied field. About 30
other variants in the sample end by run 7.

With M1, `ifDoSome2` does not end: the `doSome2` MUST premise goes one
field deeper in each forward run (H3 `arg(0).B.MUST/FLOW`, H5 `B.B`, H7
`B.B.A`, H9 `B.B.A.B`, H11 `B.B.A.B.B`, H13 `B.B.A.B.B.A`), each with a
DEMAND answer one field deeper (H13 `{ret.A.B.B.A.B.B.MAY/FLOW},D`).
VERIFIED. This is the objection to M1 of §3: the start depth follows the
run.

### 2.8 The key obstacle

Question: `doSomething` (and `doSome2`) is easy to summarize. Why does
the analysis not close?

1. **The summary exists.** In every forward run from run 3, `doSome2`
   has the complete NORMAL row `arg(0).B.MUST/FLOW -> {ret.MUST/FLOW},N`,
   and B3 applies it to its start `var(16).MUST/T` (§2.7, REPLY). The
   NORMAL result reaches the sink, and the finding is confirmed in run 3.
   VERIFIED. So the method summary is not the problem.
2. **A STAR premise cannot carry a read of its hidden part.** A FLOW STAR
   premise `p.*` stands for every exact shape `p.σ`, and its FLOW edges
   keep the hidden suffix: `p.σ -> q.σ`. `inner(p.b)` reads the first
   accessor of σ: σ = `B·σ'` gives `ret.σ'`, and another σ gives nothing.
   No suffix-preserving edge says this, so `arg(0).B.*/FLOW` answers with
   the DEMAND row `{ret.MAY/FLOW},D`: "some location of `ret`; give me a
   deeper premise". One field deeper, `arg(0).B.B.*/FLOW` carries the
   read: its DEMAND rows are only `ret.A.MAY` and `ret.B.MAY` (the C5
   cuts of `r.a = p` and `r.b = p.b`), not `ret.MAY`. VERIFIED (H5 to
   H13). This part is the `*` abstraction itself, and it is correct.
3. **The demand answer arrives at a start that cannot refine it.** The
   actual `arg(0).MUST/T` of the start `var(16).MUST/T` covers every
   callee premise below `arg(0)`, so it also receives the answer of
   `arg(0).B.*/FLOW`. The DEMAND result reaches the sink under the start
   `var(16).MUST/T`. A target belongs to a start (`emitTarget(premise,
   ...)`, `engine/BlockRunState.kt`), and the hand-off writes it in the MAY
   form of the start: `TARGET => var(16).MAY/T`. That is the B3 entry
   that made the start (`ZERO -> {var(16).MAY/T},D`, already in H2 from
   the any-field sink). The backward run answers the target with the
   same entry. VERIFIED (H2 to H12).
4. **A demand that progresses has a deeper target.** In `mustOneField`
   the DEMAND result comes from the STAR start `var(12).CT.*/T` itself.
   Its target `TARGET => var(12).CT.*/T` is one field below the entry,
   the backward run refines the entry to `var(12).CT.MAY`, the next start
   is MUST at the entry path, and the analysis ends in run 5
   (`mustTwoFields`: run 7, one field for each round). VERIFIED. In
   `arrayLoopDoSome2` the target is at the entry: the refinement step is
   zero.
5. **The NORMAL answer does not retire it.** The same start has the
   NORMAL answer `ret.MUST/T` at the same sink, and it covers `ret.MAY/T`.
   Layers never subsume each other (T3). So the NORMAL witness does not
   remove the DEMAND witness, and each forward run makes the same target
   again.

**Statement.** The key obstacle is a DEMAND answer that loses its
address at the call. The callee knows what is unknown: the hidden suffix
below `arg(0).B`. The caller start that receives the answer is at the
depth of its entry, and it is already complete: a NORMAL MUST start
(every shape is tainted), whose own NORMAL answer reaches the same sink.
The target of this start asks the question that its entry already asks.
So no row gets finer, and the hand-off repeats. In summary terms: the
analysis has the right summary (MUST to MUST), but it also applies a
coarser summary (STAR to MAY, DEMAND) to the same caller fact, and the
demand of the coarser summary has no owner that can refine it.
`doSome2` has no loop and no recursion, and it keeps 5 demand edges in
each forward run to the run limit (VERIFIED), so the fixture breaks the
acceptance requirement "acyclic code converges".

**Why the links of §2.7 are needed** (INFERENCE from the ablation; only
the native arm is traced):

- No read: the STAR premise has a complete answer (step 2).
- No `r.a = p`: run 2 has no coarse helper entry `ret.* -> arg(0).MAY`
  (H2), which C2 turns into the shallow STAR premise, and no C5 cut below
  `ret.A`.
- Any-field position only: B3 has no exact entry below `var(16)`, so the
  loop exit makes no actual one field below `var(16)` and no STAR start at
  `var(16).B`.
- No loop: the source is in the root scope, the start is ZERO, and its
  target `TARGET => ZERO` is the root row of every hand-off; it makes no
  entry.

**The tested remedy and its price.** The MUST-cover reply rule
(acyclic-convergence-proposal §5.4) drops the DEMAND answer of step 3
when a NORMAL MUST answer under the same caller start covers it. On the
fixture the analysis then ends in run 11 (NO_DEMAND_EDGE; forward demand
edges 9, 4, 5, 7, 3, 0 in runs 1 to 11; report equal). VERIFIED. It
closed the OWASP `doSomething` families. Without a scope it widened
Conductor H7 2.2 times (181,935 against 84,720 rows; run 7 385 s against
91 s) in the loop bodies of `ParametersUtils#replace` and `#replaceList`,
because the dropped demand rows held coarse C5 cuts. With the acyclic
scope it is a scope switch, which is rejected. That measurement is from
23 November, before Group A, P3 and R1/R2 landed; it is not repeated on
the current base.

**Candidate directions.** INFERENCE when written. O2 is prototyped and
gated as rule MC in [must-cover-reply-20261128.md](must-cover-reply-20261128.md)
(28-29 November).

| # | Direction | Progress measure | First test |
| --- | --- | --- | --- |
| O1 | The target keeps the address of the callee premise: a DEMAND result that comes from a callee premise P gives the target at the caller instance of P (here `var(16).B.*`, which B3 already has as a start), not at the start that receives it. | Each such target is at least one field below the entry of the receiving start, as in `mustOneField`. | Ablation on the fixture, then OWASP 01000 single entry. Risk: the instance must be a start of the caller; the target set changes, so the route census is needed. |
| O2 | The MUST-cover reply rule of §5.4, without a scope, measured again on the current base. | Removes the anchor; no new form. | 3 solo Conductor launches against native, OWASP, Stirling-PDF. **Done (rule MC):** OWASP ends in run 7 with equal results and routes; Conductor run 7 2.7 times slower, root cause in §7 of the MC document. |
| O3 | Find the maker of the Conductor widening of §5.4 (which coarse C5 cut held the depth-3 FLOW leaves of `replace` block 2) and fix it there. | As O2, without the C5 cost. | Owner trace of `replace` block 2 with the §5.4 flag. |

### 2.9 Without MUST there is no cycle (28 November)

Question: can the cycle occur without a MUST fact, for example with a
source that marks one concrete deep field chain?

**Fixtures.** The same B3 code and the same `doSome2` as
`arrayLoopDoSome2` (§2.7). Only the source changes: it marks EXACT
locations. No trace has a MUST fact. VERIFIED (proto
`proto/inside-case-ablation-20261128`, owner traces):

| Entry | Source | End | Run |
| --- | --- | --- | ---: |
| `exactArray1LoopDoSome2` | rule: `ret.[].b` | NO_DEMAND_EDGE | 7 |
| `exactArrayLoopDoSome2` | rule: `ret.[].b.b` | NO_DEMAND_EDGE | 9 |
| `exactArray3LoopDoSome2` | rule: `ret.[].b.b.b` | NO_DEMAND_EDGE | 9 |
| `exactTwoLoopDoSome2` | rule: `ret.[]` and `ret.[].b.b` | NO_DEMAND_EDGE | 9 |
| `exactNodeLoopDoSome2` | rule: `ret.b.b`, chosen in a loop | NO_DEMAND_EDGE | 9 |
| `exactChainLoopDoSome2` | `m.b = sourceExact(); it.b = m` before the loop | NO_DEMAND_EDGE | 9 |
| `exactChainInLoopDoSome2` | the same chain built in the loop | NO_DEMAND_EDGE | 9 |
| `exactArrayIfDoSome2` | rule: `ret.[].b.b`, no loop | NO_DEMAND_EDGE | 9 |

The report is confirmed in every arm.

**The same steps, side by side** (B3 rows; `arrayLoopDoSome2` against
`exactArrayLoopDoSome2`). VERIFIED:

| Step | MUST source (cycle) | EXACT source `param.b.b.$` (ends in run 9) |
| --- | --- | --- |
| H2, B3 entry | `var(16).MAY,D` (any-field sink through `r.a = p`) | the same |
| Run 3, B3 start that gets the DEMAND answer | `var(16).MUST/T,N`, at the depth of the entry | `var(16).B.*/T,D`, the cut of `var(16).B.B.$` to one field below the entry |
| H3, target | `TARGET => var(16).MAY` = the entry | `TARGET => var(16).B.*`, one field below the entry |
| H4, B3 entry | `var(16).MAY,D` again | `var(16).B.MAY,D`; the coarse entry is gone |
| Run 5 | the same start gets `ret.MAY,D` again | EXACT start `var(16).B.B.$/T`; its DEMAND answers are C5 cuts (`ret.A.MAY`) |
| `doSome2` backward demand | `ret.* -> arg(0).B.MAY` in each backward run | `ret.* -> arg(0).B.MAY` (H4), `ret.A.* -> arg(0).B.B.MAY` (H6), `ret.A.B.* -> arg(0).B.B.A.MAY` (H8) |
| End | the run limit | run 9: no fact matches `arg(0).B.B.A`, so no demand |

**Why MUST is necessary.** The cycle needs a start that is at the depth
of the coarse entry and that also matches a deeper callee premise
(`arg(0).B.*`). Only a MUST fact is both: it is at `var(16)` and it holds
every shape below `var(16)`. An EXACT fact at the entry depth
(`param.$`, `exactTwoLoopDoSome2`) matches no deeper premise. An EXACT
fact that matches one (`param.b.b.$`) is deep, so its target is below the
entry. The backward run then refines the entry, and the callee chain
moves down until it passes the end of the finite exact shape.
INFERENCE for the general claim; VERIFIED for these 8 arms.

## 3. Rule M1: a MUST actual that fits the cap starts as itself

**Status: WITHDRAWN (28 November, user decision).** M1 starts a MUST
actual as itself only when the actual fits the relative cap. With one more
counted field between the entry and the MUST tail (for example
`var(27).BY.f1.MUST` below the entry `var(27).MAY`) the actual does not
fit, C2 cuts it to a STAR start, and the cycle comes back. To start every
MUST actual as itself breaks the `*` abstraction of the cap. The
plain-Java fixture confirms the objection (§2.7): with the M1 probe,
`arrayLoopDoSome2` still runs to the limit, and `ifDoSome2`, which ends
in run 3 without M1, runs to the limit because its MUST premise goes one
field deeper in each forward run. VERIFIED. F1 (§3.8) is the cost rule of
M1 and is dropped with it. The rest of §3 and the M1 parts of §6 to §14
are the record of the 27 November gate. The open problem is §2.8.

### 3.1 Statement

| Row | Run | Entry `Dc` | Actual | CURRENT start | NEW start |
| --- | --- | --- | --- | --- | --- |
| M1.1 | forward restricted | ANY tail with a concrete mark, actual strictly below `Dc` | NORMAL MUST (ANY_TAINT), fits the cap | STAR start at the actual's path (DEMAND for a concrete mark) + FLOW STAR companion | the actual itself: `x.p.MUST/E/T`, NORMAL must-premise; no STAR start, no FLOW STAR companion |
| M1.2 | forward restricted | as M1.1 | as M1.1, but `result(...)` gives null | as M1.1 | CURRENT (fallback; dead code, §9 R8) |
| M1.2a | forward restricted | ANY tail with an abstract mark `*` | MUST, fits the cap | FLOW STAR start | CURRENT (unchanged; v4 guard, §9 R6) |
| M1.2b | forward restricted | as M1.1 | a DEMAND MUST actual, fits the cap | STAR start (DEMAND) | CURRENT (unchanged; v5 guard: a DEMAND actual gets a DEMAND start in both forms, so M1 would only split its key by `E`) |
| M1.3 | forward restricted | as M1.1 | MUST, does not fit the cap (a counted field after the first one) | STAR start at the cut | CURRENT (unchanged) |
| M1.4 | forward restricted | as M1.1 | EXACT, or MAY, or STAR | EXACT start (EXACT, fits) or STAR start | CURRENT (unchanged) |
| M1.5 | backward | any | any | CURRENT | CURRENT (unchanged: `legalInitial` rejects ANY_TAINT in a backward run) |
| M1.6 | forward restricted | any | any | other companion starts (EXACT companion, root FLOW EXACT) | CURRENT (unchanged) |

`canEmitInitial` follows `emit`: it accepts the M1.1 start.

The NEW start is an existing start form. ap.md §6.5 has the row
`(x, p, [any-taint], E, T)` → must-premise, NORMAL, forward restricted
runs only. The Lean model of the emission (`Restricted.emitM`, case
`.below r → some a`, and `AnyTaintExDefs.emitTX` with the must flag)
already starts the actual itself. So M1 makes production follow the
spec emission on the M1.1 rows. M1 adds no tail, no kind and no layer.

### 3.2 Real case (prototype v3)

Run 5, `BenchmarkTest01009#doPost`, B3 entry 88, actual
`var(27).CT.MUST/T,N`. VERIFIED (`owasp/v3-routes`):

```
CURRENT initials=[var(27).CT.*/T,D ; var(27).CT.*/FLOW,N ; var(27).$/FLOW,N ; var(27).CT.$/T,N]
NEW     initials=[var(27).CT.MUST/T,N ; var(27).$/FLOW,N ; var(27).CT.$/T,N]
```

M1 fires 78 times in OWASP, all in run 5 (`BIDI_MUSTPROBE`). In the
traced owners it fires 31 times.

### 3.3 Why the cycle stops

The NEW start is NORMAL. It reaches the sink as a NORMAL fact, so the
sink records a NORMAL witness, not a DEMAND witness. No DT is made, and
the backward run hands off no DEMAND row for B3. H7 is empty, so the
analysis ends with NO_DEMAND_EDGE at run 7. VERIFIED (§6).

### 3.4 Serve every route

Sink route census (`-Dorg.opentaint.bidi.sinkRouteCensus=true`: every
NORMAL leaf at a sink witness), union over all forward runs. VERIFIED
(`owasp/routes-native` run limit 21, `owasp/v3-routes`):

| | Native | M1 |
| --- | ---: | ---: |
| NORMAL sink leaves (union) | 5,356 | 5,330 |
| Leaves only in this arm | 26 | 0 |

- The 26 native-only leaves are deep exact leaves below `arg(0)` at 3
  sinks: 01446 command injection, 01009 and 01474 SQL injection (for
  example `arg(0).CT.SB.SB.[].$/T`). They first occur in native run 7:
  they are the K-following chain of §2.4.
- At each of the 3 sinks, M1 has the NORMAL leaf `arg(0).MUST/T`. It
  covers every location below `arg(0)`. So every native route is served
  by an M1 route at the same sink. VERIFIED.

### 3.5 Execution site and volume

- **Site.** One extra test per C2 query in the ANY branch of
  `RestrictedInitialPolicy.emit`: one tail compare and one
  `result(...)` call when the actual fits the cap. No new per-fact work.
- **Volume** (OWASP, the largest project that M1 changes): 78 firings in
  run 5. The test runs on each C2 query of an ANY entry; the M1 rows
  replace two starts (STAR + FLOW STAR) with one.
- **Saving.** H5 108 → 18 rows, H6 242 → 31, H7 157 → 0. Runs 8 to 11
  are not made. VERIFIED.

### 3.6 Trivial alternatives

| Alternative | Result | Evidence |
| --- | --- | --- |
| T1. Stop on an exact repeat of the hand-off (FIXED_POINT) | The repeat starts at H7. A proven repeat needs two periods of equal state, and K changes the state in each run (§2.4): the earliest stop is run 13 or later. It also keeps the DEMAND rows that are the cause. | INFERENCE from the digests |
| T2. Probe v2: concrete marks only, keep a FLOW STAR companion | Still cycles to run 21 (70 firings per run). | VERIFIED (`owasp/routes-mp`) |
| T3. Exact start: start a deep actual at its full depth (acyclic-convergence §8) | Rejected there because it relaxes the relative cap. M1 does not: it starts the actual only when the actual fits the cap (Lean `new_depth`). | Spec |
| T4. A lower run limit | A numeric cutoff. Rejected by the stop rules. | - |

### 3.7 Withdrawal condition

Withdraw M1 if one of these occurs:

1. A confirmed or provisional result of a reference project differs
   from the native launch, apart from a provisional entry that becomes
   confirmed with the same rule, method and statement, and only after a
   hand check of the flow (§6.1 has the two fixture cases).
2. The sink route census of a reference project has a native NORMAL leaf
   that no M1 leaf at the same sink covers.
3. A backward run gets an ANY_TAINT start (the guard is lost).
4. A project gets more hand-off rows or more runs with M1 than without.

Status: condition 4 holds on Conductor for M1 alone in v3, v4 and v5
(§6.2, §6.4). M1 alone is withdrawn. M1 v5 with rule F1 is gated in
§6.7 and §6.9: condition 4 still holds for the Conductor hand-offs H3 to
H5, and not for H6, H7 or the number of runs (two more runs in the same
time). §11 weighs both.

### 3.8 Rule F1: the C5 companion clause takes FLOW MUST

**Status: DROPPED with M1 (28 November).** F1 removes a cost that only
M1 makes (§11: "F1 alone: none needed").

F1 removes the cost that M1 causes on Conductor (§6.5). M1 and F1 are
one landing unit: M1 stops the OWASP cycle, and F1 removes the cost
that M1 exposes. F1 is also gated alone (§6.7).

The principle (the **instance law**). A FLOW member is one relation for
every mark. Under a concrete-mark row it answers for the row's mark. So
C5 accepts it under that row when its concrete instance (the same path,
tail and `E` with the row mark) is a legal start under the row. CURRENT
applies this law to the FLOW STAR member only (`canStoreInitial`, the
companion clause). There the law equals the C2 image, because C2 emits
the FLOW STAR companion of each concrete STAR primary. F1 applies the
same law to the FLOW MUST member.

| Row | Run | Row entry `Dc` | Member | CURRENT | NEW |
| --- | --- | --- | --- | --- | --- |
| F1.1 | forward restricted | concrete mark, ANY tail | FLOW MUST `x.p.MUST/E/FLOW` (no excluded mark) whose concrete instance `x.p.MUST/E/T` is a legal start under `Dc` | not accepted: only the abstract rows serve it | accepted, as a FLOW STAR member with a legal concrete instance is |
| F1.2 | forward restricted | concrete mark | FLOW STAR | accepted (companion clause) | CURRENT (unchanged) |
| F1.3 | any | abstract mark | any | CURRENT | CURRENT (unchanged, Lean `new_eq_cur_abs_entry`) |
| F1.4 | backward | any | FLOW MUST | not accepted (`legalInitial` rejects ANY_TAINT backward) | CURRENT (unchanged) |
| F1.5 | any | concrete mark | FLOW EXACT, FLOW MAY, a concrete member | CURRENT | CURRENT (unchanged) |

Where the concrete instance is legal (`canEmitInitial`):

- At the entry path under an ANY entry: the CURRENT C2 row
  `ANY_TAINT -> result(p, ANY_TAINT, ...)`. This case exists without M1
  (Lean `native_equal_path`: without M1, F1 adds only members at the
  entry path).
- One counted field below an ANY entry: the M1 row (M1.1). This case
  exists only with M1.
- Never deeper than `FL(Dc)+1` (Lean `cap_stays`) and never beyond K
  (`legalInitial`, `fitsBudget`).

**Real case.** Conductor, run 3, `ParametersUtils#replace`, block B2.
With M1, the premise `var(3).HeaderIterator#headers.MUST/FLOW` meets
only the abstract rows and publishes the depth-1 pieces
`var(3).X.MAY/FLOW,D` (§6.5 step 4). With F1 it also meets the concrete
row `var(8).MAY/T => var(3).$/T`, as its STAR twin does, and gets the
depth-0 piece. The Lean vectors (`FlowMustCompanion.Vec`) have this row.

**Why the cost goes.** The depth-0 piece covers the depth-1 pieces of
the same premise in the store, so the hand-off gives the FLOW MUST
premise the depth-0 row that native gives its STAR twin. Backward run 4
then has no 2-deep crossing of the alias set. H4 `replace`: 14,464
(native), 44,265 (M1), 14,655 (M1 + F1). VERIFIED (§6.7).

**Execution site and volume.** One more tail test in the companion
clause of `canStoreInitial` for each C5 acceptance test of a FLOW
member. Each member that F1 accepts gets the row restriction
(`restrictConclusionOnly`), the exit-depth limit and the merge, the
same work as a FLOW STAR member under that row. The prototype has no
firing counter; the volume is measured as rows and time (§6.7).

**Trivial alternatives.**

| Alternative | Result | Evidence |
| --- | --- | --- |
| A5: a MUST actual at an abstract entry gives a FLOW STAR start | Removes the M1 cost, but +49% H4 rows and +40% wall time alone (a FLOW STAR premise keeps the path: one row for each path, §6.8) | VERIFIED (§6.6, A5c in §6.8) |
| A C2 FLOW MUST companion for each concrete MUST primary | Makes C5 equal to the C2 image again (R10), but adds starts: a new companion form (more MUST machinery) | Not built; the A4 companion (FLOW STAR) had no effect on rows (§6.6) |
| Cut the depth of FLOW MUST hand-off conclusions | A numeric cut of rows | Rejected by the design rules |
| Fix only the native loop cost (group A, P2 and P3) | Does not touch the C5 asymmetry; M1 would still add +125% H4 rows | INFERENCE from §6.5 |

**Withdrawal condition.** Withdraw F1 if one of these occurs:

1. A confirmed or provisional result of a reference project differs
   from the native launch (F1 alone or M1 + F1).
2. The sink route census of a reference project has a native NORMAL
   leaf that no leaf of the F1 arm at the same sink covers.
3. F1 accepts a member in a backward run, or a member deeper than
   `FL(Dc)+1`.
4. Wall time or peak memory of a reference project is worse than native
   (the gate of design-guide.md), for F1 alone or for M1 + F1.

Status: conditions 1 to 3 do not hold (§6.7). Condition 4 holds for M1 +
F1 without H1 (run 6 +55% to +62%; OOM in Conductor run 8 in its one
3,000 s launch, §6.9). For the landing set M1 + F1 + H1, Conductor gets
further in the same time and peak RSS is within 1%, but run 6 is slower,
run 8 goes above the 90% memory threshold, and the Stirling-PDF fast form
takes up to 8% more wall time: this is the price of decision D1 (§14).

## Part B. Stirling-PDF

## 4. Root cause of the Stirling-PDF fast/slow split

Full report: `docs/reports/stirling-split-20261126.md` on branch
`proto/stirling-split-20261126` (`70c10d61d`). This section gives the
summary that the rule needs.

### 4.1 The extra row

- Owner: `EmlProcessingUtils#decodeMimeHeader(String)`, premise
  `ret.*/xss`. In a slow launch, backward run 6 stores an exact row
  `ret.* -> {arg(0).X.$/xss},D,P` next to the MAY row
  `ret.* -> {arg(0).MAY/xss},D,P`. X is `String#bytes`, `CT`, or the
  three leaves `arg(0).$`, `Matcher#group.$`, `Matcher#input.$`. The MAY
  row covers every leaf of the exact row. VERIFIED in 11 of 11 launches
  that made the row.
- f6 (the owner's H6 rows) has +1 to +3 rows. Run 6 is the first run
  that differs. VERIFIED.

### 4.2 The decision point

- The root summary store keeps a TAINT lane in two parts: the diagonal
  relations (a tree with an ANY or STAR tail and no exact leaves) and the
  scalar groups (all other trees). The TaintGroup law
  (`ap/Groups.kt`, `subtractSubsumed`) runs only inside one group. No
  code compares a group row with a diagonal row. VERIFIED (code).
- If the exact value is the first protected value that reaches the root
  for `ret.*`, it goes to the scalar groups and stays. If the MAY value
  is first, the exact value is not fresh at the completion store and
  never reaches the root store. VERIFIED (PUB order, 14 of 14 launches;
  COMPL trace).
- The order is an arrival order inside run 6. It is fixed per launch:
  one worker thread gives both outcomes, and one launch makes the same
  choice again in runs 8 and 10 (report §3.3). VERIFIED.
- Its source (§6.11): the exact and the MAY values reach the root block
  from the return block through the saved block records of that block,
  which are applied in the order of the scoped record index. The index is
  rebuilt in the iteration order of the premise groups of the summary
  stores (`IdentityHashMap`s), an identity-hash slot order that changes
  from launch to launch. With the groups in insertion order (ablation),
  5 of 5 launches have the same rows from H3 on and the same form (2 of 2
  with one worker thread, the same from H2 on); 10 native launches have
  4 different H5 values and both forms. VERIFIED.
- Control: for the EXACT premise `ret.$` both values go to the scalar
  groups, and the law removes the exact row in every launch. VERIFIED.

### 4.3 Causal chain

| Step | Fast | Slow (+1 row) | Slow (+3 rows) |
| --- | ---: | ---: | ---: |
| f6 extra rows | 0 | 1 | 3 |
| Owner offers, run 7 | 31,501 | 175,451 | 1,239,866 |
| Values over the field limit at a loop boundary, run 7 | 6 | 65,913 | 565,841 |
| Run 7 engine time | 3.1 s | 17.9 s | 123.1 s |

VERIFIED. The extra row gives forward run 7 an extra EXACT NORMAL
start `arg(0).X.$`. A loop in the owner wraps an exact value one field
deeper on each pass; a STAR value absorbs the chain, an exact value does
not. The loop restriction cannot cut NORMAL values, so only the field
limit stops them. INFERENCE for the loop mechanism.

### 4.4 Ablation

A drop of only the extra row at the f6 hand-off makes run 7 fast in 3
of 3 slow launches (offers within 1% of the fast form). VERIFIED.

### 4.5 Is the fast form valid? Is it an optimization?

The fast form is the analyzer's own output in the launches where the MAY
value arrives first (about 2 of 10 launches). The extra row is legal but
redundant: it asks for a subset of what the MAY row asks for. So the
fast form is not a bug in the fast launches; the slow form is a gap in
the store normal form. The optimization is to make every launch give the
fast form.

## 5. Rule H1: the hand-off normalizes each TAINT lane

### 5.1 Statement

| Row | Site | CURRENT | NEW |
| --- | --- | --- | --- |
| H1.1 | hand-off read (`HandOff.toCompacted`), per store and premise, a lane with 2 or more TAINT edges | every stored demand edge is projected | in a launch-independent order (header, then sorted decoded leaves), each tree loses the leaves that the other current trees of the lane cover (the subtraction of `TaintGroup.subtractSubsumed`), until no tree changes; an empty tree is removed |
| H1.2 | as H1.1, a lane with 1 TAINT edge | projected | CURRENT (unchanged) |
| H1.3 | FLOW and REACH edges; a tree with mixed protection | projected | CURRENT (unchanged) |
| H1.4 | the stores themselves, in-run publication, compaction keys | CURRENT | CURRENT (unchanged: H1 reads; it does not write a store) |

No tree is merged, no leaf is rewritten, no field limit changes.

### 5.2 Prototype result (from the Stirling report §8)

4 of 4 full launches with H1: COMPLETE at run 11, SARIF byte-identical
to the reference (32 confirmed + 2 provisional, same code flows). In 3
of them run 6 made the extra row, and H1 removed it; f6 is then the fast
form, and run 7 has the fast-form offers (31,197 and 31,439 against
31,501; 13,322 against 13,247). Peak RSS 9.92-10.18 GB against 10.49 GB.
VERIFIED. Gate queue 3 measures H1 again on all projects (§6).

### 5.3 Execution site and volume

- **Site.** Once per hand-off, per (store, premise) with 2 or more
  TAINT edges in one lane. Not on any per-fact path.
- **Volume** (Stirling-PDF, p01): 712 to 251,996 demand edges scanned
  per barrier, 14 to 565 lanes, 6 to 21 removed edges, at most 246 ms
  (305 ms in p04) per barrier, including the edge scan that the baseline
  also does. VERIFIED.

### 5.4 Trivial alternatives

| Alternative | Result | Evidence |
| --- | --- | --- |
| T1. Insert-time check in `FlowBackedSummaries.addPacket` | No: the exact value arrives before the MAY value in 11 of 11 slow launches, so no diagonal row exists at insert. | VERIFIED |
| T2. One worker thread | No: s01 is slow with one thread. | VERIFIED |
| T3. MAY coverage in the compactor keys (`HandoffServiceKeys.c5Alternatives`) | Would remove the row, but the compactor keys are "exact C5 image containment, never C2 MAY coverage". A row-level MAY rule needs its own C2 proof. | Code |
| T4. Two-way store normal form at insert | Gives the fast form at the barrier, but changes the fresh deltas inside each run. Larger change, not built. | INFERENCE |

H1 is the cheapest candidate: once per barrier, the subtraction that the
store already uses, no in-run change.

### 5.5 Withdrawal condition

Withdraw H1 if one of these occurs:

1. A confirmed or provisional result differs from the native reference.
2. A Stirling-PDF launch with H1 has an f6 row set for the owner that is
   not the fast form of its f5 state, or a run 7 with owner offers more
   than 2x the fast form.
3. A module, jvm or rule suite fails with H1 on.
4. The root summary store gets a normal form across its two parts. Then
   H1 removes nothing and is dead code.

### 5.6 Formal definition of H1 (28 November)

This section answers the question "does H1 add a subsumption rule, or
does it only fix the arrival order?". Short answer: H1 adds no
subsumption relation. It applies the relation that the store already
uses, to a set of trees that the store never compares. It does not
change the arrival order; it makes the hand-off rows of a lane
independent of that order.

**Lane.** At a barrier, fix a summary store S, a premise π and a lane
λ = (base, layer, protection class). The lane holds the TAINT trees
T_1, …, T_n of (S, π, λ) from both parts of the store: the diagonal
relations and the scalar groups (§4.2). A tree T has a header
h(T) = (t, E): its ANY tail t ∈ {MAY, MUST, STAR} and its exclusion E.
A MAY tree has E = ∅ (`admittedTree`, `ap/Groups.kt`). VERIFIED (code).

**Coordinates.** A coordinate of T is x = (h(T), p, k, m): a leaf path p,
a leaf kind k ∈ {exact, any} and one mark m of that leaf. C(T) is the
finite set of coordinates of T, and C(L) = ⋃ C(T_i) for a lane L.

**Cover relation.** y ⪰ x ("y covers x") holds when y and x have the same
mark and one of these rows holds (y = ((t_y, E_y), p, k_y, m),
x = ((t_x, E_x), q, k_x, m); p ≤ q means that p is a prefix of q,
p < q a strict prefix, and f(q − p) the first accessor after p):

| Row | y | x | Path condition |
| --- | --- | --- | --- |
| R1 | exact | exact | q = p |
| R2 | any, t_y = MAY | exact | p ≤ q |
| R3 | any, t_y = MAY | any, every t_x | p ≤ q |
| R4 | any, t_y = t_x ∈ {MUST, STAR} | any | q = p and E_y ⊆ E_x |
| R5 | any, t_y = t_x = MUST | any | p < q and f(q − p) ∉ E_y |

This table is the `at` and `below` masks of `TaintGroup.subtractSubsumed`
(`ap/Groups.kt`, lines 372 to 388): a stored tree y removes from a tree x
the coordinates that the table names. VERIFIED (code). No other relation
takes part.

**Lemma 1.** ⪰ is a preorder. Reflexive: R1, R3 and R4 with x = y.
Transitive: by cases on the row of z ⪰ y. R1 and R2 make y exact, and an
exact y covers only an equal exact x (R1). R3: every row that y ⪰ x can
use keeps q at or below the path of y, so z covers x by R2 or R3. R4:
y ⪰ x by R4 gives E_z ⊆ E_y ⊆ E_x; by R5, f(q − p) ∉ E_y ⊇ E_z. R5: z is
MUST at p, y is MUST at p·σ with f(σ) ∉ E_z; y ⪰ x by R4 or R5 keeps x at
or below p·σ, so f(q − p) = f(σ) ∉ E_z and z ⪰ x by R5. A proof by
hand; not yet in Lean (the Lean model takes `cov` reflexive and
transitive as hypotheses).

**The normal form.** For a lane L and a total order σ on its trees, one
pass visits the trees in σ order. At tree T_i it removes the coordinates
that a coordinate of another current tree covers:

  T_i := { x ∈ T_i | ¬∃ j ≠ i, ∃ y ∈ T_j : y ⪰ x }

The passes repeat until no tree changes, and empty trees are dropped.
NF_σ(L) is the result. Trees are not merged, and no coordinate is
rewritten.

**Rule H1.** For a lane with two or more TAINT trees, the hand-off
projects NF_σ*(L), where σ* is the launch-independent order (header,
then the sorted decoded leaves). Other lanes, FLOW and REACH edges, and
trees with mixed protection are projected as they are (§5.1).

**Theorem 1 (no new demand).** C(NF_σ(L)) ⊆ C(L). PROVED
(`HandoffLaneSubsume.normalize_sub`).

**Theorem 2 (no lost coverage).** For every x ∈ C(L) there is
y ∈ C(NF_σ(L)) with y ⪰ x. So the union of the location sets of the lane
does not change. PROVED (`normalize_covers`, for every reflexive and
transitive relation).

**Theorem 3 (canonical form).** Assume that each input tree is
irredundant: no two different coordinates of one tree cover each other.
(The scalar groups have this from `TaintGroup.canonicalize`, VERIFIED
(code); for the diagonal relations it is INFERENCE.) Let ≡ be mutual
cover. Then for every order σ, C(NF_σ(L)) holds exactly one element of
each ⪰-maximal ≡-class of C(L), and no other element.
Proof. (i) At the fixed point, no kept x is covered by a coordinate of
another tree. (ii) A kept x is maximal: if z ⪰ x and not x ⪰ z, then by
Theorem 2 some kept w ⪰ z ⪰ x; w in another tree contradicts (i); w in
the tree of x is w = x by irredundance, so x ⪰ z, a contradiction.
(iii) Each maximal class keeps at least one element: Theorem 2 gives a
kept w ⪰ m, and maximality gives w ≡ m. (iv) At most one: two kept
equivalent elements contradict (i) in two trees and irredundance in one
tree. NOT YET IN LEAN; the Lean file states the weaker fact that the
normal form is not order-independent without the sort key.

**Corollaries.**

1. **H1 adds no subsumption relation.** It uses only ⪰, the relation of
   the TaintGroup law, and only its removal half. What is new is the
   domain: CURRENT applies the law inside the scalar groups of a lane,
   and H1 applies it across both parts of the lane, at the read.
2. **Two orders give the same rows, up to which tree holds a shared
   coordinate.** By Theorem 3, NF_σ and NF_τ keep the same ≡-classes.
   They can differ only in which tree holds a coordinate that two trees
   share (an exact leaf, or an any leaf under two equal headers). With
   the fixed σ*, the projected rows are a function of the lane's
   coordinates, so they do not depend on the arrival order.
3. **A lane with no cross-tree cover is unchanged** (NF(L) = L): no step
   removes a coordinate. So H1 changes a lane only where a coordinate of
   one tree covers a coordinate of another tree.

**What H1 does not do.**

- It does not change the arrival order. Inside run 6 the order is still
  the identity-hash order of §6.11, and the in-run publications still
  depend on it. H1 acts only on what the barrier hands off.
- It does not remove the other order dependences: H3 to H5 still differ
  between native launches (§6.10, §6.11). These are different rows, not
  a covered pair inside one lane.
- It does not keep the starts of the next run. C2 is not monotone in
  ⪰: a removed deep EXACT row can take away an EXACT NORMAL start that
  the covering MAY row does not make (§7.2, §9 R1, D2).
- "H1 gives the CURRENT rows of the cover-first order" is VERIFIED for
  the Stirling-PDF lane only (§4.2: when the MAY value comes first, the
  exact value is not fresh at the completion store). For every lane it is
  INFERENCE: it needs the freshness test of the completion store to be
  the same ⪰, which is not checked.

## 6. Gate

Gate queue 3 (`scripts/gate-queue3.sh`, log `gate-queue3.log`, data
`gate/`). Build: branch `proto/mp-hs-20261126` at `dd068a66f` (M1 v3
and H1 on top of the diagnostics). Arms: native (both flags off), mp
(M1), hs (H1), both. All launches and suites ran under the project lock,
one at a time.

### 6.1 Module and rule suites

| Suite | native | mp (M1 v3) | hs (H1) | both (v3) | mp (M1 v4, §6.4) |
| --- | --- | --- | --- | --- | --- |
| dataflow module (2,807 tests) | 0 failed (landing baseline) | 11 failed | 0 failed | 11 failed (the same 11) | 10 failed (the v3 set without the abstract-mark `EmissionTest` case) |
| cycle fixtures (8 classes, 38 tests) | 0 failed | 7 failed | not run | 7 failed | 7 failed (the same 7, the same report entries) |
| jvm module (474 tests) | 0 failed (landing baseline) | 0 failed | 0 failed | 0 failed | 0 failed |
| rule suite (bidirectional) | pass (landing baseline) | pass | pass | pass | pass (M1 fires 20 times) |

The 11 M1 failures, classified (VERIFIED, `gate/unit-dataflow-mp`):

| Class | Tests | Expected (CURRENT) | Observed (NEW) | Verdict |
| --- | --- | --- | --- | --- |
| C2 table tests | `EmissionTest` ×3, `ReferenceOperationsTest` ×1, `ExcludedGuardCycleTest` "fine query" ×1 | STAR start (and its FLOW or abstract-mark companion) for a MUST actual that fits the cap | the M1.1 start `arg(0).p.MUST/E/T` | The table records the CURRENT row. Update it to the NEW row. |
| Cycle diagnostics | `AlternatingConditionalCycleTest`, `DifferentUniformReplyCycleTest`, `ExcludedGuardCycleTest`, `ProvisionalMustReplayCycleTest`, `ProvisionalUniformReplayCycleTest` (assert RUN_LIMIT at run 101), `ConditionalMarkMayCycleTest` (asserts run 5) | the native cycle | NO_DEMAND_EDGE at run 3 | The tests capture the native cycle as a diagnostic. M1 removes it. Update them. |

Report entries of the cycle fixtures (`OPENTAINT_BIDI_REPORT_ENTRIES`,
`gate/fixtures-*`), VERIFIED:

| Fixture | Native | M1 (mp and both) |
| --- | --- | --- |
| DifferentUniformReply, ProvisionalMustReplay, ProvisionalUniformReplay | 2 confirmed, RUN_LIMIT 101 | the same 2 confirmed, NO_DEMAND_EDGE 3 |
| ConditionalMarkMay (3 cases) | 1 confirmed each, runs 5/3/3 | the same, runs 3/3/3 |
| **AlternatingConditional** | 1 **provisional**, RUN_LIMIT 101 | the same entry **confirmed**, NO_DEMAND_EDGE 3 |
| **ExcludedGuard** | 1 **provisional**, RUN_LIMIT 101 | the same entry **confirmed**, NO_DEMAND_EDGE 3 |

The two marked rows are a result change (provisional → confirmed, same
rule, method and statement). A provisional entry is a sink that the last
run reached only through DEMAND when the run limit stopped the analysis
(`driver/Report.kt`). Hand check of the fixture flows:

- AlternatingConditional: `arg(0).f` is MUST/T. Call 1 meets rule 0
  (`arg.f.g` carries T), so `x` is MUST/U. Call 2 meets rule 2
  (`x.f.g` carries U), so `y` is MUST/T. Call 3 meets rule 0 again, so
  `z` is MUST/U. The sink `z.MAY/U` matches. The flow exists.
- ExcludedGuard: statement 1 cuts `a.f.g`, so `a.f` is MUST/T with
  `E = {g}`. Rule 0 cannot fire. Rule 1 (`arg.MAY/T`) fires because
  `a.f` itself carries T, so `x.h` is MUST/U; rule 3 gives `y.h` MUST/T;
  rule 1 gives `z.h` MUST/U; the sink `z.MAY/U` matches. The flow exists.
  The CURRENT STAR start `a.f.*/T,D` ignores the hole at `g` and fires
  rule 0 as coarse DEMAND that nothing can confirm: the maker of §2.3 in
  a small form.

So the two changes are a verified status change, not an unverified
precision gain. They need the user's decision (§11).

### 6.2 Reference projects, M1 v3 and H1 (gate queue 3)

One launch per arm, `--last-forward-run 11`, timeout 1080 s (OWASP
1000 s). Build `dd068a66f` (M1 v3: every mark). VERIFIED (`gate/`).

| Project | Arm | End | Confirmed / provisional | Wall | Peak RSS | Rule activity |
| --- | --- | --- | --- | ---: | ---: | --- |
| OWASP | native | RUN_LIMIT, run 11 | 2,633 / 0 | 215 s | 9.27 GB | - |
| OWASP | mp | **NO_DEMAND_EDGE, run 7** | 2,633 / 0 | 208 s | 9.32 GB | M1: 54 firings, run 5 |
| OWASP | hs | RUN_LIMIT, run 11 | 2,633 / 0 | 216 s | 9.33 GB | H1: 13 rows removed at H4 |
| OWASP | both | **NO_DEMAND_EDGE, run 7** | 2,633 / 0 | 211 s | 9.29 GB | M1: 28 firings; H1: 13 at H4 |
| Stirling-PDF | native | TIMEOUT in run 11 (slow form: owner f6 = 239) | 32 / 0 | 1,112 s | 9.64 GB | - |
| Stirling-PDF | mp | **TIMEOUT in run 6** | 32 / 0 | 1,112 s | 9.31 GB | M1: 82 (run 3), 602 (run 5) |
| Stirling-PDF | both | **TIMEOUT in run 6** | 32 / 0 | 1,112 s | 9.30 GB | as mp |
| Conductor | native | TIMEOUT in run 8 | 7 / 0 | 1,129 s | 9.73 GB | - |
| Conductor | mp | TIMEOUT in run 8 | 7 / 0 | 1,127 s | 9.42 GB | M1: 18,233 / 13,175 / 16,158 (runs 3/5/7) |
| Conductor | hs | TIMEOUT in run 8 | 7 / 0 | 1,127 s | 9.47 GB | H1: 56-300 rows removed per hand-off (H2-H7) |

- OWASP: the three SARIF files of mp, hs and both have the same 2,633
  results and the same results with code flows as native
  (`compare_sarif.py`). M1 gives H5 = 18, H6 = 31, H7 = 0 in all four M1
  launches (here and §2.6, §3.4). Native OWASP is itself order-dependent:
  this native launch had H5 = 53, H6 = 109 and a period 63/90; earlier
  launches had 108/242/157/254 and 79/165/103.
- **Stirling-PDF, M1 v3: backward run 6 stalls.** Native run 6 takes
  7.6 s. With M1, run 6 makes 4,687 events in 10 s and then holds one
  event in flight with no progress for 16 min 32 s, to the timeout. The
  GC log has pauses at a steady rate in that time, so the event works;
  it is not a deadlock. H5 has fewer rows with M1 (1,038 against 1,162).
  2 of 2 M1 launches stall at the same place. A third v3 launch with
  thread dumps (`gate6/Stirling-PDF-mpv3-diag`) stalls in run 6 too: the
  event is in block-output admission
  (`BlockRunState.admitOutputs` → `ScopedEdgeStore.addPacket` →
  `TaintGroup.addAll` → `canonicalize` → `subtract`), and the heap has
  10.5 M `LeafFrame` objects (337 MB). v4 removes the stall (§6.4).
- **Conductor, M1 v3: more demand rows.** H3 15,123 → 18,439, H4
  15,267 → 18,053, H5 13,827 → 23,688 (+71%); run 6 6 min 24 s → 9 min
  40 s. Withdrawal condition 4 of M1 applies.
- **Conductor, H1: fewer rows, same end.** H4 15,267 → 14,836, H5
  13,827 → 12,817, H6 67,285 → 64,360, H7 38,619 → 37,646; run 6 6 min
  24 s → 5 min 42 s. Run 8 still times out (the native end).
- **Verdict on M1 v3: fails the gate** (Stirling-PDF run 6, Conductor
  rows). The large Conductor firing counts agree with reviewer attack R6:
  restricted runs use abstract marks, and v3 makes one FLOW MUST premise
  per exclusion. v4 (concrete marks only) is gated in §6.4.
- The Conductor native run 6 also holds one event for minutes. Its
  thread dumps (`gate/conductor-native-1/stall-run6-jstack-*.txt`) show
  the loop restriction path (`LoopOutputRestriction.restrict` → `trial`
  → `observe` → `savedRows` / `probeLoopAdmissions`, `FlowGroup.addAll`),
  the known cost of N4 and N8 of the next-iteration proposal.

### 6.3 Stirling-PDF: forms, H1 and the route census (gate queues 5 and 7)

Build `d6cbcada0` (wt-v4; the native and hs arms run the same code as
`dd068a66f`). Sink route census on in every launch. VERIFIED (`gate5/`).

| Launch | Form (owner f6) | End | Confirmed / provisional | Wall | Peak RSS | Run 7 / run 9 | NORMAL sink routes |
| --- | --- | --- | --- | ---: | ---: | --- | ---: |
| native 1 | fast (234) | RUN_LIMIT, run 11 | 32 / 2 | 154 s | 9.47 GB | 1.4 s / 1.4 s | 126 |
| native 2 | fast (234) | RUN_LIMIT, run 11 | 32 / 2 | 155 s | 9.45 GB | 1.4 s / 1.6 s | 126 (equal set) |
| native 3 | **slow (235)** | **TIMEOUT in run 11** | 32 / 0 | 1,055 s | - | 11.5 s / 3 min 13 s | 126 (runs 1-9, equal set) |
| hs 1 | fast (234) | RUN_LIMIT, run 11 | 32 / 2 | 154 s | 9.48 GB | 1.5 s / 1.4 s | 126 (equal set) |
| both 1 | fast (238) | RUN_LIMIT, run 11 | 32 / 2 | 161 s | 9.46 GB | 2.1 s / 2.3 s | 126 (equal set) |
| gate-queue3 native 1 | slow (239) | TIMEOUT in run 11 | 32 / 0 | 1,112 s | 9.64 GB | - | - |

- **Route census.** The slow form, the fast form and H1 have the same
  126 NORMAL sink routes (the same set, union over the forward runs).
  So the extra row of the slow form serves no NORMAL route that the
  fast form or H1 does not serve. VERIFIED.
- **H1 also acts in fast launches.** hs 1 removed 6 to 19 covered rows
  at each hand-off (`BIDI_PROTO_SUBSUME`), in owners other than
  `decodeMimeHeader`. The routes stay equal and H7 has fewer rows (860
  against 876-885).
- **The slow form is a large cost.** With the default timeout, a slow
  launch loses the two provisional entries of run 11 (32 / 0 against
  32 / 2) and takes 7x the wall time. 2 of the 6 native launches in this
  gate had the slow form.
- With H1, 6 of 6 launches had the fast form (4 in the Stirling report,
  hs 1 and both 1 here). In hs 1 and both 1, run 6 did not make the
  extra row (f6 is the fast native value), so these two launches do not
  test H1. The test is §5.2: in 3 of the 4 report launches run 6 made
  the extra row, H1 removed it, and run 7 had the fast-form offers.

### 6.4 M1 v4 and v5 on the reference projects (gate queues 5, 7, 9, 10)

v4 (`d6cbcada0`): concrete entry mark only. v5 (`4221a2391`): v4 and a
NORMAL actual only. VERIFIED (`gate5/`, `conductor-m1/`, `m1v5/`).

| Project | Arm | End | Confirmed / provisional | Wall | Peak RSS | M1 firings |
| --- | --- | --- | --- | ---: | ---: | --- |
| OWASP | native 2 | RUN_LIMIT, run 11 | 2,633 / 0 | 213 s | 9.27 GB | - |
| OWASP | v4 ×2 | **NO_DEMAND_EDGE, run 7** (2 of 2) | 2,633 / 0 | 212 s, 209 s | 9.24, 9.30 GB | 28 (run 5) |
| OWASP | v5 | **NO_DEMAND_EDGE, run 7** | 2,633 / 0 | 211 s | 9.26 GB | 54 (run 5) |
| Stirling-PDF | v4 ×3 | 1 fast (RUN_LIMIT, run 11); 2 slow (TIMEOUT in run 11) | 32 / 2 fast; 32 / 0 slow | 159 s fast | 9.42 GB fast | 18 / 160 / 138 / 97 / 101 |
| Conductor | native | TIMEOUT in run 8 | 7 / 0 | 1,129 s | 9.73 GB | - |
| Conductor | v4 ×2 | **OOM in run 6** (2 of 2) | 7 / 0 | 724 s | 9.43 GB | 8,062 (run 3), 6,096 (run 5) |
| Conductor | v5, to run 5 | (run 5 limit) | 7 / 0 | 300 s | 9.48 GB | 5,665 (run 3), 2,453 (run 5) |

- **OWASP.** v4 and v5 converge as v3: H5 = 18, H6 = 31, H7 = 0. The
  route census of v4 has the same result as v3 (§3.4): 5,330 against
  5,356 NORMAL sink leaves, 0 v4-only, and the 26 native-only leaves are
  covered by `arg(0).MUST/T` at the same 3 sinks.
- **Stirling-PDF.** v4 has no run-6 stall (3 of 3; v3 stalled in 3 of 3).
  The route census is equal to native (126 routes). M1 does not change
  the fast/slow split (§4). In the fast form the forward runs 7, 9 and 11
  take 0.7 to 1.1 s more than native (1 launch).
- **Suites (v4).** Fixtures: the same 7 failures and report entries as v3.
  Dataflow module: 10 failures (the v3 set without the abstract-mark
  `EmissionTest` case). jvm module and rule suite pass; M1 fires 20 times
  in the rule suite.
- **Conductor: M1 fails the gate.** v4 runs out of memory in backward
  run 6 in 2 of 2 launches; native times out in run 8. v5 has the same
  rows as v4 (table below), so the DEMAND-actual case is not the cause.

Hand-off rows to run 5 (`handoffDump`, union of method and block rows),
VERIFIED:

| Hand-off | Native | v4 | v5 |
| --- | ---: | ---: | ---: |
| H3 (forward) | 18,541 | 24,363 | 23,318 |
| H4 (backward) | 30,961 | 69,797 | 69,579 |
| H5 (forward) | 26,083 | 60,203 | 60,374 |
| H4 block-scope FLOW rows | 18,041 | - | 52,736 |
| H4 `ParametersUtils#replace` | 14,464 | - | 44,265 |
| H4 `replace`, loop block B2, `MAY/FLOW@2 => */FLOW@2` | 777 | - | 28,652 |

### 6.5 Root cause of the M1 cost on Conductor

The chain. Each step is VERIFIED unless marked. Data: Conductor to run 5
with the hand-off dump (`conductor-m1/native-r5b`, `m1v5/`). Owner
`ParametersUtils#replace(Map, DocumentContext, String)`, context `[{}]`,
map-entry loop block B2 (header port 40). `var(3)` is the iterator.

1. **M1 fires often on Conductor.** v5: 5,665 firings in run 3 and 2,453
   in run 5 (OWASP: 54, all in run 5). Each firing replaces a STAR DEMAND
   start with a NORMAL MUST start.
2. **MUST facts reach the loop.** CURRENT cuts each NORMAL MUST actual at
   a call or block entry with a concrete ANY entry to a STAR DEMAND
   start. This cut keeps MUST facts out of the callees and blocks. M1
   removes the cut, so MUST facts go into them. Example: B2 gets
   `var(3).Iterator#Element.Map$Entry#Value.MUST/T`.
3. **CURRENT makes FLOW MUST starts from them.** VERIFIED (owner trace
   of `replace`, run 3, `m1trace/v5-r5` against `m1trace/native-r5`).
   Native run 3 has no C2 query of `replace` with a MUST actual. v5 has
   103 C2 queries that start a FLOW MUST premise, at two sites. (a) The
   method entry: a T MUST actual `arg(0).MUST/T` (24 queries) or a FLOW
   MUST actual `arg(0).MUST/FLOW` (20) at an abstract ANY entry one field
   deeper starts `arg(0).X.MUST/FLOW` (the `p.startsWith(q)` row of
   `RestrictedInitialPolicy.emit`: `ANY_TAINT -> result(p, ANY_TAINT,
   d.exclusion)`). (b) The loop header of B2: the actual `var(3).MUST/FLOW`
   starts 11 premises `var(3).X.MUST/FLOW`, one for each alias X that
   has an abstract entry (the same row), and `var(3).MUST/FLOW` itself;
   an actual
   `var(3).X.MUST/FLOW` starts itself (the `q == p` row). M1 changes
   neither row. The aliases X include `Iterator#Element`,
   `Map$Entry#Value`, `Map$Entry#entryData`, `HeaderIterator#headers`,
   `HeaderElementIterator#headerElements` and `StrTokenizer#inputContent`.
4. **C5 gives a FLOW MUST premise only depth-1 DEMAND pieces.** VERIFIED
   (publications, run 3, B2 exit 40; code `canStoreInitial`). The C5
   companion clause accepts a FLOW STAR member under a concrete-mark row
   when its concrete STAR instance is a legal start. So a FLOW STAR
   premise `var(3).X.*/FLOW` also meets the concrete rows of B2, and a
   concrete row with a depth-0 exit (for example `Dc = var(8).MAY/T`,
   `Dp = var(3).$/T`) gives it the depth-0 DEMAND piece
   `var(3).*/FLOW,D`. The clause has no FLOW MUST case: a FLOW MUST
   premise meets only the abstract rows, and their exits are the depth-1
   aliases. Count: 6 of the 7 depth-1 FLOW STAR premises of B2 have a
   depth-0 DEMAND piece; 0 of the 6 depth-1 FLOW MUST premises have one.
   In the store a depth-0 piece covers the depth-1 pieces of the same
   premise. So the H3 row of a FLOW STAR premise has a depth-0 conclusion
   (`var(9).MAY/FLOW => var(3).HeaderIterator#headers.*/FLOW`), and a FLOW
   MUST premise keeps one depth-1 conclusion for each alias
   (`var(9).X.MAY/FLOW => var(3).HeaderIterator#headers.MAY/FLOW`).
5. **A loop-carried FLOW relation over the alias set.** H3 for B2 has
   the rows `var(3).X.MAY/FLOW => var(3).X'.MAY/FLOW`: a FLOW MUST premise
   at `X'` (the hand-off writes MUST as MAY) and its conclusion at `X`
   after one pass: 132 rows, 6 premises and 22 conclusions. Rows of B2
   with a depth-1 FLOW entry at `var(3)`: 121 in v5, 22 in native, 22
   with A5. B2 itself has few H3 rows (304 against 273).
6. **The backward run crosses the alias set two levels deep.** Backward
   run 4 starts each depth-1 FLOW demand one counted field deeper (the
   relative cap). So B2 gets 2-deep STAR FLOW starts `var(3).X.Y.*/FLOW`
   for every pair of aliases. One entry,
   `var(3).Iterator#Element.ImmutablePair#right.MAY/FLOW`, has 351 such
   premises (400 in the second context of the owner). H4 for B2: 16,989
   rows (13,095 with a 2-deep entry) against 3,348 in native.
7. **Run 6 runs out of memory.** H5 has 60,374 rows against 26,083.
   VERIFIED (`m1trace/v5-r7`, the second v5 launch to run 7, OOM in run 6
   again after 7 min). 21 thread dumps in run 6, one every 20 s: the
   runnable analyzer threads are in loop observation
   (`LoopConsumerObservation.observe`, 6), block-summary application
   (`BlockSummaryLinks.deliver`, 6), C2 initials (`DemandStore.initials`,
   4), C5 (`PreparedOutputPrograms.intersect`, 3) and other (5). GC is not
   the cost: 9 s of pauses in 420 s. The heap after GC stays at 5.1 GB
   for 4 minutes and then grows to 7.4 GB before the OOM. Native run 6
   spends its time on the same loop paths (§6.2). The intervention test is
   rule F1 (§3.8): it gives the FLOW MUST premises the companion clause,
   and with it H5 and run 6 come back near native (§6.7).

So M1's own row (M1.1) does not make the cost. CURRENT's FLOW MUST rows,
the missing FLOW MUST case of the C5 companion clause and the backward
relative cap make it, on more MUST facts. The CURRENT cut of §2.3 step 4
is a cost control as well as the maker of the OWASP cycle.

### 6.6 Ablations of the Conductor cost

Each ablation is a diagnostic flag on `proto/mp5-20261127` (worktree
`wt-v4`; F1 at `8c70ee97e`, worktree `wt-v5`). Conductor to run 5 with the hand-off dump, one launch per arm,
under the project lock. All arms end at the run-5 limit with 7 confirmed
and 0 provisional. VERIFIED (`m1v5/`, `gate-queue11.log` to
`gate-queue16.log`).

| Arm | What it changes | H3 | H4 | H5 | H4 `replace` | Wall |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| native | - | 18,541 | 30,961 | 26,083 | 14,464 | 293 s |
| v5 | M1 | 23,318 | 69,579 | 60,374 | 44,265 | 300 s |
| v5 + A1 | the hand-off writes a concrete MUST premise as `x.p.*/T`, not `x.p.MAY/T` | 23,687 | 70,091 | 62,650 | 44,212 | 296 s |
| v5 + A2 | A1, and a FLOW MUST premise as `x.p.*/FLOW` | 23,681 | 70,392 | 62,511 | 44,214 | 293 s |
| v5 + A3 | the backward read of a concrete MUST record demands `x.p.$/T`, not `x.p.MAY/T` | 23,687 | 70,152 | 63,008 | 44,302 | 312 s |
| v5 + A4 | the M1 start keeps the FLOW STAR companion | 23,681 | 69,917 | 60,686 | 44,214 | 302 s |
| v5 + A5 | a MUST actual at an abstract ANY entry gives a FLOW STAR start, not a FLOW MUST start | 22,664 | 46,850 | 34,983 | 18,771 | 381 s |
| v5 + A6 | the backward read of a FLOW MUST record demands `x.p.*/FLOW`, not `x.p.MAY/FLOW` | 23,673 | 76,496 | 62,267 | 46,303 | 361 s |
| native + A1 | A1 without M1 | 18,558 | 30,987 | 26,200 | 14,464 | 301 s |
| native + A2 | A2 without M1 | 18,560 | 30,995 | 26,290 | 14,462 | 293 s |
| native + A5 | A5 without M1 | 18,527 | 46,103 | 35,680 | 18,558 | 410 s |
| v5 + F1 | rule F1 (§3.8): the C5 companion clause also takes a FLOW MUST member | 23,489 | 34,401 | 37,139 | 14,655 | 284 s |
| native + F1 | F1 without M1 | 18,545 | 31,043 | 27,004 | 14,477 | 301 s |

A3 in the STAR form (`x.p.*/T`) stops in backward run 4 with "A concrete
exact premise cannot have a STAR target" (`ap/EdgeApplication.kt:25`):
the read premise is EXACT, and an EXACT premise cannot have a STAR
target. The table has the EXACT form.

Results:

- **Not the cause:** the hand-off form of the MUST premise (A1, A2: the
  T rows go back to the STAR form, `MAY/T@2 => */T@1` 253 → 2,839, but
  H4 does not change), the backward read of MUST records (A3, A6), and
  the FLOW STAR companion (A4).
- **The cause:** the FLOW MUST start rows of CURRENT C2 (A5). With A5 in
  both arms, M1 adds almost no rows: v5 + A5 against native + A5 is
  +1.6% at H4 and -2.0% at H5. Without A5, M1 adds +125% at H4 and +131%
  at H5.
- **A5 is not a fix.** A5 alone costs +49% H4 rows, +37% H5 rows and
  +40% wall time to run 5 in native. It also changes CURRENT for every
  MUST actual.
- OWASP with v5 + A1 converges (NO_DEMAND_EDGE in run 7, 2,633 / 0).
- **F1 removes the loop cost** (gate queue 19, `f1/`). With F1, M1 adds
  +1.3% H4 rows in `replace` (14,655 against 14,464) instead of +206%,
  and +11% H4 rows in total instead of +125%. F1 alone is near native
  (H4 +0.3%, H5 +3.5%). The F1 arms are the intervention test of §6.5
  steps 4 to 7. The rest of the H5 excess of v5 + F1 (+42%) is in other
  owners (§6.7).

### 6.7 Gate of F1 and of M1 + F1 (gate queues 19 to 29)

Build `8c70ee97e` (`proto/mp5-20261127`, worktree `wt-v5`). Arms: `f1` =
F1 alone (`mustFlowC5`); `mpf1` = M1 v5 + F1 (`mustProbe`,
`mustFlowC5`); `mpf1hs` = M1 v5 + F1 + H1 (`protoHandoffSubsume`), the
landing set. Each launch runs alone under the project lock. The machine
is shared: from about 10:25 other users' jobs raised the load to 20-24 on
20 cores. The run-1 engine time is the load control of each launch
(Conductor 23 s, Stirling-PDF 24 s, OWASP 1m 22s when the machine is
quiet); a launch with a high control is used for results, not for time.
SARIF: `compare_sarif.py`. Routes: the sink route census (§3.4) against
the native census of the same form. VERIFIED (`f1/`, `gate-queue19.log`
to `gate-queue29.log`).

**OWASP** (native reference `gate/OWASP-native-1`, routes
`owasp/routes-native`):

| Arm | Launch | End | Confirmed / provisional | SARIF | Routes (native 5,356 leaves) | Wall | Peak RSS | H5 / H6 / H7 |
| --- | --- | --- | --- | --- | --- | ---: | ---: | --- |
| native | 1 | RUN_LIMIT, run 11 | 2,633 / 0 | - | - | 215 s | 9.27 GB | 53 / 109 / 63 |
| f1 | 1 | RUN_LIMIT, run 11 | 2,633 / 0 | same results and flows | 5,386: every native leaf, 30 more | 215 s | 9.30 GB | 108 / 228 / 157 (a native order form, §6.2) |
| mpf1 | 1 | **NO_DEMAND_EDGE, run 7** | 2,633 / 0 | same results and flows | not censused | 213 s | 9.36 GB | 18 / 31 / 0 |
| mpf1 | 2 | **NO_DEMAND_EDGE, run 7** | 2,633 / 0 | same results and flows | 5,330: the 26 native-only leaves are covered (as M1 alone, §3.4) | 217 s | 9.27 GB | 18 / 31 / 0 |
| mpf1hs | 1 | **NO_DEMAND_EDGE, run 7** | 2,633 / 0 | same results and flows | 5,330, as mpf1 2 | 285 s (load: run 1 1m 36s) | 9.36 GB | 18 / 31 / 0 |
| mpf1hs | 2 (queue 38) | **NO_DEMAND_EDGE, run 7** | 2,633 / 0 | same results and flows | not censused | 215 s (run 1 1m 25s) | 9.31 GB | 18 / 31 / 0 |

OWASP time: the engine time of runs 2 to 7 is 37.3 s to 38.0 s in the
quiet M1 + F1 and landing-set launches against 37.4 s native, and
native's runs 8 to 11 take 0.3 s. So the OWASP cycle costs the end
status (run limit), not time, and the fix neither saves nor costs time
on OWASP.

**Stirling-PDF** (native fast launches `gate5/Stirling-PDF-native-1`,
`-2`; native slow launch `-3`; each arm is compared with the native
launch of the same form):

| Arm | Launches | Form (run 7) | End | Confirmed / provisional | SARIF | Routes (126) | Wall | Peak RSS |
| --- | --- | --- | --- | --- | --- | --- | ---: | ---: |
| native | 3 | fast 2 (1.4 s), slow 1 (11.5 s) | RUN_LIMIT 11 (fast), TIMEOUT in run 11 (slow) | 32 / 2 (fast), 32 / 0 (slow) | - | - | 154-155 s (fast), 1,112 s (slow) | 9.45-9.54 GB |
| f1 | 1 | slow (37 s; load: run 1 32 s) | TIMEOUT in run 11 | 32 / 0 | same as native slow | equal | 1,137 s | 9.43 GB |
| mpf1 | 3 | slow 3 (25 s, 12 s, 14 s) | TIMEOUT in run 11 | 32 / 0 | same as native slow | equal | 1,112-1,120 s | 9.13-9.55 GB |
| mpf1hs | 5 (4 and 5: queue 38) | **fast 5** (3.3 s, 2.2 s, 1.7 s, 1.4 s, 2.1 s) | RUN_LIMIT 11 | 32 / 2 | same as native fast | equal (launches 1-3) | 158-258 s; 158, 166, 167 s in the 3 launches with a quiet control | 9.38-9.54 GB |

- M1 + F1 stops the OWASP cycle in 4 of 4 launches (with or without H1)
  with the results and routes of M1 alone. F1 alone does not stop it (F1 is the cost rule).
- Neither M1 nor F1 changes the Stirling-PDF form or its results: the
  form stays order-dependent (§4). With H1 (the landing set) the form is
  fast in 5 of 5 launches, as in §5.2.
- Stirling-PDF time in the fast form, the 3 landing-set launches with a
  quiet control (run 1 23.4 s to 24.9 s): the sum of the engine times is
  89.1 s, 96.3 s and 99.5 s against 89.2 s and 89.4 s for native fast;
  wall 158 to 167 s against 154 to 155 s (+2% to +8%). The extra time is
  in runs 6 to 11 (46.0 s and 47.2 s against 39.5 s to 39.8 s) of 2 of
  the 3 launches. The load in runs 6 to 11 was about the same in these 3
  launches (12.4 to 13.3). The hand-offs H3 to H8 have 0.6% to 9% fewer
  rows than native fast, and H9 to H11 are within 3%. H1 alone has wall 154 s (`gate5/Stirling-PDF-hs-1`).
  The cause of the 2 slower launches is a run-5 sub-form (§6.10). Against the
  native slow form (1,112 s, 1 of 3 native launches) the landing set
  saves about 950 s.
- The 2 provisional entries of the fast form are the native fast-form
  entries; the slow form loses them at the timeout in every arm (§6.3).

**Conductor** (native reference `gate/conductor-native-1`; the f1prof
pair `f1prof/conductor-{native,mpf1}-r7` stops after run 7). Per-run
times are engine times (`BIDI_RUN_END`); "to the end of run 7" is the
sum of the engine times of runs 1 to 7:

| Arm | Launch | Run 1 (load control) | End | Confirmed / provisional | SARIF | Wall | Peak RSS | H4 | H5 | H6 | H7 | Run 4 | Run 6 | To the end of run 7 |
| --- | --- | ---: | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| native | 1 | 23.6 s | TIMEOUT in run 8 | 7 / 0 | - | 1,129 s | 9.73 GB | 29,920 | 25,236 | 149,889 | 85,380 | 1m 56s | 6m 24s | 655 s |
| native | f1prof r7 | 23.7 s | run limit 7 | 7 / 0 | - | - | - | - | - | - | - | 1m 57s | 6m 25s | 659 s |
| f1 | 1 | 42 s (loaded) | TIMEOUT in run 6 | 7 / 0 | same results and flows | 1,165 s | 9.44 GB | 29,926 | 25,066 | - | - | 4m 16s | - | - |
| mpf1 | 1 | 23.0 s | TIMEOUT in run 8 | 7 / 0 | same results and flows | 1,128 s | 9.47 GB | 32,688 | 33,625 | 123,933 | 53,029 | 1m 26s | **9m 56s** | **831 s** |
| mpf1 | f1prof r7 | 23.6 s | run limit 7 | 7 / 0 | - | - | - | 32,919 | 33,718 | 129,023 | 56,101 | 1m 27s | **10m 21s** | **859 s** |
| mpf1 | 2 | 32.6 s (loaded) | TIMEOUT in run 6 | 7 / 0 | same results and flows | 1,146 s | 9.43 GB | 31,813 | 33,273 | - | - | 1m 57s | - | - |
| mpf1hs | 1 | 27 s (loaded: run 2 62 s against 46 s) | TIMEOUT in run 6 | 7 / 0 | same results and flows | 1,142 s | 9.51 GB | 31,242 | 31,502 | - | - | 1m 36s | - | - |

- M1 + F1 has no OOM on Conductor (M1 alone: OOM in run 6 in 2 of 2
  launches). The results are equal in every launch. Peak RSS is lower
  (9.47 GB against 9.73 GB).
- H6 is 14-17% smaller and H7 34-38% smaller than native, and run 7 is
  faster (43-45 s against 66-69 s).
- **Run 6 is 55-62% slower** in the two launches with a quiet run-1
  control, and the time to the end of run 7 is 27-30% longer. The two
  launches agree within 5%. The root cause is in §6.8.
- At the 1,080 s timeout both arms end in run 8 with the same results, so
  the wall time is equal by construction. §6.9 has the launches with a
  3,000 s timeout.

**Suites** (`f1/fixtures-*`, `f1/unit-*`, `f1/rule-*`):

| Suite | f1 | mpf1 |
| --- | --- | --- |
| cycle fixtures (38 tests) | 0 failed | 7 failed: the 7 of M1 alone (§6.1); the report entries are byte-equal to M1 alone |
| dataflow module (2,807 tests) | 0 failed | 10 failed: the 10 of M1 v4 (§6.1: C2 table rows and native-cycle diagnostics) |
| jvm module | 0 failed | 0 failed |
| rule suite (bidirectional, 808 tests) | pass: 786 success, 0 false negatives, 0 false positives, 22 disabled; the same entries as the landing baseline | pass: the same as f1 |

F1 adds no test failure. The M1 failures are the classified set of §6.1.

### 6.8 Root cause of the remaining run-6 cost of M1 + F1 on Conductor

The chain goes backward in time, from the cost in run 6 to its start in
run 3. Each step is VERIFIED. Data: the run-6 owner time and block
counters (`f1prof/conductor-{native,mpf1}-r7-ot`, gate queue 24), the
owner traces of `getTaskInputV2` (`*-r5-gti`, queue 27) and of
`UserDefinedTaskMapper` with its callees (`*-r5-udt`, `*-r5-udt3`,
`mpf1-r5-udt4`, queues 28, 32 and 34), and the hand-off dumps
(`conductor-m1/native-r5b`, `f1/conductor-mpf1-r5`). T is the
path-traversal mark. Steps 1 to 9 are traced on M1 + F1 without H1;
"The chain with H1" below repeats the key steps on the landing set.

1. **The time is in `ParametersUtils#replace`.** Run-6 owner time: 261 s
   to 411 s (context `arg(0) == HashMap`) and 122 s to 250 s (context
   `[{}]`). Every other owner changes by less than 5 s. In the loop block,
   C2 hits grow x3.3 and x5.2, C5 plan hits x2.5 and x2.9; the external offers to
   the owner change by +7% only. So the extra work is made inside
   `replace` by more premises, not by more callers.
2. **More DEMAND premises of `replace`.** H5 root rows of `replace` in
   the context `[{}]`: 8 to 82. 77 of the new rows have the STAR DEMAND
   premises `arg(0).Map#MapKey.*/T` (59 rows) and `arg(0).Map#MapValue.*/T`
   (18 rows), each with a conclusion `ret.<path>.$/T`. Native has 4 T rows
   in this context, with the MUST premises `arg(0).Map#MapKey` and
   `arg(0).Map#MapValue` (the dump prints MUST as MAY). In the context
   `arg(0) == HashMap` the STAR T rows grow from 120 to 155.
3. **They come from DEMAND starts of `getTaskInputV2` in run 5.** With
   M1 + F1, `getTaskInputV2` starts the DEMAND actuals
   `arg(0).Map#MapKey.*`, `arg(0).Map#MapKey.MUST`,
   `arg(0).Map#MapValue.*` and `arg(0).Map#MapValue.MUST` (layer D)
   that `ParametersUtils#getTaskInput` passes from its own DEMAND
   premises. Native has no such actual: its 12 DEMAND actuals
   `arg(0).*/T,D` (one for each task mapper) are rejected in both arms.
4. **The callers keep DEMAND because their run-5 entries are one field
   shallower.** `UserDefinedTaskMapper#getMappedTasks`, H4:

   ```
   native   arg(0).TaskMapperContext#workflowTask.WorkflowTask#inputParameters.MAY/T => ret...inputData...
   M1 + F1  arg(0).TaskMapperContext#workflowTask.MAY/T                              => ret...inputData...
   ```

   The run-5 C2 queries of the mapper show the effect. Native: one query
   for each field, `{workflowTask.WorkflowTask#X.*/T},D`, and only
   X = `inputParameters` gives starts. M1 + F1: the query
   `{workflowTask.*/T},D` gives the start `workflowTask.*/T,D` (the
   CURRENT cut of a DEMAND actual, M1.2b) next to the M1 start
   `workflowTask.MUST/T,N`. So the whole object is DEMAND, and the DEMAND
   goes on to the parameter utilities.
5. **The shallow entry is a raw backward exit of run 4.** C5 input of the
   mapper, run 4, under the three `inputData` premises: M1 + F1 has the
   DEMAND exit `arg(0).workflowTask.MAY/T`. C5 keeps it: the H3 premise is
   the M1 start `workflowTask.MUST/T`, and `q == p` gives the meet. Native
   has only deep exits: `workflowTask.inputParameters.Map#MapKey.MAY/T`
   and `workflowTask.inputParameters.Map#MapValue.MAY/T`.
6. **The shallow exit is an answer of `getWorkflowTask`.** The mapper
   reads `workflowTask = taskMapperContext.getWorkflowTask()`
   (`UserDefinedTaskMapper.java:71`). Answers of the getter at
   `this.workflowTask` with the mark T and layer D, run 4 (owner trace
   `*-r5-udt3`; lines counted, P = a provisional answer):

   | Result | M1 + F1 | native |
   | --- | ---: | ---: |
   | deep, saved record: `this.workflowTask.inputParameters.MAY/T,D` (native: `...inputParameters.Map#MapKey.MAY/T,D` and `...Map#MapValue.MAY/T,D`) | 6 | 7 |
   | deep, read view: the same results | 6 | 7 |
   | shallow, read view: `this.workflowTask.MAY/T,D` | **8** | 0 |
   | shallow, read view, mark `FLOW\xss,T`: `this.workflowTask.MAY/...,D` | **25** | 0 |

   Each of the 8 shallow T answers comes from the view
   `ret.WorkflowTask#inputParameters.*/FLOW -> this.workflowTask.MAY/FLOW,D`,
   which is the read view of the FLOW MUST record (step 7).

   In the store an `[any]` fact at `workflowTask` covers the `[any]` facts
   below it, so only the shallow exit is left at the method entry.
7. **A MUST record answers at its premise path.** A must-premise starts
   end-exact (ap.md §6.5): each of its edges relates every continuation
   of the premise to every continuation of the conclusion. So the record
   of `this.workflowTask.MUST/FLOW` cannot tell that the getter returns
   the field itself, and its read view answers at `this.workflowTask`. A
   FLOW STAR premise starts with the identity, its edges keep the path,
   and its answer goes one field deeper. This deeper answer is the native
   step that moves the mapper entry from depth 1 (H2) to depth 2 (H4).
8. **The FLOW MUST premise of the getter comes from M1.** Run-3 offers of
   the mapper to `getWorkflowTask`: with M1 + F1 the mapper makes 4 MUST
   offers: `this.workflowTask.MUST/T,N` and `this.workflowTask.MUST/sqli,N`
   (M1 starts), `this.workflowTask.MUST/FLOW,N` (their FLOW companion) and
   `this.taskDefinition.MUST/FLOW,N`. Each offer at `workflowTask` gives
   the start `this.workflowTask.MUST/FLOW,N` (the CURRENT C2 row for a
   MUST actual at an abstract entry, §6.5 step 3). Native offers no MUST
   fact (0 offers): CURRENT cuts the actual at the mapper entry to
   `workflowTask.*/T,D`, whose FLOW companion `workflowTask.*/FLOW,N`
   gives only the FLOW STAR start.
9. **The same shape one call later.** `getTaskInputV2(...,
   taskDefinition)` gets a FLOW MUST premise at `arg(3)` (H3
   `ret.MAY/FLOW => arg(3).MAY/FLOW`, native: only `arg(3).*/FLOW`). Its
   36 H4 rows at `arg(3)` have the premise `arg(3).MAY/FLOW` where the 36
   native rows have `arg(3).TaskDef#inputTemplate.MAY/FLOW`. In run 4 it
   answers the mapper with the shallow `arg(3).MAY/T,D` 7 times (native:
   `arg(3).TaskDef#inputTemplate.MAY/T,D`, 3 times). C5 drops this exit
   (no H3 premise at `taskDefinition`), so it does not change the entry.

This also explains the ablations of §6.6. The T MUST actual alone gives
the FLOW MUST start of step 8, so keeping a FLOW STAR companion (A4)
does not remove it. A5 replaces exactly this C2 row (a FLOW STAR start
for a MUST actual at an abstract entry), so A5 removes both the loop
cost (§6.5) and the depth cost (this section); but A5 costs +49% rows
without M1 (§6.6). F1 removes only the loop cost.

So the remaining cost has the same origin as the cost of M1 alone
(§6.5): M1 lets NORMAL MUST facts into blocks and callees, where CURRENT
kept them out. F1 removed the loop part (the FLOW MUST premises inside
`replace` now take the companion pieces). The part that remains is the
**depth** of the backward exits: a MUST premise has end-exact edges, so a
backward run cannot find out which field of a MUST premise the method
reads. The run-4 exits stay at the depth of the MUST start, the run-5
entries stay one field shallower than native, and a shallower entry
admits more DEMAND actuals. Native deepens because its premises at the
same sites are STAR.

**The chain with H1 (the landing set)** (gate queues 39 and 40, build
`c9e4fdeeb`, the landing-set flags: `h1share/conductor-mpf1hs-r5` with
hand-off dumps, `-r7-ot` with owner time and the `replace` owner trace as
in `f1prof/conductor-*-r7-ot`, `-r5-gti` with the owner trace of
`getTaskInput` and `getTaskInputV2`). VERIFIED:

| Step | native | landing set | M1 + F1 |
| --- | ---: | ---: | ---: |
| Covered TAINT edges that H1 removes at H4 / H5 (`BIDI_PROTO_SUBSUME`) | H1 alone: 170 / 140-143 | 337-338 / 533-537 | - |
| Mapper entry at H4 (step 4) | `workflowTask.inputParameters.MAY/T` | `workflowTask.MAY/T` | `workflowTask.MAY/T` |
| `getTaskInputV2` T starts, run 5 (step 3) | 26 MUST | 26 MUST N, 26 STAR D, 2 MUST D | as the landing set |
| `getTaskInputV2` root T edges at the run-5 hand-off (kept by compaction) | 4 (4) | 8 (5) | 10 (6) |
| `getTaskInputV2` H5 rows with a STAR DEMAND premise | 0 | 6 | 30 |
| `replace` H5 root rows, context `[{}]` / `HashMap` (step 2) | 8 / 132 | 33 / 45 | 82 / 164 |
| `replace` run-6 starts, root / block, context `[{}]` | 809 / 89,739 | 1,276 / 136,478 | 1,452 / 163,877 |
| `replace` run-6 EXACT T DEMAND starts | 4,281 | 5,116 | 10,801 |
| `replace` run-6 owner time, both contexts (step 1) | 383 s | 567 s | 661 s |

(Run-6 mean load: 8.5, 8.1 and 7.5.) Steps 1, 3 and 4 are the same with
H1; step 2 has a smaller volume. H1 removes covered TAINT edges at each
hand-off, and M1 + F1 makes 2 to 5 times as many of them as H1 alone (H4
337 against 170, H5 537 against 140, H7 553 to 756 against 155). With H1
the run-5 store of `getTaskInputV2` keeps one STAR DEMAND edge instead
of two, and `replace` gets 33 root DEMAND rows in the context `[{}]`
instead of 82. This removes about one third of the extra `replace` work
of M1 + F1 in run 6 (+184 s instead of +278 s over native). The rest is
the depth cost of steps 4 to 9, which H1 does not change. Which H4
removal removes which run-5 edge is not traced: the effect goes through
the run-5 summaries of the callees (INFERENCE for the link per edge; the
counts are VERIFIED). That the same removals keep M1 + F1 + H1 below the
memory limit in run 8 (H1 removes 462 to 865 edges at each of H6 to H9)
is INFERENCE.

**Intervention test: ablation A5c** (gate queue 35, `a5c/conductor-mpf1a5c-r7`,
build `c9e4fdeeb` on `proto/mpf1-diag-20261127`, flag
`concreteMustFlowStar`). A5c is A5 restricted to a concrete-mark actual:
a concrete MUST actual at an abstract ANY entry gives the FLOW STAR
start, and a FLOW MUST actual keeps the FLOW MUST start. One launch, M1 +
F1 + A5c, Conductor to run 7, run-1 control 25.3 s:

| | native | M1 + F1 | M1 + F1 + A5c |
| --- | ---: | ---: | ---: |
| MUST offers of the mapper to `getWorkflowTask`, run 3 | 0 | 4 | 0 |
| shallow answers `this.workflowTask.MAY/T,D`, run 4 | 0 | 8 | 0 |
| H3 | 17,454-17,470 | 20,668-20,757 | 19,692 |
| H4 | 29,918-29,920 | 31,813-33,351 | **44,875** |
| H5 | 25,172-25,236 | 33,273-34,064 | 32,104 |
| Run 4 (mean load in the run) | 1m 56s-1m 57s (10.7) | 1m 27s (12.3-14.0) | **3m 41s** (11.8) |
| Run 6 (mean load in the run) | 6m 24s (7.5) | 9m 56s-10m 21s (8.5-9.0); no end in 12m 19s (14.3) | no end in 11m 37s (13.9) |

(Native: `gate/conductor-native-1`, `f1prof/conductor-native-r7`. M1 + F1
rows: `f1/conductor-mpf1-1`, `-2`, `f1prof/conductor-mpf1-r7`, `-r7-ot`;
M1 + F1 run times: the launches without the `replace` owner trace,
`mpf1-1` and `mpf1-r7`, and for the loaded run 6 `mpf1-2`. The A5c
launch has a small owner trace of `getWorkflowTask`. The load is the
mean 1-minute load average in the run.)

A5c removes the cause at the traced site: the mapper has no MUST fact at
`workflowTask`, and the getter answers only below `inputParameters`
(VERIFIED, owner trace). But the FLOW STAR premises that replace the FLOW
MUST premises keep the path and make more rows (H4 +35% to +41% against
M1 + F1), and run 4 takes 2.5 times as long at a similar load. Run 6
does not separate the arms: A5c ran it at a mean load of 13.9 and did
not end it in 11m 37s, and M1 + F1 at a load of 14.3 did not end it in
12m 19s. This is the trade-off of A5 (§6.6) again. A FLOW
MUST premise is the compact form (one relation for the whole subtree);
its price is the shallow backward answer. A FLOW STAR premise is the
precise form; its price is one row for each path. Neither start form
removes the cost. A5c is rejected.

Other alternatives for the depth cost:

| Alternative | Result | Status |
| --- | --- | --- |
| A5c (above) | worse than M1 + F1 | VERIFIED, rejected |
| A must-premise that keeps the path (a precise MUST record) | changes the end-exact law of ap.md §6.5 and every MUST record; a new MUST form | not built (more MUST machinery) |
| Drop a backward exit at the path of its own NORMAL MUST premise | the next run loses the entry of that route when no deeper answer exists (serve every route) | rejected by the design rules |
| Cut the exit depth by a number | a numeric cut | rejected by the design rules |

H6 and H7 are 14% to 38% smaller with M1 + F1 (§6.7). Which owners make
that difference is not measured (§10).

### 6.9 Conductor with a 3,000 s timeout (gate queues 33, 36 and 37)

Native Conductor never ends in 1,080 s (§6.7), so the wall time at the
1,080 s timeout is equal by construction. These launches give each arm
3,000 s of analysis time, one launch at a time under the project lock.
Build `8c70ee97e` (`wt-v5`). Arms: native (2 launches), the landing set
M1 + F1 + H1 (3 launches) and M1 + F1 without H1 (1 launch). Times are
engine times (`BIDI_RUN_END`); the number in brackets is the sum of the
engine times of runs 1 to N in seconds (the hand-off time between runs
is not counted). Rows are `BIDI_HANDOFF_COMPACTION rows=`. Heap after
GC is from the GC log (G1 Young and Full pauses only). The memory
manager (`MemoryManager.kt`) acts when the heap after a GC is above 90%
of the 8 GB heap: it clears the soft references of the engine caches
and asks for a Full GC; when the heap stays above 90% it stops the
analysis (OOM). The load is the 1-minute load average, sampled each
second by the launcher; it includes the analyzer's own threads.
VERIFIED (`f1long/`, `gate-queue33.log`, `gate-queue36.log`,
`gate-queue37.log`, `scripts/longtable.py`, `scripts/gcruns.py`).

| Run | native 1 | native 2 | landing set 1 | landing set 2 | landing set 3 | M1 + F1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 25.3 s (load control) | 28.7 s (load control) | 23.1 s (load control) | 25.2 s (load control) | 24.6 s (load control) | 25.6 s (load control) |
| 2 | 50.8 s (76) | 55.5 s (84) | 46.3 s (69) | 50.1 s (75) | 49.6 s (74) | 50.5 s (76) |
| 3 | 10.1 s (86) | 11.6 s (96) | 14.0 s (83) | 15.0 s (90) | 15.3 s (89) | 14.5 s (91) |
| 4 | 2m 8s (214) | 2m 14s (230) | 1m 20s (164) | 1m 35s (185) | 1m 24s (173) | 1m 32s (182) |
| 5 | 9.5 s (224) | 10.4 s (241) | 20.8 s (185) | 24.7 s (210) | 20.1 s (194) | 20.5 s (203) |
| 6 | 7m 9s (653) | 7m 26s (687) | 7m 56s (661) | 9m 21s (770) | 9m 26s (760) | 11m 17s (880) |
| 7 | 1m 16s (728) | 1m 10s (757) | 41.1 s (702) | 46.0 s (816) | 40.9 s (801) | 48.8 s (929) |
| 8 | **no end in 37m 0s** | **no end in 36m 20s** | 29m 43s (2,485) | 32m 15s (2,751) | **no end in 35m 43s** | **OOM after 24m 56s** |
| 9 | - | - | 1m 59s (2,604) | 2m 21s (2,892) | - | - |
| 10 | - | - | **no end in 5m 38s** | **no end in 49.6 s** | - | - |
| End | TIMEOUT in run 8 | TIMEOUT in run 8 | TIMEOUT in run 10 | TIMEOUT in run 10 | TIMEOUT in run 8 | OOM in run 8 |
| Confirmed / provisional | 7 / 0 | 7 / 0 | 7 / 0 | 7 / 0 | 7 / 0 | 7 / 0 |
| SARIF against `gate/conductor-native-1` | byte-identical | byte-identical | same results and flows | same results and flows | same results and flows | same results and flows |
| Wall | 3,055 s | 3,058 s | 3,049 s | 3,053 s | 3,055 s | 2,536 s |
| Peak RSS | 9.54 GB | 9.48 GB | 9.48 GB | 9.59 GB | 9.40 GB | 9.64 GB |
| Run 8: max heap after a Young or Full GC (8 GB heap) | 7.01 GB, 0 Full GC | 6.13 GB, 0 Full GC | 7.20 GB, 1 Full GC | 7.21 GB, 1 Full GC | 7.21 GB, 1 Full GC | 7.22 GB, 4 Full GC |
| Run 8: heap above 90% after a GC (memory-manager events) | 0 | 0 | 1 (soft references cleared: 6,752) | 1 (soft references cleared: 6,524) | 1 (soft references cleared: 6,750) | 6 (soft references cleared: 493) |
| Run 8: mean 1-minute load (20 cores) | 11.0 (max 17) | 15.5 (max 63) | 9.5 (max 13) | 10.4 (max 16) | 21.0 (max 70) | 10.3 (max 16) |

| Hand-off | native 1 | native 2 | landing set 1 | landing set 2 | landing set 3 | M1 + F1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| H3 | 17,511 | 17,511 | 20,623 | 20,417 | 20,596 | 20,691 |
| H4 | 29,921 | 29,909 | 31,605 | 30,938 | 31,100 | 32,602 |
| H5 | 25,063 | 25,087 | 32,373 | 31,411 | 31,579 | 33,212 |
| H6 | 149,480 | 149,950 | 118,234 | 121,035 | 119,806 | 128,705 |
| H7 | 85,043 | 86,521 | 50,373 | 51,418 | 50,344 | 55,614 |
| H8 | - | - | 309,915 | 311,727 | - | - |
| H9 | - | - | 100,999 | 101,351 | - | - |

- **Where run 8 ends.** Native ends run 8 in 0 of 2 launches, the landing
  set in 2 of 3. Landing sets 1 and 2 end run 8 in 29m 43s and 32m 15s,
  end run 9 in about 2 minutes, and stop in run 10. Run 8 starts from H7,
  which is 40% to 42% smaller with the landing set.
- **Load in run 8.** Native 1, landing sets 1 and 2, and M1 + F1 ran run
  8 at a mean load of 9.5 to 11.0. Native 2 had a load spike from 3 to 9
  minutes into run 8 (mean 52 for 3 minutes), then a load of 10 to 12 for
  27 minutes; it did not end run 8 in 36m 20s. Landing set 3 ran at a
  load of 8 to 10 for the first 21 minutes of run 8, then at 18 to 57 to
  the timeout, before the time at which landing sets 1 and 2 ended run 8.
  That this spike stopped landing set 3 is INFERENCE.
- **Memory.** No landing-set launch runs out of memory (3 of 3). In every
  launch of every arm the heap goes above 90% twice in run 2, and the
  memory manager clears about 84,700 soft references. In run 8 each
  landing-set launch goes above 90% once more, 20 to 22 minutes into the
  run: the manager clears 6,524 to 6,752 soft references, and the heap
  after the Full GC is 7.20 to 7.21 GB. Native does not go above 90% in
  37 minutes of run 8 (at most 7.01 GB after a GC). Peak RSS is 9.40 to
  9.59 GB against 9.48 to 9.54 GB.
- **M1 + F1 without H1 runs out of memory in run 8** (one launch, load
  10.3). About 25 minutes into run 8 the heap goes above 90% with only
  493 soft references left to clear; it goes above 90% 5 more times in
  11 seconds, and the memory manager stops the analysis. Its H6 and H7
  are 6% to 11% larger than in the landing set, and its run 6 takes 11m
  17s. Why H1 makes this difference is not traced (§10).
- **Results.** 7 confirmed, 0 provisional in every launch. The SARIF of
  each landing-set launch and of M1 + F1 has the same results and the same
  results with code flows as native.
- **Before run 8 the landing set is slower.** Run 6 takes 7m 56s to 9m
  26s, against 7m 9s and 7m 26s here and 6m 24s in the quiet native
  launches of §6.7. Paired by the mean load in run 6: landing set 1 (load
  8.6) against the quiet native (7.5) is +24%; landing sets 2 and 3 (10.7
  and 10.3) are +26% to +32% against native 1 and 2 (11.9), and +46% to
  +47% against the quiet native. So the run-6 price is +24% to +47%, and
  +24% to +32% for the pairs with the nearest load. The sum of the engine
  times to the end of run 7 is 702 s to 816 s against 728 s and 757 s
  here (655 s and 659 s in the quiet native launches of §6.7). Runs 4 and
  7 are faster, runs 3, 5 and 6 slower.

### 6.10 Root cause of the Stirling-PDF fast-form time, and rule H2 (gate queues 39 to 51)

**Status of H2: POSTPONED (28 November, user decision)** for
simplicity. H2 has no large time effect: it removes the costly sub-form
of the landing set, and without M1 a covered result gives no new start,
so H2 alone has no cost to remove (§11). The root cause below stays
valid.

The landing set gives the fast form in every Stirling-PDF launch (9 of 9
launches to run 11). But the fast form has two sub-forms, and one of them
takes 6 to 7 s more in runs 6 to 11. This section gives the cause and
its source (an identity-hash order), an intervention test, and rule H2
with its prototype, gate and proof. VERIFIED, except where marked.

**The two sub-forms.** The launches with a quiet run-1 control (23.3 s
to 24.9 s) that run to run 11:

| Launches | Sub-form | H5 | H6 | Runs 6 to 11 | `decodeMimeHeader`, runs 6 to 11 |
| --- | --- | ---: | ---: | ---: | ---: |
| native fast 1, 2 | - | 1,196 to 1,204 | 1,297 | 39.5 s, 39.7 s | not measured |
| landing set d2, d4, mpf1hs-4 | cheap | 1,099 to 1,111 | 1,204 | 39.7 s to 40.4 s | 36.5 s, 37.4 s (d4, d2) |
| landing set d1, d3, mpf1hs-2, mpf1hs-5 | costly | 1,119 to 1,130 | 1,208 | 46.0 s to 47.2 s | 43.4 s (d1, d3) |

- The cheap sub-form takes the native fast time. The costly sub-form
  takes 6.0 to 6.9 s more in `EmlProcessingUtils#decodeMimeHeader`, and
  this is the full difference in runs 6 to 11 (owner time,
  `BIDI_OWNER_TIME`). Per run the owner takes 0.7 to 1.2 s more (d1 against d2).
- Run 5 is the first run that differs. H3 and H4 are equal in d1 and d2
  (hand-off dumps, 1,560 and 4,826 rows). H5 of d1 has 37 rows more and 1
  row less than d2: `decodeMimeHeader` +19 (FLOW block rows with the
  premises `arg(0).String#bytes.*/FLOW` and `var(21).String#bytes.*/FLOW`,
  and xss rows with `String#bytes.MAY` premises),
  `processEmailHtmlBody` +14, `EmlParser#safeMimeDecode` +4.
- 8 of 20 landing-set launches have the costly sub-form: 5 of the 9 that
  run to run 11, and 3 of the 11 traced launches that stop after run 5 or
  run 7 (`t1` to `t5`, `a1` to `a4`, `r1`, `r2`).

**The chain** (owner traces of run 5 with the events C2, OFFER, START,
PUB and the reply events REPLY_SAVED, REPLY_VIEW, REPLY_CURRENT):

1. **Program shape.** `EmlProcessingUtils#appendAttachmentsSection` has a
   loop over the attachments. The loop body calls
   `escapeHtml(EmlParser.safeMimeDecode(attachment.getFilename()))`, and
   `safeMimeDecode` calls `decodeMimeHeader`. In run 5 the loop blocks
   B2@24 and B2@74 have the NORMAL premise
   `var(14).…EmailAttachment#filename.MUST/xss` (M1 lets NORMAL MUST
   facts into blocks and callees, §6.5).
2. **Two saved records answer one call.** At the call
   `attachment.getFilename()`, the replay of the saved forward records of
   `getFilename` gives the caller two results for the actual
   `<this>.filename.MUST/xss`:
   - R_s: `<this>.filename.*/FLOW -> {ret.*/FLOW}` gives `{ret.MUST/xss},N`.
   - R_d, a FLOW MUST record:
     `<this>.filename.MUST/FLOW -> {ret.[].MUST | ret.Matcher#group.MUST | ret.Matcher#input.MUST | ret.String#bytes.MUST}/FLOW`
     (in r2 also `ret.Matcher#pattern.MUST`) gives the same leaves with
     the xss mark.

   The result of R_s covers each leaf of the result of R_d: an
   `[any-taint]` fact subsumes the `[any-taint]` facts strictly below its
   path that its exclusion admits (ap.md §8.1, `subsumes` in
   `ap/Reference.kt`). So the result of R_d is redundant.
3. **A statement keeps the first arrival.** A statement sends only the
   fresh part of a new fact to its successors
   (`BlockRunState.admitOutputs`, `edges.addAll`). It never withdraws a
   fact that it sent before. If the result of R_s arrives first, the
   result of R_d is not fresh and stops. If the result of R_d arrives
   first, it goes on to the successors, and the later result of R_s does
   not take it back from them. VERIFIED (code).
4. **The replay order and its source.** R_s and R_d are at the same node
   `<this>.filename` of the entry trie of `getFilename`. A trie node keeps
   its records in insertion order (`store/PathTrie.kt`, `LinkedHashSet`),
   and `replayPersistedSummaries` (`engine/PersistedSummaryReplay.kt`)
   resumes the caller once per record in that order. In r1 (cheap) the
   order is R_s, R_d at both call sites; in r2 (costly) it is R_d, R_s.
   The insertion order comes from one map:
   - After each persist, `rebuildIndexes` (`store/RecordStore.kt`) clears
     the entry trie and adds the records again in the iteration order of
     `rows.all()` of the method's `FlowBackedSummaries`
     (`store/FlowBackedSummaries.kt`). `all()` iterates `groups`, an
     `IdentityHashMap<PremiseKey, ConclusionGroup>`. VERIFIED (code).
   - An `IdentityHashMap` iterates in the slot order of its table. The
     slot of a key is `((h << 1) - (h << 8)) & (length - 1)`, with
     `h = System.identityHashCode(key)`, and a taken slot moves the key
     to the next free slot. VERIFIED (JDK code).
   - The identity hash of an object is set when it is first asked for.
     HotSpot takes it from a thread-local random generator, so it
     changes from launch to launch. INFERENCE for the generator (JVM
     code, not traced); VERIFIED that it changes: 4 launches, 8 different
     hashes (table below).

   Gate queue 46 (`stirling-ls/Stirling-PDF-mpf1hs-o1` to `-o4`, landing
   set to run 5 with the owner trace `RECORD_INDEX` and `OFFER`;
   `RECORD_INDEX` prints, at each persist, the identity hash of each
   premise key of `getFilename`; the table of `groups` has length 128 for
   its 26 keys):

   | Launch | First record | Identity hash R_d / R_s | Slot R_d / R_s | Deep offers to `safeMimeDecode` | H5 |
   | --- | --- | --- | --- | ---: | ---: |
   | o1 | R_d | 1,451,076,014 / 1,939,962,545 | 92 / 98 | 2 | 1,118 |
   | o2 | R_s | 796,843,623 / 198,143,504 | 78 / 32 | 0 | 1,111 |
   | o3 | R_d | 1,820,991,509 / 1,563,724,062 | 42 / 60 | 2 | 1,119 |
   | o4 | R_s | 585,968,416 / 135,671,829 | 64 / 42 | 0 | 1,111 |

   The lower slot replays first in 4 of 4 launches, and the order gives
   the sub-form in 4 of 4. The order of all 26 keys follows the slots
   (with the moves of taken slots), and it is the same at persists 3, 4
   and 5 of one launch. VERIFIED. So the costly sub-form comes when the
   identity hash of the MUST premise key falls in a lower slot than that
   of the STAR premise key: a launch-random choice with no program cause.
   (o2 and o4 have H5 = 1,111 and not 1,099: in them the deep record of
   `getHtmlBody` has the lower slot, step 7.)

   Two consequences. The owner trace allocates objects on the analyzer
   threads, which moves the identity hashes, so a traced launch can give
   another sub-form than the same launch without the trace (INFERENCE:
   the H2 v1 launches s1 and s2 with the trace had H5 = 1,115, and d1 and
   d2 without it had 1,103). And a fixed record order (`mustLast`, below)
   is not the same as removing the dependence: any other pair of records
   whose results cover each other can have either slot order.
5. **The extra start.** With R_d first, the call `safeMimeDecode(...)`
   gets a second actual `{arg(0).String#bytes.MUST/xss},N` (3 of 3
   costly traced launches; 0 of 8 cheap ones). M1 starts it as itself,
   because it fits the cap below the concrete ANY entry (§3.1). F1 gives
   it the FLOW companion `arg(0).String#bytes.*/FLOW` (§3.8).
   `safeMimeDecode` gives the same actual to `decodeMimeHeader`, so
   `decodeMimeHeader` gets the root start `arg(0).String#bytes.MUST/xss`
   and its block starts. In run 5 the traced owners have 13,979 events
   in t5 (costly) that t1 (cheap) does not have (25,822 against 12,074
   events in all).
6. **The cost.** The extra starts give the extra H5 rows (+19
   `decodeMimeHeader`, +4 `safeMimeDecode`) and 4 more H6 rows. Each
   later run analyzes `decodeMimeHeader` again from these rows: +6.0 to
   +6.9 s in runs 6 to 11.
7. **A second site without a cost.** The same replay order decides the
   call `processEmailHtmlBody(content.getHtmlBody(), …)` in
   `generateEnhancedEmailHtml`. With the deep record first, the callee
   gets `{arg(0).CharSequence#content.MUST/xss | arg(0).String#bytes.MUST/xss},N`,
   and H5 has 12 more rows (the launches with H5 = 1,111 against 1,099). Runs 6 and 7
   take the same time (run 6: 8.06 s and 8.17 s in t1 and t2, 8.20 s and
   8.24 s in t3 and t4).

Native has no sub-form at this site: without M1 the loop block has no
NORMAL MUST premise, so the chain does not start. INFERENCE (native is
not traced at this site; the native fast launches take 39.5 s and 39.7 s
in runs 6 to 11).

**Intervention test: ablation of the replay order** (gate queue 45, flag
`ablateReplayOrder` on `proto/mpf1-diag-20261127`, `6613d7e5b`). The flag
sorts the entry records of one added leaf before the replay: `mustLast`
replays the records with an ANY_TAINT premise last, `mustFirst` first.
The sort is stable, so the store order stays inside each group. Landing
set, launches to run 7, interleaved, load 12.4 to 18.1:

| Arm | Launches | Deep offer to `safeMimeDecode` / `processEmailHtmlBody` | H5 | H6 | H7 | Run 6 | Run 7 |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| `mustLast` | 3 | 0 / 0 in 3 of 3 | 1,099 | 1,204 | 839 | 6.6 s to 6.7 s | 1.4 s |
| `mustFirst` | 3 | 2 / 1 in 3 of 3 | 1,130 to 1,131 | 1,208 | 870 to 871 | 7.8 s to 8.0 s | 2.1 s to 2.3 s |

The replay order alone decides the sub-form: `mustLast` gives the cheap
sub-form and `mustFirst` the costly sub-form in 3 of 3 launches each.
VERIFIED.

**Is the cheap sub-form valid? Is it an optimization?** The result of
R_d is redundant at the return site, because the result of R_s covers
it. The cheap sub-form is the analyzer's own output in the launches where
R_s replays first. The results and the route census are equal in both
sub-forms (§6.7: mpf1hs launches 1 and 2 are costly, launch 3 is cheap;
126 routes equal). So the costly sub-form is a gap in the normal form of
one replay: a covered value survives because it arrives first. This is
the class of §4, in a forward run and at a call return instead of a
summary store. The optimization is to give the cheap sub-form in every
launch: rule H2.

**Rule H2: one replay of saved records is one batch.** Native prototype
on `proto/mpf1-diag-20261127`, flag `protoReplayBatch`. The gated form
is v3 (`01add0221`).

- CURRENT: the replay of the saved records for one offer resumes the
  caller once per record and view, in the trie order (step 4). A
  statement sends only the fresh part of a fact and never takes back a
  sent fact. So a covered result that arrives before its cover goes on.
- NEW: the replay collects the results of all its records and views for
  one offer and then resumes the caller once (`flushReplayBatch`).
  Before that, it groups the TAINT and FLOW results by lane: the caller
  premise and the identity candidate, the keys with which
  `resumeCallees` writes a result. The plain results and the results
  with a pending demotion are two separate groups. The results of a lane
  arrive, in one launch-independent order, at one scratch statement
  store (`ConclusionGroup`, the store law of a statement in a restricted
  run). A result with no fresh part in that store goes. The order is
  general first: the shallowest leaf, then the wider tail (ANY,
  ANY_TAINT, STAR, EXACT), then more leaves, then the canonical key of
  the result (`replayOrderKey`). REACH results pass unchanged. H2 never
  cuts or merges a result.
- What it is: NEW is CURRENT with one fixed arrival order for the
  results of one replay. It removes only a result that the statement
  store of the call also finds not fresh when its cover arrives first.
  So it is the cheap sub-form, made independent of the identity hashes.

**Prototype history.** Each form was measured; the lesson of each form
is the reason for the next one.

| Form | Commit | Law | Result |
| --- | --- | --- | --- |
| v1 | `21be721ae` | TAINT lanes only, with the lane law of H1 (`subsumeTaintLane`); FLOW results pass | Not enough. The deep TAINT offer to `safeMimeDecode` goes (0 in 4 of 4 launches), but the deep FLOW offer `arg(0).String#bytes.MUST/FLOW` stays, and M1 + F1 start it: H5 = 1,103 (d1, d2) and 1,115 (s1, s2, with the owner trace) against 1,099. The covered result has a FLOW half, and the statement store keeps both kinds. |
| v2 | `4d5a4d2c3` | `ConclusionGroup` per lane for TAINT and FLOW; a result goes when a store with all other current results of its lane has no fresh part for it | The cheap sub-form in 5 of 5 launches, also when the store order is forced to the costly one (queue 48). But the cost is quadratic in the lane size: OWASP run 3 spends 1,485 ms in the law (43,148 results in 3,872 lanes), and runs 2 to 7 spend 1.6 s to 1.9 s. |
| v3 | `01add0221` | one scratch `ConclusionGroup` per lane; the results arrive in the general-first order | The same removals as v2 where both forms ran on the same input (Stirling-PDF run 3: 12,451 against 12,453 removed results), and linear cost: 0.2 s in all runs of OWASP, 0.65 s in all runs of Stirling-PDF. |

**Execution site and volume.** `flushReplayBatch`
(`engine/RunMethodCallServices.kt`) runs once per original offer in a
restricted run, after `replayPersistedSummaries`. The law runs only on
lanes with two or more results. Sums over all runs (v3, landing set +
H2, except where marked):

| Project | Launch | Batches | Lanes with 2 or more results | Results in these lanes | Removed results | Time in the law |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Stirling-PDF | lsh2-2 | 237,468 | 30,960 | 84,417 | 42,507 | 649 ms |
| Stirling-PDF | lsh2-1 (v2) | 237,434 | 30,880 | 84,278 | 42,514 | 1,976 ms |
| OWASP | h2v3-1 (H2 alone) | 27,368 | 7,635 | 57,545 | 9,070 | 202 ms |
| OWASP | lsh2-1 (v2) | 26,264 | 7,240 | 54,205 | 6,603 | 1,627 ms |
| Conductor | lsh2-1, runs 1 to 7 | 1,323,100 | 411,918 | 2,015,787 | 1,078,235 | 8.2 s (run 6: 4.0 s) |

Run 3 of Stirling-PDF has the most work: 12,473 lanes and 12,451
removed results in 0.28 s to 0.35 s (3 launches). Conductor has the
largest volume: in run 6, 528,735 removed results in 207,238 lanes in
4.0 s of a run of 8m 31s (0.8%); in runs 1 to 7, 8.2 s of 732 s (1.1%). Per run, H2 removes
2,759 to 4,871 results in runs 4 to 11. These are results that CURRENT
sends to a statement that then keeps only their fresh parts, or that
CURRENT stops at the statement when their cover arrives first.

**Intervention test: H2 against the forced costly order** (gate queue 48
for v2, queue 50 for v3; landing set + H2 to run 7; the flag
`ablateReplayOrder` sorts the store order before the replay, and the
owner trace counts the deep offers of run 5):

| Form | Store order | Launches | Deep offers to `safeMimeDecode` (xss / FLOW) / `processEmailHtmlBody` | H5 | H6 | H7 | Run 6 |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| landing set (queue 45) | `mustFirst` | 3 | 2 / - / 1 in 3 of 3 | 1,130 to 1,131 | 1,208 | 870 to 871 | 7.8 s to 8.0 s |
| landing set (queue 45) | `mustLast` | 3 | 0 / - / 0 in 3 of 3 | 1,099 | 1,204 | 839 | 6.6 s to 6.7 s |
| H2 v2 | `mustFirst` | 2 | 0 / 0 / 0 | 1,099 | 1,204 | 839 | 6.6 s, 6.7 s |
| H2 v2 | natural | 2 | 0 / 0 / 0 | 1,099 | 1,204 | 839 | 6.6 s, 6.8 s |
| H2 v2 | `mustLast` | 1 | 0 / 0 / 0 | 1,099 | 1,204 | 839 | 6.7 s |
| H2 v3 | `mustFirst` | 2 | 0 / 0 / 0 | 1,099 | 1,204 | 839 | 6.8 s, 6.7 s |

With H2, the store order has no effect: the forced costly order gives
the cheap sub-form in every launch. VERIFIED.

**Lean model** (`spec/lean/ApSpec/ReplayBatch.lean`, constructive: only
`propext` and `Quot.sound`). A coordinate is covered by another one
through a reflexive and transitive relation `cov`. A replay is a list of
rows (one per record, in the store order). The statement keeps the
coordinates that it has sent and sends a new one only when no sent one
covers it (`sent`, `after`; the CURRENT store law). The theorems hold for
every normal form that keeps only coordinates of the replay and covers
each of them (section `Normal`), so for v3 (`keepF`, `normalizeF`,
theorems `h2_*`) and for v2 (`normalizeW`):

1. H2 is CURRENT with the normal form first: the batch sends exactly what
   CURRENT sends when the normal form arrives before all results of the
   replay (`batch_eq_cover_first`, `h2_eq_cover_first`).
2. No new result (`batch_sub`, `h2_sub`).
3. No lost coverage in any store order: after the replay, the sent
   coordinates of H2 and of CURRENT cover each other
   (`batch_equiv_current`, `h2_equiv_current`).
4. Order independence up to coverage: two replays with the same results
   in any order end with sent coordinates that cover each other
   (`batch_perm_equiv`, `h2_perm_equiv`).
5. v2 needs one pass (`normalizeW_fixpoint`).
6. Vectors (`decide`): the `getFilename` lane. CURRENT sends the 4 deep
   results when R_d replays first and only the cover when R_s replays
   first. v3 with the general-first order and v2 send only the cover in
   both store orders. v3 without the order is CURRENT again, so the
   order is part of the rule. The `getHtmlBody` lane and a result that
   the cover does not cover (it stays).

The model differences are D15 to D18 in §8.

**Trivial alternatives.**

1. A fixed store order (`mustLast`). It gives the cheap sub-form here
   only because the cover has a STAR premise and the covered record has
   an ANY_TAINT premise. A cover can have any premise tail. Rejected as a
   rule; it stays an ablation.
2. A deterministic map for `groups` (a `LinkedHashMap`). Then the trie
   order is the insertion order of the premise keys, which is the order
   in which the forward run of the method first writes each premise.
   That order comes from the worklist of a multi-threaded run, so the
   dependence moves but stays; and the cover can still be inserted after
   the covered record. It also changes a store that every run uses.
   Not chosen. It can be a later cleanup next to H2, not a fix.
3. Withdraw a sent fact when its cover arrives. The engine has no
   withdrawal; the worklist is monotone. Rejected.
4. M1 does not start a MUST actual that a start of the same callee
   covers. This is order-dependent too: the covering start can arrive
   later. Rejected.
5. v2, the order-free form. The same removals, but quadratic in the lane
   size (OWASP: 1.6 s to 1.9 s in the law against 0.2 s). Rejected for
   v3.

**Reviewer attack (self).**

- H2 removes a result that a later statement would use with a deeper
  path. It cannot lose a route: the cover is at the same statement, in
  the same lane, and covers the removed result (theorem 3). The route
  census agrees: equal routes on Stirling-PDF and OWASP with the
  landing set, and on OWASP with H2 alone (§11 rows).
- The general-first order is a choice, not a normal form: with union
  coverage, another order can keep another subset. True, and theorem 4
  bounds it: every order keeps a set that covers the same results. The
  order is launch-independent, so one launch and the next keep the same
  subset (up to D17).
- H2 changes which actual M1 and F1 start. Yes: that is the purpose. The
  start set equals the CURRENT start set of a launch in which the cover
  replays first (theorem 1), so it is a CURRENT form, not a new one.
- H2 normalizes one replay only. Current-run replies (`REPLY_CURRENT`)
  arrive one at a time and are not in a batch, so an order between a
  saved and a current result stays. The Stirling-PDF case uses saved
  records only (r1, r2). OWASP keeps order-dependent cycle forms with H2
  alone (below), so other order sources exist; H2 does not claim them.
- H2 alone on OWASP (no landing set). OWASP H5 has 108, 108 and 79 rows
  in 3 launches with H2 alone; native has 53, 53, 79 and 82 in this
  campaign (and 108 in older launches, §11). The OWASP cycle is a union
  of order-dependent groups of test cases: a fixed core (6 test cases,
  46 rows), the groups {01117, 01985} and {01446, 01474}, which each
  join in some launches, and 01988 with 7 or 12 rows. Every one of the 108 H5 rows of the H2 launch
  `h2diag/OWASP-h2v3-d` is a row of a native launch (`OWASP-native-d`
  or `OWASP-native-t`). VERIFIED. So H2 alone moves OWASP between its
  native forms and adds no cycle row. With the landing set the cycle is
  gone with and without H2 (H5 = 18, H6 = 31, H7 = 0).

**Gate of H2** (gate queues 49 and 50; no owner trace; the reference of
the arm lsh2 = landing set + H2 is the landing set `f1/*-mpf1hs-*`, the
reference of the arm h2 = H2 alone is native `gate/*-native-1`). Queue 49
ran its first four launches with v2 (`4d5a4d2c3`); every later launch
of queues 49 and 50 ran v3 (`01add0221`), marked v2 or v3 below.

Stirling-PDF, landing set + H2, to run 11 (quiet run-1 control 23.3 s to
24.2 s in every launch):

| Launch | Form | Wall | Peak RSS | H5 | Runs 6 to 11 | All runs | Results | SARIF against the landing set | Routes |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| lsh2-1 | v2 | 158 s | 9.48 GB | 1,099 | 40.1 s | 89.2 s | 32 / 2 | byte-identical | 126 = 126 |
| lsh2-2 | v3 | 158 s | 9.37 GB | 1,099 | 40.6 s | 90.5 s | 32 / 2 | byte-identical | 126 = 126 |
| lsh2-3 | v3 | 155 s | 9.47 GB | 1,099 | 39.5 s | 88.1 s | 32 / 2 | byte-identical | 126 = 126 |
| lsh2-4 | v3 | 155 s | 9.54 GB | 1,099 | 40.4 s | 89.5 s | 32 / 2 | byte-identical | 126 = 126 |
| lsh2-5 | v3 | 156 s | 9.44 GB | 1,099 | 41.1 s | 89.6 s | 32 / 2 | byte-identical | 126 = 126 |
| landing set, cheap (mpf1hs-4, d2, d4) | - | 154 s to 159 s | 9.36 to 9.52 GB | 1,099 to 1,111 | 39.7 s to 40.4 s | 88.2 s to 89.8 s | 32 / 2 | - | 126 |
| landing set, costly (mpf1hs-2, -5) | - | 166 s, 167 s | 9.38, 9.54 GB | 1,119, 1,130 | 46.0 s, 47.2 s | 96.3 s, 99.5 s | 32 / 2 | - | 126 |
| native fast (§6.10 table) | - | 154 s, 155 s | | 1,196 to 1,204 | 39.5 s, 39.7 s | | 32 / 0 | | |

(d2 and d4 wrote hand-off dumps; their wall times include the dumps.)
H2 gives the cheap sub-form in 5 of 5 launches to run 11 (and in 7 of 7
launches of v2 and v3 to run 7, intervention test above). Its wall time is the
native fast time (155 s to 158 s against 154 s and 155 s), so the up to
8% price of the Stirling-PDF fast form in D1 goes.

Stirling-PDF, H2 alone, to run 11: 3 launches (h2-1 v2, h2-2 and h2-3
v3). All 3 have the native slow form: TIMEOUT in run 9 or 11 at 1,111 s
to 1,112 s, run 7 11.5 s to 93 s, H6 = 1,298 to 1,300 (the +1 and +3
forms of §4.3). Results 32 / 0, SARIF byte-identical to native-1 (also a
slow launch), routes 126 = 126. Peak RSS 9.42 to 9.69 GB against 9.54
and 9.64 GB in the native slow launches. The rate of the slow form (gate
queues 53 and 54, `h2rate/`, H2 alone and native interleaved, to run 7):

| Arm | Launches | Fast | H5 | H6 | H7 | Run 7 of the slow launches |
| --- | --- | ---: | --- | --- | --- | --- |
| H2 alone (v3) | 5 + 1 traced | 0 | 1,196 in 6 of 6 | 1,298 in 6 of 6 | 943 or 945 | 11.6 s to 25.1 s (traced: 39.1 s) |
| native | 5 + 1 traced | 1 (native-4: run 7 1.4 s, H6 = 1,297) | 1,204 to 1,223 | 1,297 to 1,304 | 939 to 973 | 11.8 s to 1m 54s (traced: 20.5 s) |

With the launches to run 11, H2 alone is fast in 0 of 9 launches and
native in 3 of 10 (Fisher's exact test: p = 0.21). So the gate does not
show a change of the rate, and it does not exclude one. The traces show
why H2 alone keeps the slow form: the decision of §4.2 is at a block
boundary (saved block records), where H2 does not act (§6.11).

OWASP:

| Launch | Form | End | Results | SARIF flows | Routes | Wall | Peak RSS | Runs 2 to 7 (or to 11) | H5 / H6 / H7 |
| --- | --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |
| lsh2-1 | v2 | NO_DEMAND_EDGE, run 7 | 2,633 / 0 | equal to the landing set | 5,330 = 5,330 | 216 s | 9.34 GB | 39.4 s (run 3: 11.5 s, the v2 law) | 18 / 31 / 0 |
| lsh2v3-1 | v3 | NO_DEMAND_EDGE, run 7 | 2,633 / 0 | equal to the landing set | 5,330 = 5,330 | 210 s | 9.29 GB | 37.2 s | 18 / 31 / 0 |
| landing set mpf1hs-2 (quiet) | - | NO_DEMAND_EDGE, run 7 | 2,633 / 0 | - | 5,330 | 215 s | 9.31 GB | 37.3 s | 18 / 31 / 0 |
| h2-1 | v2 | RUN_LIMIT, run 11 | 2,633 / 0 | equal to native | 5,386 ⊇ 5,356 | 217 s | 9.28 GB | 40.6 s (run 3: 11.7 s, the v2 law) | 108 / 228 / 157 |
| h2v3-1 | v3 | RUN_LIMIT, run 11 | 2,633 / 0 | equal to native | 5,356 = 5,356 | 216 s | 9.22 GB | 38.3 s | 79 / 165 / 103 |
| native-1 | - | RUN_LIMIT, run 11 | 2,633 / 0 | - | 5,356 | 215 s | 9.27 GB | 37.7 s | 53 / 109 / 63 |

H2 alone keeps OWASP in its native order-dependent cycle forms (the
reviewer attack above): 4 launches with H2 alone have H5 = 108, 108, 79
and 82, native launches have 53, 53, 79 and 82. The traced pair
`h2diag/OWASP-native-t` and `OWASP-h2v3-t` (same trace, so the same
perturbation) has identical hand-off rows in runs 3, 4 and 5. In h2-1
(v2), the later forward runs serve 30 more sink leaves than native in
the cycle form 108 (routes of runs 7 to 11); no native leaf is lost.

Conductor (1,080 s, v3; the landing-set references are the 3,000 s
launches `f1long/conductor-mpf1hs-*-long`, whose runs 1 to 7 are the
same work; quiet run-1 control in lsh2-1, h2-1, native-1 and
mpf1hs-long):

| Launch | End | Results | SARIF | H4 | H5 | H6 | H7 | Run 4 | Run 6 | Runs 1 to 7 | Heap after GC, run 6 / run 7 | Peak RSS |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| lsh2-1 | TIMEOUT in run 8 | 7 / 0 | byte-identical to the landing set | 31,231 | 31,901 | 124,291 | 53,385 | 1m 18s | 8m 31s | 732 s | 6.02 / 5.50 GB | 9.65 GB |
| lsh2-r7-2 (to run 7, with dumps) | RUN_LIMIT, run 7 | 7 / 0 | byte-identical to lsh2-1 | 31,235 | 31,829 | 122,531 | 50,883 | 1m 18s | 8m 20s | 720 s | 6.05 / 5.21 GB | 9.44 GB |
| lsh2-r7-3 (to run 7, with dumps) | RUN_LIMIT, run 7 | 7 / 0 | byte-identical to lsh2-1 | 31,155 | 31,474 | 118,321 | 50,318 | 1m 16s | 8m 00s | 692 s | 5.99 / 5.48 GB | 9.36 GB |
| landing set (4 launches: 3 long, `h2gate/conductor-ls-r7-d` to run 7) | TIMEOUT in run 8 or 10 (3,000 s); RUN_LIMIT, run 7 | 7 / 0 | - | 30,938 to 31,605 | 31,411 to 32,373 | 118,234 to 121,035 | 50,344 to 51,843 | 1m 18s to 1m 35s | 7m 56s to 9m 26s | 699 s to 816 s | 5.84 to 6.13 / 5.18 to 5.49 GB | 9.31 to 9.59 GB |
| h2-1 | TIMEOUT in run 8 | 7 / 0 | byte-identical to native | 29,955 | 25,158 | 149,979 | 85,583 | 1m 53s | 6m 21s | 646 s | 5.96 / 5.22 GB | 9.47 GB |
| native (native-1 and 2 long launches) | TIMEOUT in run 8 | 7 / 0 | - | 29,909 to 29,921 | 25,063 to 25,236 | 149,480 to 149,950 | 85,043 to 86,521 | 1m 57s to 2m 14s | 6m 24s to 7m 26s | 655 s to 757 s (the long launches had a higher run-1 control) | 5.93 / 5.49 GB (native-1) | 9.48 to 9.73 GB |

- Landing set + H2 against the landing set: results and SARIF equal.
  The rows are in the landing-set spread: lsh2-1 had H6 and H7 3% to 6%
  above the first 3 landing-set launches, but the replicates have
  122,531 and 118,321 (H6) and 50,883 and 50,318 (H7), and a fourth
  landing-set launch has 119,642 and 51,843, so the 7 launches overlap.
  Run 6 is 8m 00s to 8m 31s against 7m 56s to 9m 26s, runs 1 to 7 692 s
  to 732 s against 699 s to 816 s, heap after GC in run 6 5.99 to
  6.05 GB against 5.84 to 6.13 GB. Not worse. H2 removes 1.08 million
  results in runs 1 to 7 and spends 8.2 s in the law (1.1%).
- H2 alone against native: results and SARIF equal, rows in the native
  spread, run 4 1m 53s and run 6 6m 21s against 1m 57s and 6m 24s
  (native-1, the same load), heap after GC equal. Not worse.
- Run 8 is not compared: in 1,080 s each arm stops in run 8.

Suites:

| Suite | landing set + H2 | landing set (reference) | H2 alone | native (reference) |
| --- | --- | --- | --- | --- |
| dataflow module (2,807 tests) | 10 failed | the same 10 | 0 failed | 0 failed |
| cycle fixtures (38 tests) | 7 failed, report entries equal | the same 7 | 0 failed, report entries equal | 0 failed |
| jvm module (474 tests) | 0 failed | 0 failed | 0 failed | 0 failed |
| rule suite (bidirectional) | pass: OK 786, FP 0, FN 0, disabled 22 (the same lists); H2 removed 8 results in 26 lanes | pass (the same) | pass: OK 786, FP 0, FN 0, disabled 22 (the same lists) | pass |

**WI classification of H2** (§11). On top of the landing set, H2
removes the costly sub-form in every launch and has no measured cost:
results, SARIF and routes are equal on all three projects, the suites
are equal, the OWASP and Conductor times are in the landing-set range,
and the law takes 0.2 s on OWASP, 0.65 s on Stirling-PDF and 1.1% of
runs 1 to 7 on Conductor. **H2 is WI on top of the landing set** (D4).
H2 alone changes no result and no measured cost on OWASP and Conductor.
On Stirling-PDF it keeps the native slow form, whose decision is outside
H2 (§6.11), and the gate cannot exclude a higher rate of the slow form
(0 of 9 fast against 3 of 10). H2 alone also has no target: without M1 a
covered result does not become a start. So **H2 is not WI alone**; it
lands only with the landing set, where H1 removes the slow form in every
order (§5).

### 6.11 Source of the §4.2 order (gate queues 53 to 56)

§4.2 gives the decision point of the Stirling-PDF fast/slow split: the
first protected value for `ret.*/xss` that reaches the root of
`decodeMimeHeader` in run 6. This section isolates what sets that order
in each launch. All launches are native unless marked, on `wt-diag`
(`01add0221` and later diagnostic commits), to run 7 or run 11, with a
quiet run-1 control (23.1 s to 24.6 s).

**The forms in native launches.** 10 native launches have 4 different
H5 values and both forms:

| Launches | H5 | H6 | H7 | Run 7 | Form |
| --- | ---: | ---: | ---: | ---: | --- |
| `gate5` native-1, `h2rate` native-4 | 1,204 | 1,297 | 939 | 1.4 s | fast |
| `gate5` native-2 | 1,196 | 1,297 | 930 | 1.4 s | fast |
| `gate5` native-3 | 1,196 | 1,298 | 943 | 11.5 s | slow (+1) |
| `h2rate` native-2, native-3 | 1,204 | 1,298 | 952, 954 | 11.8 s, 25.3 s | slow (+1) |
| `h2rate` native-t (traced) | 1,215 | 1,302 | 960 | 20.5 s | slow |
| `gate` native-1, `h2rate` native-5 | 1,223 | 1,302 | 959, 969 | 26.7 s, 13.5 s | slow |
| `h2rate` native-1 | 1,223 | 1,304 | 973 | 1m 54s | slow |

H3 and H4 are equal in all 10 (1,571 or 1,573 and 4,821). So runs 3 and
4 can already differ (H3), and runs 5 and 6 differ in most pairs.

**The path of the decision** (owner traces `h2rate/Stirling-PDF-native-t`
and `-h2-t`, events PUB and COMPL of run 6). The protected values for
`ret.*/xss` reach the root block B0 from the return block B3 (entry
port -2, exit 93) in one completion sequence: in native-t
`var(21).CharSequence#content.$`, then `var(21).String#bytes.$`, then
`var(21).MAY`; in h2-t `var(21).String#bytes.$`, then
`var(21).CharSequence#content.$`, then `var(21).MAY`. The root then
publishes the first exact value (`{arg(0).CharSequence#content.$},D,P` and
`{arg(0).String#bytes.$},D,P`), which is the extra row of §4.1. VERIFIED.
These completions come from the saved block records of B3:
`MethodBlockRuntime.replaySaved` applies them at the block boundary
before the current summaries of B3, in the order that
`selectSavedRecords` reads from the scoped record index (`gate=true`
marks a reversed view of a forward record, `applySavedView`). VERIFIED
(code; the COMPL lines come only from `onApplied`, which only these two
calls reach).

**Where the order comes from.** The scoped record index is rebuilt like
the entry index of §6.10 step 4: `RecordStore.rebuildIndexes` adds each
record in the iteration order of the `FlowBackedSummaries` that keeps the
records of one method, scope and exit. That store iterates its premise
groups, an `IdentityHashMap`, in identity-hash slot order. The summary
store of a run (`RunSummaries.groups`, also an `IdentityHashMap`) gives
the persisted records in the same kind of order. VERIFIED (code).

**Intervention test** (gate queue 56, ablation `ablateGroupOrder=insertion`
on `proto/mpf1-diag-20261127`, `313e70630`). The ablation keeps the
premise groups of `FlowBackedSummaries` and `RunSummaries` in a
`LinkedHashMap`. A premise key has identity equality, so the members are
the same; only the iteration order changes, from identity-hash slot order
to insertion order.

| Arm | Launches | H3 | H4 | H5 | H6 | H7 | Run 7 | Form |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| insertion order | 5 (`grouporder/Stirling-PDF-ins-1` to `-5`) | 1,571 | 4,821 | 1,223 | 1,302 | 969 | 13.2 s to 13.3 s | slow, 5 of 5 |
| insertion order, one worker thread (`diagThreads=1`) | 2 (`-ins1t-1`, `-2`) | 1,571 | 4,584 | 1,265 | 1,302 | 969 | 14.0 s, 14.4 s | slow, 2 of 2 |
| native (table above) | 10 | 1,571 or 1,573 | 4,821 | 1,196 to 1,223 (4 values) | 1,297 to 1,304 | 930 to 973 | 1.4 s to 1m 54s | fast in 3 of 10 |

With insertion order, the 5 launches have equal rows from H3 to H7 and
the same run-7 time within 0.2 s; native has 4 H5 values and both forms.
The rows of the run-2 hand-off still differ by up to 22 rows (265,835 to
265,857), so runs 1 and 2 have another order source, but it does not
reach H3. That source is the worker schedule: with insertion order and
one worker thread, the 2 launches are equal from H2 on (H2 = 265,859 in
both). One thread gives another insertion order than ten threads, so its
H4 and H5 differ, and it reaches the same H6 and H7. The insertion-order
form is the form of the native launch
`h2rate` native-5 (the same H5, H6 and H7; run 7 13.5 s), so the
ablation selects one native form and makes no new one. So the per-launch
choice of §4.2, and the run-5 forms before it, come from the
identity-hash order of the premise groups. VERIFIED (intervention, 5 of
5 against 10 native launches; 2 of 2 with one worker thread).

**A sort of the selected block records is not enough.** Before the
intervention test, a sort of the selected block records by the premise
tail (`ablateBlockRecordOrder=anyFirst`, `8c54b0b98`) was tried: the
launch stayed slow (`{arg(0).$},D,P` first, run 7 2m 46s; VERIFIED, 1
launch, `blockorder/`). The likely reason: a backward block record
carries the value in its conclusion, and a forward record in its
premise, so the premise tail does not order the values (INFERENCE, code
reading). The intervention on the store order does not depend on this
detail.

**Consequence for the design.** The fast/slow choice of §4.2 is a
launch-random identity-hash order with no program cause, as the
sub-form of §6.10. H1 makes the outcome the same in every order (§5), so
the design does not depend on the order. A fixed store order is not a
fix: with insertion order, the launches take one fixed native form, here
a slow one.

**H2 alone and the §4.2 decision.** H2 alone acts at the replay of saved
call records, not at the block boundary. The traced H2-alone launch has
the same decision path as native (above). Its rate of the slow form:
0 of 9 H2-alone launches are fast (`h2gate` h2-1 to h2-3 to run 11,
`h2rate` h2-1 to h2-5 and h2-t to run 7), against 3 of 10 native
launches (Fisher's exact test: p = 0.21, two-sided). So the gate does
not show a change of the rate, and it does not exclude one. H2 alone has
H5 = 1,196 in 9 of 9 launches, against four values in native: it removes
an order dependence of runs 1 to 5 (the f5 split of the Stirling report
§3.4 is at `safeMimeDecode`, a saved-call-record replay site). INFERENCE
for the f5 link.

## 7. Semantic scope (proof-guide.md)

### 7.1 M1

| | CURRENT | NEW |
| --- | --- | --- |
| Changed: C2 start of a NORMAL MUST actual that fits the cap below a concrete ANY entry, forward restricted run | STAR start, DEMAND (concrete mark) + FLOW STAR companion | the actual itself, NORMAL must-premise with the actual's `E` |
| Unchanged | all other C2 rows (M1.2-M1.6), C5, the backward run, the relative cap, `fitsBudget`, K, the stores, the hand-off, report building | same |

Affected invariants and proofs: the C2 contract with exclusions
(`AnyTaintExCov.emitX_contract`) now covers the M1.1 rows directly,
because M1.1 is the spec emission (`MustStartFit.new_eq_spec`). The
relative cap (`new_depth`). The layer of the start
(`cur_start_demand`, `new_start_normal`).

Hidden changes (checked):

- **Summary keys.** The start is the key of the callee or block summary.
  A MUST key is a different key from the STAR key. So M1 changes summary
  sharing: a MUST-key summary applies only where an actual satisfies the
  must-premise (`satX`). The route census (§3.4) and the reports show no
  loss on OWASP.
- **FLOW STAR companion removed.** M1.1 makes no FLOW STAR companion. The
  FLOW STAR companion fed the helper inside-read DEMAND rows (§2.5).
  No NORMAL route is lost (§3.4).
- **Layer of downstream facts.** Facts from the M1 start are NORMAL. This
  is the intended change: it is why the cycle stops, and it is why two
  fixture entries become confirmed (§6.1).
- **Exclusion.** The NEW start keeps the actual's `E`. A location that
  the actual excludes is not covered by the start (`new_start_covers_iff`).
  CURRENT ignored `E` (STAR start with an empty exclusion).
- **MUST facts in blocks and callees (missed in the first scope; found
  by the Conductor gate).** The CURRENT cut keeps NORMAL MUST facts out of
  each block and callee with a concrete ANY entry. M1 lets them in, and
  CURRENT rows that M1 does not touch act on them: the FLOW MUST start
  rows of C2, the C5 companion clause and the backward relative cap
  (§6.5). F1 removes the loop part of this cost (§3.8). The depth part
  stays: a FLOW MUST record answers at its premise path (§6.8).

### 7.2 H1

| | CURRENT | NEW |
| --- | --- | --- |
| Changed: the demand rows that the hand-off projects for a lane with 2 or more TAINT edges | every stored edge | the lane normal form: covered leaves removed, empty trees removed |
| Unchanged | stores, in-run publication, compaction keys, FLOW/REACH edges, mixed-protection trees, report building | same |

Affected invariants: H1 keeps the union of the location sets of the lane
rows (`HandoffLaneSubsume.normalize_covers`) and adds no coordinate
(`normalize_sub`). H1 does NOT keep the C2 starts of the next run: a
removed deep EXACT row can take away an EXACT NORMAL start (§9 R1). This
is the store subsumption rule of ap.md, which CURRENT already applies in
one store part and in every fast launch.

Hidden changes (checked):

- **Start forms of the next run.** A removed exact row gave an EXACT
  NORMAL start; the covering MAY row gives a STAR start (DEMAND for a
  concrete mark) and a FLOW EXACT companion at the root. This is the same
  start set that a native fast launch makes. Route census for Stirling-PDF:
  §6.3.
- **Order.** H1 runs in a sorted order, so its output does not depend on
  the store order.

### 7.3 F1

| | CURRENT | NEW |
| --- | --- | --- |
| Changed: C5 acceptance (`canStoreInitial`) of a FLOW MUST member with no excluded mark under a concrete-mark ANY row, when its concrete MUST instance is a legal start under the row | not accepted | accepted (the instance law of §3.8) |
| Unchanged | C2 (F1 adds no start), the FLOW STAR clause, abstract-mark rows, the backward run, the relative cap, K, the stores, the hand-off, report building | same |

Affected invariants and proofs: C5 keeps every CURRENT piece
(`FlowMustCompanion.f1_keeps`), so no route that CURRENT serves is lost
by F1. The statement "C5 keys are the complete C2 image" (comment of
`canStoreInitial`) becomes the instance law: for a FLOW member, C5
accepts it when its concrete instance is in the C2 image of the row
(R10). For FLOW STAR both statements are the same.

Hidden changes (checked):

- **Store form.** A FLOW MUST premise gets more pieces. A depth-0 piece
  covers its depth-1 pieces in the store (measured, §6.5 step 4), so the
  hand-off has fewer and shallower rows for it. A piece that no existing
  piece covers is new work (reviewer R14).
- **Conclusion shape and layer at the caller.** The conclusion of a FLOW
  MUST premise under a concrete EXACT exit becomes `$`/E and then FLOW
  `*`/E (`FlowSummaryNormalization`), and it is NORMAL. CURRENT does the
  same for a FLOW STAR premise (R11, R12).
- **Empty-replay skipping.** `skipEmptyDataReplay` finds fewer empty
  plans when F1 accepts more rows. This is cost, measured in §6.7.

## 8. Proof scope and model/production differences

Lean modules (constructive: only `propext` and `Quot.sound`, see the
`#print axioms` lines):

- `spec/lean/ApSpec/MustStartFit.lean` (M1): `new_eq_cur_off`,
  `cur_on_rows`, `new_eq_spec`, `new_contract`, `cur_start_demand`,
  `new_start_normal`, `new_start_is_actual`, `new_start_covers_iff`,
  `new_depth`, and 7 `decide` vectors (the OWASP rows: MUST fits, MUST
  cut, EXACT, MAY, uncounted accessor).
- `spec/lean/ApSpec/MustStartFit.lean`, section 6 (M1 v5): `v5_normal_eq_v4`
  (on a NORMAL actual v5 is v4, so every M1 theorem above holds) and
  `v5_demand_eq_cur` (on a DEMAND actual v5 is CURRENT), and 2 `decide`
  vectors.
- `spec/lean/ApSpec/FlowMustCompanion.lean` (F1): `new_of_cur` (F1 only
  adds acceptance), `new_eq_cur_off` (the only changed row is a FLOW MUST
  member), `new_eq_cur_abs_entry` (abstract-mark rows unchanged),
  `cur_row_false` and `new_row` (on the F1 row CURRENT rejects and F1
  accepts exactly when the concrete instance is a legal start),
  `uniform` (one law for STAR and MUST), `native_equal_path` (without M1
  only members at the entry path change), `cap_stays` (an added member
  below the entry has exactly `FL(Dc)+1` counted fields),
  `admitted_mono` and `f1_keeps` (C5 keeps every CURRENT piece), and 8
  `decide` vectors (the Conductor B2 row: FLOW STAR and FLOW MUST members
  with and without M1, the equal-path member, a member beyond the cap,
  an abstract entry).
- `spec/lean/ApSpec/HandoffLaneSubsume.lean` (H1): `step_sub`,
  `passZ_sub`, `normalize_sub`, `step_covers`, `passZ_covers`,
  `normalize_covers`, `step_removes_covered`, and 4 `decide` vectors (the
  Stirling-PDF lane in both arrival orders, the +3 form, a row that is
  not covered).
- `spec/lean/ApSpec/ReplayBatch.lean` (H2, §6.10): the CURRENT statement
  law (`sent`, `after`, `sent_append`, `after_covers`); the landed form v3
  (`keepF_sub`, `keepF_covers`, `normalizeF_sub`, `normalizeF_covers`) and
  the order-free form v2 (`normalizeW_sub`, `normalizeW_covers`,
  `normalizeW_fixpoint`); for every normal form with these two
  properties `batch_eq_cover_first`, `batch_sub`, `batch_equiv_current`
  and `batch_perm_equiv`, instantiated for v3 as `h2_eq_cover_first`,
  `h2_sub`, `h2_equiv_current`, `h2_perm_equiv` and for v2 as
  `h2w_eq_cover_first`; and 10 `decide` vectors (the `getFilename` lane
  under CURRENT, v3 and v2 in both store orders, v3 without the order,
  the `getHtmlBody` lane, a result that the cover does not cover).

Differences between the models and production:

| # | Model | Production | Effect |
| --- | --- | --- | --- |
| D1 | `fitsB` counts all fields with one predicate `cnt` | `firstFieldEnd` has a STATIC anchor rule | Not modelled. In the traced owners every M1 start has an `arg(i)` or `var(i)` base (VERIFIED, `owasp/v3-routes`, 106 MUST starts); no launch shows a STATIC case. |
| D2 | No field limit K, no `fitsBudget` | `result(...)` checks the budget; null → fallback | The fallback is CURRENT (M1.2). |
| D3 | The model uses the actual's mark for the start | production uses the bound mark (`boundMark`: the entry mark, or the actual mark for a group entry) | With the v4 guard both are concrete and equal by `markMatchB` for a non-group entry. v3 (any mark) had FLOW MUST starts that the model does not cover (§9 R6). |
| D4 | Companion starts are not modelled | `emitAdmissions` adds EXACT and FLOW companions | M1 removes only the FLOW STAR companion of the replaced STAR start (§3.2, measured). |
| D5 | M1 has no direction | production checks `direction == FORWARD`; `legalInitial` rejects ANY_TAINT backward | M1.5 by code reading and the v1 → v3 fix. |
| D6 | H1: a coordinate is covered by ONE coordinate of another row; `cov` is reflexive and transitive | `alg.subtract` subtracts a whole stored tree with `at`/`below` rules, exclusions and marks | The model proves the lane law for any such `cov`. That `alg.subtract` is such a coverage is the TaintGroup law of the store, not proved here. |
| D7 | H1: the normal form depends on the order for equal rows (the later one stays) | production sorts by a launch-independent key | Not proved: order independence for every input. |
| D8 | H1: rows are lists of coordinates | rows are TaintTrees with headers (tail, exclusion) | Header coverage (`coversAny`, `atAny`) is in the production `covered` function only. |
| D9 | H1: the theorems are about location sets | the next run uses each row as a C2 entry with its own relative cap | The location union is kept; the C2 starts are not (§9 R1). The model does not claim them. |
| D10 | M1: the v4 model has no layer | v5 starts only a NORMAL actual (M1.2b) | Closed: `MustStartFit` section 6 models the v5 guard (`v5_normal_eq_v4`, `v5_demand_eq_cur`). |
| D11 | F1: empty exclusions | a FLOW MUST member is accepted with any `E`; the STAR clause needs an empty `E` (as C2: a MUST start keeps the actual's `E`) | Not proved for a non-empty `E`. The concrete instance keeps the member's `E`, and `canEmitInitial` accepts it with any `E` on the M1 and equal-path rows. |
| D12 | F1: no mark groups, no `insideDemand` | `boundMark`, `isGroup` (a group entry mark is rejected for both tails), `insideDemand` (prefix and exclusion test) | The same checks run for both tails; with empty exclusions `insideDemand` is the prefix test of `canEmit`. |
| D13 | F1: the model is the acceptance test | production also restricts each accepted pair (`restrictConclusionOnly`), limits it to the exit depth and merges it into the store | The cost effect (a depth-0 piece covers depth-1 pieces) is measured (§6.5, §6.7), not proved. |
| D14 | F1: forward only | `legalInitial` rejects ANY_TAINT in a backward run | So neither the primary nor the F1 clause accepts a MUST member backward (reviewer attack 2, refuted). |
| D15 | H2: a coordinate is covered by one coordinate; `cov` is reflexive and transitive | `ConclusionGroup.addAll` subtracts the stored trees from the new tree (TAINT and FLOW, with tails, exclusions, marks and layers) | The theorems hold for any such `cov`. That the store law is such a coverage is the store law itself (as D6 for H1). |
| D16 | H2: the statement compares the facts at the stage input | the statement store compares them after the call stages (cleaner, write of the return value) | Not claimed: that these stages are monotone in coverage. The same assumption is in the store law of every statement. |
| D17 | H2: exact order independence needs a sort key that is a function of the result set | `replayOrderKey` is a canonical string of the result (kind, tail, exclusion, layer, base, sorted leaves) | Two different results with the same key keep their store order. Not seen; a blind spot. |
| D18 | H2: one replay is one list of rows | production also keeps the results with a pending demotion apart and normalizes them in their own group | Each group satisfies the model. |

## 9. Reviewer attack

A read-only reviewer got the code of both rules (not the verdicts of this
document) with the task to break them. Each claim below was checked
again in the code. Verdicts: **CONFIRMED** (true in the code),
**PLAUSIBLE** (possible, not shown in a launch), **REFUTED**.

| # | Attack | Verdict | Response |
| --- | --- | --- | --- |
| R1 | H1 removes a deep EXACT demand row under a MAY row. C2 is not monotone in region coverage: an EXACT entry at the actual's path gives an EXACT start (NORMAL for a NORMAL actual, `RestrictedInitialPolicy.emit`, `q == p` branch); a MAY entry above it gives a STAR start at the first counted field (DEMAND for a concrete mark). So the next run can lose a NORMAL start, and a confirmed finding can become a DEMAND target. | **CONFIRMED** (code) | The loss is not new. ap.md (store subsumption) says that `[any]` at `p` subsumes every demand fact at or below `p` with its mark, so the spec store makes the same removal. CURRENT makes it in every fast Stirling-PDF launch (completion store) and for every EXACT premise (scalar groups). H1 makes it independent of the arrival order for STAR premises too. The Stirling-PDF case is this attack: the removed row gave an EXACT NORMAL start from a STAR NORMAL actual. Real effect: SARIF identical in 14 launches; route census in §6.3. The spec rule is an open question (§11). |
| R2 | The same at depth 1 when M1 is off. | **CONFIRMED** for STAR and MUST actuals (M1 off) | With M1, a MUST actual at depth 1 gets the MUST start. A STAR NORMAL actual at depth 1 still gets a STAR DEMAND start: the Stirling-PDF case. |
| R3 | H1 can stall progress: the removed row comes back in each backward run, and the deep NORMAL start is never made. | **PLAUSIBLE** | H1 cannot make a false NO_DEMAND_EDGE (each lane keeps one row). Stirling-PDF ends at run 11 in both forms. |
| R4 | M1 drops the FLOW STAR companion; a leaf of another mark on the same path loses its route through the callee. | **PLAUSIBLE** | The companion feeds the OWASP cycle (§2.5, v2). CURRENT already has no FLOW STAR companion for a MUST actual at the entry path. OWASP route census: no NORMAL sink leaf lost (§3.4). Withdrawal condition 2. |
| R5 | A NORMAL MUST start ignores an EXACT cleaner (`Clean.kt`), so a sink behind it can be confirmed where CURRENT stays provisional. | **PLAUSIBLE** (a result change, as specified by ap.md §6.3) | Gate: no reference project result may change (§6.2). |
| R6 | v3 M1 starts an abstract-mark entry as a FLOW `[any-taint]/E` premise one field below the entry (`boundMark` keeps the entry mark `*`). The ap.md start table has no FLOW must row, and one premise per `E` loses the cross-mark sharing. | **CONFIRMED** (code) | **v4** adds the concrete-mark guard of the EXACT rule (`mark is MarkSlot.Concrete`) to `emit`, `canEmitInitial` and the oracle (`d6cbcada0`). CURRENT has the same FLOW form at the entry path; that is out of scope here. In the traced OWASP owners all 25 M1 starts had a concrete mark. v4 is gated in §6.4. |
| R7 | The test oracle mirrors M1 line by line, so the oracle tests cannot find a semantic error in M1. | **CONFIRMED** | The independent check is the Lean model: the M1 row equals the spec emission (`new_eq_spec`) and has the C2 contract (`new_contract`). |
| R8 | M1 fallback (M1.2) is dead code: `legalInitial` gives the same answer for STAR and ANY_TAINT at the same path and mark. | **CONFIRMED** | Drop the fallback in the landed form. |
| R9 | (Found by the gate, not by the reviewer.) M1 removes the cut that keeps NORMAL MUST facts out of blocks and callees; CURRENT's FLOW MUST start rows then multiply them in loops. | **CONFIRMED** (Conductor, §6.5, §6.6) | M1 alone is not WI. Rule F1 removes the loop cost (§3.8, §6.6). |
| R10 | (F1 reviewer, a second read-only review of the F1 code.) F1 has no C2 counterpart: C2 never starts a FLOW MUST member under a concrete entry (`emitAdmissions` adds only the FLOW STAR and root FLOW EXACT companions), so C5 is no longer the complete C2 image. | **CONFIRMED** (code) | F1 is the instance law (§3.8): a FLOW member is accepted under a concrete row when its concrete instance is a legal start. For FLOW STAR this equals the C2 image. C5 wider than C2 keeps more pieces, never fewer (`f1_keeps`). The alternative (a C2 FLOW MUST companion) adds starts and a new companion form (§3.8). Spec change: §7.3. |
| R11 | A FLOW MUST conclusion under a concrete EXACT exit becomes `$`/E, then FLOW `*`/E: wider than the concrete `$`; and an abstract conclusion is kept whole under a concrete exit. | **CONFIRMED** (code: `meetConclusion`, `FlowSummaryNormalization`) | CURRENT does both for FLOW STAR premises. F1 adds no new shape. |
| R12 | F1 publishes NORMAL FLOW conclusions under rows where the concrete instance would be DEMAND (a DEMAND actual gets a DEMAND STAR start in v5). | **CONFIRMED** (code) | The FLOW STAR companion is NORMAL next to a DEMAND concrete STAR primary in CURRENT too (`emitAdmissions`). A FLOW relation is NORMAL; the layer comes from the concrete fact that applies it. |
| R13 | The STAR clause needs an empty `E`; F1 accepts a MUST member with any `E`. The Lean model assumes empty exclusions. | **CONFIRMED** | The same as C2 (a MUST start keeps `E`). Model difference D11. |
| R14 | F1 can change results (more admitted conclusions) and can add work (a new piece when no existing piece covers it). | **PLAUSIBLE** | Measured: §6.7 (results, routes, rows, time). Withdrawal conditions 1 and 4 of F1. |
| R15 | The test oracle (`SelectedDemandReference.stores`) mirrors only the STAR clause, and no test sets the F1 flag. | **CONFIRMED** | Landing: add the F1 row to the oracle and a table test with the Lean vectors of `FlowMustCompanion`. The suites with the flag on are in §6.7. |
| R16 | M1 drops the FLOW STAR companion below the entry, and F1 restores nothing where no abstract row exists: a route can still be lost with M1 + F1. | **PLAUSIBLE** | Route census with M1 + F1 (§6.7). F1 only adds pieces (`f1_keeps`), so a loss can come only from M1, whose census is §3.4. |
| R17 | (Found by the 3,000 s gate.) The Conductor gain of the landing set comes from H1, not from M1 + F1. | **CONFIRMED in part** | M1 + F1 without H1 runs out of memory in run 8 (§6.9), and H1 alone ends in run 8 like native at 1,080 s (§11.1; no 3,000 s launch of H1 alone). So the gain needs all three rules. H1's share in run 6 is measured (§6.8, "The chain with H1"): M1 + F1 makes 2 to 5 times as many covered TAINT edges as H1 alone, and H1 removes them, which removes one third of the extra `replace` time. M1 + F1 lands only with H1 (D1). |
| R18 | (Found by the 3,000 s gate.) A gate in equal time measures progress, not the time to a common state, and the landing set is slower before run 8. | **CONFIRMED** | Run 6 is +24% to +47% and the sum of the engine times to the end of run 7 is 702 s to 816 s against 728 s and 757 s (§6.9). The first common state after run 7 is the end of run 8: the landing set reaches it in 30 to 32 minutes of run 8 (2 of 3 launches); native does not reach it in 37 minutes (native 1, normal load) or 36 minutes (native 2, a 6-minute load spike). This is the price of D1. |
| R19 | (Found by the 3,000 s gate.) The landing set runs Conductor run 8 near the heap limit; another launch can run out of memory, as M1 + F1 without H1 did. | **PLAUSIBLE** | 3 of 3 landing-set launches end without OOM, but each goes above the 90% threshold of the memory manager once in run 8 and continues only because the manager clears about 6,500 soft references (§6.9). M1 + F1 without H1 had 493 soft references left at that point and stopped. Native does not go above 90% in 37 minutes of run 8. The cost source in run 8 is not traced (§10). |
| R20 | (Found by the Stirling-PDF traces.) The landing set is not order-independent: in 8 of 20 launches a covered MUST result reaches `safeMimeDecode` first and gives the costly sub-form. | **CONFIRMED** (§6.10) | The order is the replay order of saved records (CURRENT), and its source is the slot order of the identity hashes of two premise keys in `FlowBackedSummaries.groups` (4 of 4 launches predicted). M1 + F1 turn the covered result into a new start. Results and routes are equal in both sub-forms, and the ablation shows that the order alone decides the sub-form. H2 removes the order: the cheap sub-form in 5 of 5 launches to run 11 and in 7 of 7 to run 7, also under the forced costly order (§6.10). |
| R21 | (H2.) The general-first order is a choice, not a normal form: with union coverage, another order keeps another subset of results. | **CONFIRMED** (code) | Theorem 4 of `ReplayBatch` bounds it: every order keeps a set that covers the same results, and CURRENT keeps such a set too (theorem 3). The order is launch-independent, so H2 keeps the same subset in every launch, except for ties of the canonical key (D17). |
| R22 | (Found by the H2 gate.) H2 alone changes the OWASP cycle: H2 alone had H5/H6/H7 = 108/228/157 where native had 53/109/63. | **REFUTED** | The OWASP cycle forms are launch-random in both arms: H2 alone 108, 108, 79, 82; native 53, 53, 79, 82. Every H5 row of the H2 launch with 108 rows is a row of a native launch, and the traced pair (same trace) has identical rows in H3 to H5 (§6.10, gate of H2). With the landing set, H5/H6/H7 = 18/31/0 with and without H2. |
| R23 | (Found by the H2 prototype.) H2 on TAINT lanes only (v1) is not enough: the deep FLOW result of the same record stays, and M1 + F1 start it. | **CONFIRMED** (v1 launches) | v2 and v3 normalize TAINT and FLOW with the statement-store law (`ConclusionGroup`), which holds both kinds. |
| R24 | (H2.) H2 hides an order in current-run replies: `REPLY_CURRENT` results are not batched. | **CONFIRMED** (code) | Limit of H2. The Stirling-PDF case uses saved records only. Other order sources exist (OWASP keeps its random cycle forms with H2 alone); H2 does not claim them. |
| R25 | (Found by the H2 gate.) H2 alone makes the Stirling-PDF slow form certain: 9 of 9 H2-alone launches are slow. | **PLAUSIBLE** | Native is slow in 7 of 10 launches; the difference is not significant (p = 0.21). The decision of §4.2 is at a block boundary (saved block records, §6.11), outside H2, but H2 alone fixes the run-5 forms (H5 = 1,196 in 9 of 9), and an upstream form can change the rate. H2 is not WI alone (§11); with the landing set H1 removes the slow form in every order. |
| R26 | (§6.11.) A fixed store order (insertion order) is a simpler fix than H1 and H2. | **REFUTED** | The insertion order gives one fixed native form, here the slow one (5 of 5, run 7 13.2 s). An order is not a normal form: the outcome follows the order, as in §6.10 step 4. H1 and H2 make the outcome the same in every order. |
| - | F1 acts in a backward run or on the run-2 rows; F1 exceeds `FL(Dc)+1` or K; F1 changes C2, the target rows or the control rows; the prepared and the native C5 paths disagree (both call `canStoreInitial`) | **REFUTED** (code) | - |
| - | M1 exceeds the cap; M1 at a STATIC anchor; M1 makes a NORMAL start from a DEMAND actual (a DEMAND actual gives a DEMAND start, `AdmittedInitial`); M1 in a backward run; `canEmitInitial` and `emit` disagree; M1 claims a mark the actual lacks; the H1 coverage relation is wrong for exclusions, STAR, MUST, protection; a row removed by a later-reduced row is not covered; H1 changes stores, records or targets | **REFUTED** (code) | - |

## 10. Blind spots

- **ThingsBoard.** Run 1 goes out of memory. M1 acts only in restricted
  forward runs (run 3 and later), and H1 only at a hand-off. Neither
  rule can act on ThingsBoard.
- **M1 on other projects.** M1 fires on all three projects: OWASP 28 to
  54 (run 5), Stirling-PDF 18 to 160 per forward run, Conductor 5,665
  (run 3, v5). The cost shows only on Conductor.
- **Start site of §6.5 step 3.** Closed: the owner trace of `replace`
  shows the C2 queries (§6.5 step 3).
- **One mapper traced (§6.8).** Steps 4 to 9 trace
  `UserDefinedTaskMapper`. The other 11 task mappers and
  `ParametersUtils#getTaskInput` are not traced one by one; step 3 shows
  their DEMAND actuals at `getTaskInputV2`.
- **H6 and H7 with M1 + F1.** They are 14% to 38% smaller (§6.7); the
  owners that make the difference are not measured.
- **F1 volume.** Landed code has no counters, and the proto branch has
  none for F1. The F1 effect is measured by rows, owner time and time
  (§6.6, §6.7), not by a firing count.
- **F1 tests.** The test oracle mirrors only the STAR clause, and no
  table test has the F1 row yet (R15). The suites ran with the F1 flag on
  (§6.7).
- **One launch per ablation arm.** The row counts repeat within 2% where
  two arms must be equal (v4 against v5; A1, A2 and A4 against v5).
- **Conductor never completes.** Native times out in run 8 with 1,080 s
  and with 3,000 s; the landing set times out in run 10 with 3,000 s at
  normal load (§6.9). So the Conductor gate compares the run that each arm reaches in
  the same time, the per-run times, rows and the results at the end. No
  arm reaches NO_DEMAND_EDGE on Conductor.
- **A5c: one launch.** Its run 4 (3m 41s against 1m 26s to 1m 41s) and
  its H4 (+35% to +41%) are far outside the spread of the M1 + F1
  launches, so one launch is enough to reject it.
- **H1 share, per edge.** §6.8 ("The chain with H1") measures what H1
  removes and its effect on `getTaskInputV2` and `replace` in counts. Which
  H4 removal removes which run-5 edge is not traced, and that the same
  removals keep the landing set below the memory limit in run 8 is
  INFERENCE. H1 alone has no 3,000 s launch (R17).
- **Run 8 is not traced.** The landing-set run 8 (30 to 32 minutes, one
  pass above the 90% memory threshold) has no owner time or heap census.
  Its cost source is not known (R19).
- **Long launches and load.** Conductor with 3,000 s: 2 native, 3 landing
  set, 1 M1 + F1; M1 + F1 without H1 has one launch only. Native 2 and
  landing set 3 had load spikes in run 8 (§6.9).
- **Stirling-PDF fast-form time.** Traced and isolated (§6.10): the slot
  order of the identity hashes of two premise keys in
  `FlowBackedSummaries.groups` decides the replay order. H2 removes the
  dependence; its volume and gate are in §6.10. That HotSpot takes the
  identity hash from a thread-local random generator is JVM code, not
  traced here; that the hashes change from launch to launch is measured.
- **H2 limits.** Current-run replies are not batched (R24). Ties of the
  canonical key (D17) are not seen in the traces, but no counter
  checks for them. OWASP keeps its launch-random cycle forms with H2 alone
  (R22), so other order sources exist; H2 does not claim them.
- **Queue 49 build mix.** Each launch rebuilds the tree, and the H2 v3
  change went into the tree while queue 49 ran. So launches 1 to 4 of
  queue 49 ran v2 and all later launches ran v3. Every row of §6.10
  names its form.
- **`decodeMimeHeader` in the fast form.** In the cheap sub-form it takes
  36.5 to 37.4 s of the 39.7 to 40.4 s of runs 6 to 11 (§6.10). It is
  the largest cost that stays in the Stirling-PDF fast form. It is not
  analyzed.
- **H1 route census.** Done for Stirling-PDF (§6.3: 126 equal routes). Not
  done for OWASP and Conductor; their results are equal.
- **H1 in module suites.** The suites do not log the hand-off lines, so
  that the test JVMs used the H1 flag is INFERENCE (the M1 flag reached
  them by the same mechanism and changed the results).
- **Source of the §4.2 order.** Isolated (§6.11): the identity-hash
  order of the premise groups, by an intervention (insertion order: 5 of
  5 launches with the same rows from H3 on). That HotSpot takes the
  identity hash from a thread-local random generator is JVM code, not
  traced. Under insertion order the run-2 hand-off still differs by up to
  22 rows; that source is the worker schedule (with one worker thread 2 of
  2 launches are equal from H2 on), and it does not reach H3. H1 makes
  the outcome of §4.2 the same in every order (§5), so the design does not
  depend on it.
- **H2 alone and the slow form.** The gate cannot exclude that H2 alone
  raises the rate of the Stirling-PDF slow form (0 of 9 fast against 3 of
  10, p = 0.21). H2 is proposed only with the landing set, where H1
  removes the slow form.
- **Machine load.** The machine is shared, and from 10:25 on 27 November
  other jobs kept the load at 14 to 24 on 20 cores. A time claim uses
  only launches whose run-1 engine time (the load control) is the quiet
  value: Conductor 23-24 s, Stirling-PDF 24-25 s, OWASP 1m 22s-1m 27s.
  The two quiet M1 + F1 Conductor launches agree within 5% on run 6.
  Rows, offers and counters do not depend on the load.

## 11. WI classification

28 November: M1 is withdrawn, F1 is dropped and H2 is postponed (§14).
The rows of M1, F1 and H2 below are the record of the gate. The landing
candidate is H1 alone (its row and §11.1).

| Rule | Improvement | Negative consequence | Verdict |
| --- | --- | --- | --- |
| H1 | Stirling-PDF: the fast form in every H1 launch, including the 3 launches where run 6 made the extra row (§5.2); a slow native launch takes 7x the wall time and loses 2 provisional entries at the timeout (§6.3). Fewer hand-off rows: Conductor H4 to H7 -2% to -9%, Stirling-PDF H7 860 against 876-885, OWASP 13 fewer at H4 (§6.2, §6.3). After H4, OWASP follows one of its order-dependent native forms (H5/H6 = 53/109, 79/165 or 108/242 in native launches); H1 launch 1 had 108/228. | None measured: results equal on all projects, Stirling-PDF SARIF byte-identical and route census equal, suites pass. R1 (an EXACT NORMAL start can go) is the CURRENT store law; it is the same start set as a native fast launch. | **WI.** The spec question of R1 is a user decision (§14, D2). 3 launches per project: §5.2, §6.3, §11.1. |
| M1 alone | OWASP: NO_DEMAND_EDGE in run 7 instead of the run limit, results equal, every route served (§3.4, §6.4). | Conductor: +125% H4 rows, +131% H5 rows, OOM in run 6 in 2 of 2 launches (§6.4). | **Not WI.** |
| F1 alone | None needed: F1 is the cost rule of M1. | None measured: OWASP and Stirling-PDF results and routes equal, Conductor rows within 0.3% to 3.5% (§6.6, §6.7), suites pass. | Lands only with M1. |
| M1 + F1 + H1 (the landing set) | OWASP: NO_DEMAND_EDGE in run 7 in every M1 + F1 launch with or without H1 (4 of 4), results, SARIF flows and routes equal; time equal (runs 2 to 7: 37.3 s against 37.4 s native; wall 215 s against 215 s at a quiet control, §6.7). Stirling-PDF: the fast form in 9 of 9 launches to run 11 (native: 2 of 3), results and SARIF flows equal to native fast, routes equal (§6.7); against the native slow form it saves about 950 s. Conductor: results and SARIF flows equal in every launch, no OOM (3 of 3 with 3,000 s); it ends run 8 in 2 of 3 launches (29m 43s and 32m 15s) and stops in run 10, where native does not end run 8 in 0 of 2 (§6.9); H6 -19% to -21%, H7 -40% to -42%. | Conductor: backward run 6 +24% to +47% (+24% to +32% for the pairs with the nearest load); H3 +17% to +18%, H4 +3% to +6%, H5 +25% to +29%, so withdrawal condition 4 of M1 (§3.7) holds for H3 to H5 and not for H6, H7 or the number of runs; run 8 goes above the 90% memory threshold once in each launch and continues after the memory manager clears about 6,500 soft references (native: not above 90% in 37 minutes of run 8); peak RSS 9.40 to 9.59 GB against 9.48 to 9.54 GB. Stirling-PDF fast form: sum of engine times 89 s to 99 s against 89 s, wall 158 to 167 s against 154 to 155 s (+2% to +8%, 3 quiet launches); the cause is a run-5 sub-form in 8 of 20 launches (§6.10); H2 removes it (row H2 below). OWASP peak RSS 9.31 to 9.36 GB against 9.27 GB. 2 cycle fixtures change from provisional to confirmed (§6.1, D3). The cause of the Conductor run-6 price is traced for M1 + F1 (§6.8), and no start-form rule removes it without a larger cost; the landing set has the same chain with a smaller volume (§6.8, "The chain with H1"). | **WI with a price.** The improvement is measured on every project, and the price is measured. The design guide asks for no negative consequence, so the user decides whether the price is acceptable (§14, D1). |
| M1 + F1 without H1 | As the landing set on OWASP. | Conductor run 6 +55% to +62% and the sum of the engine times to the end of run 7 +27% to +30% (2 quiet launches, §6.7); in its one 3,000 s launch it runs out of memory in run 8 (§6.9). Withdrawal condition 4 of F1 (§3.8) holds. | **Not WI.** The landing set is better on Conductor run 6, the hand-off rows H3 to H7, peak RSS and Stirling-PDF (fast form); M1 + F1 lands only with H1. |
| H2 alone | None needed: H2 is the normal form of one replay. Without M1 a covered result does not become a new start, so H2 alone has no cost to remove. | None measured: results, SARIF flows and routes equal to native on OWASP (2 launches; v3: routes 5,356 = 5,356) and Stirling-PDF (2 launches: SARIF byte-identical, routes 126 = 126); OWASP runs 2 to 11 38.3 s against 37.7 s (v3), peak RSS 9.22 GB against 9.27 GB; suites as native. OWASP stays in its launch-random native cycle forms (R22). Conductor: results, rows, run times and heap after GC equal to native (1 launch, §6.10). Stirling-PDF: the native slow form in 9 of 9 H2-alone launches (native: 7 of 10, Fisher p = 0.21); the decision of §4.2 is at a block boundary, where H2 does not act (traced, §6.11), so the gate cannot exclude a higher slow rate. H2 alone gives H5 = 1,196 in 9 of 9 launches (native: 4 values). | **Not WI alone**: a higher slow rate on Stirling-PDF is not excluded. Lands only on top of the landing set. |
| M1 + F1 + H1 + H2 | Stirling-PDF: the cheap sub-form in 5 of 5 launches to run 11 and in 7 of 7 to run 7, also under the forced costly order; wall 155 s to 158 s (native fast: 154 s and 155 s; landing set: 154 s to 167 s); runs 6 to 11 39.5 s to 41.1 s against 46.0 s to 47.2 s in the costly sub-form. The OWASP gain of the landing set stays (NO_DEMAND_EDGE in run 7, 2 of 2; runs 2 to 7 37.2 s with v3 against 37.3 s). | None measured on Stirling-PDF and OWASP: results, SARIF and routes equal to the landing set, peak RSS 9.29 to 9.54 GB in the landing-set range; suites equal to the landing set (dataflow 10, fixtures 7 with equal report entries, jvm 0, rule suite 786 OK). The v2 law cost 1.6 s on OWASP; v3 0.2 s. Conductor: results and SARIF equal, rows in the landing-set spread, run 6 8m 00s to 8m 31s against 7m 56s to 9m 26s, runs 1 to 7 692 s to 732 s against 699 s to 816 s (3 launches against 4); the law takes 1.1% of runs 1 to 7. | **WI** on top of the landing set (§14, D4). It removes the Stirling-PDF part of the D1 price. |

### 11.1 H1 replicates on OWASP and Conductor

Gate queue 17: launches 2 and 3 of the hs arm, the settings of gate
queue 3, build `73e07fdb2` (`wt-v4`; every ablation flag off, so the arm
is CURRENT + H1). Rows are `BIDI_HANDOFF_COMPACTION rows=`. VERIFIED
(`h1rep/`, `gate-queue17.log`).

| Project | Launch | End | Confirmed / provisional | SARIF against native 1 | Wall | Peak RSS | H4 | H5 | H6 | H7 |
| --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| OWASP | native 1 | RUN_LIMIT, run 11 | 2,633 / 0 | - | 215 s | 9.27 GB | 529 | 53 | 109 | 63 |
| OWASP | hs 1 | RUN_LIMIT, run 11 | 2,633 / 0 | same results and flows | 216 s | 9.33 GB | 516 | 108 | 228 | 157 |
| OWASP | hs 2 | RUN_LIMIT, run 11 | 2,633 / 0 | same results and flows | 214 s | 9.26 GB | 516 | 82 | 172 | 117 |
| OWASP | hs 3 | RUN_LIMIT, run 11 | 2,633 / 0 | same results and flows | 212 s | 9.27 GB | 516 | 82 | 172 | 117 |
| Conductor | native 1 | TIMEOUT in run 8 | 7 / 0 | - | 1,129 s | 9.73 GB | 29,920 | 25,236 | 149,889 | 85,380 |
| Conductor | hs 1 | TIMEOUT in run 8 | 7 / 0 | same results and flows | 1,127 s | 9.47 GB | 28,944 | 22,917 | 145,099 | 83,185 |
| Conductor | hs 2 | TIMEOUT in run 8 | 7 / 0 | same results and flows | 1,127 s | 9.63 GB | 29,223 | 23,921 | 146,004 | 83,291 |
| Conductor | hs 3 | TIMEOUT in run 8 | 7 / 0 | same results and flows | 1,127 s | 9.73 GB | 29,257 | 24,011 | 145,850 | 83,304 |

- H1 does not change the end or the results of OWASP and Conductor in 3
  of 3 launches. H1 is not a fix for either problem; it is the Stirling-PDF
  rule, and these launches check that it costs nothing elsewhere.
- OWASP H4 is 516 in all H1 launches (native 529). After H4, OWASP has
  its order-dependent forms in both arms (§6.2).
- Conductor has fewer rows at H4 to H7 in 3 of 3 launches (-2% to -9%).
  Peak RSS is not higher (9.47 to 9.73 GB against 9.73 GB). Wall time is
  the timeout in both arms.

## 12. Checklist

```text
[x] Failure class and real trace (project, run, owner, count)        §2.1, §4.1, §6.5
[x] Ablation result on the real case                                  §2.6, §4.4, §6.6
[x] Native prototype result: findings, time, memory, 3 launches       §5.2, §6.2-§6.4, §11.1
[x] Execution site and measured volume of each new operation          §3.5, §5.3
[x] Selected semantic scope: changed / unchanged                      §7
[x] Proof scope, and each difference between model and production    §8
[x] Withdrawal condition                                              §3.7, §5.5
[x] WI classification                                                 §11
[x] Proofs (H1; M1 v5: MustStartFit §6; F1: FlowMustCompanion)       §8
[x] Root cause of the measured Conductor costs (M1 loop, M1+F1 depth) §6.5, §6.8
[x] Root cause of the Stirling-PDF fast-form time (up to +8% wall)     §6.10
[x] Intervention test of the sub-form cause (replay order ablation)  §6.10
[x] Source of the Stirling-PDF sub-form order (identity-hash slots)  §6.10 step 4
[x] H2 prototype (v1 to v3), intervention test under the forced order §6.10
[x] H2 execution site and measured volume                            §6.10
[x] H2 gate: alone and with the landing set, all projects and suites §6.10, §11
[x] H2 proof (ReplayBatch) and model differences D15 to D18          §8
[x] Intervention test of the depth cause (A5c, rejected)              §6.8
[x] Conductor gate in equal time (3,000 s: 2 native, 3 landing set)  §6.9
[x] Quiet-control launches of the landing set (OWASP 1, Stirling 2)   §6.7
[x] Source of the §4.2 order (premise-group order, intervention 5/5)  §4.2, §6.11
[x] H2 alone: slow-form rate and the decision path (traced)          §6.10, §6.11
[x] 28 Nov: OWASP cycle in plain Java, no library model (exact period 2) §2.7
[x] 28 Nov: ablation of each of the six links of the plain-Java cycle  §2.7
[x] 28 Nov: M1 probe on the fixture (cycle stays; a converging case diverges) §2.7, §3
[x] 28 Nov: corrected cycle chain (target on the NORMAL MUST start)     §2.3, §2.8
[x] 28 Nov: key obstacle stated, tested remedy and its price            §2.8
[x] 28 Nov: formal definition of H1 (relation, normal form, theorems)   §5.6
[x] 28 Nov: no MUST, no cycle (8 exact-source arms converge)            §2.9
[ ] H1 Theorem 3 (canonical form) in Lean                              §5.6
[x] 29 Nov: O2 (rule MC) prototyped and gated                          must-cover-reply-20261128.md
```

## 13. Evidence paths

- OWASP: `owasp/full-a` (native, run limit 21, row census),
  `owasp/full-trace-native` (owner trace), `owasp/routes-native` and
  `owasp/v3-routes` (route census), `owasp/full-mp` (probe v1),
  `owasp/v2-trace` and `owasp/routes-mp` (probe v2),
  `owasp/single-01474-a` (EXACT control).
- Plain-Java fixture (§2.7, §2.8): `plain-java-20261128/` (owner traces
  of the native arm, the M1 probe and the controls; `README.md` has the
  command). Branch `proto/inside-case-ablation-20261128` (`5bcf01adf`),
  `InsideCaseCycleSample`, `InsideCaseCycleDiagTest`.
- Stirling-PDF: `stirling/launches/` (see the Stirling report §13).
- Gate: `gate/`, `gate-queue3.log`.
- M1 v4 and v5: `gate5/` (v4, native and the route census),
  `conductor-m1/` (Conductor native and v4 to run 5 with the hand-off
  dump, `mp-r7-diag`), `m1v5/` (v5 and ablations A1 to A6),
  `gate6/Stirling-PDF-mpv3-diag` (v3 stall dumps). Logs
  `gate-queue5.log` to `gate-queue16.log`; scripts in `scripts/`.
- H1 replicates: `h1rep/`, `gate-queue17.log`.
- F1 and M1 + F1: `f1/` (gate launches, suites, route census
  `*.routes`), `f1prof/` (launches `*-r7` of the run-6 jstack samples, owner time
  `*-r7-ot`, owner traces `*-r5-gti`, `*-r5-udt*`, ablation
  `mpf1a1a3-r7`), `f1long/` (3,000 s launches), `a5c/` (ablation A5c).
  Logs `gate-queue18.log` to `gate-queue38.log` (queue 38: the
  quiet-control launches `f1/OWASP-mpf1hs-2`, `f1/Stirling-PDF-mpf1hs-4`
  and `-5`, build `8c70ee97e`). Analysis scripts in
  `scripts/`: `routecmp.py` (route census coverage), `otcmp.py`
  (owner-time and block-counter comparison), `ownerprof.py` (jstack owner
  shares), `longcmp.py` and `longtable.py` (per-run and cumulative times
  of long launches), `gcruns.py` (heap after GC per run).
- Landing-set traces and the Stirling-PDF sub-forms (gate queues 39 to
  45, build `c9e4fdeeb`, ablation build `6613d7e5b`): `h1share/`
  (Conductor run-5 hand-off dumps `conductor-mpf1hs-r5`, owner time and
  the `replace` trace `conductor-mpf1hs-r7-ot`, owner traces
  `conductor-mpf1hs-r5-gti`), `stirling-ls/` (hand-off dumps and owner
  time `Stirling-PDF-mpf1hs-d1` to `-d4`; run-5 owner traces `-t1` to
  `-t5`, `-a1` to `-a4`, `-r1` and `-r2`; ablation `-mustLast-1` to `-3`
  and `-mustFirst-1` to `-3`). Logs `gate-queue39.log` to
  `gate-queue45.log`. Scripts: `dumpdiff.py` (rows only in one of two
  hand-off dumps, per owner), `otdiff.py` (owner-trace events only in
  one of two launches, per run), `gticmp.py` (run-5 offers and starts
  of `getTaskInputV2`).
- Order source and H2 (gate queues 46 to 51; builds: the `RECORD_INDEX`
  trace and H2 v1 `21be721ae`, v2 `4d5a4d2c3`, v3 `01add0221`; flag
  `protoReplayBatch`):
  `stirling-ls/Stirling-PDF-mpf1hs-o1` to `-o4` (identity hashes of the
  premise keys, queue 46), `h2/Stirling-PDF-mpf1hsh2-s1`, `-s2`, `-d1`,
  `-d2` (v1, queues 46 and 47), `h2/Stirling-PDF-mpf1hsh2v2-*` (v2
  intervention, queue 48), `h2/Stirling-PDF-mpf1hsh2v3-mustFirst-1`, `-2`
  (v3 intervention, queue 50), `h2gate/` (the gate: `*-lsh2-*`,
  `*-h2-*`, `*-h2v3-*`, `*-lsh2v3-*`, route census `*.routes`, suites
  `fixtures-*`, `unit-*`, `rule-*`), `h2diag/` (OWASP native and H2 v3
  with hand-off dumps, `*-d` to run 7 and `*-t` to run 5 with the owner
  trace of `BenchmarkTest01117`). Logs `gate-queue46.log` to
  `gate-queue51.log`. Lean: `spec/lean/ApSpec/ReplayBatch.lean`.
- Conductor replicates and the §4.2 order (gate queues 52 to 56):
  `h2gate/conductor-lsh2-r7-2`, `-3` and `h2gate/conductor-ls-r7-d`
  (landing set with and without H2 to run 7, hand-off dumps from run 5,
  queue 52); `h2rate/Stirling-PDF-h2-1` to `-5`, `-native-1` to `-5`
  (queue 53) and `-h2-t`, `-native-t` (owner trace of `decodeMimeHeader`
  in runs 5 and 6, queue 54); `blockorder/Stirling-PDF-anyFirst-1`
  (block-record sort, `8c54b0b98`, queue 55, stopped after this launch);
  `grouporder/Stirling-PDF-ins-*` (premise groups in insertion order,
  `313e70630`, queue 56). Logs `gate-queue52.log` to `gate-queue56.log`.
- Thread dumps and class histograms (`run6-sample-*.txt`,
  `stall-run6-jstack-*.txt`, `stall-run6-histo.txt`,
  `m1trace/v5-r7/run6-histo-*.txt`, `f1prof/conductor-*-r7/run6-histo-*.txt`) were removed after
  the analysis, as the campaign rule asks. Their findings are in §6.2,
  §6.5 step 7 and §6.7.
- Branches: `proto/cycle-trace-20261126` (diagnostics, M1 v3 at
  `3b1322f49`), `proto/must-probe-20261126` (= `3b1322f49`),
  `proto/stirling-split-20261126` (H1 at `87a315db4`, report
  `70c10d61d`), `proto/mp-hs-20261126` (both, `dd068a66f`),
  `proto/mp4-hs-20261127` (M1 v4, `d6cbcada0`), `proto/mp5-20261127`
  (M1 v5 `4221a2391`, streamed hand-off dump `578ffaf7c`, ablations A1 to
  A6 up to `73e07fdb2`, F1 `8c70ee97e`), `proto/mpf1-diag-20261127`
  (F1 build plus diagnostics: thread owner names, per-owner run time,
  owner-trace kind filter, `ce3d36380`; ablation A5c, flag
  `concreteMustFlowStar`, `c9e4fdeeb`; replay-order ablation, flag
  `ablateReplayOrder`, `6613d7e5b`; `RECORD_INDEX` trace and H2 v1
  `21be721ae`, H2 v2 `4d5a4d2c3`, H2 v3 `01add0221`, flag
  `protoReplayBatch`).

## 14. Decisions for the user

**Decisions of 28 November.** D1: not landed (M1 withdrawn, F1
dropped). D3: no longer needed (it was a consequence of M1). D4: H2
postponed. D2 stays open: H1 can land alone. New open item D5: the OWASP
direction of §2.8 (O1, O2 or O3). The text of D1 to D4 below is the 27
November state. 29 November: D5 has the gate of O2 (rule MC) and its
own decisions in [must-cover-reply-20261128.md](must-cover-reply-20261128.md) §15.

**D1. Land M1 + F1 + H1 as one set (recommended).** The OWASP fix is
designed and gated: M1 (§3) stops the cycle with the start row of ap.md
§6.5, F1 (§3.8) removes the loop cost that M1 exposes on Conductor, and
H1 (§5) is needed as well: without H1, M1 + F1 has a larger run-6 cost
and ran out of memory in Conductor run 8 (§6.9). The set improves every
project (§11): OWASP ends in run 7 at equal time, Stirling-PDF is always
fast, and in 3,000 s Conductor ends run 8 in 2 of 3 launches (native: 0
of 2). The decision is about its measured price:

- Conductor backward run 6 is +24% to +47% slower. The cause is traced
  with and without H1 (§6.8: the shallow backward answers of FLOW MUST
  records keep the task-mapper entries one field shallower, and more
  DEMAND reaches `replace`). No start-form rule removes it without a
  larger cost (A5, A5c).
- Conductor run 8 goes above the 90% memory threshold once in each of 3
  launches and continues after the memory manager clears about 6,500
  soft references; no OOM. Native does not go above 90% in run 8.
- The Stirling-PDF fast form takes up to 8% more wall time (158 to 167 s
  against 154 to 155 s, 3 quiet launches). The native slow form, which
  the landing set removes, takes 1,112 s. The cause is a run-5 sub-form
  in 8 of 20 launches (§6.10): a covered MUST result of a saved getter
  record replays first, and M1 + F1 give `decodeMimeHeader` an extra
  start (+6 to +7 s in runs 6 to 11). H2 removes it (D4): with H2 the
  wall time is 155 s to 158 s in 5 of 5 launches.

The alternative is to keep CURRENT for OWASP: the reports are final at
run 3, and the cost of the cycle is the end status (run limit), not time
(§2.1).

Landing work if D1 is accepted (no flags, no counters in landed code):

1. M1 v5 in `RestrictedInitialPolicy.emit` and `canEmitInitial`, without
   the dead fallback (R8); F1 in the companion clause of
   `canStoreInitial`; H1 in the hand-off projection.
2. Update the 10 dataflow tests and the 7 cycle fixtures of §6.1 to the
   NEW rows (D3).
3. Add the F1 row to the test oracle (`SelectedDemandReference.stores`)
   and a table test with the `FlowMustCompanion` vectors (R15).
4. ap.md: the instance law for FLOW members of C5 (§7.3) and the lane
   normal form of the hand-off (§7.2, D2).

**D2. H1 and C2 monotonicity (R1).** H1 can remove an EXACT demand row
that a covering MAY row makes redundant. In the next run this can give a
STAR DEMAND start in place of an EXACT NORMAL start, because C2 is not
monotone in region coverage. CURRENT makes the same removal in every fast
Stirling-PDF launch. Decide: land H1 as it is (the store law of ap.md),
or first make the spec say which form the hand-off keeps.

**D3. Fixture status (with M1).** Two cycle fixtures change from
provisional to confirmed with M1 (§6.1). The hand check says that both
flows exist. This is a result change in a test fixture, not in a
reference project; it needs your acceptance under the rule that no
result may change without a decision.

**D4. Land H2 on top of the landing set (recommended).** H2 (§6.10)
makes the TAINT and FLOW results of one replay of saved records arrive
at the statement in one launch-independent order. The costly
Stirling-PDF sub-form came from a launch-random order: the identity
hashes of two premise keys of one getter. With H2 the cheap sub-form
comes in 5 of 5 launches to run 11 and in 7 of 7 to run 7, also under
the forced costly order, and Stirling-PDF takes the native fast time.
H2 is CURRENT with one fixed arrival order (`ReplayBatch` theorem 1), so
it adds no new form, keeps every route (theorem 3, route census) and
changes no result on any project. Gate: §6.10 and §11. On Conductor
it is not worse (3 launches: rows in the landing-set spread, run 6 and
runs 1 to 7 in the landing-set range).
H2 alone is not WI: on Stirling-PDF it keeps the native slow form, and
the gate cannot exclude a higher rate of it (§6.11). So H2 lands only
together with the landing set or after it.

Landing work if D4 is accepted (no flags, no counters in landed code):

1. `flushReplayBatch` with the v3 law (one scratch `ConclusionGroup` per
   lane, the general-first order) in `RunMethodCallServices`, without
   the flag, the counters and the owner-trace line.
2. A table test with the `ReplayBatch` vectors (the `getFilename` lane
   in both store orders, the `getHtmlBody` lane, a result that is not
   covered).
3. ap.md: the replay of saved records for one offer is one batch; it
   resumes the caller with the statement-store normal form of the
   batch, computed in the general-first order.

The alternative is to keep CURRENT and accept the sub-form as part of
the D1 price (up to 8% of the Stirling-PDF wall time in about 40% of the
launches).

**D5. The OWASP direction (open, 28 November).** §2.8 gives the key
obstacle: the DEMAND answer of a callee STAR premise reaches the sink
under a NORMAL MUST caller start, and the target of that start is its own
entry, so the demand never gets finer. Three directions, none
prototyped: O1 (the target keeps the address of the callee premise), O2
(the MUST-cover reply rule of acyclic-convergence-proposal §5.4 without a
scope, measured again on the current base) and O3 (fix the coarse C5
cut that made the §5.4 cost on Conductor). Recommended order: O2 first,
because the flag exists and the only measurement of its cost is from
before Group A, P3 and R1/R2; then O3 if the cost stays; O1 as an
independent ablation on the fixture.
