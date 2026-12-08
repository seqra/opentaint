# Next iteration: proposals after the `[any]` kinds landing

Status: PROPOSAL, 8 December 2026. Input: the landing measurement of
the `[any]` kinds, steps 1-3
([report](../reports/bidirectional-anykinds-landing-20261207.md)).
Parent proposal:
[bidirectional-next-iteration-mustcover-20261130.md](bidirectional-next-iteration-mustcover-20261130.md).

> This landing changed no result of OWASP, Conductor and ThingsBoard,
> and added 2 Stirling-PDF results. OWASP now ends by empty demand at
> run 7, for the first time. Two projects became slower: Stirling-PDF
> 7.4 times (one backward run of 446-465 s), Conductor times out in
> run 6 (parent run 8). A rule ablation (report §7.3) finds two
> planned rules behind the Stirling-PDF slowdown, each enough for a slow
> run: EA1 with IA1 and IA3 (step 1), and the cleaner kinds CL2/LF9
> (`a9c64bf35`). Without both, the head takes 91.3 s (parent 87.6 s)
> with the parent results exactly. On Conductor, EA1 with IA gives the
> larger hand-offs and the slow runs 3-5; without it, run 6 is still
> slower than the parent (K3). ThingsBoard runs out of
> memory in run 1 as before (15 false negatives). This document ranks
> the next changes.

Design rules: [design-guide.md](../../spec/design-guide.md). The gate for
every item:

- The confirmed and provisional results are identical to the parent
  build (`40f248924`).
- All suites are green: module, jvm, the rule suite in bidirectional
  mode, and Lean. The 4 recursive tests are pinned to the EA1 behaviour
  (`426d75ce7`); an item that changes them needs decision D-1.
- Time, heap after GC (Young and Full pauses only) and GC pause time
  are not worse than the parent. Compare them in **paired, interleaved
  launches on the same machine state**: in this campaign the load was
  9-20, and run 1 of single launches was 25-50% slower than in the parent
  campaign at a load of 3-6, with the same work.

No item relaxes the FL+1 caps. No item stops on reports, cuts work by a
number, or switches a rule off in a scope. A census runs only on a
proto branch; the landed code has no switch, no census and no counter.

Data paths are relative to the campaign directory
`/drive-testcomp/opentaint-go-rules/anykinds-landing-20261207/`. Code
paths are relative to
`core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/`.

## 0. Ranking

Rank = the expected effect on the four projects. The two regressions of
this landing rank first: the parent did not have them, and while
Conductor times out in run 6, no later item can be gated on its runs 6-8.
Then the parent order: a false negative (ThingsBoard) before a timeout,
a timeout before a run-limit stop, a run-limit stop before a cost item.
For a similar effect, the algorithmic item (it removes work or stored
state) ranks before the technical item (the same work at a lower cost).

| Rank | # | Proposal | Kind | Target | Evidence (this landing) | Expected effect |
| ---: | --- | --- | --- | --- | --- | --- |
| 1 | K7 | The EA1 start in forward run 7: census, then a rule design (A1 is part of it) | census + design | Stirling-PDF run 7 (step 1: 206-228 s; parent 1.1 s), spec item G1; Conductor barriers 3-5 and runs 3-5 | On step 1, EA1 + IA alone make the slow run, and step 1 with every other rule on is fast (74.6 s). A1 (meet exit) cuts run 7 to 67.5 s, not to the parent. On Conductor, without EA1 + IA, barriers 3-4 and runs 3-5 are near the parent (report §7.3) | Conductor runs 3-5 near the parent; with K6, Stirling-PDF near 91 s and the 2 extra results gone or explained |
| 2 | K6 | The lane of the cleaner kinds: census, then a rule or cost design | census + design | Stirling-PDF run 6 (446-465 s; parent 2.9 s) | The cleaner kinds (CL2, LF9) with the record-view role make the run-6 slow run at the head; reverted, run 6 takes 7.8 s and the EA1 run 7 comes back (report §7.3) | Run 6 back to seconds, if the census finds the packets that the kept `ro` trees make |
| 3 | K1 | Admission of a TAINT packet without a canonicalization of the whole lane | algorithmic | Stirling-PDF | 95% of run 6 is one method (`updateConnectionsSettings`): 6.15 M packets; each one that changes its tree canonicalizes the whole lane (19,048 nodes). Prototype of part 1 (skip covered packets): exact, run 6 −12% | Part 2 (local canonicalization): the cost of each packet, after K6 |
| 4 | K3 | Conductor run 6 without EA1: census of the barrier-5 rows and the heap | census + design | Conductor timeout in run 6 (parent run 8) | The larger hand-offs and runs 3-5 come from EA1 + IA (K7). Without EA1 + IA, run 6 still takes > 774 s (parent 426 s), barrier 5 26-31 K rows (20 K), 68-70% G1 marking near the time limit (report §7.3) | Conductor back to run 8 |
| 5 | L1 | Run-level memo of loop observations and admission answers (carried over) | algorithmic | Conductor runs 4-6 | The loop output restriction is 57.4% of run 4 and 72.2% of run 6; `PreparedOutputPrograms.intersect` 13.5% of run 6 (report §7.3) | Most of the restriction time if the hit rate is high (census first, as in the parent proposal) |
| 6 | A1 | IA4-meet: the exit of an EA1 row is the meet of the start and the entry | design | 4 failing recursive tests; F70 "restriction = intersection" | The EA1 start with a wide IA4 exit repeats the demand store with period 4-6 runs in recursive code (report §9; `ea1-cycle/design.md`) | Removes the cycle; keeps EAE1-EAE3; the tests still need decision D-3 (second layer) |
| 7 | T1-T3 | ThingsBoard run-1 memory (carried over) | algorithmic + technical | ThingsBoard OOM: 15 false negatives | The same wall at the same event count; the kinds add ≤ 43 MB (report §8) | As in the parent proposal: T1 + T2 about 1.8-2.4 GB, T3 the rest |
| 8 | K4 | One guard pass per demand in `emitAdmissions`; a cheap common-leaf test in `FlowGroup.kindJoin` | technical | Conductor runs 2-6; Stirling-PDF runs 8, 10 | `ea1` and `aboveImage` repeat the `emit` guards: 2,162 of 2,674 kind samples of Conductor; `kindJoin` is 13-15% of Stirling-PDF runs 8 and 10 (report §7.1) | 2-3% of Conductor; up to 13% of Stirling-PDF runs 8, 10 |
| 9 | K5 | Census of the 64% more OWASP run-1 demand edges | census | OWASP run 1 (CI project) | Run-1 demand edges 111,438 (67,953) with the same methods; Java worker CPU +28% (report §6) | Run-1 time only; decides if a design is needed |
| 10 | R1, E1, C1 | Barrier index, root-list scan, `fitsBudget` state, form building (carried over) | algorithmic + technical | all projects | Barrier 1 is still led by the root-list scan; compaction costs 12.8-30.9 ms per 1,000 rows (5.0-10.6) (report §6) | As in the parent proposal |
| 11 | N10, G1 | Annotation index; G1 marking threshold (carried over) | technical, tuning | run 1; Conductor GC | GC and VM 40-55% of the process CPU in Conductor runs 3-6 | As in the parent proposal |

Order of work: the censuses of K6, K7, K3 and K5 and the hit-rate
census of L1 first; they are independent and decide the designs. K2 is
done (report §7.3, the section K2 below). K1 part 1 is
exact and measured (−12% of Stirling-PDF run 6); part 2 waits for the
census. A1 waits for the user decisions D-1 to D-4. K4 is exact and
can land at any time.

## K1. Admission of a TAINT packet without a canonicalization of the whole lane

**Current.** `TaintGroup.addAll` (`ap/Groups.kt`):

1. It merges the packet into the tree with the same header (tail,
   exclusion, kind; E0T).
2. If that tree changes, it runs `canonicalize` on the whole lane: it
   compacts each `rw` and `[any-taint]` tree (`subtract(tree, tree)`),
   then subtracts each tree from each other tree (`subtractSubsumed`),
   and repeats until no tree changes.
3. It computes the new part with `minusNode` against the old trees.

The cost of one call is a walk of the whole lane. In Stirling-PDF run 6,
the lane of `SettingsController#updateConnectionsSettings(Map)` has an
`ro` tree of 1,143 nodes and an `rw` tree of 19,048 nodes, and gets
6.15 M packets of one path each: 410 s, about 67 µs per call. 4.27 M
calls give no new part. INFERENCE: these packets are covered by the
tree of the other kind (C1T: an `rw` tree covers other positions). Step
1 adds them to the tree of their own kind, and step 2 removes them again.

**New.**

1. **Covered-packet test.** Before the merge, subtract the other trees
   of the lane from the packet with the same `subtractSubsumed` law. If
   nothing stays, and the packet is inside the tree of its own header,
   the lane does not change: return an empty result. The cost is the
   size of the packet times the depth of the lane.
2. **Local canonicalization.** For the part `d` that stays, merge `d`,
   and remove from the other trees only the coordinates that `d` covers
   (`minusNode` with a mask built from `d`). The rest of the lane is
   already canonical.

**Why it improves.** In a canonical lane, the trees do not cover each
other. A packet changes the lane only at its own coordinates and at the
coordinates that it covers. So the work per packet is the size of the
packet, not the size of the lane.

**Exactness.** The result must equal the current `canonicalize` result
for each input order. Two steps are not local: `kindJoin` (LJ4: a join
of the `ro` and `rw` trees at one position) and `fillMustHole`. The
design must show that they act only at the coordinates of `d`, or run
them on the touched coordinates only.

**Check.** Before any project launch:

- the Kotlin copy of the Lean `insertNew` order test (T-ORDER, 5,832
  sequences): the new admission gives the same lane as `canonicalize`;
- the same comparison on the packets of the Stirling-PDF lane, replayed
  from a proto-branch dump.

**Prototype of part 1** (`proto/k1-covered-20261208`, `ba55bf29c`: skip
a packet that the trees of other headers in its lane cover; one
Stirling-PDF launch, `k1proto/stirling-1`): the SARIF is byte-identical
to the head, and run 6 takes 395.6 s (head 446-465 s in 5 launches).
So part 1 saves about 12%: the covered packets are not the main cost.
The inference above is wrong for most of the 4.27 M calls. The main
cost is in the calls that change the lane (part 2) and in the number of
lanes and packets (K2).

**Census first** (proto): per `addAll` call on the slow method, the
lane (node, premise), the size of `d` and the lane size. This gives the
saving of part 2, and the number of premises per node for K2.

## K2. Which rule feeds the slow lane: done

**Result** (report §7.3; one Stirling-PDF launch per arm, data
`k2abl/`, branches `proto/k2-<arm>-20261208`):

| Arm | Slow run | Engine s | Results (parent 34) |
| --- | --- | ---: | --- |
| step 1, all 8 step-1 rules in the parent form | none | 90.4 | 34, equal |
| step 1, one rule group only: NF1 / CP1 / EE1 / SC1 / CL10 | none | 66-122 | equal (NF1 without SC1: −4) |
| step 1, all rules but EA1, IA1, IA3 | none | 74.6 | 34, equal |
| step 1, EA1, IA1, IA3 only | run 7 (stopped at 120 s) | — | — |
| head, one of SC1, CP1, EE1, CL10, EA1 + IA off | run 6, 440-591 s | 627-796 | 31-36 |
| head, the cleaner part of `a9c64bf35` reverted | run 6 7.8 s; run 7 (stopped) | — | — |
| head, EA1 + IA off and the cleaner part reverted | none | 91.3 | 34, equal |
| head, cleaner part reverted, A1 (meet exit) on | run 7 67.5 s | 190.4 | 36: +2 |

So there are two sources, and each is enough for a slow run:

1. **EA1 with IA1 and IA3** (forward run 7). This is spec item G1; the
   spec linked it to NF1, but NF1 does not make it.
2. **The cleaner kinds** CL2 and LF9, with the record-view role
   (backward run 6 at the head). Before `a9c64bf35`, a cleaner gave
   `rw`, so its kept `ro` tree merged into the `rw` tree.

Both are rules of the spec and are implemented as the spec gives them.
The 2 extra Stirling-PDF results come from the same rules:
`InviteLinkController:285` from EA1, and `AdminLicenseController:337`
from EA1 and from the cleaner kinds. The rest of the landing costs
about 4% on Stirling-PDF (91.3 s against 87.6 s).

## K6. The lane of the cleaner kinds

**Current.** A cleaner keeps the kind of the tree that it keeps (CL2),
and a selected-mark cleaner keeps the tail and the kind (LF9). The
record view applies with the read role SAVED_OPPOSITE. In
`SettingsController#updateConnectionsSettings(Map)`, backward run 6, the
DEMAND lane at the entry (`arg(0)`, `[any]`) then has an `ro` tree
(1,143 nodes) and an `rw` tree (19,048 nodes). It gets 6.15 M packets,
and 1.88 M of them change it. With the cleaner part reverted, the whole
run takes 7.8 s.

**Census** (proto, Stirling-PDF, two arms: the head, and the head with
the cleaner part reverted):

- per `addAll` call on the slow method: the header (tail, exclusion,
  kind) of the packet, whether it changes the lane, and the statement
  that made it;
- per cleaner on the path to the slow method: the kind of the kept tree
  and the number of facts it sends on;
- the hand-off rows into run 6, by kind.

**Then.** One of two designs, chosen by the census:

- **A rule design**, if the packets come from facts that are equal
  except for the kind: a spec change of where the kept `ro` tree meets
  the `rw` tree (the Q-A join, KJ). It must keep the maximum sound claim
  (memory rule: `rw` only with a counterexample) and add no cover outside
  SA.
- **A cost design (K1 part 2)**, if the packets are distinct facts that
  the spec needs: the work per packet becomes the packet size.

**Why second.** At the head this source alone makes the Stirling-PDF
slow run (with or without EA1), and it costs 440-590 s of the
640-660 s. It does not change Conductor. K7 ranks first because EA1
slows two projects.

## K7. The EA1 start in forward run 7

**Current.** EA1 gives the start `x.q.*/∅` for a STAR added fact
strictly above the entry `x.p`. IA3 finds the pairs of a start among the
entries at, above and below its path, and IA4 hands off the wide exit
`x.q.*/∅`. On step 1 this alone makes run 7 take 206-228 s (parent
1.1 s), and step 1 with every other rule on is fast (74.6 s). On
Conductor it makes the hand-offs at barriers 3-5 3-8 times larger and
runs 3-5 slower (report §7.3, K3).

**Evidence for A1.** A1 (the meet exit, `69ef2fd37`) on the head with
the cleaner part reverted: run 7 takes 67.5 s and the total 190.4 s,
with the same 36 results. So the wide exit is a part of the cost, but
not all of it.

**Census** (proto, Stirling-PDF and Conductor, step 1 and step 1 + A1): per EA1 start
in runs 6-7, the entry, the added fact, the number of pairs that IA3
binds, and the rows and hand-off pairs that the start makes.

**Then.** A spec design for the EA1 start (for example, fewer pairs per
start in IA3, or a narrower start), with the Lean model. It must keep
the EAE1-EAE3 routes (`InviteLinkController:285` is one) and every
source/sink pair of the parent.

**Design (8 December).** `docs/design/ea1-alternative-caller-side-20261208.md`:
motivation examples M1-M6 on the head, the no-EA1 arm and the carrier arm,
and the proposal PJ (the start at the entry path) + PR (the read from
above), which replaces EA1 and IA1-IA4. Open: D-E1 to D-E5.

## K3. Conductor run 6 without EA1

**Current.** The rule ablation (report §7.3) puts the larger Conductor
hand-offs at barriers 3-5 and the slow runs 3-5 on EA1 + IA (K7):
without them, the barrier-3 and barrier-4 rows are 17.3 K and 33-34 K
(parent 17.2 K and 29.1 K), and runs 3-5 take 10.9-11.2, 163-164 and
18-25 s (11.7, 136.9, 12.7 s), with the 7 parent results. Run 6 still
stops at the time limit after 774-785 s (parent 426.4 s). Barrier 5 has
26-31 K rows (20.0 K). Near the time limit, 68-70% of the samples are
G1 concurrent marking (heap after GC 7.3 GB of 8 GB); the loop output
restriction is 8-20%.

**Census** (proto, Conductor, the head with EA1 + IA off, one launch per
arm): classify each kept row of barrier 5 by its source (a kind split,
a CP1 companion, an ES1 `$` start, a row that the parent also hands
off), and take a heap census at the start of run 6 (memory rule: on an
event, not with `jmap`).

**Then.** If one class is the growth: a design for that class, in the
spec first. A row of the same pair with an `rw` kind covers the `ro` and
`wo` rows only where the store law already says so (C1T, KJT). No new
cover outside SA (memory rule "no cover beyond SA"). If the heap is the
limit: T1-T3 (ThingsBoard) first, as they lower the same footprint.

## L1. Run-level memo of loop observations (carried over)

Unchanged from the parent proposal (§L1) and the design of 1 December
(`c7bc54eb7`; growth decision open). New evidence: the restriction is
57.4% of Conductor run 4 (one worker from 70 s to 360 s) and 72.2% of
run 6; `PreparedOutputPrograms.intersect` is 13.5% of run 6, 97.4% of
it from the loop consumer observation. The prepared C5 programs now
carry the kind (`40f248924`), so the memo key must hold the premise
class and the kind of the leaf.

## A1. IA4-meet

**Current.** In a backward run, the added fact `x.q.*` at a recursive
call is above the callee entry `x.p.[any]`, so EA1 gives the start
`x.q.*/∅`. IA4 hands off its D row with the exit `x.q.*/∅`, which is
wider than the old entry. The next forward run cuts it at
`depth(q) + 1` and gives the old entry again: the demand store repeats
with period 4 or 6 runs. This breaks F70 (the premise lies inside its
entry; Lean `emitM_inside`, `restrictI_someM`).

**New.** The exit of an EA1 row is the meet `x.p.*` of the start and
the entry (candidate A of `ea1-cycle/design.md`).

**Why.** The exit is inside the entry, so the restriction is an
intersection again. The start stays, so EAE1-EAE3 keep their pairs.

**Evidence** (proto `proto/ea1-meet-20261207`): the cycle goes away; no
emission test changes; the 4 recursive tests still do not end naturally
(they grow by one field per B/F pair, the "second layer"). On Stirling-PDF
(head, cleaner part reverted) it cuts the EA1 run 7 from more than 120 s
to 67.5 s (K7).

**Needs.** Spec rows (IA4, DV-A, B29), the Lean model of the meet exit,
a project gate, and decisions D-1 to D-4.

## T1-T3. ThingsBoard run-1 memory (carried over)

Unchanged from the parent proposal. The census of this landing (report
§8) gives the same ranking at the same wall: one store set per loop
method 1.0-1.3 GB; release of complete subgoals 0.75-0.79 GB; each
published summary stored once up to 0.33 GB; caller-family compaction
about 0.76 GB; small-key interning about 0.46 GB. New for T3: the kind
field made `GroupKey` 48 B (40 B), 34 MB at the guard; a kind packed into
a byte of an existing field gives these bytes back.

## K4. Guard and join costs of the kind code

Two technical changes with no change of result:

1. **One guard pass per demand.** `RestrictedInitialPolicy.emitAdmissions`
   calls `ea1` first; `ea1` runs the guards of `emit` (`validDemand`,
   `normalizeDemandFieldExclusion`, `markSub`, `fitsBudget` twice), and
   the primary path runs them again. `canStoreInitial` calls
   `aboveImage`, which runs `validDemand`, `legalInitial` and
   `fitsBudget` again. New: compute the guard values once per demand
   and pass them to `ea1`, the primary path and `aboveImage`. Evidence:
   2,162 of the 2,674 Conductor kind samples; 88% of the run-6 samples
   below them end in `fitsBudget`.
2. **Common-leaf test in `FlowGroup.kindJoin`.** For each ordered pair
   of `[any]` trees that are not both `rw`, `kindJoin` calls `minusNode`
   twice, also when the trees have no common leaf. New: first test for a
   common leaf (the `allLeaves` cache of `TrieNode`, or a walk that stops
   at the first common path); skip the pair if there is none. Evidence:
   13-15% of Stirling-PDF runs 8 and 10.

Gate: the unit tests of the kinds (T-STORE, T-ORDER, T-C2) unchanged;
paired launches.

## K5. Census of the OWASP run-1 demand edges

Run 1 of OWASP makes 111,438 demand edges (67,953) with the same
analysed methods and target demand. INFERENCE: the store law keeps trees
of different kinds apart (E0, DV-K), so more D edges stay. Census
(proto): the run-1 D edges by the kind of their fact and by the store
rule that kept them. If the extra edges are `ro`/`rw` twins of one
position, the design question is whether KJ can join them earlier; if
not, no change.

## Carried over (unchanged)

R1 (index only the changed records at a barrier), E1 (root test as a
set lookup; budget state for `fitsBudget`), C1 (form building census;
`IntDisjointSets` without a full copy), N10 (annotation index), G1 (G1
marking threshold), F1 (one normal form for FLOW hand-off rows; its
Stirling-PDF part). O1 is void: OWASP now ends by empty demand at run 7.

## Decisions for the user

| # | Decision | Report |
| --- | --- | --- |
| D-1 | The 4 recursive tests are now pinned to the EA1 behaviour (`426d75ce7`: run 7 with one adapted transition; run limit 101; the wall limit), findings kept: accept these pins, or another rule (A1 changes them again)? | §1.3, §9 |
| D-2 | Under A1 the two "long shared-word" tests find the true route of their fixture at run 15 (the tests pin 0): accept the recall gain, or review it first? | §9 |
| D-3 | Land A1 (IA4-meet) in the next iteration? | §9 |
| D-4 | The growth in recursive code (one field per B/F pair) has no rule that ends it under the current constraints: a separate topic? | §9 |
| D-5 | The 2 extra Stirling-PDF results: `InviteLinkController:285` xss (confirmed; from EA1, an EAE1 route; the same class as the parent's stored-data results) and `AdminLicenseController:337` path traversal (provisional; from EA1 and from the cleaner kinds; its path is a constant in the source code, so it is not a true positive). Keep them until K6/K7, or require their removal as a condition of K6/K7? | §3.3, §7.3 |
| D-6 | `AcyclicTerminationBaselineTest` pins: `rootMayRenewal` ends at run 5 (9), `globalCutGrowth` at run 7 (5): accept? | §1.3 |
| D-7 | `RepeatedDemandHiddenRenameTest`: its witness is gone (the helper guide is 3 pairs and the cut keeps the sink): find a new witness, or remove the test? | §1.3 |
| D-8 | T-RW: run 1 handles 6-27 fewer events (≤ 0.02%) under forced `rw` than step 1 (cause not found): accept? (The G-2 delivery difference is now closed leaf by leaf: DV-K, DV1 and arrival order only.) | §1.4, §1.5 |
| D-9 | The selection for the next iteration from §0. | — |

**User answers (8 December 2026):**

- **Slowdowns:** accepted for this iteration. The Stirling-PDF and
  Conductor slowdowns are fixed in the next iteration through K7 and K6,
  with a spec design first. So K7 and K6 are selected (D-9, in part).
- **D-1:** the 4 re-pinned recursive tests are accepted. A1 can change
  them again if it lands.
- **D-5:** both extra Stirling-PDF results stay until K6/K7. The gate of
  K6/K7 requires that `AdminLicenseController:337` goes and that
  `InviteLinkController:285` is explained.
- **D-8:** the T-RW run-1 difference (≤ 0.02%) is accepted as a known
  open point.
- Still open: D-2, D-3, D-4, D-6, D-7, and the rest of D-9.

## Not proposed

- A stop when the hand-off repeats (Stirling-PDF runs 7-11, the
  recursive tests): rejected before (no report-based or repetition
  stops).
- A switch that turns EA1 or the cleaner kinds off for large map lanes,
  or a revert of CL2/LF9 to `rw`: a scope switch, and a claim wider than
  the spec without a counterexample (both rejected before). K6 and K7
  change the rule or its cost instead.
- A cap on the lane size in `TaintGroup`: a cut by a number (rejected
  before).
