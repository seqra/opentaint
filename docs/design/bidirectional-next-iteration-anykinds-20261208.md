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
> run 6 (parent run 8). The bisect puts the Stirling-PDF cause in the
> C2/C5 rules of step 1, not in the kind code. ThingsBoard runs out of
> memory in run 1 as before (15 false negatives). This document ranks
> the next changes.

Design rules: [design-guide.md](../../spec/design-guide.md). The gate for
every item:

- The confirmed and provisional results are identical to the parent
  build (`40f248924`).
- All suites are green: module, jvm, the rule suite in bidirectional
  mode, and Lean. The 4 failing recursive tests of the parent (report
  §9) are the exception until the user decides D-3.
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
| 1 | K2 | Which step-1 rule feeds the slow method (census, then design) | census + design | Stirling-PDF 7.4 times slower; spec item G1 | The slow run appears with step 1 (no kind field); the parent run 6 takes 2.9 s; spec item G1 linked the storm to NF1, but neither the NF1 revert nor the removal of EA1 removes it (report §7.3) | Decides the fix: a rule design (spec G1) or K1 |
| 2 | K1 | Admission of a TAINT packet without a canonicalization of the whole lane | algorithmic | Stirling-PDF | 95% of run 6 is one method (`updateConnectionsSettings`): 6.15 M packets; each one that changes its tree canonicalizes the whole lane (19,048 nodes). Prototype of part 1 (skip covered packets): exact, run 6 −12% | Part 2 (local canonicalization): not known before the census |
| 3 | K3 | Census of the larger Conductor hand-offs at barriers 3-5, then a design | census + design | Conductor timeout in run 6 (parent run 8) | Rows: 63,875 / 94,365 / 165,239 (17,209 / 29,154 / 19,995); runs 3-5 take 46.6 / 372.8 / 247.4 s paired (11.7 / 136.9 / 12.7 s) (report §4.1, §5) | Back to the parent run times, if the extra rows have one source |
| 4 | L1 | Run-level memo of loop observations and admission answers (carried over) | algorithmic | Conductor runs 4-6 | The loop output restriction is 57.4% of run 4 and 72.2% of run 6; `PreparedOutputPrograms.intersect` 13.5% of run 6 (report §7.3) | Most of the restriction time if the hit rate is high (census first, as in the parent proposal) |
| 5 | A1 | IA4-meet: the exit of an EA1 row is the meet of the start and the entry | design | 4 failing recursive tests; F70 "restriction = intersection" | The EA1 start with a wide IA4 exit repeats the demand store with period 4-6 runs in recursive code (report §9; `ea1-cycle/design.md`) | Removes the cycle; keeps EAE1-EAE3; the tests still need decision D-3 (second layer) |
| 6 | T1-T3 | ThingsBoard run-1 memory (carried over) | algorithmic + technical | ThingsBoard OOM: 15 false negatives | The same wall at the same event count; the kinds add ≤ 43 MB (report §8) | As in the parent proposal: T1 + T2 about 1.8-2.4 GB, T3 the rest |
| 7 | K4 | One guard pass per demand in `emitAdmissions`; a cheap common-leaf test in `FlowGroup.kindJoin` | technical | Conductor runs 2-6; Stirling-PDF runs 8, 10 | `ea1` and `aboveImage` repeat the `emit` guards: 2,162 of 2,674 kind samples of Conductor; `kindJoin` is 13-15% of Stirling-PDF runs 8 and 10 (report §7.1) | 2-3% of Conductor; up to 13% of Stirling-PDF runs 8, 10 |
| 8 | K5 | Census of the 64% more OWASP run-1 demand edges | census | OWASP run 1 (CI project) | Run-1 demand edges 111,438 (67,953) with the same methods; Java worker CPU +28% (report §6) | Run-1 time only; decides if a design is needed |
| 9 | R1, E1, C1 | Barrier index, root-list scan, `fitsBudget` state, form building (carried over) | algorithmic + technical | all projects | Barrier 1 is still led by the root-list scan; compaction costs 12.8-30.9 ms per 1,000 rows (5.0-10.6) (report §6) | As in the parent proposal |
| 10 | N10, G1 | Annotation index; G1 marking threshold (carried over) | technical, tuning | run 1; Conductor GC | GC and VM 40-55% of the process CPU in Conductor runs 3-6 | As in the parent proposal |

Order of work: the censuses of K2, K3 and K5 and the hit-rate census of
L1 first; they are independent and decide the designs. K1 part 1 is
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

## K2. Which step-1 rule feeds the slow lane

**Current.** The bisect (report §7.3) shows that step 1 (`006a18bac`:
NF1, CP1, SC1, EA1, EE1, IA1-IA4, CL10; no kind field) already makes a
run of 228-739 s. The parent run 6 takes 2.9 s. The diagnostic ran only
at the head.

**Census** (proto, Stirling-PDF, one launch per arm, paired):

- the `addAll` diagnostic of `proto/run6-diag-20261207` on the parent:
  the size of the `updateConnectionsSettings` lane and its packet count;
- the same on step 1 with one rule removed per arm. Done at the head
  (report §7.3): without EA1, run 6 takes 466 s; with the FLOW form
  back (NF1 revert), run 6 stops at the time limit. So neither rule
  alone. Next arms: SC1 (C2 reads the static carry with the mark `*`;
  the 4 Dec proto had SC1 alone with 0 storms in 6 launches on older
  code), CP1, EE1, IA1-IA4, CL10.

Also count the premises (lanes) per node of the slow method. The first
hypothesis (NF1 alone: each concrete STAR start of the nested map is its
own premise) is refuted: the NF1 revert makes run 6 longer. EA1 alone is
refuted too.

**Then.** If one rule makes the packets: a design question for that
rule. If the packet count is only the true demand of the
nested maps: K1 alone.

**Why it matters.** K1 makes each packet cheap. If the rule makes 10-100
times more packets than the parent, a cheap packet is not enough for the
next field limits (runs 8 and 10 grow too: 32-34 s and 60-70 s against
5.5 s and 7.1 s).

## K3. Census of the larger Conductor hand-offs at barriers 3-5

**Current.** Barrier 2 is 84% smaller than in the parent (77,918
against 477,919 rows), but barriers 3, 4 and 5 are 3.7, 3.2 and 8.3
times larger. Runs 4-6 spend 57-72% in the loop output restriction. The
paired control: runs 3-5 take 46.6, 372.8 and 247.4 s (11.7, 136.9,
12.7 s), and the timeout comes in run 6 (run 8).

**Census** (proto, Conductor, one launch per arm): classify each kept
row of barriers 3-5 by its source:

- a kind split (rows that differ only by the pair kind);
- an EA1 start, a CP1 companion, an ES1 `$` start;
- an IA4 exit wider than its entry (the §9 mechanism);
- a row that the parent also hands off.

**Then.** If one class is the growth: a design for that class, in the
spec first. A row of the same pair with an `rw` kind covers the `ro` and
`wo` rows only where the store law already says so (C1T, KJT). No new
cover outside SA (memory rule "no cover beyond SA").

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
(they grow by one field per B/F pair, the "second layer").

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
| D-5 | The 2 extra Stirling-PDF results, both from step 1: `InviteLinkController:285` xss (confirmed; traced to EA1, an EAE1 route) and `AdminLicenseController:337` path traversal (provisional; not EA1, other step-1 rule not found): accept as recall gains, or review first? | §3.3 |
| D-6 | `AcyclicTerminationBaselineTest` pins: `rootMayRenewal` ends at run 5 (9), `globalCutGrowth` at run 7 (5): accept? | §1.3 |
| D-7 | `RepeatedDemandHiddenRenameTest`: its witness is gone (the helper guide is 3 pairs and the cut keeps the sink): find a new witness, or remove the test? | §1.3 |
| D-8 | G-2: the stored rows differ from step 1 exactly by DV-K, but 9.6% of the OWASP run-1 delivery difference is not traced leaf by leaf to DV-K or DV1 (no other cause found). T-RW: run 1 handles 6-27 fewer events (≤ 0.02%) under forced `rw` than step 1 (cause not found). Accept, or ask for a leaf-level dump first? | §1.4, §1.5 |
| D-9 | The selection for the next iteration from §0. | — |

## Not proposed

- A stop when the hand-off repeats (Stirling-PDF runs 7-11, the
  recursive tests): rejected before (no report-based or repetition
  stops).
- A switch that turns the step-1 rules off for large map lanes: a scope
  switch (rejected before); K2 finds the rule first.
- A cap on the lane size in `TaintGroup`: a cut by a number (rejected
  before).
