# R1: field enumeration of the PJ demand in recursion (campaign)

Status: first design round complete; 10 Dec 2026. No rule WI. Branch of the campaign: `proto/r1-20261210` (from the landing arm `proto/pj-y1r-20261210`).
Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/`. Process: `spec/design-guide.md`.

## 1. Problem

Spec `spec/summary-application.md` §6.1. In a recursive method whose sink side reads k branch fields (`f`, `g`), the
demand entries are the words over `{f, g}`: `ret.f.g.f`, `ret.g.g.f`, ... PJ gives one start for each entry below an
added fact (cell PJ8), and each start hands off its own pairs. So the pair count is about k^d at depth d.

| Measured (synthetic, k = 2) | Head (EA1 + IA) | Landing arm (PJ + PR + K8) |
| --- | --- | --- |
| demand pairs at runs 6, 10, 14, 18 | 9-28, a period-4 cycle, depth at most 3 | 72, 440, 1,930, 8,230 |
| deep true routes (recursion gap search) | 7 of 11 confirmed | 11 of 11 confirmed |

The head is small only because its IA4 cycle cuts the depth back, and that cycle loses deep true routes. Data:
`sapp-20261208/dtests/wordchunk/README.md` §7, §8.

## 2. The key observation (user, 10 Dec)

The only goal of PJ is to keep the demand edge for the later runs, where the demand can be refined. A PJ start does
not need to analyze each entry separately. It must keep what the next run needs from the call (N1 a callee pair, N2 a
callee record, N3 a caller pair; `spec/pj-pr.md` §1) so that a later run can refine it.

## 3. Properties to keep (design guide rule 8)

| # | Property |
| --- | --- |
| P1 | reports (confirmed and provisional) equal to the landing arm: suites, recall tests (M1-M7s, E2V1), the T1 battery, SappGen, the gap-search sets (`PjAcyclicEndVariantsTest`, `WordChunkGapSearchTest`, `DtestEss5Test`, `DtestK1FixedTest`), OWASP, Conductor; Stirling-PDF under KI1 |
| P2 | the R1 test: the demand pairs per run grow at most linearly in the run |
| P3 | the deep routes that PJ gains stay confirmed (WordChunk long shared-word, g2, g3, g4, g8) |
| P4 | the memory rules: no new flag or guard bit; no scope switch ("in recursion turn X off"); keep the FL+1 caps; no cover beyond SA; serve every source/sink pair |

## 4. Hypotheses

| # | Hypothesis | Test |
| --- | --- | --- |
| H1 | PJ8 creates the multiplication: one start for each entry, and each start hands off pairs with its own exit, so the next run gets the children of every entry | count per run: entries, PJ starts per added fact, pairs per start |
| H2 | the entry set is a word set also without PJ; the head's IA4 cycle only hid it | the head with IA off; the head with EA1 and IA off; the R1 test on each |
| H3 | the growth is in the hand-off exits, not in the starts: an exit that keeps the old entry keeps the demand edge and stops the multiplication | ablation of the PJ hand-off exit |
| H4 | the same class occurs on the projects (a real trace) | census of the landing arm on OWASP, Stirling-PDF, Conductor |

## 5. Plan

| Step | Content | Design guide |
| --- | --- | --- |
| S0 | the R1 test (`PjRecursionFieldEnumerationTest`): pairs bounded linearly, the deep route confirmed; it fails now on the landing arm | — |
| S1 | real trace: census of the PJ fan-out and the demand growth per method and run on the projects | rule 1, 5 |
| S2 | mechanism: trace the R1 test; ablations for H1-H3 | rule 3.1 |
| S3 | design from the key observation; one native prototype per option; measure P1-P3 | rules 3-6 |
| S4 | review against the code; the trivial alternative (a constant cap on PJ starts per added fact; EA1 back) | rule 10 |
| S5 | decision (WI), spec text, Lean | rules 11-13 |

## 6. Directions to test (not decided)

| # | Direction | Idea |
| --- | --- | --- |
| C1 | one demand-keeping start per added fact and callee | the join of the projections of the entries below the added fact |
| C2 | one start per first field below the added fact | at most k starts per added fact, not k^d |
| C3 | the PJ hand-off keeps the old demand edge | a D row of a PJ start hands off the old entry as its exit, so PJ keeps the pair and does not refine it; refinement comes only from other starts |
| C0 | trivial alternative | a constant cap on PJ starts per added fact; EA1 back |

## 7. Results

### 7.1 S0: the R1 test (DONE)

`PjRecursionFieldEnumerationTest`, `proto/r1-20261210` `28b2661b0` (a known-failing reproduction). Data:
`sapp-20261208/r1/test/README.md`.

```
main()    { x = source(); y = writer(x); z = reader(y); sink(z) }
writer(a) { ret.1 = a } | { n = writer(a); ret.2 = n } | { n = writer(a); ret.3 = n }
reader(a) { ret = a.B } | { ret = reader(a.2) } | { ret = reader(a.3) }
```

"R1 no route": `B = 2`. "R1 deep route": `B = 2.2.2.2.2.2.1` (one true route of depth 7). Run limit 15, no adapter.
Asserts: (a) pairs(r) <= 30 + 6r (3 methods, at most one new pair per branch field per run, plus a constant of the
head size); (b) the deep route is confirmed, the no-route test has 0 confirmed; (c) no wall timeout.

| Test | Arm | r6 | r8 | r10 | r12 | r14 | (a) | (b) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| no route | landing | 86 | 159 | 419 | 717 | 1,828 | FAIL | PASS |
| deep route | landing | 60 | 88 | 272 | 400 | 1,184 | FAIL | PASS (F run 11) |
| no route | head | 9 | 21 | 9 | 21 | 9 | PASS | PASS |
| deep route | head | 9 | 19 | 9 | 19 | 9 | PASS | FAIL |
| bound | | 66 | 78 | 90 | 102 | 114 | | |

The campaign branch also carries the gap-search tests and re-pins of the test-change study (`06eb17e86`).

### 7.2 S2: mechanism (DONE)

Data `sapp-20261208/r1/mech/README.md`; prints on `proto/r1-mech-20261210` `d68bb8736`.

* The demand is a word enumeration of the frontier. A transparent start (writer F `a.*`, reader B `ret.*`) has one D
  row for each exit and child field, because the NZ5c budget `depth(exit) + 1` lets each leaf go one field deeper;
  each D row becomes one pair. Factor 2.00 per round trip when the exits are a full word layer.
* No-route test: CURRENT rules fill the layer (the view of the base-branch B record, ordinary starts at equal paths).
  Without PJ the writer counts are the same; pairs at run 14: 1,734 without PJ, 1,828 with PJ.
* Deep-route test: PJ fills the layer through PR. At the recursive call of `reader` the leaf `a.*` lies above the
  entries `a.2`, `a.3`; the PR read gives the caller start a D row (572 of 576 reader F starts with a D row at run 13
  have the field `3`). Without PJ: 12-21 pairs per run, the deep route still confirmed (F run 11).
* The head cuts the depth: EA1 gives one start `ret.*`; IA4 makes its exit empty, so the budget is 1; the cut leaf
  `[rw-any]` covers the deeper D leaves; period 4, depth at most 3, the deep route (depth 7) is lost.
* The smallest demand that keeps N1-N3 for the deep route: the route chain, 1-6 pairs per run (a keep-chain filter
  confirms at F run 11). A merged pair keeps the route only if its budget is the deepest merged entry depth + 1 (the
  head uses the merged exit depth + 1 and loses the route).

### 7.3 S2: ablations (DONE)

Data `sapp-20261208/r1/abl/README.md`; switches on `proto/r1-abl-20261210` `150d40b4a`.

| Arm | Change | R1 no route (run 14) | R1 deep route (max) | Deep route | Gap routes, P1 quick set |
| --- | --- | --- | --- | --- | --- |
| landing | — | 1,828 | 1,184 | kept | kept |
| `cap0` | no PJ | 1,734 | 21 | kept | lost (M1-M4, E2V1, ...) |
| head, head with EA1 and IA off | — | 9 / 1,734 | 19 / — | lost / — | — |
| `first`, `join` (H1 (i), (ii)) | one start at the first field / at the join | unchanged / ends | — / ends | lost (`join`) | need the IA1 image and IA3 lookup back: 10-11 acyclic variants to RUN_LIMIT, 2 provisional entries added |
| `exitE` (H3) | the PJ exit = the old entry | unchanged | unchanged | kept | a PJ start already sits at its entry |
| `exitP`, `exitA`, `exitP-both`, `join+exitB` | cut the exit back above the entry | ends | ends | lost | 4-7 gap routes lost |
| `exitB` | every start strictly below its entry hands off its entry | 320 | 257 | kept, 2 runs later | kept |
| **`cap1`** | at most one PJ start per added leaf in one C2 query (the first entry in visit order) | 1,771 | **36** | kept (F run 11) | kept; `DtestEss5Test` 24/24; T1 battery as the landing arm |
| `cap2`, `cap4` | at most 2 / 4 | landing | landing | kept | kept |
| `lcapN` | the cap on the PR read only | — | 141 | — | — |

Verdicts: H2 confirmed (the no-route growth is CURRENT; the head hid it with its IA4 cycle). H1 confirmed for the
deep-route test only: the second PJ start of one added leaf and its PR read make the growth (PR read 1,184 → 141, the
start 141 → 36). H3 refuted as stated (a PJ start already hands off its own entry). Every arm that ends R1 in both
tests cuts the refinement back above the entry and loses the deep route.

### 7.4 S1: census (DONE)


Data: `sapp-20261208/r1/census/README.md`. The first Conductor launch completed run 5; the hard timeout was in run
6. The second launch was stopped after run 2. No new launch was necessary to decide H4.

| Project | Owner, site | Measure |
| --- | --- | --- |
| Stirling-PDF | `AdminSettingsController#getNestedProperty`, self-call | F3: 7 entry paths, fan 7, 63 hand leaves. B4: 9 paths, fan 8, 468 hand leaves (416 of PJ premise keys). F5: 52 depth-2 paths, 468 pairs, no summary producer |
| Conductor | `ScriptEvaluator#getObject`, self-call, B2 | one added leaf `ret.*(T8)`, six PJ starts: Element, MapKey, MapValue, each in FLOW and TAINT; six hand leaves |
| Conductor | three `Function#apply` lambdas of `AbstractProtoMapper#fromProto`, short cycle, B2 | fan 56, 32 distinct depth-1 paths per method, 221 of 223 hand leaves of PJ premise keys |
| OWASP | all runs | maximum PJ fan 1, no recursive method in the census |

The Stirling-PDF case has words such as `MapValue.MapValue`, `MapValue.headerValue`, and
`headerValue.headerValue` in F5. H4: the project has the local R1 shape and word growth. Sustained exponential
growth is **not** established. The owner has no output rows in F5. The total pair counts of successive runs in the
same direction do not show this growth. A PJ premise key can also be the key of an ordinary start, so these counts
do not attribute the growth to PJ alone.

Volumes (design guide rule 5): Conductor B2 has 33,980 explicit method pairs and 91,073 scoped pairs; F3 has
1,172 distinct PJ links (818 with fan greater than 1) and 1,365 distinct PJ starts. On an earlier PJ-only
diagnostic, Conductor F3 had 14,313 live PJ call start offers and 19,046 PR row reads, including repeats.
A new operation at every call offer has a different, much larger cost. The head R0 census had 409,324–891,556
offers per Conductor run 2–5. These are not all from the same arm. They are not timing or memory gates.

B4 of the Stirling owner has eight PJ D packets with one premise each and 416 hand leaves, so at least one packet
has at least 52 leaves with the same premise. This gives a grouping opportunity. The log does not contain the full
endpoint relation and all payloads: it does not give the exact number of merge groups.

### 7.5 S3: PJ1, a canonical one-start choice (WITHDRAWN)

Data: `sapp-20261208/r1/pj1/README.md`. Native branch `proto/r1-pj1-20261210`, commit `1c106e57f`.
Flag `OPENTAINT_PJ1_ORDER=min|max`, off = reference. It keeps one PJ start and link per added leaf in a call
query. Ordinary starts, C5, PR, K8, hand-off and loop processing do not change. The earlier `cap1` arm was
small on the deep R1 test, but did not test distinct report keys under one added leaf.

Test `DtestEss5Test.PJ1 two incomparable routes`, reduction of M3:

```
m(x) { ret = new; ret.f = x.h; ret.g = x.k; }
k(x) { v = m(x); ret.q = v; }
root() {
    v.h.q = source(); v.k.q = source(); x1 = k(v);
    sink_left(x1.q.f.q); sink_right(x1.q.g.q);
}
```

| Run | off | min | max |
| --- | --- | --- | --- |
| B2 | `m: ret.f.$, ret.g.$` | `m: ret.f.$` | `m: ret.g.$` |
| F3 | `k: x.h.$, x.k.$` | `k: x.h.$` | `k: x.k.$` |
| F5 | both confirmed | left confirmed | right confirmed |
| End | NO_DEMAND_EDGE run 5 | NO_DEMAND_EDGE run 5 | NO_DEMAND_EDGE run 5 |

72 variants (depth 1–3, both field orders, EXACT/MUST sources, two true routes or one true and one decoy, B and F
wrapper): off keeps all reports; each canonical choice loses confirmed reports in 24 programs. In the one-true
case, it can lose the only finding. The loss is not a delay: all 72 programs reach the natural end.

Decision: **not WI**. The selected start does not preserve the demand edge for the independent other branch.
Changing the order does not repair the rule. No project launches or Lean proofs for this failed rule.
The code and test stay on the prototype branch; the worktree is removed.

### 7.6 S3: prefix merge of the demand relation (WITHDRAWN)

This is a separate experiment on the hand-off, not a repair of PJ1. Data:
`sapp-20261208/r1/merge/README.md`. Native branch `proto/r1-merge-budget-20261210`, commit `c2a88e748`.
At a late FULL hand-off, after the exact-service selection, group unprotected single-premise D FLOW DATA/DATA
pairs of ordinary methods by one unchanged complete endpoint and the other endpoint's base, mark and tail (no
exclusions or statics). If the group has different paths, replace them with one ANY at their common prefix.
The merged entry payload is RW. The pair keeps the maximum depth of its old exits, so C5 has
`min(L, max(depth(exit), max(old exit depths)) + 1)`. The floor is separate from the pair key. Both C5
paths (native and prepared) use it. The floor is for the next run, not a multi-run progress counter.

| Arm | R1 no-route r14 pairs | R1 deep r14 pairs | Deep confirmed | Complete both | Acyclic changes (20 tests) |
| --- | ---: | ---: | --- | --- | --- |
| landing / off | 1,828 | 1,184 | yes, F11 | yes | 0 |
| entry merge | 4 | 4 | **no** | yes | 15 (11 reach RUN_LIMIT) |
| exit merge | 4,099 | 4,097 | yes, F9 | **no** | 12 |
| entry then exit merge | 2 | 2 | **no** | yes | 15 (10 reach RUN_LIMIT) |
| entry then exit, old NZ5c budget | 2 | 2 | **no** | yes | not run |

The exit-only arm grows to 8,194 pairs in deep run 15 and ends with OOM; the no-route case has a TIMEOUT in
run 14 (30 s test wall). The entry and both arms hold the incoming entry depth at zero after run 2. They lose
the deep confirmed result and add provisional reports in two acyclic cases. In the both arm, the 11
`WordChunkGapSearchTest` tests pass, but this does not compensate for the loss. The off arm has only the
two known R1 bound failures in 33 tests and gives the same R1 counts and reports as the landing arm.
The local-budget control gives the same R1 outcome as the both arm with the depth floor.

The review gives a reason that is independent of the field cut. With an admitted entry `e`:

| Operation | Pairs `(e,p.f.*), (e,p.g.*)` | Merged pair `(e,p.[any])` |
| --- | --- | --- |
| C5 selects a raw `p.[ro-any]` D | `p.f.[ro-any]`, `p.g.[ro-any]` D | `p.[ro-any]` D |
| Apply maximum old budget | same two leaves | same one leaf |
| Next hand-off | two RO entries | one RO entry at `p` |
| C2 for the added `p.f.$`, FLOW entry | `p.f.$` N | only `p.$` N (RO companion); for a TAINT RO entry, no start |

C5 selects before it cuts. The depth number does not keep the old endpoint paths, and an RO entry at the
common prefix does not give the same start as the original one. This is a code-level service counterexample;
the tests above establish native report and convergence changes. This sample uses RO in the new hand-off
because the raw selected leaf is RO; making a widened guidance payload RW also changes the C2 service, not
just the cut. See `r1/carrier-review.md`.

Decision: **not WI** for each arm. The merge changes C2 and C5 services even with the maximum exit budget.
The exit-only rule makes R1 worse. The execution site of the merge is per projected hand-off pair; the
floor is read per C5 row/program ticket. The real trace gives population counts, not the number of eligible
merge groups or the cost of the floor read. No project timing or Lean work after the native failure.
The code stays on the prototype branch. Its worktree is removed.

## 8. S4: comparison and independent review

The review (`sapp-20261208/r1/carrier-review.md`) states the demand service, not the number of PJ starts:

* For each live route, a callee pair **or** an applicable callee record (N1/N2), and the caller pair (N3), must
  stay when no other row supplies the service. A PJ link's PR read cannot confirm a report by itself. But a
  PJ start can produce a normal record; other leaves can also use its ordinary rows. Thus a replacement cannot
  only preserve a coarse caller MAY result and drop the callee refinement service.
* In M1, the prior pair is `(ret.f.[ro-any], y.*)`. The new B record is `ret.f.* → y.h.*` N, and the
  caller pair involves `a.h.[ro-any]` D. The old pair does not name `y.h`. In M3, the records can name
  different paths `y.h` and `y.k`. The PJ1 test shows that these paths can serve different report keys.
* A reverse read of the old demand pair (PA) makes a D caller result, not a saved N record. PA alone was
  refuted before (C0b in `docs/design/ea1-alternative-caller-side-20261208.md`). A keep of the old pair would
  also need the service of callees that do not run, a progress guarantee, and a retirement rule. This is a
  change of the single-barrier model. Do not treat the guidance relation (which can project ND members and
  normalize tails and exclusions) as an exact executable summary.

| Alternative | Result |
| --- | --- |
| no PJ | loses M1–M4 and E2V1; leaves CURRENT R1 |
| one PJ start (any fixed canonical order) | native independent-route loss |
| only one PR link, all starts | deep R1 still 141 pairs in run 14; no proof for the skipped caller service |
| first field or join start | needs above-entry IA rules again; join loses deep route, acyclic cycles |
| old entry as PJ exit | same pairs as the landing arm on R1 |
| prefix merge plus deepest exit budget | native loss or larger growth (§7.6) |
| direct demand read with no keep | previously measured loss; the callee service goes |

### 8.1 Shadow replay: a different kind of group

A common-prefix group is a cover, not the demand itself. The rendered synthetic hand-off traces have many
families of paths with the same fixed endpoint. The LCP grouping replay gives 2–3 groups for deep R1 and
2–7 groups for no-route R1 across the writer/reader hand-offs. It does not keep all paths.

A second shadow replay retains the complete rendered path set of a group in a graph. It makes a trie,
shares equal suffix subtrees, and checks that enumeration of the graph gives the original rendered path
set (no widening). The grouping uses one fixed rendered endpoint and the varying base and rendered tail.

| Hand-off r13 | Rendered pairs | Group roots | Graph nodes | Graph arcs |
| --- | ---: | ---: | ---: | ---: |
| deep route | 1,184 | 3 | 30 | 57 |
| no-route | 1,828 | 7 | 53 | 97 |

Data: `sapp-20261208/r1/merge/{replay_dag.py,dag-replay.md}`. This is an opportunity for a compact relation,
not a native result: the replay starts with all rows, has no full native identity or payload, and does
not reduce the logical C2 starts or PR row applications. A graph that is expanded at C2 still enumerates
the words. No WI claim.

The native code already shares immutable suffix subtrees in `FlowTree` and `TaintTree` (`TrieInterner`).
The lost sharing is at `LeafViews.leafViews` (a Pattern per path), `projectSummaryGuidance` (leaf × premise),
the hand-off compactor, and the row-index builder. An exact family of unary FLOW pairs can keep the existing
packet tree and one fixed endpoint instead. Its expansion must give the same complete pair set, with the
same payload on each terminal, the same PD5 entry payload join across groups, and the same per-exit budget.
Preserve native order or measure a changed order (KI1). Do not replace a disjunction of alternative starts
with a multi-premise key (AND).

However, C2 emits an `InitialAp` for each admitted path, and the engine keeps one analysis identity for
each distinct premise. PR also holds links to individual keys and reads individual publications. To reduce
the number of native operations (not just the size of the snapshot), the grouped relation must survive these
sites. The exact family alone therefore fails the current logical-pair metric. If the goal becomes a bound
on materialized rows and field visits instead, the R1 test must state that metric explicitly and keep its
recall and completion checks. An exact path language can have a large minimal graph for other path sets; the replay does
not give a global linear bound.

There are smaller performance-only tests: share identical complete C2 query results/PJ link families while
keeping the per-ref offer marker, or use the existing prepared C5 output programs to scan a raw packet once
instead of once per matched exit. Neither drops a logical pair; neither is a fix of P2 on its own.
First measure repeats, allocation and row checks. Earlier repeated-offer memo results (§3.3 of the landing
spec) do not show a saving for a new per-offer cache.

### 8.2 Exact real-project replay (DONE)

One targeted diagnostic launch of Stirling-PDF, branch `proto/r1-exact-pairs-20261210` (`ad4c78b37`),
stopped after the F5 hand-off. The log gives full normalized DATA pair identity and payload at
`AdminSettingsController#getNestedProperty`, plus actual live C2 offers at its self-call.
Data: `sapp-20261208/r1/census/exact-pairs/{README.md,tables.md,replay_exact.py}`.

| Incoming run | Full native pairs | Entry identities × exit identities | Entry DAG nodes/arcs | Exit DAG nodes/arcs | Exact roundtrip |
| --- | ---: | ---: | --- | --- | --- |
| F3 | 7 | 7 × 1 | 2 / 7 | 1 / 0 | yes |
| B4 | 63 | 9 × 7 | 2 / 8 | 2 / 7 | yes |
| F5 | 468 | 52 × 9 | 4 / 22 | 2 / 8 | yes |

For each run this is an exact full Cartesian relation, not a prefix cover. Every pair has a FLOW ANY
entry, FLOW STAR exit, no exclusion and EntryInfo RW (empty exclusion). No control or scoped pair for
this owner. The replay also checks the PD5 join. In F5 the 9 fixed exits share the same entry-language
root; the 52 fixed entries share the same exit-language root. Thus the whole 468-pair relation can be
described by two exact path languages and one rectangle. The node counts do not include owner/header,
order, indices, or runtime query work. The earlier rendered labels would collapse 468 actual pairs to
102, because the display names of some fields are equal but their accessor IDs are different.

At the real self-call F3 has 17 live offers (7 PJ leaf-offers each with fan 7, 49 PJ emissions and
7 ordinary emissions); B4 has 10 offers (one PJ leaf-offer with fan 8, 8 PJ and 26 ordinary emissions).
All seven F3 PJ offers have the same structural added leaf (base, path, tail, mark exclusions and field
exclusions) and the same set of seven projected start patterns. The log does not include the added
layer or the caller ref premise. This gives a possible exact shared family (49 memberships as 7 keys
and 7 family references), not permission to deduplicate the subscriptions or complete C2 result.
A factorized snapshot alone still makes the broad C2 query enumerate 7 or 8 starts. The F5 snapshot
has no active summary producer at this owner. The diagnostic is not a project time/memory gate.

## 9. Decision and next design question

No tested rule is WI. Keep the current PJ/PR/K8 semantic contract of the landing spec. Do not restore EA1/IA,
choose an arbitrary entry, or replace a set of entries by its common prefix on the basis of the R1 count.
The deep-route count is not a sufficient gate. The other source/sink pairs and acyclic convergence must stay.

P2 is not weakened. Track two parts of the target separately:

* P2-PJ: the additional demand that PJ/PR makes must not enumerate the fields of a branch family just to
  keep its demand. The deep R1 fixture measures this mechanism.
* P2-CURRENT: the transparent start with one D row per exit and child field must not enumerate the branch
  family. The no-route fixture has this growth even with PJ off. A PJ-only rule cannot meet the total P2.

The promising design question is **how to keep the relation of independent demand edges without eager
enumeration**. A choice of one edge and a widened prefix both lose information. The shadow replay suggests
that the word relation itself can be small if it retains its branch structure.

Two distinct next-round options:

| Option | Selected experiment, before a new semantic rule |
| --- | --- |
| Exact path families | Use the exact Stirling rectangle (§8.2) and synthetic branch languages. Measure the remaining C5/PR visits and exact family sizes on Conductor if necessary. A native experiment must use the grouped relation without expanding every path just to preserve a D edge. If it expands all paths for C2/PR, measure it only as a storage change; it does not meet P2 |
| Lazy demand service | Shadow-measure which PJ projections have an ordinary origin, supply N records or are read by other normal leaves, give new caller D rows, and later get a precise input. A small D-only carry experiment must retain N1/N2 and N3 for *all* pending edges, including independent children, and measure delay, retained obligations and termination. Do not skip a route on the basis of the baseline shared-start count; it changes when PR is removed |

**Exact family sketch (EF, not selected):** inside one owner and compatible endpoint/payload class,
write the pair relation as the union of complete rectangles `E × X`. Here `E` is an exact entry language
and `X` an exact exit language. Merge two rectangles only if their unchanged language, endpoint class
and payload are equal. Do not create a cross product from unrelated pairs. A unary packet with one
premise already has the form `E × {x}` at hand-off, and repeated equal packet languages can share a
root. For C5, for a member `j`, test whether some `e ∈ E` admits `j`, then select the raw result against
each applicable `x ∈ X` with the original per-exit cut. There is no need to visit the same exit once for
each admitted entry in that rectangle. For C2, the union of all entry languages with the PD5 payload
join must give the CURRENT/PJ emission family. A broad STAR query cannot be replaced by one start:
it needs a family-aware demand operation or equivalent service for every projected start. Start with
the C5 work counter, not a new fact type; shadow-compare the exact outputs (including order and layers)
with the ungrouped path. This is a performance experiment, not a claim to meet P2.

For either design, the relation has to keep owner/context, block ports, marks, exclusions, layers, the paired
exit, and its refinement budget. A lazy rule needs a precise trigger for mandatory refinement if a sharper
input does not arrive, and a retirement test that does not terminate with an unserved route. A rule that
carries prior rows over multiple barriers, changes the natural-end test, or changes normal record service
selects new semantic scope (proof-guide.md). It needs a distinct design round, not another repair of PJ1.

### Design guide checklist

| Item | State |
| --- | --- |
| Failure class, real trace, volume | DONE for local R1 trigger; no sustained project exponent established |
| Ablation and native prototype | DONE for the synthetic mechanisms and candidates; all candidates fail |
| Project findings/time/memory gate | not run for withdrawn candidates; original landing gate is still open |
| Selected/unchanged scope | no rule selected; landing PJ/PR/K8, C2/C5, records, cutoff, control and field transfer stay |
| Review, trivial alternative | DONE (§8, PJ1 and both-local controls) |
| WI, proofs/model | none WI; no new Lean model or proof for these rejected rules |

Blind spots: the full paired native project trace covers one owner only; no real counterfactual for the growth mechanism, no native
symbolic or lazy relation prototype, no measurement of its execution cost, no formal eventual-refinement
proof. All project counts are descriptive census data. Do not use them as a performance gate. The R1
risk remains open in the landing spec; the landing arm still needs its original project gate.


## 10. Follow-up: direct read and preservation of the demand (second round)

The user gave the vector `x.* → y.f.[rw]`, `x.* → y.g.[rw]`, then the caller leaf `y.*`.
Instead of running PJ, reverse the D relation, make the common caller result, and
keep the independent callee demand edges. The investigation and prototype results
are in [R1 direct demand carrier](r1-pj-demand-carrier-20261210.md).

The native virtual-row keep is different from a literal pair swap. It preserves
all 110 reduced report cases, including the 37 cases lost by read-only and literal
flip. It does not meet the total gate: the acyclic deep wrapper cycles (19 pairs,
runs 9–101); the deep R1 pair sequence and unique analyzed starts are unchanged.
The real Stirling direct output is a D cover of the actual PR output, not
equal service (F3 one vs nine D results, B4 seven vs 52). PA-K is not WI.
The direct grouped read and a pending, rather than perpetually active, demand
family with a mandatory refinement contract remain the design direction.

### Follow-up decision (idea II)

The user selected the physical-work objective: the exact logical demand
relation may have exponential membership if kept compact and not eagerly
enumerated just to preserve demand. This supersedes the logical-pair cost
assertion in P2; the deep-recall, report identity and completion gates
are unchanged. Track P2-PJ and P2-CURRENT separately as before.

See [reversible demand refinement forest / exact family service](r1-reversible-refinement-forest-20261210.md)
for the native lifetime ablations, exact family representation and
query/transfer probes, selected conservative design and proposed physical
gate. Keep the native logical selector and iteration contract. No WI
and no new production rule until the integrated physical and project
gates pass.
