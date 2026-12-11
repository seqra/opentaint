# R1: direct read and keep of a demand edge (second design round)

Status: first native direct-carrier round complete, 10 Dec 2026. No rule WI. Process: [design guide](../../spec/design-guide.md).
Reference: `proto/r1-20261210` (`06eb17e86`), the PJ/PR/K8 landing arm with the R1 tests.
Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/`.
Previous round: [R1 field enumeration](r1-field-enumeration-20261210.md).
No change to the landing rules until a native candidate passes its gates.

## 1. User example and hypothesis

Prior run: two producer demand edges.

```
x.* → y.f.[rw] D
x.* → y.g.[rw] D
```

Next run: the added caller leaf is `y.*`. The incoming demand pairs are
`(y.f.[rw], x.*)` and `(y.g.[rw], x.*)`.

| Operation | PJ + PR | Direct read and keep (hypothesis) |
| --- | --- | --- |
| C2 | two projected starts `y.f.*` and `y.g.*` | no callee analysis for those starts |
| Callee | assume the only rows of the two starts are `y.f.* → x.[rw]` D and `y.g.* → x.[rw]` D | the reversed demand relation gives the same D-only virtual rows |
| Caller | PR applies both rows to the broad leaf; one `x.[rw]` D stays | read the paired exit directly; one `x.[rw]` D stays |
| Hand-off | two pairs `(x.[rw], y.f.*)`, `(x.[rw], y.g.*)` | keep both pairs, no callee analysis needed to construct them |

The aim is not to select one of the two entries and drop the other.
The aim is to keep both independent demand edges and read the same caller result, without
a separate analysis that only makes those edges again. A direct result is D; it is not a
new normal record, a confirmed target, or evidence that a callee ran.

Hypotheses:

* H5: the direct read gives the same caller D fact. Apply the native read, mark and cut rules.
* H6: the next hand-off can keep the callee demand without the callee analysis.
* H7: the skipped analysis does not supply a different or additional service that the later runs need.
* H8: this removes work on the real R1 trigger. A reduction in logical pairs is a separate measure.

H5 and H6 in the table follow from the assumed row set. H7 is a condition on actual analysis,
not a consequence of the caller being STAR or the old entry being RW.

## 2. Why the virtual row, not a literal swap

A demand pair is not an executable normal summary. Its entry is a normalized conclusion of
the previous run, with a payload. The exit is the normalized previous premise. The two
directions use different C2 cells.

A direct read for the example uses the projected start key at the entry path and a
D MAY result at the paired exit. The PR read of that virtual row has the same geometry,
kind and layer as the actual row in the example. Keep the next pair as if the virtual row
had been projected at the hand-off. This makes `(x.[rw], y.f.*)`, not the literal endpoint
swap `(x.*, y.f.[rw])`. The latter would give a late STAR entry at x: C2 below that entry
cannot emit a start. A RW entry has a different C2 service.

One-barrier candidate (PA-K):

1. On a PJ-eligible STAR leaf strictly above a local explicit DATA entry, first select the complete
   paired exit relation, with its payload. For the first ablation use FLOW RW ANY entries, FLOW STAR
   exits, no endpoint field exclusions, no ZERO, targets, scoped or virtual static pairs.
2. Form the legal projected premise (with the NZ1 normalization where needed) and the
   virtual D result at each paired exit. Use the native application to the caller. Do not create an
   N record. The direct result can be grouped by equal complete paired exit and result kind;
   in the example the two rows give one caller fact.
3. Do not enqueue the PJ starts for these pairs. Keep all ordinary admissions and all other
   PJ cases. Keep the next pairs of the virtual D rows in the usual hand-off.
4. The no-keep ablation does step 2 only. The literal-swap ablation is a control, not the
   proposed semantics.

This prototype deliberately selects a class by the old endpoints and payload. It does not
prove H7. It does not keep a suspended multi-run store or change the end test.
A retained pair is a refinement permission in the next run, not evidence of execution.

The user example uses RW. The other kinds need the inverse kind transport
(`WO → RO`, `RO → WO`, `RW → RW`, under the native pair transport conditions).
The projected premise is important: an ANY premise that is read literally does not
satisfy the STAR-premise cases of `callKind`. The initial prototype must not silently
reuse a stronger kind for a projected row that does not justify it.

Native sites: `RestrictedInitialPolicy.pjApplies`, `InitialEmissionResults.offer`,
`RunMethodCallServices.enterCallees/applyPjRows`, `EdgeApplication.callKind/moveKind`,
`projectSummaryGuidance`, `HandOff.of`. The field cut, mark/layer rules, target and
static handling, ordinary starts, K8 and normal record service stay unchanged unless a
separate semantic change is selected.

## 3. Counterexample to "RW means there is no progress"

Existing root test M2 (native landing log, `r1/abl/runs/land/R/results/TEST-org.opentaint.jvm.sast.dataflow.AltEa1ExamplesTest.xml`):

```
m2(y) { ret = new; mid = new; mid.h = y.h; ret.n = mid; return ret; }
k2(y) { r = m2(y); ret = new; ret.f = r; return ret; }
```

| Run | Actual row and result |
| --- | --- |
| F1 | m2 `y.* → ret.n.[rw-any]` D |
| B2 | pair `(ret.n.[rw], y.*)`; PJ gives `ret.n.* → y.h.[ro-any]` D |
| B2 caller | k2 `ret.f.* → y.h.[ro-any]` D |
| F3 | m2 `y.h.* → ret.n.h.*` N |

The old pair does not name y.h. Direct reverse read gives y.[rw] in place of y.h.[ro].
The C5 budget of the old exit y.* permits a one-field refinement. Thus a broad
caller does not prevent callee-side demand progress, even for a RW pair. A stronger
normal result in the callee can also supply N2 or another ordinary reader; equal caller
D facts alone do not establish H7.

A two-sibling variant of M2 writes independent fields (not M3, whose original entries
are RO). This is an adversarial native test for the user example's shape.

## 4. Shadow replay of the existing synthetic R1 trace

Unique rendered PJ start keys, by run and owner. Predicted raw virtual rows use the
paired exit and inverse kind. Compare with all recorded native N/D summary rows of the
start (not just the PR result). Data: `r1/mech/trace-pj2/out/{deep,noroute}.log`.

| Test | Owner | Old entry kind | Raw virtual row set equal | Unique PJ start keys |
| --- | --- | --- | ---: | ---: |
| deep | reader | WO | 254 | 254 |
| deep | reader | RW | 0 | 168 |
| deep | writer | WO | 30 | 1,134 |
| no route | reader | WO | 1 | 254 |
| no route | reader | RW | 0 | 168 |
| no route | writer | WO | 30 | 1,422 |

Deep-reader WO rows are `a.word.* → ret.[ro-any]` D. This is an observed case
of exact local reverse service. Group its printed PR reads by run, caller,
caller start, added MAY leaf and raw result row: 844 distinct premise reads
give 254 output groups (170 groups of size 2 and 84 of size 6).
The grouped direct read can give one result for a common exit if some
matched entry supplies it. It must retain the complete eligible entry set,
not the witness alone. The prior real Stirling trace has exact entry × exit
rectangles, so the existing pair relation is a useful input for this operation. Deep-reader RW rows also give RO, not RW.
No-route reader often gives additional `ret.2/3.[rw]` D and N rows.
Writer WO rows often give RW in place of the predicted RO (the native analysis can
lose the kind claim). Thus the user example is a condition, not a general law of RW.

The synthetic trace's PJ class is mostly WO: deep 2,716 WO and 168 RW emission
visits, no-route 3,556 WO and 168 RW; the log deduplicates visit strings per run,
so this is not a live execution count. Every baseline PJ start in this trace also
has an ordinary origin. A direct exact replacement of its PR read and hand-off
preserves the same number of logical pairs. It can remove redundant call work,
but does not by itself stop the CURRENT transparent-start expansion.

This replay uses rendered geometry and final local row sets. It does not prove
same-run external service, descendant service, full native identity, operation
order, or a report result. The real-project shadow comparison must use full
native identities and the actual caller layer and premise.

## 5. Progress and the logical pair count

If a direct row, all other callee services and the next pair set are exactly equal,
the following run receives the same logical relation. This can save analysis work
at the current call. It cannot reduce the logical pair growth of the full R1
round trip without an additional change to demand handling.

In the example the next direction has the entry x.[rw]. If its actual caller
leaf is again x.*, C2 can start x.* and recreate the previous two producer D
edges. The next broad y.* can repeat the same direct read. A policy that always
skips can cycle, or miss the only refinement that finds a narrower path as in M2.
A larger effective NZ5c budget can also enable progress at the same added
path: in M2 the original RW row came from a field cut. New saved records or
dependent summaries can enable progress without a sharper actual leaf.

A genuinely deferred carrier would retain an exact relation for both directions
and awaken it on a more precise actual input. If no precise input arrives, it
needs mandatory native refinement of unresolved live obligations (and their
dependent callee services) before declaring natural end. Merely adding a
multi-barrier keep to the hand-off is not a progress proof; the field-limit
schedule and the hard run limit matter. A deferred edge must not certify a
normal flow. This is a distinct semantic change and requires a distinct gate.

The first native candidate tests the simpler single-barrier PA-K rule. Do not
add a fallback or progress repair until its native results are understood.

## 6. Real-project shadow (DONE)

Target: Stirling-PDF `AdminSettingsController#getNestedProperty`, from the exact pair
census of the previous round. One diagnostic launch through complete F5, no change
to the analyzer's results. Branch `proto/r1-direct-reverse-shadow-20261210`
(`58ef36cda`), from `ad4c78b37`. Data: `r1/census/direct-reverse/{README.md,tables.md,replay.py}`.

The shadow reads an eligible RW incoming pair as D by native SAVED_OPPOSITE
application. It compares with all actual PR results for each complete
(callee, caller ref, added leaf, layer) key. The shadow never offers its results.
For these strictly-above FLOW STAR inputs the raw ANY-premise pair read and
the virtual RW projected-row read give the same D result.

| Run | Full call keys | Direct pair reads / key | Distinct direct D outputs / key | Actual PR applications / key | Distinct actual D outputs / key |
| --- | ---: | ---: | ---: | ---: | ---: |
| F3 | 7 | 7 | 1 | 77 | 9 |
| B4 | 1 | 56 | 7 | 472 | 52 |

* F3: direct `ret.[rw]` D, actual `ret.[ro]` D and eight field-specific RO D
  leaves. Seven different caller premises have the same structural added leaf
  and N/N layer. The direct result is not equal for any of the seven full keys.
  The callee has seven N packets (14 leaves, seven record-retain calls) and
  seven D packets (63 leaves) at its PJ keys.
* B4: direct seven depth-1 RW leaves of `arg(0)`; actual 52 depth-2 RW leaves.
  Here the PJ keys give D rows. The native hand-off has 468 pairs in F5.
  A literal swap gives 0/63 old pairs; even the virtual normalization gives
  0/63 equal next pairs because the native paths grow. Every old pair has
  deeper refinement successors.
* The direct RW result covers the actual PR leaves in the existing same-layer
  FLOW RW-ANY location-cover relation (63/63 summed distinct outputs of the
  F3 keys and 52/52 of B4). The converse cover does not hold. This supports
  the weaker demand-carrier hypothesis, **not** exact service equality.
  The narrower paths and RO claims can change later C2 service.
* All seven F3 and all eight B4 PJ start patterns also have an ordinary origin
  at this self-call in the run. Removing a PJ admission need not remove the
  analysis of its key. This is a measurement of the unchanged run, not a
  guarantee about which keys start after an ablation.

RW here is the normalized frozen EntryInfo payload. In F3 the actual D rows
are RO with FLOW mark exclusions; PD normalization gives them RW at the next
hand-off. Thus B4 has RW incoming payload but not genuinely RW source rows.
The preceding raw B2 producer kind is not in the logs. A guard on the original
row kind would need a selected representation of the dropped information.
The native M2 example in §3 is a genuine RW producer-row counterexample.

This is the measured real trigger: the direct read is cheaper in the number
of applications it could make (not a timing measurement), but it is broader.
A virtual keep could defer the refinement; the shadow alone cannot show that
the later runs recover the lost service or that the found reports stay.

## 7. Native single-barrier ablations (DONE)

Branch `proto/r1-pa-reverse-20261210` (`8ed050b37`).
Data: `r1/pa-reverse/README.md`, test XML and `tables.txt`.
Flag `OPENTAINT_PA_R1=read|keep|flip|keep-all` (off = landing).
The RW arms use local explicit FLOW ANY entry / FLOW STAR exit pairs,
empty endpoint exclusions, no control or static/virtual composition. A concrete
actual can match a FLOW entry by the ordinary mark gate. The all-kind arm
uses the inverse payload kind for the virtual D row. No change to ordinary
starts, the normal record rules, hand-off end rule or field transfer.
The virtual pairs go in the next native hand-off, not the callee's analyzed
row store. Each direct application reads a virtual D row with the projected
premise; no N row or target from this action.

Tests: M1 with RO, M2 with a genuine RW producer edge, 72 independent-route
and decoy variants of M3 (RO and controls), 36 two-RW sibling variants,
20 acyclic end variants, two R1 fixtures.

| Arm | Reduced 110 cases: report losses | Acyclic end test changes (20 tests) | R1 deep max pairs | R1 no-route max pairs |
| --- | ---: | --- | ---: | ---: |
| off | 0 | 0 | 1,184 | 1,828 |
| direct read, no keep | 37 | 0 | 1,184 | 1,828 |
| literal flip | 37 | 0 | 1,184 | 1,828 |
| virtual D keep, RW | 0 | 5 (1 RUN_LIMIT 101) | 1,184 | 1,828 |
| virtual D keep, all kinds | 0 | 8 (7 RUN_LIMIT 101; one further end change; added provisional report) | 1,184 | 1,734 |

All arms keep the R1 deep confirmed report in F11. No arm meets the R1
pair bound. The RW keep has the *same* 110 reduced report results and end
runs as off. Keeping the demand, not just the caller result, is necessary.

### 7.1 M2: a positive result for the user's preservation claim

| Run | Off | Direct read only | Direct read + virtual keep |
| --- | --- | --- | --- |
| B2 | m: `ret.f.* → x.h.[ro]` D; k: `ret.q.* → x.h.[ro]` D | no m start; k: `ret.q.* → x.[rw]` D | same broad k result, no m start; keep `(x.[rw],ret.f.*)` |
| F3 | narrower service from m | k has x.$ / x.h.* starts; no m start, no report, natural end | m starts at x.$ and x.h.*; row `x.h.* → ret.f.g.*` N |
| F5 | confirmed | no route | confirmed |

The literal flip also loses the finding: its late STAR entry does not admit
the below-entry actual. The synthetic virtual D row permits the future
refinement. Thus the hint has a positive native result: it is possible to
skip the current PJ analysis and keep the demand that brings the route back
in the following iteration, even when the current caller result is coarser.
The 36 independent RW branch variants give the same distinction between
read/flip (loss) and virtual keep (equal reports).

### 7.2 Why the rule is not WI

The native acyclic `deepWrapper` (nv11) has 19 pairs in every run 9–101
with RW keep. Even runs from 10 have 5 direct reads and 5 retained carriers;
odd runs have 7 direct reads and 6 carriers. It keeps re-making the demand
without progress. The landing arm has natural end at run 21; the keep arm
reaches RUN_LIMIT at 101 (the confirmed finding stays). With all-kind keep,
seven acyclic cases reach RUN_LIMIT and a wrong-sink case gets a new
provisional result.

There is also a direct R1 work measurement. For all four PA arms, the
unique processed non-ZERO premise-pattern counts by method equal the
flag-off counts in every one of the 30 fixture/run observations. For example,
deep reader run 13 has 640; deep writer run 14 has 688. The all-kind keep
makes 2,528 direct reads and 608 retained virtual pairs in deep run 14.
It removes PJ admission calls, but the ordinary admissions of the same
keys stay. Deep R1 has the same logical pair sequence as the landing arm
with both keep forms. The user example's equal D result explains this:
putting the same D demand back in the normal hand-off keeps the cause of
the next growth.

No full project timing or memory gate for these ablations because none
passes the native gate. No Lean model or new proof for a withdrawn rule.

## 8. Design decision

The two user claims have different results:

1. **Preserve without analysis:** possible in the native M2 and two-RW
   sibling cases. Use virtual D-row projection, not literal pair reversal,
   and preserve every independent paired exit.
2. **Same caller result:** correct for the stated vector when the
   actual rows are the two virtual rows. The deep-R1 WO reader trace gives
   exact local examples. It is not a general law of broad STAR + RW.
   On the real Stirling trigger the direct result is a broader D cover;
   the native PJ output has new paths, kinds and normal record service.
   The stronger claim that a broad input cannot give progress is false.

The tested always-direct PA-K policy is not WI. It puts virtual demand back
as active rows, has a measured acyclic cycle, and does not remove R1's
distinct analyses or its logical pair growth. Avoid a cap or another prefix
cover. Do not add a stop rule that discards the 19 repeating pairs merely
because their count is constant.

**Next design question:** a demand relation that stays pending, not necessarily
a new set of active refinement rows at every barrier. It can be represented
as the exact path family of the prior round. A broad read of the family
with common paired exit can make one D caller result and preserve all
unserved entry members. A refined actual or changed effective C5 budget
requires ordinary analysis of the relevant relation. If no refined actual
appears, the unresolved service needs a mandatory native wake (do not stop
or pass the hard limit with a route lost). The virtual row evidence does not
establish the lifetime, dependency closure or wake condition. Select these
semantics before a separate native lazy-carrier rule. Full exact family
batching and the small exact PR-work reduction are separate from this
semantic change.

Blind spots: no behavior-changing ablation of the single real owner; no
real-project timing/heap gate; no complete route attribution from shadow
coverage; no multi-barrier lazy prototype or proof. The real trace is one
owner and its normalized RW payload cannot recover the original row kind.
The R1 no-route CURRENT growth is still outside a PJ-only fix.
