# Summary application project performance

The active measurements use separate KEEP revisions. Each
time and memory cell gives driver seconds and launch peak GiB.
For each project the three configurations use the same pinned inputs.

| Project | CURRENT | PJ/PR/K8 | Active KEEP | KEEP end and findings |
| --- | ---: | ---: | ---: | --- |
| [OWASP](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-owasp-root-check-order-20261216/native-active/tables.md) | 172.28 / 9.52 | 173.66 / 9.57 | 174.31 / 9.54 | `5e8e0b174`, F7 with no demand, all 2,633 confirmed fingerprints |
| [Conductor](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-two-lane-20261216/live-b4/three-configurations/tables.md) | 1,039.74 / 10.03 | 1,039.72 / 10.10 | 106.88 / 9.67 | `727b0ff3d`, B4 HashMap C2 rejection after both admissions, 5 partial fingerprints |
| [Stirling-PDF](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-attach-20261216/active-f5/tables.md) | 732.13 / 9.78 | 748.12 / 9.64 | 79.05 / 9.55 | `14d5ebe21`, F5 serves both AuthController FLOW ranks and then rejects a UserController offer. 29 of 33 confirmed, 0 of 3 provisional. |

OWASP fails the driver time gate. Conductor ends before the B4
handoff. Stirling-PDF completes B4 and ends during F5. Both have
partial findings. The first timed prototype has gaps in demand
retention. Its comparison appears below.

## Configurations

| Configuration | Summary application and handoff |
| --- | --- |
| CURRENT | Pinned head `74d6b63a0`. EA1 emits a broad start above the entry. IA permits that start in C5. Pass selected demand to the next run and drop older demand. |
| PJ/PR/K8 | `b9b525623`. PJ projects a STAR caller to the deeper entry. PR reads new rows and targets through the projected link in MAY form. K8 permits a matching STAR to read a saved same-direction NORMAL record below it and gives DEMAND. Use the same handoff policy as CURRENT. |
| KEEP prototype | `70f294c74` on `proto/r1-keep-native-20261214`. Use PJ/PR/K8 and drop older demand in runs 1–3. From B4, disable PJ and PR. Retain selected demand roots with producer identity, ports, and PD5 support. Read current D and resolve supported requests with the bounded native executor. Continue K8 for saved NORMAL records. |

KEEP uses `OPENTAINT_R1_KEEP=true`. The two PJ-based launches use
`OPENTAINT_PJ_Y1R=true` for K8, `OPENTAINT_PJ_K8=false` for the older
experiment, and `OPENTAINT_PJ_DIAG=false`. The full design permits a
reverse read only from an opposite producer. The producer must supply
the current request authority or a certificate for the exact older
service and order. A previous same-direction D row supplies no read
authority. Native CURRENT publication in this run follows its usual
rules. The prototype keeps the historical archive dormant.
[Summary application spec](../../spec/summary-application.md) ·
[KEEP design](../design/r1-reversible-refinement-forest-20261210.md)

The policy requires the following retained state.

| Boundary | Demand tree | Active input |
| --- | --- | --- |
| F1 and B2 handoffs | Empty | Native handoff |
| F3 handoff into B4 | Selected F3 demand and its support | Native H3 |
| Each completed run from B4 | Previous tree ∪ all admitted D offers, D publications, D targets and their exact support | Native selected handoff |

Keep both pairs in `x.* → y.f.[rw]` and `x.* → y.g.[rw]`. Their shared
caller result `x.[rw]` can use one output packet. Each pair remains
available for a later exact refinement, even if its native offer gives
an empty publication delta or the handoff omits its owner.

In g4, the tree already has the B4 demand with exit budget 4. F5
loses the depth-4 child when the ordinary start receives only the
budget-3 permission. Binding both permissions before that same start
restores the native result. In g10, a live B6 request uses selected
F3 demand after current and saved service give no answer. The local
lease restores the F7 finding. The two cases expose gaps in request
authority and service. They leave the full KEEP soundness gate open.
[g4 B4 producer and F5 consumer receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-g4-flow-transaction-20261215/README.md:12) ·
[g10 native comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-automatic-singleton-20261214/README.md)

### Implemented demand tree

The KEEP prototypes keep one immutable generation per completed producer
from F3. Each generation links to the previous one. `RetainedDemand`
keeps selected handoff roots and their available support.
`FullDemandArchive` adds native store membership from B4 in active KEEP.
The passive flag `OPENTAINT_R1_KEEP_FULL_D_ARCHIVE=true` also enables
this capture. The measured OWASP and Stirling-PDF builds pass the
archive as a separate chain. The measured Conductor build attaches
the archive to `RetainedDemand`.

```text
after F1 and B2:  no retained generation
after F3:         RetainedDemand = selected F3 roots + available support
after run r ≥ 4:  RetainedDemand = previous + selected roots + available support
                  FullDemandArchive = previous + native D membership for run r
for run r+1:      active input = H_r.demand

producer = (run, direction, field limit, method, block, entry port, exit port)
membership[producer, offered | published, premise, output header] = output DAG root
target[producer] = set of premises with an admitted DemandTarget
```

| Record | Stored data | Use |
| --- | --- | --- |
| Selected roots, from F3 | DATA and target source roots in native handoff order. Keep available support, including removed DATA roots that can contribute to PD5, the joined entry permission. | Recover the selected pair and explain its permission. |
| Offered D, from B4 | The input to native summary-store admission after C5. This includes offers that give an empty delta. | Keep demand that actor cover absorbs. |
| Published D, from B4 | The actual DEMAND deltas, including kind joins. | Keep rows that later cover removes from the handoff. |
| Admitted D targets, from B4 | Target premise members at each physical port, including target-only owners. | Keep demand for a terminal target. |

The archive tags each generation with the producer run, direction and
field limit. It indexes membership by method, block, entry port and
exit port in the producer's direction. The selected handoff roots use
the consumer ports, with entry and exit reversed. FLOW and TAINT use shared
access-path DAG roots keyed by typed premise and conclusion header.
Each root keeps one typed premise paired with its exact outputs,
including types, tail, exclusions, kind and marks. REACH and targets use
typed premise sets. For example, one `x.*` entry can share an output
root that has both `y.f.[rw]` and `y.g.[rw]` branches. KEEP stores both
branches without a PJ start for either one. Root union can visit DAG
nodes and arcs without expanding the root into individual pairs.

Equal offers share one membership entry at a port. The archive counts
offers with an empty delta. Membership answers which pairs reached the
store and which pairs published. Selected C5, cover and target receipts
also identify contributors. Complete ordered parent links for each
offer, including equal offers, and capture from every compact producer
remain open.

The lineage trial (`10a332cb1`) attaches the archive to each
`RetainedDemand` generation. It also keeps selected compact C5
contributions and offer deltas, selected raw and normalized FLOW and
TAINT admissions, handoff cover bases, and target-control receipts.
These records supply evidence for the selected producers.
[Compact C5 archive](#compact-scoped-c5-demand-history)

`H_r.demand` supplies the next active C2/C5 index. A completed run
seals its archive even when that index is empty. Native CURRENT
publications supply this run's visible results. The archive stays
dormant. A limited historical service path can bind selected
`RetainedDemand` roots for an exact opposite-direction request.
Earlier same-direction demand supplies lineage only.

Stirling-PDF B4 at `14d5ebe21` recorded 19,095 offers, including
12,755 with empty deltas, and 6,340 published deltas. The archive
holds 5,730 summary membership slots and 304 target slots.
At `getNestedProperty`, a separate capture
found 49 FLOW coordinates that pass C5 and never publish. That capture
used 37 root slots and visited 41,781 merge arcs and zero leaf paths.
[B4 archive counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-attach-20261216/active-f5/Stirling-PDF/bidi/analyzer.log:817) ·
[Native membership census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-lane-trace/post-c5-typed-membership-census.txt:23) ·
[Live capture cost](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-inline-post-c5-stirling-live-20261214/README.md:44) ·
[Provider tests](#parent-support-before-c5-result-union)

`87c6ba4e6` transfers the joined membership indexes into the
archive. Both flag settings pass seven focused tests. The transfer
and copy snapshots match in the same fixture, including an offer with
an empty publication delta. OWASP transfers all 930 summary root slots
(897 in B4 and 33 in B6). The prior launch has 893 B4 slots and two
more B4 offers. The two launches have the same 2,633 confirmed
fingerprints and end at F7 with no demand.

OWASP takes 175.49 s / 9.55 GiB with transfer, compared with
174.31 s / 9.54 GiB on its parent. B4 through F7 take 6.38 s and
6.69 s, respectively. B2 takes 4.78 s more before transfer starts.
The launch fails the driver time gate. Withdraw this rule from the
selected design.
[Three-configuration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-archive-membership-transfer-20261216/native-active/tables.md) · [Archive receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-archive-membership-transfer-20261216/native-active/transfer-receipt.json)

The measured `fa970e011` line uses a separate archive chain with
`OPENTAINT_R1_KEEP_FULL_D_ARCHIVE=true`. The newer custody test
(`db27c5c23`) verifies that a covered offer, a displaced publication,
and a target-only owner survive an empty F5 handoff. Eight focused
KEEP tests pass. The control has 19 passes and two skips. The broader
KEEP test stops at an unbound family.
[KEEP tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mandatory-custody-20261215/keep-tests.log) ·
[Control tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mandatory-custody-20261215/control-tests.log) ·
[Broader KEEP test](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mandatory-custody-20261215/keep-broad-tests.log:205)

The audit of `e39271c19` finds membership capture at native ROOT and
scoped ports. It also finds a gap in the compact path. The graph
emits a merged packet to the native store after contributor union.
The store keeps that geometry. Each contributor needs a link before
the union. The separate whole-owner family trial keeps its final
authority but omits its offered and covered history from the archive.
The full tree must seal both sources of demand in the same generation.
The selected DATA receipts cover only a subset of C5 providers.
[Demand tree contract](../../spec/summary-application.md#61-known-risk-r1-demand-growth-in-recursion-with-several-branch-fields-open-design-campaign)

At Conductor B4 `getDynamicTasksSimple` port `2/93 → 93`, two raw
inputs give the same admitted D packet. The first publishes a delta.
The second still needs its lineage in the tree. A separate replay of
native inputs checks two permission rows that produce the same D
packet within one C5 operation. That case needs both provider links
before C5 result union.
[Live actor cover](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-scoped-c5-20261215/native-b4/body.jsonl:5377) ·
[Scoped C5 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-lineage-20261215/README.md)

OWASP reaches F7 with no outgoing demand and the same 2,633 confirmed
fingerprints. B4 keeps 1,027 archive slots, including 134 targets.
F7 ends with 1,086 slots. B4 takes 8.26 s / 9.58 GiB, against
7.76 s / 9.49 GiB for original KEEP. Total driver time is 179.35 s and
peak RSS is 9.68 GiB, against 173.66 s and 9.57 GiB for PJ/PR/K8.
This launch fails the project cost gate. It gives no isolated cost
estimate for the archive.
[Per-run timings, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mandatory-custody-20261215/project-OWASP/tables.md) ·
[Archive counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mandatory-custody-20261215/project-OWASP/OWASP/bidi/analyzer.log:525)

## Measurement

One KEEP launch per project, with the archived controls. Project model
hashes, test revision, heap, deadline, mark mode, and field schedule match
within each project. KEEP uses the ranked base `09a487132`. OWASP also
has a same-revision flag control. Conductor and Stirling-PDF use the
archived controls.

Each cell gives seconds / GiB. A completed iteration includes the engine
and handoff. `F` means forward and `B` means backward. The F3
measurement includes retained-root capture at the
handoff. A timeout or rejection gives elapsed time to that event.
Iteration RSS is the highest process sample in that interval.
Launch peak RSS uses the harness samples. The newer launches sample
iteration RSS about every 0.1 s. The archived CURRENT launches for
Conductor and Stirling-PDF use about 1 s. The launch and iteration
samplers can capture different peaks. A dash means the iteration
was outside the launch. [Normalized timings, RSS, and fingerprint deltas](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/native-20261214/measurements.json) ·
[Iteration data](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/native-20261214/iterations.tsv)

## End conditions and findings

This table uses the first timed KEEP prototype. Each cell gives the
end condition and confirmed / provisional counts.

| Project | CURRENT | PJ/PR/K8 | KEEP prototype |
| --- | --- | --- | --- |
| OWASP | F7, no outgoing demand, 2,633 / 0 | F7, no outgoing demand, 2,633 / 0 | F7, no outgoing demand, 2,633 / 0 |
| Conductor | B6 timeout, 7 / 0 | B6 timeout, 7 / 0 | B4 rejection, 5 / 0 |
| Stirling-PDF | F11 run limit, 33 / 3 | F11 run limit, 33 / 3 | B4 rejection, 29 / 0 |

The full CURRENT and PJ/PR/K8 launches reach the same end iteration and
emit the same sink fingerprints on each project. The earlier Conductor
and Stirling-PDF census launches had an external stop after the F5
handoff. The Conductor controls have the same deadline. PJ/PR/K8 reaches
B6 sooner and spends more of that deadline there.
[Earlier census launcher](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/launch.sh) ·
[Stirling-PDF report counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/Stirling-PDF/bidi/analyzer.log:1006)

The first Conductor and Stirling-PDF KEEP runs end before the B4
handoff. Each reports its F3 count.
PJ/PR/K8 also has 5 Conductor and 29 Stirling-PDF findings at F3. It
reaches 7 and 33 at F5. The rejections leave family service unfinished.
The delayed-route tests show a separate failure when a live request
cannot use retained demand. In g4, two B4 permissions support one F5
start. Removing the budget-4 permission from the request removes the
depth-4 D child. A request-local read of that retained permission
restores the child and the native service order with the same start.
[Conductor F3–F5](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/conductor/bidi/analyzer.log:778) ·
[Stirling-PDF F3–F5](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/Stirling-PDF/bidi/analyzer.log:784) ·
[B4 retained permission test](#retained-c5-permission-on-an-active-start)

End-to-end launch time includes analyzer setup and the final report.
Each cell gives IFDS seconds / harness wall seconds up to the end
condition above.

| Project | CURRENT | PJ/PR/K8 | KEEP prototype |
| --- | ---: | ---: | ---: |
| OWASP | 224.16 / 296.27 | 224.31 / 290.97 | 236.63 / 293.74 |
| Conductor | 1080.02 / 1142.66 | 1080.01 / 1142.28 | 142.76 / 202.69 |
| Stirling-PDF | 759.00 / 918.26 | 777.59 / 817.68 | 79.86 / 120.58 |

## OWASP

| Iteration | CURRENT | PJ/PR/K8 | KEEP prototype |
| --- | ---: | ---: | ---: |
| F1 | 120.46 / 9.39 | 120.78 / 9.49 | 125.64 / 9.44 |
| B2 | 31.32 / 9.46 | 32.93 / 9.54 | 33.66 / 9.49 |
| F3 | 13.84 / 9.47 | 13.45 / 9.54 | 14.34 / 9.49 |
| B4 | 2.52 / 9.47 | 2.31 / 9.54 | 7.76 / 9.49 |
| F5 | 2.39 / 9.48 | 2.43 / 9.54 | 2.64 / 9.49 |
| B6 | 0.99 / 9.48 | 0.89 / 9.54 | 1.15 / 9.49 |
| F7 | 0.74 / 9.48 | 0.87 / 9.54 | 0.76 / 9.49 |
| **Driver s / launch peak GiB** | **172.28 / 9.52** | **173.66 / 9.57** | **185.96 / 9.56** |

All three arms emit the same 2,633 sink fingerprints. KEEP issues zero
late family requests. It retains 486 native roots by F7. In B4 the engine
time rises from 1.64 s to 7.05 s against PJ/PR/K8. Handoff time goes from
0.66 s to 0.72 s. The KEEP scheduler records 31,619 source descriptors in
B4 with zero family requests. [KEEP log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/native-20261214/OWASP/bidi/analyzer.log)

### Same-revision flag control

Both `70f294c74` launches end at F7 and match all 2,633 sink fingerprints.
The off launch uses the same model, rules, heap, deadline, mark mode, and
field schedule. The driver intervals give these measurements.

| Measure | KEEP off | KEEP on |
| --- | ---: | ---: |
| B4, s / sampled peak GiB | 2.73 / 9.43 | 7.76 / 9.49 |
| Driver s / launch peak GiB | 181.33 / 9.46 | 185.96 / 9.56 |

[All iteration timings, RSS, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/keep-flag-control-owasp-20261214/tables.md)

## Conductor

| Iteration | CURRENT | PJ/PR/K8 | KEEP prototype |
| --- | ---: | ---: | ---: |
| F1 | 31.71 / 9.51 | 31.84 / 9.55 | 33.12 / 9.46 |
| B2 | 47.38 / 9.59 | 39.48 / 9.65 | 40.35 / 9.55 |
| F3 | 50.63 / 9.62 | 27.06 / 9.70 | 27.17 / 9.57 |
| B4 | 397.79 / 9.71 | 288.68 / 9.83 | 0.87 (rejected) / 9.56 |
| F5 | 246.40 / 9.85 | 47.43 / 9.85 | — |
| B6 | 265.82 (timeout) / 9.82 | 605.23 (timeout) / 9.93 | — |
| **Driver s / launch peak GiB** | **1039.74 / 10.03** | **1039.72 / 10.10** | **101.52 / 9.61** |

KEEP rejects two origins with different paths and tails at
`ChatCompleteTaskMapper#getMappedTask`. Its partial report has two fewer
reference fingerprints and zero additions. F3 capture visits 33,491
origins and retains 15,126 roots across 502 owners, including 3,131 typed
support roots. [KEEP log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/native-20261214/conductor/bidi/analyzer.log)

## Stirling-PDF

| Iteration | CURRENT | PJ/PR/K8 | KEEP prototype |
| --- | ---: | ---: | ---: |
| F1 | 27.56 / 9.30 | 27.15 / 9.42 | 27.57 / 7.67 |
| B2 | 20.21 / 9.40 | 17.57 / 9.50 | 17.87 / 9.38 |
| F3 | 4.53 / 9.41 | 5.46 / 9.50 | 5.02 / 9.40 |
| B4 | 18.49 / 9.41 | 18.65 / 9.51 | 0.81 (rejected) / 9.40 |
| F5 | 2.83 / 9.44 | 3.45 / 9.52 | — |
| B6 | 535.07 / 9.45 | 490.28 / 9.58 | — |
| F7 | 7.14 / 9.64 | 5.49 / 9.61 | — |
| B8 | 36.28 / 9.63 | 49.43 / 9.71 | — |
| F9 | 4.86 / 9.67 | 5.23 / 9.62 | — |
| B10 | 70.18 / 9.76 | 113.08 / 9.62 | — |
| F11 | 4.99 / 9.68 | 12.32 / 9.62 | — |
| **Driver s / launch peak GiB** | **732.13 / 9.78** | **748.12 / 9.64** | **51.31 / 9.44** |

KEEP rejects three origins with different paths or mark shapes at
`EmlProcessingUtils#generateEnhancedEmailHtml`. Its partial report has
seven fewer reference fingerprints and zero additions. F3 capture
visits 3,103 origins and retains 832 roots. [KEEP log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/native-20261214/Stirling-PDF/bidi/analyzer.log)

The native late-no-PJ ablation disables PJ/PR from B4 and completes
at the F11 run limit. It matches all 33 confirmed and three provisional
fingerprints. Driver time and launch peak RSS are 707.95 s / 9.66 GiB
against 748.12 s / 9.64 GiB for PJ/PR/K8. B6 takes 492.49 s versus
490.28 s. B10 takes 83.89 s versus 113.08 s. The design still requires
retained service for g4 and g10. The Stirling-PDF result measures the
effect of disabling late PJ/PR on this project. In all three arms,
88–90% of the B6 Bidi execution sample stacks include TAINT
canonicalization in scoped point admission.
[Per-run ablation, fingerprints, and exact end](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/late-no-pj-terminal-stirling-20261215/README.md)

A terminal launch at `cce2aa621` adds B4-onward membership and selected
Eml ROOT FLOW receipts to native late-no-PJ. It reaches the F11 limit
with the same 33 confirmed and three provisional fingerprints. Driver
time and launch peak RSS are 690.13 s / 9.69 GiB. B4 takes 19.64 s /
9.38 GiB and B6 takes 484.42 s / 9.41 GiB. The launch captures 737,910
D offers, of which 705,884 give no publication. It retains 30,903
slots by F11. The 38 FLOW transactions at the selected port account
for 114 of those slots. B10 has the largest offer volume, with
294,201 empty publication deltas across 299,542 D offers.

B4 has 18,830 admitted D offers, including 12,834 with empty deltas.
The same archive logs 51 DATA provider receipts and 25 FLOW
transactions at its configured scope. These counts measure different
things. The root union keeps edge membership at all native ports.
Exact contributor capture still needs coverage at the other ports and
for ZERO, REACH, and Target service.

Harness time is 832.14 s against 817.68 s for PJ/PR/K8. Analyzer
startup takes 79.66 s with a cold build, against 4.08 s for the pinned
control. The archive launch leaves the active authority native. The
comparison measures the combined arm and leaves the cost of each
capture mechanism open.
[Per-run timings, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-live-demand-tree-20261215/demand-tree/tables.md) ·
[Confirmed and provisional fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-live-demand-tree-20261215/demand-tree/fingerprints.md) ·
[Archive counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-live-demand-tree-20261215/demand-tree/archive.tsv)

`67263e396` adds an opt-in meter for an empty publication delta. It
counts whether the offer adds a typed coordinate to the archive union
already computed at the port. The native FLOW and TAINT tests each
give one new covered offer and one repeat. Ordered deltas and exact
membership match the control. All 17 tests pass. In the pinned Stirling
launch, B10 gives 316,879 empty deltas. Of these, 3,335 offers add at
least one exact coordinate and 313,544 contain only prior coordinates.
These are membership counts. A distinct occurrence can still add support
for a coordinate that the tree already holds.
The metered run reaches F11 with the same 36 fingerprints. Driver
time and launch peak RSS are 735.41 s / 9.64 GiB, against 690.13 s /
9.69 GiB for the archived unmetered launch. B2 demand differs before
the meter starts, so its isolated cost remains open.
[Meter tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-offered-union-meter-20261215/focused-retry.log) ·
[Per-run archive counts, times, RSS, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-offered-union-meter-20261215/meter-on/comparison.md)

In the terminal late-no-PJ launch with the archive, inclusive B6
samples contain `TaintGroup.canonicalize` in 27,262 of 30,715 Bidi
stacks. B10 has `retainSummary` in 85 of 2,536 stacks and
`publishCallResult` in 1,717. The metered launch has the same pattern,
with 75 of 2,429 B10 stacks in `retainSummary`. The two profiles put
most sampled work outside the summary-offer site.
[Unmetered execution samples](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-live-demand-tree-20261215/demand-tree/selected-frame-counts.txt) ·
[Metered execution samples](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-offered-union-meter-20261215/meter-on/selected-frame-counts.txt)

Prototype `80a5e75e9` skips cover between unchanged canonical TAINT
rows. A restored lane takes the complete native pass first. In the
focused insertion, subtraction visits 12 nodes and four arcs, against
33 nodes and 11 arcs in the native pass of the shadow comparison.
All 83 tests pass in each of the shadow and active modes. The project
effect on B6 time and RSS remains open.
[Native TAINT cover results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-clean-cover-20261215/README.md)

## Reduced tests and limits

The same build passed 56 PJ control tests and 47 KEEP tests. The 26
acyclic cases and 110 ESS outcomes match. Delayed g4 and g10 match the
report, first NORMAL run, end condition, and all 220 observed iteration
checkpoints. The retention test covers ordered roots and PD5 support
from an origin that native selection removes. Detailed packet order
remains outside this comparison. [PJ test summary](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-20261214/pj-control-tests/summary.txt) ·
[KEEP test summary](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-20261214/keep-actor-tests/summary.txt) ·
[Delayed fixture comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-20261214/compare-delayed-fixtures.txt)

Both R1 stress cases stop in F5 at an unsupported reader family.
The deep route ends before its expected F11 report. The B4 meter records
65,842 work units for the deep route and 90,929 for no route. The
completed B4 sample leaves the full materialized bound open.
[R1 stress results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-20261214/r1-stress/results/TEST-org.opentaint.dataflow.bidi.PjRecursionFieldEnumerationTest.xml)

The cheaper late-PJ removal still leaves CURRENT-driven field growth.
The prototype keeps the native scalar C5 and handoff indexes. It builds
bounded typed origin keys for live requests. General family execution,
historical activation, and a complete materialized work bound remain
open. The short rejection times end partial work. KEEP remains
experimental under the design guide.
[Late-PJ ablation](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/late-no-pj/README.md) ·
[Design guide](../../spec/design-guide.md)

## Typed family continuation

Revision `80d81058a` groups the unresolved origins at their native
ranks by raw and NZ1 headers and effective layer. The header excludes
the field path. A singleton uses its complete C5 fiber. A repeated
header uses one family region. Intervening ranks require a shared
program with separate slices in the native work order.

With `OPENTAINT_R1_KEEP_TYPED_FAMILY=true`, Conductor claims both
singleton origins at `ChatCompleteTaskMapper#getMappedTask` in B4.
Their raw and NZ1 fibers contain one and three rows respectively.
A concurrent request stops B4 during actual scoped child admission at
`ParametersUtils#replace`, before the singleton bodies can be verified.
The driver ends after 100.00 s at 9.62 GiB launch peak. It emits five
partial fingerprints. [Continuation timings and evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/typed-family-conductor-20261214/tables.md)

The scoped admission must keep the actual method context, child block,
entry port, logical route, and target. Use that scope's complete typed
C5 fiber and each exit budget. Its native order is saved replay, target
admission, current-link registration, then body work. The archived
Conductor census recorded 3,521,620 scoped scans and 221 projected
members for one `ParametersUtils#replace` entry in B4. This entry is
a measured size reference. The continuation stack trace identifies
the owner and admission site. [Native stack](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/typed-family-conductor-20261214/conductor/bidi/console.log:1654) ·
[Scoped census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/conductor-census.txt:205)

Stirling-PDF's recorded B4 rejection has two equal-header FLOW origins
with a TAINT origin between them. The earlier full native Eml trace
also shows both FLOW origins offering the same complete packet at
`getAttachments` and receiving the same saved view. The parent
premises stay distinct through the bind-back. At `e54d65b95` the
native FLOW operator maps a shared suffix without per-origin transfer.
At `a8e456319` one native saved-view application and bind-back keep
both captured origins. The focused suite passes four tests. These
are operator checks. The continuation below tests scoped admission and
interleaved rank slices. Historical D activation remains open.
[Native Eml trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-mixed-rank/trace/ORACLE-events.txt:3161) ·
[Focused test results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-20261214/replay-tests/summary.txt)

## Scoped admission and rank slices

The scoped prototype `d48897fac` reuses a raw key only in the same child
state and effective layer. It keeps target admission and the original
CURRENT link when the existing state owns all requested work. A fresh
singleton uses the native physical entry and per-exit C5. Repeated
unresolved paths in one typed header still require a grouped body.
`30a403127` checks the complete offer before it allocates AP keys and
allocates selected scalar keys at their first rank within the offer.
The scoped suites passed 10 and 15 tests, respectively.
[Scoped tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-20261214/focused-tests/summary.txt) ·
[Allocation-order tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-order-20261214/focused-tests/summary.txt)

The two active Graal Conductor trials record 16 and 15 scalar
singleton starts before their B4 rejections. Neither trial starts
different paths with the same typed header at the same target.
The Stirling-PDF local scalar
diagnostic records two such paths in one offer under PJ with local
projection disabled. It uses the scalar body to measure that offer.
These counts cover the observed prefixes.
[Singleton count and run policies](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/scoped-singleton-census.json)

The scoped Conductor launch of `d48897fac` claimed both previously
observed `getMappedTask` singleton regions and stopped at a root C5
request for `ChatCompleteTaskMapper#getHistory`. B4 ended after
1.09 s at 9.56 GiB sampled RSS. The driver took 104.07 s and launch
peak RSS was 9.60 GiB. It emitted five partial fingerprints. The
launch leaves the earlier `ParametersUtils#replace` entry unverified.
[Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/scoped-family-conductor-20261214/tables.md) ·
[Rejection stack](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/scoped-family-conductor-20261214/conductor/bidi/console.log:1655)

`371e4c18a` separates the ordered root C5 fiber from the execution
capability of the method's scoped bodies. The root fiber uses root
DATA, control, and PD5 only. A native singleton can then use its
physical scoped views. The bounded graph compiler retains its
scope guard. Six tests passed, including a root raw and NZ1
fiber comparison with conflicting scoped rows and a scoped target.
[Root C5 tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-20261214/root-c5-tests/summary.txt)

`41b772073` compiles the repeated FLOW header once and schedules
each slice at its original rank. Six tests passed. In a native
one-step work quantum, the intervening TAINT work sees only the
later FLOW slice. The full publication sequence matches the scalar
actor. This compiler still rejects Stirling-PDF's distinct field
symbols. [Rank-slice tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-20261214/rank-slices-checked-final/results/TEST-org.opentaint.dataflow.bidi.TypedFamilyRanksTest.xml)

`9346a01e9` replays the Conductor `replace` query against its recorded
369 paired DATA rows. It reproduces all 18 native request ranks.
Exact ownership subtraction leaves ranks 9, 12 and 17. Paired C5
matches at both exits. Setup reads 21 C2 nodes and 20 arcs, and
stores 19 rank nodes. Selection uses four material row slots and
one C2 candidate, against 78 slots and 19 candidates in the scalar
query. The compact query creates no initial keys and decodes no
leaf paths. All 18 focused tests pass. Live actor integration is open.
[Native C2 replay and counters](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/compact-scoped-c2-20261215/README.md)

## Combined prototype

`068a77288` combines typed root and scoped admission with rank slices.
It passed 55 focused tests. The native PJ control comparison matches 26
acyclic cases, 110 ESS outcomes, and 220 delayed g4 and g10 iteration
checkpoints. The delayed reports, first NORMAL run, and end also match.
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-composed-20261214/focused-tests/summary.txt) ·
[Control comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-composed-20261214/semantic-comparison.txt)

The same build passed 19 handoff and trie tests in PJ/PR/K8 mode and
18 in KEEP mode. The handoff fixture calls late C2 without an actor
request binding. KEEP rejects that fixture in run 4.
[PJ results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-composed-20261214/handoff-control/summary.txt) ·
[KEEP failure](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-composed-20261214/handoff-tests/results/TEST-org.opentaint.dataflow.bidi.HandoffCompactorTest.xml:6)

| Conductor iteration | Seconds / sampled peak GiB |
| --- | ---: |
| F1 | 33.02 / 9.53 |
| B2 | 40.40 / 9.60 |
| F3 | 27.65 / 9.63 |
| B4 | 1.38 (rejected) / 9.63 |
| Driver / launch peak | 102.47 / 9.64 |

Conductor admitted two scoped FLOW singletons at `ParametersUtils#replace`
and a root request with two C5 rows at `ChatCompleteTaskMapper#getHistory`.
Inside `getHistory`, one FLOW STAR offer on `var36.[440].*` reached child
block 5, entry 392. It required four unresolved paths with the same
header. B4 rejected this request before body work. The launch returned
five of the seven reference fingerprints. The archived full B4 census
at this entry records seven offers, 11 projected members, and seven
fresh starts. [Full timing comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/composed-family-conductor-20261214/tables.md) ·
[Live scoped evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/composed-family-conductor-20261214/conductor/bidi/scoped-evidence.log) ·
[Native census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/conductor-census.txt:249)

The entry relation is `P = {([440,f], [440,f]) | f ∈ {21100, 21104,
11996, 12112}}`. One exact suffix trie holds `P`. The body must keep
the origin paired with each fact. Apply C5 at the physical exit and
publish through the native CURRENT link in native order. The trace
ends before the body, so its transfer and exit packets remain open.

Stirling-PDF at `933ec1784` still rejects the Eml family with typed
rank slices and scoped admission enabled. B4 stops in 0.73 s at
9.48 GiB and emits 29 of 36 reference findings. At that offer, no
ordinary advance covers the three unresolved origins. The older
native trace had ordinary ownership of the bytes origin. Its two
content origins still produced fresh summary records after saved
replay. [Composed launch](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/composed-family-stirling-20261214/tables.md) ·
[Native Eml trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-lane-trace/live-B4.tsv:46043)

The `a9b95874c` shadow checks one shared FLOW prefix at admission.
Ten focused tests pass. In the live Eml run, the two FLOW origins
occur at ranks 3 and 5. The shadow stops at backward start rules
before its first transfer. Native B4 still rejects the family.
The reduced prefix result leaves the live start rules and child
continuation open.
[Corrected live prefix shadow](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-prefix-shadow-20261214/stirling-corrected/Stirling-PDF/bidi/console.log:1131) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-prefix-shadow-20261214/tests-corrected.log)

`8e4c5351d` applies the actual backward start transfer to both FLOW
origins. The live form has 74 sink descriptors, which do not run
for this backward input. The shadow reaches points 109, 107, 106,
and 105. It crosses the modeled `toString` call and preserves the
17-mark mask on both origins. The first `append` stage with multiple
packets stops the single-packet lift. Native B4 still emits 29
partial findings. Eleven focused tests passed.
[Native entry and call trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-boundary-20261214/stirling/Stirling-PDF/bidi/console.log:1658) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-boundary-20261214/focused-tests.log)

`6c62f56ca` keeps the ordered output occurrences of each modeled call.
For origin `o`, read `[p | p ∈ outputs, o ∈ support(p)]` in list order.
The Eml shadow crosses both modeled calls. `append(String)` emits two
occurrences for both origins and reaches the point admission boundary.
Twelve focused tests passed. Native B4 still rejects the family and
returns 29 partial findings.
[Live packet trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-call-packets-20261214/stirling/Stirling-PDF/bidi/console.log:1658) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-call-packets-20261214/focused-tests.log)

`5723a8627` checks the native post-point cells for both FLOW origins.
All four checked points have empty cells. The two `append(String)`
outputs have the same complete packet and exact origin relation. The
first offer gives one delta per origin. The second gives none in the
native store test. The live shadow stops at routing. The scalar trace
processes the same output at point 103 first and at 97 later. A family
must keep both deliveries and their order. On the native LIFO stack,
`push([97,103])` makes 103 the first pop and leaves 97 pending.
All 13 focused KEEP tests passed. Native B4 still rejects and returns
29 partial findings.
[Live point check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-point-20261214/stirling/Stirling-PDF/bidi/console.log:1658) ·
[Native pop at 103](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-lane-trace/live-B4.tsv:54455) ·
[Native pop at 97](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-lane-trace/live-B4.tsv:75457) ·
[Focused KEEP tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-point-20261214/focused-keep-tests.log)

`5fc667448` leaves the family remainder in its native stack position.
Work from an inline CURRENT reply or a point route goes above it. The
native reduction first publishes a child summary. For two ready
origins, `b` then `a`, the old cursor gives `call(b), call(a), post(a),
post(b)`. The corrected cursor gives `call(b), post(b), call(a),
post(a)`. Both the call and fan-out tests match native visits,
summary rows, and work counts at quanta 1 and 3. The tests use
native child calls. The graph recipient and parked child wait remain open.
[Old cursor failures](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-work-order-20261214/old-placement-results/TEST-org.opentaint.dataflow.bidi.FamilyWorkOrderTest.xml) ·
[Corrected native tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-work-order-20261214/anchored-placement.log) ·
[Eml point-route trigger and native comparator](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-point-route-trigger-20261214/README.md)

`6cd075077` plans the first Eml fan-out over one typed FLOW header and
the exact support of each output occurrence. The second equal output
adds no support. At four points the live B4 shadow finds empty cells
for both origins. One shared packet at point 105 uses one route query
gives push order `[97,103]`. The focused actor tests pop 103 first,
keep its continuation ahead of 97, and match native point deltas at
quanta 1 and 3. They use zero family starts in both contiguous and
split ranks. All 18 focused tests pass. The live shadow still reaches
the Eml family rejection. A live graph prefix needs exact point
authority when native processing resumes at the frontier.
[Native tests and live evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-graph-point-route-20261214/README.md) ·
[Point authority audit](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-graph-point-route-20261214/authority-audit.md)

The same-revision scalar ablation starts the two selected FLOW
origins at ranks 3 and 5. The first origin pops 103 before 97 and
gives one fresh delta from two equal offers at point 105. B4 then
rejects the ninth compatible paired C5 row at `processEmailHtmlBody`.
The shadow and ablation take 52.62 s / 9.41 GiB and 51.21 s / 9.53 GiB
for the driver and launch peak. Both return the same 29 confirmed
fingerprints. The pinned control has four more confirmed and three
provisional fingerprints. These are partial launches. An older native
B4 tape has a nine-row fiber used by three actual offers at that
owner. The live rejection gives the width lower bound and leaves the
exact raw key open.
[Shadow timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-graph-point-route-20261214/shadow/tables.md) ·
[Same-source ablation timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-graph-point-route-20261214/scalar-oracle/tables.md) ·
[Native C5 rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-graph-point-route-20261214/scalar-oracle/Stirling-PDF/bidi/console.log:1147) ·
[Archived typed fiber and comparator](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-graph-point-route-20261214/next-fiber-trigger.md)

`61db7f9b7` lets a ROOT request borrow its C5 authority from the
open native input epoch. It keeps the same ordered permissions and
does not copy rows at singleton admission. The Stirling width
observer confirms nine raw and nine NZ1 rows for `ret.String.content`
with a concrete EXACT mark. Borrowing reaches family classification
with four unresolved origins. The graph compiler then rejects the
family header before their body work. The observed and borrowed
launches take 51.41 s / 9.68 GiB and 51.37 s / 9.58 GiB. Both return
the same 29 confirmed fingerprints and zero provisional. These
timings cover partial runs through B4.
[Per-run timings, RSS, and exact width](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-borrowed-c5-fiber-20261214/README.md) ·
[Four-origin trigger and archived comparator](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-borrowed-c5-fiber-20261214/next-family-trigger.md)

Both authority modes pass 15 focused tests. The delayed g4 and g10
comparisons match the recorded frontiers, reports, ends, steps, and
edge deltas. Across 98 late g4 runs the sum of retained request row
references falls from 436 to zero, with 316 borrowed handles across
the runs. Named work falls by 0.36%. The two g10 comparisons change
named work by +0.14% and −0.95%.
[Native meter comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-borrowed-c5-fiber-20261214/meter-comparison.txt)

The scalar diagnostic `2ff3668d4` runs the two exact siblings in
`processEmailHtmlBody` with their separate seven- and nine-row C5
fibers. Both reach the same first three body points with distinct
exact field paths. The same-revision run with the D archive and Eml
provider capture enabled prepares 316 F3 provider roots. Both runs
reject the same three-origin scoped family at `decodeMimeHeader`
before the B4 handoff. Both return the same 29 confirmed fingerprints
and zero provisional. B4 takes 1.97 s / 9.58 GiB with the scalar
diagnostic and 1.88 s / 9.51 GiB with the archive enabled. These are
partial samples. They measure the rejection, so they give no archive
cost at a completed B4 handoff.
[Both siblings and their C5 fibers](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-taint-family-20261214/scalar-oracle/Stirling-PDF/bidi/console.log:1737) ·
[Next rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-taint-family-20261214/scalar-oracle/Stirling-PDF/bidi/console.log:1888) ·
[Scalar timing and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-taint-family-20261214/scalar-oracle/tables.md) ·
[Archive timing and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-taint-family-20261214/scalar-oracle-archive/tables.md)

The scoped scalar diagnostic `1668bcdfa` captures the `decodeMimeHeader`
method-start leaf at child `3/−2`, target 81. Two ordinary admissions
precede three DEMAND requests. The current input has 40 paired DATA
rows at exit 93. The C5 entry predicate selects 11, 21, and 18 rows
for the three requests, with 23 distinct rows across them. The exit
predicate still depends on the raw result. A separate owner,
`PdfAttachmentHandler#processInlineImages`, rejects a block family
before the scoped body runs. The partial report still has 29 confirmed
findings. B4 takes 1.86 s / 9.34 GiB up to rejection.
[Scoped offer and authority](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-eml-family-20261215/scoped-oracle/Stirling-PDF/bidi/console.log:1896) ·
[Iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-eml-family-20261215/scoped-oracle/diagnostic-tables.md)

Native PJ/PR/K8 shadow `034ae1cb9` reaches the same scope. The three
body visits start in reverse rank order, with the EXACT origin between
the two STAR origins. C5 gives no result at exit 7. At point 75, one
packed `ret.* → var(76).*` transfer gives the two native STAR results
with their separate origin paths. Calls at points 72, 71, and 70
follow the transfer. Point 71 gives the shallow STAR an `ANY/RO`
result and the deeper STAR also gives a `STAR` result at the same
coordinate. Exit 93 publishes protected demand. The shadow checks
the one transfer with native body execution and C5 in control.

B4 completes in 19.80 s / 9.56 GiB. The archive keeps 6,052 membership
slots, including 304 target premises. The diagnostic stops after the
B4 handoff, with 29 findings at that frontier.
[Native prefix comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-eml-family-20261215/native-pj-trace/Stirling-PDF/bidi/console.log:2029) ·
[Completed iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-eml-family-20261215/native-pj-trace/tables.md)

All 14 focused tests pass at `27ee7fe53`. The prefix test selects a
subtree of a shared trie with 262,144 logical origins. It keeps the
subtree by reference and checks a specific origin without decoding
the other paths. [Focused KEEP tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-eml-family-20261215/prefix-tests-keep/gradle.log)

`4e907125a` uses the packed transfer at both native STAR ranks. Both
arms use typed requests at the selected scoped ingress and PJ/PR/K8
at other sites. Both arms complete B4 with 6,107 outgoing demand edges,
304 demand targets and 29 findings. All 530 recorded scoped events
match in order. The active arm keeps native admission, point stores,
cuts, and later calls. It computes the point-75 edge once for the
two STAR origins. B4 takes 19.26 s / 9.47 GiB in the active arm and
19.09 s / 9.45 GiB in the scalar arm. Archive totals differ, at 6,033
and 6,049 slots respectively. The launches stop after B4. Full report
parity and a project cost improvement remain unverified.
[Matched prefix comparison and timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-active-scoped-prefix-20261215/comparison.md)

`8a21d795d` compares structural admissions in loop observations.
It keeps the ordinary and requested keys by physical scope and by
adjacent or repeat role. The query creates no initials for these keys.
In `decodeMimeHeader`, four adjacent queries each have two ordinary
keys and one distinct request. B4 reaches a separate live offer at
child `2/80`, target 69. That offer has six unresolved NORMAL FLOW
origins and rejects. B4 takes 2.15 s / 9.48 GiB up to rejection and
returns 29 confirmed fingerprints. The run exercises the observer
with an uncovered request. All 30 focused loop tests pass. They
include a check against native scoped projection that verifies the
observer creates zero new initials. The run gives no completed KEEP handoff.
The next global KEEP launch at `89e14f065` rejects a different
six-origin FLOW request in the same method at `1/20`, target 18.
It also stops before B4 handoff, with no B4 archive to carry forward.
[Alternate first rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-flow-core-20261215/witness/Stirling-PDF/bidi/console.log:1940) ·
[Observer queries and next rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-covered-loop-observation-20261215/observation/Stirling-PDF/bidi/console.log:1937) ·
[Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-covered-loop-observation-20261215/observation/tables.md) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-covered-loop-observation-20261215/focused-tests/gradle.log)

The paired diagnostic at `9e0693754` reaches `2/80`, target 69, with
PJ/PR/K8 active at other sites. One ranked cursor shares the route
lookup and dispatches six typed origins through the native body.
Each origin matches its 2,048 recorded events. The offer rank order
differs before dispatch. Both runs reach B4 handoff with 6,107 active
demand edges, 304 demand targets and 29 findings. The archive has
6,052 slots in the scalar run and 6,064 in the cursor run. Both runs
stop before final SARIF.
B4 takes 19.29 s / 9.56 GiB in the scalar run and 19.50 s / 9.53 GiB
with the cursor. This diagnostic leaves full order and cost open.
[Ordered receipts and timing](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-leaf-flow-20261215/comparison.md)

The raw edge shadow at `82f429f99` matches 18 native applications
in `decodeMimeHeader`, scope `2/80`, node 67, stage 7. The
`Matcher.pattern` origin ends above the source of each of three
edges. Each gives one DEMAND result. All 15 other comparisons
give empty results. B4 completes in 19.77 s / 9.39 GiB before the
intentional stop. This check covers the raw results of these edges.
[Native image verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-above-source-edge-20261215/native-shadow/verification.json)

The active edge replay at `94eea7e17` preserves the three native
callbacks in order. It replaces 18 scalar edge evaluations with three
family evaluations. Trie child probes increase from 21 to 27 and
the replacement creates three trie nodes. Both arms issue zero starts
and zero initial-key requests. Twenty tests pass and two skip. The
live tape reaches point 67 in six of 2,624 scoped pops.
Project time and RSS for active reuse remain open.
[Active focused replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-above-source-edge-active-20261215/README.md)

Both traces give the same 279 distinct typed D offer coordinates at
`2/80`. Of these, 220 have no publication in the captured contour.
Four origins account for 180 such coordinates. Both traces give equal raw
C5 input sets for all 220 coordinates. Of these, 58 have several distinct
inputs. For `Matcher.group`
at exit 20, six inputs give the same offered-only coordinate
`var(23).Matcher.input:Object.ANY/WO` with mark exclusions `{75,76}`.
Exit 80 has the same coordinate at a separate physical port. The tree
shares the geometry and keeps the separate raw support and ports.
[Typed demand census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-masked-scoped-selector-20261215/demand-membership.tsv:14) ·
[First raw input](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-leaf-flow-20261215/scalar/Stirling-PDF/bidi/console.log:1975) ·
[Second raw input](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-leaf-flow-20261215/scalar/Stirling-PDF/bidi/console.log:2157)

`ff7bcf03b` replays the masked caller and its 39 native permissions.
The selector matches the ordinary admission and the six missing
requests in native order. It visits nine frozen nodes, nine profiles,
and seven fields. It requests zero native keys and walks zero leaves.
C5 matches the recorded WO offer at both exits. The first call also
has a fresh DEMAND/RO effect for `Matcher.pattern`. Shared execution
of that call and later use of the covered-only D remain open.
[Scoped replay and limits](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-masked-scoped-selector-20261215/README.md)

The native B4 control at `3322e2608` reaches the earlier rejected
ingress at `1/20`, target 18. It has 18 physical DATA permissions at
exit −1. The six typed origins enter call 14 and produce 33 C5 inputs.
Three origins publish four NORMAL and twelve DEMAND packets. The
NORMAL packets are required service for this family comparison.
The control completes B4 in 18.90 s / 9.37 GiB and then stops.
[Native route and publication census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-native-route-20261215/README.md)

A packed C2 replay uses all 18 pairs and matches the current native
order in two allocator orders. It selects six origins with no owner
and five with `String.bytes` owned. Selection uses one frozen node
and zero field visits or initial-key requests. The read-only native
form inventory confirms physical route `19 → 18` and sole first
destination 14, `Pattern.matcher`. The loaded form at node 77 contains
a lambda constructor child stage. The live tape below checks when
it supplies service.
[Packed C2 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-native-route-20261215/entry20-packed-c2-replay.md) · [Native form inventory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-native-route-20261215/native-forms/inventory.txt:4)

At `f97f7171b`, the ordered FLOW cursor shares the above-source
edge operation. It matches all 18 native raw results at entry `2/80`.
The entry-20 reduction matches all 18 point offers for the six typed
origins and keeps the accepted `Matcher.pattern` DEMAND successor
before its NORMAL successor. Nine focused tests pass. The complete
live call form is measured below.
[Ordered FLOW replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-native-route-20261215/entry20-ordered-above.md)

`a458bd034` captures all 248 records from the actual B4 call leases at
14, 11, and 77. Two selected return cleaners pass the nine node-14
argument packets unchanged and add the same two mark exclusions to
all seven node-11 return packets. The recorder matches all 39 node-11
point offers, including both field types named `Matcher.input`. The
source stages give no output on 23 FLOW inputs. At node 77,
the constructor gives one local result per packet. All seven callee
offers have zero saved reads, C2 starts, subscriptions, and callbacks.
B4 completes in 20.63 s / 9.29 GiB with tracing. The diagnostic stops
after the handoff. Active family service still needs a live check of
the constructor's saved and C2 results.
[Leased stages and typed point checks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-call-tape-20261215/native-b4/call-verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-call-tape-20261215/native-b4/tables.md)

`5d238afbe` applies the native FLOW cleaner in the ordered family
cursor. Focused replay matches the two leased cleaners on all six
relative NORMAL members and the constant DEMAND/RO member. The cursor
keeps the original support and duplicate output order. Ten tests pass
with zero new initial keys or leaf visits in this operation. Live
family application remains open.
[Cleaner replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-call-tape-20261215/selected-cleaners/README.md)

`5cdb06d3d` checks the shared cursor inside the live form leases.
Five shared evaluations cover all 20 calls. The cursor matches all
64 ordered raw exits and all seven constructor offers, with exact
origins and identity. The same-launch tape confirms zero child
service for those offers. It also matches 719 typed block records
with the earlier native control, in order within each origin. The
cursor applies 56 edge images. The 20 scalar calls have 176 same-base
edge trials. Twelve focused tests pass. B4 takes 20.34 s / 9.29 GiB
with both paths running. Active replacement and project cost remain open.
[Live equality and trial counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-call-cursor-shadow-20261215/native-b4/cursor-verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-call-cursor-shadow-20261215/native-b4/tables.md)

`938ebc960` replaces all 20 selected native call walks with the five
shared evaluations. Their 64 exits use the native point store, and
the seven child offers use native dispatch. No selected call falls
back to the scalar walk. The 719 typed block records agree with both
native controls. The F3/B4 handoff row counts are 1,988/6,106, as in
the earlier native run. The shadow has 1,990/6,107. B4 takes 19.32 s /
9.49 GiB with tracing. All 12 focused tests pass. This arm uses PJ at
ingress and stops after B4. The full KEEP gates remain open.
[Active call verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-call-cursor-active-20261215/native-b4/active-verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-call-cursor-active-20261215/native-b4/tables.md)

Live KEEP at `45e4e9497` finds six entry-20 requests with projection
disabled. One already has an owner. The first selector rejects the
other five because it requires six fresh requests. At `7953f6f06`,
entry 80 arrives first and hits the same fresh-count check. The
two-port diagnostic `9f49a665c` reserves the five fresh entry-20
ranks from the exact 18-row native C5 authority. Entry 80 arrives
before their queue runs. Its distinct `CharSequence.content:Object`
request already has an owner, so the complete native request set has
seven members and the six-member shape check rejects it.
[Live entry-20 rank and two-port receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/witness-both/ranked-verification.json) · [Alternate arrival order](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/witness-resident/Stirling-PDF/bidi/console.log:1363)

`0edc2b944` accepts both `var(21)` families with PJ disabled. Each
port reserves five fresh ranks. The third offer is for `var(18)` at
the same physical `2/80` entry and target 69. It has a different mark
mask and three fresh requests. The current scoped owner can hold one
family. KEEP rejects this third offer before either rank queue
dispatches, so the shared call cursor does not run. B4 stops in
2.23 s / 9.37 GiB with 29 confirmed findings and no handoff. This
locates the next service gap in concurrent scoped family ownership.
[Live owner partition](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/witness-partitioned/ranked-verification.json) · [Third offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/witness-partitioned/Stirling-PDF/bidi/console.log:1593) · [Timings and findings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/witness-partitioned/tables.md)

Current authority for the third offer has 12 `var(18)` DATA rows at
exit 20 and 21 at exit 80. `df57e4d7e` tests the earlier resident
`CharSequence.content:Object` case. The selector leaves the key with
its owner. If that owner is absent, it keeps the request unresolved.
All seven focused admission tests pass.
[Typed authority](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/witness-partitioned/var18-authority.json) · [Admission regression](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/ranked-members-test/TEST-org.opentaint.dataflow.bidi.ScopedFamilyAdmissionTest.xml)

Native PJ at `2b5ae7264` reaches the same 17-mark `var(18)` offer.
Its 33 ordered C5 rows, including PD5, match the KEEP snapshot.
It has one fresh ordinary root, one resident request and three fresh
projected requests. Those three origins reach statement 67 and give
at least 300 C5 queries, 28 NORMAL publications and 52 DEMAND
publications. Each trace reaches its cap. The NORMAL publications
establish that this offer requires service beyond retention. B4
completes in 20.08 s / 9.26 GiB with tracing. The run stops after
the handoff.
[Native scoped service](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-native-20261215/native-b4/verification.json) · [Timing and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-native-20261215/native-b4/tables.md)

`a6d96af58` tests separate live reservations for the two typed
families. The owner index keeps exact membership by base and field.
Each queued family keeps its own native order. An ordinary repeat
can keep its local link with zero new initial keys. An overlap check
declines partial reservation before it changes the index. Eleven
focused admission, CURRENT and lifecycle tests pass. The fixture
uses the captured typed entry shapes and mask widths.
[Scoped reservation tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-ranked-active-20261215/scoped-owners-test/focused.log)

With projection disabled, `4f5af9a0e` selects four families at the
two physical entry ports and reserves 16 fresh ranks. The next
`var(23)` offer has two fresh paths, `Matcher.pattern` and
`Matcher.pattern.regex`. Its C5 permissions differ for the two
paths. The one-field selector rejects the offer before any reserved
rank dispatches. B4 takes 2.22 s / 9.41 GiB and has no handoff.
[Live selection and rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-structural/verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-structural/tables.md)

`969d1e95b` stores the complete path for each ranked request. The
focused test keeps separate terminals for `Matcher.pattern` and
`Matcher.pattern.regex`. The requests allocate zero initial keys at
reservation. Both dispatched facts match the native starts. All
19 focused tests pass.

The Stirling-PDF trial dispatches 20 fresh ranks in the recorded
request order. It records 20 calls through the selected entry-20
cursor and native work for four `arg(0)` ranks at entry 80. The
`var(23)` offer does not recur in this launch. B4 rejects the
License root family at `family_origin_header` in 8.30 s / 9.31 GiB,
with 29 partial reports and no handoff. The diagnostic flags permit
earlier scalar service and the scoped scheduler creates native
initial keys at dispatch.
[Path regression](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/focused-nested.log) · [Native rank verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-nested/verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-nested/tables.md)

`fe189d102` selects requests from the frozen FLOW trie at entry 20.
All 25 focused tests pass. In the live trial, the first compact
offer has six fresh ranks. Three repeats each have zero fresh
ranks. Four unsupported offers use the existing admission path.
At entry 80, the `var(23)` offer recurs. Both nested ranks dispatch
in order and the trace records 58 D publications from them. B4
ends at the License guard in 8.69 s / 9.30 GiB. It has no handoff.
[Compact C2 tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-entry20-compact-c2-active-20261216/README.md) · [Live selection and service](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-compact/verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-compact/tables.md)

For the License root, `f2d0c5f14` checks the native entry and first
call with the two recorded typed paths. The entry has 18 ordered
deliveries, including repeated recipients. The first call uses
seven shared transfers and gives three ordered results. Each
origin matches its native accepted point results. The focused
test passes. Active ranked entry, the other pending deliveries,
and later STATIC, C5 and child service remain open.
[License entry and first call replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-license-root-prefix-20261216/README.md)

The live shadow at `dd59b6cf7` reaches the same two License ranks
with PJ disabled. It leases the native call at point 63 and
records seven shared moves, three outputs, and no pending effect
in that call. The original root guard still rejects B4 before
handoff. B4 takes 9.47 s / 9.33 GiB in this diagnostic.
[Live root prefix](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-shadow/verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-shadow/tables.md)

With the root trial enabled, `50add6827` reserves the two
License ranks in the live actor. Rank 1 admits three point
results at 63 and parks at the child stage at 44. The cursor
keeps rank 0 and 24 pending positions, including repeats. The
live call and park frames match the focused frames byte for
byte. B4 ends before handoff in 9.30 s / 9.32 GiB.
[Matched live frames](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-active/matched-root-trace.txt) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-active/tables.md)

The earlier native B4 tape also gives the first child boundary at
License point 44. Both origins offer `getBytes` to two targets in
the same order. Each target supplies one opposite NORMAL saved
result and zero C2 starts. `4fbfdc767` applies the selected root
view once to relative FLOW support. Its two results match the
native scalar results after the return. The shared operation
retains the suffix trie and creates zero initial keys. All 11
focused tests pass. Live child authority remains open.
[License saved result replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-license-relative-saved-20261216/README.md)

`d75b7240c` checks the native saved selection and proves C2 empty
before using the relative view at point 44. The focused actor
matches four CALL candidates in order and all 24 typed pending
positions. The lower rank stays pending. The next work point is
36. An extra saved row, an ordinary C2 emission, and a strict
C2 request each stop the trial before point admission.
[Full child differential](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-license-root-saved-20261216/native-prefix.txt:11)

The live `d75b7240c` run processes nine saved replies across
five License calls. The target order matches the earlier native
trace at all five calls. The cursor reaches C5 at point 185
with 30 pending positions and the lower rank held. The earlier
native C5 at physical exit -2 publishes a WO demand and then a
NORMAL result. The active trial stops before that publication.
B4 takes 9.46 s / 9.28 GiB and has no handoff.
[Native and live boundary check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-license-root-saved-20261216/native-live-boundary.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-saved/tables.md)

The focused exit trial at `02415ea3e` uses native C5 and summary
admission at point 185. It matches six ordered C5 attempts,
including four that give no result. It matches the WO demand,
the NORMAL publication, the D archive membership, and all 29
pending predecessors. The lower rank stays pending. The trial
starts zero additional origins. Positive provider and target
receipts and the live run remain open for this boundary.
[Native exit differential](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-license-root-boundary-20261216/native-prefix.txt:16)

The live `02415ea3e` run crosses the native C5 exit at 185 and
keeps rank 0 and 29 pending positions. It next stops before
the second `getOriginalFilename` child stage at node 8. The
earlier native trace shows a masked NORMAL FLOW return and a
masked WO demand return at that stage. B4 takes 9.87 s /
9.40 GiB and has no handoff. The C5 exit marker verifies the
live native operation. Subscriber delivery remains open.
[Live exit and next stop](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-boundary/boundary-live-check.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-boundary/tables.md)

`9367eec2f` serves the two masked saved replies at node 8 in
the live actor. It matches four CALL candidates, three fresh
deltas and 31 pending positions. The actor then processes two
more node-1 saved calls and two exits at 185. It parks at the
next node-1 child stage with the lower rank held. B4 ends in
8.62 s / 9.42 GiB with 29 partial reports.
[Live comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-mixed-saved/mixed-live-verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-mixed-saved/tables.md)

`bc78463e6` gives the same reached masked call to the native
actor. The focused replay matches all four candidates and the
next typed pop at node 1. Three native successors sit above 28
pending family positions. The lower rank stays pending. The
trial creates zero initial admissions. Positive child C2 and
cross-actor delivery remain open.
[Native call replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-native-call-20261216/README.md)

The live native call trial matches the node-8 successor count.
It also runs the masked call at node 56 and queues one
successor. The next unmasked call at the same node parks.
The earlier native tape gives both calls one backward saved
record with a STATIC NORMAL result and empty C2. B4 ends in
9.17 s / 9.56 GiB with 29 partial reports.
[Live native call evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-native-call/native-call-verification.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-native-call/tables.md) · [Masked native tape](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/license-lane-trace/live-B4-warm.tsv:147122) · [Unmasked native tape](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/license-lane-trace/live-B4-warm.tsv:147471)

`d1c4a4cb3` gives the native actor the reached call when the
packed cursor cannot certify a CHILD operation. The focused replay
matches both calls at node 56, all 19 intervening work positions
and their C5 state. One lower rank stays pending and neither
call starts an origin. The live trial executes both calls, then
parks at EFFECT stage 7 of node 117. B4 ends in 8.98 s /
9.53 GiB with 29 partial reports.
[Focused comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-child-native-handoff-20261216/README.md) · [Live timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-ranked-child/tables.md) · [Next live stop](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-ranked-child/Stirling-PDF/bidi/console.log:15897)

`fa970e011` uses the same native handoff for an EFFECT in the
initial call image. The focused node-117 replay matches 15 ordered
CALL candidates and four fresh successors. The live trial crosses
both ranks. The first node-117 call queues two successors at rank 1
and four at rank 0. Stirling-PDF completes B4 in 25.98 s / 9.28 GiB.
The archive records 18,961 offers, including 12,607 with empty
publication, and keeps 6,048 root and target slots. F5 stops at
`decodeMimeHeader` with seven unowned FLOW requests at the
scoped start. The run reports 29 partial findings.
[Focused effect comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-effect-native-handoff-20261216/README.md) · [Live rank counts and archive seal](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-ranked-effect/native-effect-comparison.json) · [Timing and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-ranked-effect/tables.md)

PJ/PR/K8 and KEEP have the same B4 demand count at each of
427 methods, with 6,106 total rows and matching target counts.
KEEP records 134 more saved crossings and 308 more zero-only
edges. PJ/PR/K8 reaches 33 confirmed reports at the F5 barrier.
The paired typed shadow records 6,106 KEEP rows and 6,120
PJ/PR/K8 rows. They share every KEEP row. The 14 extra DATA rows
cover 13 License dispatcher coordinates and one
`appendAttachmentsSection` coordinate. Each has a KEEP ANY→STAR
candidate at the same typed field paths and physical ports. Native
F5 service for these candidates remains open. Six owner lanes
change the order of common rows.
[Earlier B4 handoff census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-ranked-effect/b4-handoff-comparison.json) ·
[Typed comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-b4-handoff-census-20261216/b4-typed-comparison.json)

Native replay at `8278691f3` uses all captured rows for the four
changed entry owners. The KEEP snapshot omits concrete C2 keys for
the fixture offers. At the two License dispatcher exits, it keeps
the target permission but loses the replayed DATA result. At
`appendAttachmentsSection`, one C5 probe returns the same
packets in a different order. Same-coordinate ANY→STAR candidates
supply insufficient evidence for exact service. The replay uses
controlled caller and raw-output packets. Live effects on findings
remain open.
[Native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-b4-handoff-native-diff-20261216/README.md)

The B4 custody probe at `63f6f9cfb` checks all 14 coordinates at
their six producer ports. The shared key table contains each original
premise. All six stores have archive capture. Every coordinate is absent from
offered D, published D, actor D, and actor N. The difference is
already upstream of summary-store admission, including the
`appendAttachmentsSection` row. B4 takes 25.02 s / 9.41 GiB and
delivers 6,106 handoff rows. The selected capture and control keep
the same 29 F3 fingerprints. The probe leaves producer work and
C5 rejection as separate causes to check.
[Live custody receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-b4-selected-custody-20261216/live-stirling/custody.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-b4-selected-custody-20261216/live-stirling/measurements.json)

The upstream probe (`741ec8d23`) finds all 14 coordinates in its
B4 run. Each reaches native C5, publication, actor storage and the
handoff. At `appendAttachmentsSection`, the matching C2 offer
admits an ordinary DEMAND start. Its exact result survives the
body output, NZ1 and C5. This run has 6,120 outgoing rows. The
earlier run with 6,106 rows still leaves the first missing stage
open. Both have the same 29 partial fingerprints and stop at the
same F5 guard. B4 takes 25.70 s / 9.37 GiB in the upstream probe.
The probe compares the 14 selected coordinates. The full typed
handoff comparison remains open.
[Upstream receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-b4-upstream-custody-20261216/README.md) · [Timing, memory and findings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-b4-upstream-custody-20261216/live-stirling/measurements.json)

The two launches already differ at B2, during their common native
policy. A comparison of the earlier KEEP and PJ/PR/K8 snapshots
shows the same changes in the method counts.

| Handoff | Total rows | Methods with different counts |
| --- | ---: | --- |
| B2 | 27,116 → 27,132 | License dispatcher `163 → 179` |
| F3 | 1,988 → 1,999 | License dispatcher `82 → 91`, contextual `decodeMimeHeader` `200 → 202` |
| B4 | 6,106 → 6,120 | License dispatcher `165 → 178`, `appendAttachmentsSection` `79 → 80` |

The F1 method counts agree. These comparisons establish a different
input to B4. The typed early rows and their causal links remain open.
[Checked frontier differences](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-b4-upstream-custody-20261216/live-stirling/f3-b4-frontier-diff.json)

The early handoff observer (`762611090`) reproduces the smaller
B2, F3 and B4 counts. It records 393 selected typed B2 rows at 14
ports and 287 F3 rows at 13 ports. Twelve scoped License keys
have no observed start offer or ownership in the smaller B4 run.
The other two keys, License ROOT and append ROOT, have the same
native admissions in both runs. Their exact outputs first differ
at the body output boundary, before C5. This identifies the first
observed missing stages. The larger run has no typed B2/F3 receipt.
[B2 to B4 custody comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/early-handoff-observer-20261216/live-comparison.md) · [Typed early handoff](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/early-handoff-observer-20261216/live-stirling/early-handoff.json)

The F5 method-entry observer at `a3c750e40` passes 17 focused
tests. In the live launch it completes B4. F5 encounters a strict C2
request from a scoped Spring dispatcher before the
`decodeMimeHeader` probe. The launch gives no new entry-rule or
service result for `decodeMimeHeader`.
[F5 observer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-methodstart-shadow-20261216/README.md) ·
[Live dispatcher rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-methodstart-shadow-20261216/native-f5/Stirling-PDF/bidi/console.log:38822)

The sealed I5 query at `f4704e0c8` gives one ordinary start and
seven strict requests in the same order as the live
`decodeMimeHeader` rejection. It finds 236 DATA permissions at
port 20 and zero control permissions. Five strict entries add
output coordinates outside the ordinary entry's outputs. The
other two have only coordinates the ordinary entry also supplies.
The method has routes to ports 7 and 20 and a nonempty entry form.
Native body effects remain open.
[Sealed and live comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-pending-snapshot-20261216/native-f5/offer-and-fibers.json)

At `be467fada`, the native entry path delivers all seven
`decodeMimeHeader` ranks to statement 80 after the ordinary start.
Their order matches this launch's C2 callbacks. F5 stops at the
Spring dispatcher, scope `2/45`, statement 16, stage 3. Its
`changeRole` offer matches a strict CLASSSTATIC entry in the
current B4 opposite epoch. B4 takes 25.41 s / 9.37 GiB. The
launch ends with the same 29 partial fingerprints as earlier KEEP.
[Native entry ranks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-method-entry-family-20261216/active-f5/entry-family.json) · [Scoped dispatcher receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-method-entry-family-20261216/active-f5/dispatcher-scope.json) · [Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-method-entry-family-20261216/active-f5/tables.md)

The live observer at `037452a28` reads one ordinary rank and one
strict rank in that order. The strict rank has a NORMAL FLOW key
with equal raw and NZ1 forms. The caller has a concrete mark.
The native ROOT gives four compatible DATA permissions in order
`[0, 3, 5, 2]`, with budgets `[3, 4, 4, 3]`. The static key is
absent from the initial-key table. The wrapper has one native
start at statement 8. The observer stops at the original scope
guard. All five focused tests pass.
[Live static request and permissions](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-root-static-witness-20261216/native-f5/spring-root-static.json) · [Test counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-root-static-witness-20261216/focused/summary.txt)

The ordinary key also accepts rows 0, 3, and 5. The strict key's
row 2 uses the same output program and budget as row 0. For the
same RAW packet, those rows supply all three strict output programs.
The archive must keep both row 0 and row 2 support. Equality of
native body and caller service remains open.
[Shared static C5 programs](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-root-static-witness-20261216/native-f5/matched-c5-programs.json)

The native PJ/PR/K8 control observes both `changeRole` STAR keys
in one F5. The raw `__repo__.*` key publishes two NORMAL
packets. The raw `__repo__.team.*` key publishes four distinct
packets, including two NORMAL packets with the `User.team`
suffix and two DEMAND packets. The recorder keeps all 98
events and F5 completes. This compares the two native producer
bodies. The KEEP B4 authority and caller delivery need their own
comparison. The harness stops the diagnostic after F5.
[Native C5 and publication comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-change-role-native-c5-20261216/native-pj-f5/c5-body.json)

Both STAR bodies offer one identical masked DEMAND packet at
ROOT exit −2. The strict offer publishes. An intervening broad
EXACT arrival normalizes to the broad STAR premise and also
publishes. The later raw broad STAR offer has an empty delta.
Offered and published membership therefore contain both
normalized premises. The later covered offer needs its own
support link to the original raw arrival.
[Native store dispositions](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-change-role-native-c5-20261216/native-pj-f5/Stirling-PDF/bidi/analyzer.log:878)

The replay at `02879d2f8` uses the native F5 store and handoff.
It reproduces the strict STAR, broad EXACT and broad STAR deltas
in order as `1, 1, 0`. The archive contains four demand offers,
three publications and one empty delta. The normalized premises
have the expected offered and published membership. The replay
and handoff add zero initial or premise-set keys after fixture
setup. All six focused tests pass. Caller delivery remains open.
[Native store and archive test](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-change-role-membership-20261216/README.md)

The caller trace (`b1a5ef54e`) captures both native read paths at
dispatcher scope `2/45`, statement 16, stage 3. On each of the two
exact caller inputs, ordinary CURRENT resumes three packets and
gives zero fresh point packets. Strict PR resumes two packets and
gives two fresh DEMAND packets. Across the two inputs, the fresh
packets include FLOW and TAINT at `Optional.Element` and `User.team`.
For `User.team`, the later broad EXACT alias gives the same resume
and CALL-cut packet. Its point delta is empty after the earlier
strict delivery. The `Optional.Element` result comes from a separate
strict WO publication and differs from the broad STAR result. Across
109 point dispositions from 134 reads at this caller, no other read
gives any of the four fresh packets. Only the later broad alias offers
the same `User.team` packets. No target callback occurs at this caller.
The trace keeps all 756 caller events and 98 producer events. Equal
admitted C5 output for one packet is insufficient for replacing the
strict service. F5 completes with 33 findings in this native control.
[Ordered caller effects and fresh packets](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-change-role-caller-20261216/native-pj-f5/caller-effects.json) · [Overlap across observed reads](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-change-role-caller-20261216/native-pj-f5/point-overlap.json)

The F5 ablation (`02a531e3e`) omits the two `Optional.Element`
resumes. The strict producer still runs and both `User.team`
resumes stay. Across 151 caller reads and 121 point dispositions,
no other observed read supplies either omitted packet at the same
caller premise. The run completes F5 with the same 33 confirmed
and three provisional finding identities as the matched native
F5 control. Both runs have 6,120 B4 handoff rows. F5 ends with
1,640 rows in the control and 1,642 in the ablation. The F5 count
changes occur at `getExtensionTypes` and `isValidOperation`. The
runs already differ at F3. The count comparison leaves the exact
handoff effect and later demand open.
[Matched F5 findings and measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-change-role-pr-ablation-20261216/matched-f5-comparison.json) · [Method counts and caller effects](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-change-role-pr-ablation-20261216/matched-frontiers.json)

At `962fb8f39`, the native singleton executor claims the
`changeRole` key and runs the ROOT entry at statement 8. The live
C5 permissions match the earlier typed rows and order. The
dispatcher rejects a separate `updateUserSettings` offer in scope
`2/45`, statement 10, stage 3, with a deeper `User.settings` entry.
That rejection is logged before the queued `changeRole` entry.
B4 takes 24.47 s / 9.66 GiB. F5 gives the same 29 partial
fingerprints. Full body and return service remain open.
[Native singleton and next offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-root-static-singleton-20261216/native-f5/spring-root-static-singleton.json) · [Typed comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-root-static-singleton-20261216/native-f5/next-scoped-offer.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-root-static-singleton-20261216/native-f5/tables.md)

The native `updateUserSettings` probe (`29d243b4f`) records one
ordinary rank and one strict rank. Their keys differ. The exact
strict NORMAL FLOW key was already admitted by the same native
callee in F5. Its four compatible ROOT rows have budgets
`[3, 4, 4, 3]`. B4 takes 26.34 s / 9.49 GiB and the original
scope guard still stops F5 with 29 partial fingerprints. This
receipt supports a trial that attaches the scoped subscriber to
the existing native key.
[Settings C2 and ownership](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-c2-shadow-20261216/native-f5/spring-settings-c2.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-c2-shadow-20261216/native-f5/tables.md)

The ownership trial (`f105751c9`) observes the same strict key
and four ROOT rows. The scoped guard still stops F5 with 29
partial fingerprints. The actor emits no reuse receipt. Five
focused tests pass. B4 completes in 23.87 s of engine time, and
the launch peaks at 9.43 GiB RSS.
[Live ownership receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-owned-20261216/native-f5/spring-settings-owned.json) · [Launch summary](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-owned-20261216/native-f5/Stirling-PDF/bidi/summary.json)

The original-read probe (`9629ded89`) finds the exact settings key
in the interner and records `NATIVE_NOT_ADMITTED` at the guard.
The later sample also has no native admission for that key. The
same F5 guard stops the run with the same 29 partial fingerprints.
B4 takes 24.67 s / 9.42 GiB. This request needs an exact service
decision at the callee. Reuse requires an actual admission there.
[Matched original and later reads](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-ownership-read-20261216/native-f5/ownership-read.json) · [Timings and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-ownership-read-20261216/native-f5/measurements.json)

The scoped singleton trial (`667f6de91`) accepts the settings
request in the caller and records one exact origin in the request
book. A separate dispatcher pop stops at the `changeRole` NORMAL
FLOW caller, scope `2/45`, statement 16, stage 3. The settings
callee gives no resolution receipt before this stop. B4 takes
24.43 s / 9.41 GiB. The 29 partial fingerprints match the previous
run. Five focused tests pass. The run leaves settings delivery and
the new FLOW caller service open.
[Settings offer and next scoped guard](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-native-request-20261216/native-f5/settings-resolution.json) · [Timings and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-settings-native-request-20261216/native-f5/measurements.json)

The focused FLOW trial (`3a3151c92`) replays the seven native ROOT
permissions for `changeRole`. The concrete TAINT and unmasked FLOW
callers each give one ordinary origin and the same strict NORMAL
FLOW origin. The four matching C5 rows keep native query order.
The trial lets the scoped FLOW caller request that origin with its
own subscriber identity. Six focused tests pass. The live trial
queues the exact `changeRole` FLOW request and stops at the
`updateUserSettings` FLOW caller at the same scope, statement 10,
stage 3. It keeps the same 29 partial fingerprints. Live service
and the project gates remain open.
[FLOW request and next guard](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-scoped-flow-request-20261216/native-f5/flow-resolution.json) · [Measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-scoped-flow-request-20261216/native-f5/measurements.json)

The focused shared rule (`a07b959e6`) checks the same repository
prefix and current ROOT authority for both observed caller kinds.
Each caller keeps its original premise, layer, scope and stage.
The native callee arbitrates ownership. The focused replay verifies
the exact strict origin for both caller kinds at both witnessed
calls. Six tests pass.
[Shared rule and focused evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-shared-root-request-20261216/README.md)

The live shared rule queues all four requests. `changeRole` claims
the exact key under the current ROOT authority and reaches its
native entry. `updateUserSettings` reuses its exact admitted key for
both callers. A later inner call fails the borrowed ROOT key check
in the controller package. F5 gives 29 partial fingerprints, which
match the previous trial. B4 takes 25.36 s / 9.53 GiB. Ordered
caller delivery and the later scopes remain open.
[Native queues and actor receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-shared-root-request-20261216/native-f5/root-request-resolution.json) · [Failure and stack](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-shared-root-request-20261216/native-f5/Stirling-PDF/bidi/analyzer.log:824) · [Measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-spring-shared-root-request-20261216/native-f5/measurements.json)

`80ae0bcfe` captures the later call from the virtual `changeRole`
entry point to the concrete controller at root node 6, stage 3.
The requested key is NORMAL FLOW `ClassStatic` STAR with equal raw
and NZ1 forms. The concrete callee has complete ROOT authority from
B4. Rows 0 and 2 each have RW PD5 and exit budget 3. This is one
request with two permissions. The old base guard rejects it. F5
stops with the same 29 partial fingerprints after B4 completes in
26.18 s / 9.42 GiB.
[Typed request and permissions](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-key-receipt-20261216/native-f5/root-key-resolution.json) · [Measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-key-receipt-20261216/native-f5/measurements.json)

`ec2632299` borrows both permissions for the single exact static
ROOT request. Both focused flag arms pass eight tests. The active
launch records the same ordered permission signature and the
concrete callee's exact native start at statement 101 before the
wrapper request. The request reaches the book without a second
claim for that key. The outer Spring dispatcher later rejects a
scoped caller. B4 completes in 26.76 s / 9.44 GiB. F5 stops after
1.31 s / 9.45 GiB with the same 29 partial fingerprints. The trace
leaves the wrapper's final delivery and the project gates open.
[Native request and callee entry](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-static-root-20261216/native-f5/root-key-resolution.json) · [Per-iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-static-root-20261216/native-f5/tables.md)

`a0d5f7b44` captures the outer dispatcher rejection. Scope `2/253`,
statement 165, stage 3, calls the AuthController dispatcher. The
observed C2 callback emits one NORMAL FLOW `User.username` STAR
key from a concrete DEMAND TAINT caller. Raw and NZ1 agree.
The callee has a ROOT index and separate scoped demand. The full
offer, first physical callee route, and ordered child service
remain open. F5 rejects at 1.36 s / 9.59 GiB with the same 29
partial fingerprints. B4 completes in 25.52 s / 9.58 GiB.
[Typed scope and emission](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-caller-authority-receipt-20261216/native-f5/scoped-caller-resolution.json) · [Per-iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-caller-authority-receipt-20261216/native-f5/tables.md)

`9a3554c6f` matches direct native admission with borrowed ROOT
singleton admission for the username fixture. Both execute five
ordered scopes, five pops, two cuts, and one ROOT publication.
The child-only DATA and target permissions stay at their physical
ports. Both flag settings pass six tests. The full live Spring
offer and directed child route still need a native receipt.
[Routed singleton differential](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-root-focus-20261216/README.md)

The F5 ROOT offer has zero ordinary keys and six strict keys.
Two keys are owned, one is interned without ownership, and three
are absent. The ten frozen ROOT rows are three DATA pairs per
FLOW rank and one target permission per TAINT rank. All four
project captures below preserve the original F5 guard and 29
partial fingerprints. Times are seconds and sampled peak GiB.

| Capture | Observation | B4 | F5 partial |
| --- | --- | ---: | ---: |
| `df5dec36b` | The same typed offer gives a different first strict callback. A callback-specific observer misses the full offer. [Typed comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-root-whole-offer-20261216/native-f5/trigger-difference.json) | 24.41 / 9.33 | 1.48 / 9.35 |
| `45f5b0144` | The whole-offer observer captures all six ranks and the first directed leaf `1/-1`, target 13. [Whole offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-root-offer-order-20261216/native-f5/whole-offer.json) | 25.09 / 9.29 | 1.52 / 9.31 |
| `5d5bcfed7` | Each of the six physical C2 reads gives zero ordinary keys and zero strict keys. The physical entry has zero frozen DATA, control, static carry, or family authority. [Physical C2](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-root-physical-20261216/native-f5/physical-offer.json) | 24.97 / 9.53 | 1.61 / 9.54 |
| `e075ff430` | Each rank reads the opposite-direction SAVED NORMAL row at port 18. The bounded reply equals its typed start packet. There are zero saved targets. [Typed row and packet join](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-root-saved-20261216/native-f5/identity-service.json) | 25.16 / 9.35 | 1.73 / 9.36 |

The native route marks method start and reads SAVED before C2.
The saved probe observes an existing target-13 method-start bit
and two pending ROOT completions. A native fixture at `d3fa709e6`
gives six completions and six wakes in both arms. The next receiver
reads ranks `1, 2, 0, 3, 4, 5`. A second offer of the four unowned
ranks adds zero completions and zero wakes. A wrong port or nonempty
physical C2 index fails the guard before delivery. All 15 tests pass.
Production caller registration for the key-absent ranks remains open.
[Native completion comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-saved-completion-20261216/focused/summary.txt) · [Project iteration tables](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-root-saved-20261216/native-f5/tables.md)

`c394a07e5` reconstructs all ten ROOT rows in their native order.
Collection and preflight create zero keys. The positive SAVED
replies create the three missing native keys at delivery. Both
arms have the same six completions, six wakes, next receiver
order and zero body starts. Both rejected controls and the repeat
add zero keys. All 15 tests pass.
`343b9c8d5` also validates the three absent ranks against their
exact DATA-to-ZERO ROOT permissions without creating keys.
[Lazy delivery key counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-saved-lazy-20261216/key-counts.txt) · [Typed ROOT control tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-saved-root-control-authority-20261216/README.md)

`4caa8f03d` matches native inline CURRENT replay, queued target
delivery, and the six SAVED completions in 17 focused tests. The
typed arm creates three keys at delivery. A second reservation or a
competing native reservation during inline replay causes a decline
before new keys or ROOT work. The book keeps the request pending
for receiver service and counted delivery after port 18.
[Subscriber comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-saved-subscriber-20261216/README.md)

`09a2a62ba` locates the actual next receiver at `2/18`, target
0. The entry has 20 DATA pairs and eight control pairs. The six
ranks give eight ordinary C2 emissions, including four distinct
fresh physical keys. The strict result is empty. Each rank selects
four ordered SAVED NORMAL candidates. The receiver has two live
CURRENT publication port indexes. It has native service to complete
after the first leaf returns. The probe stops at the original F5
guard with the same 29 partial fingerprints. B4 takes 26.19 s /
9.40 GiB and the rejected F5 takes 1.73 s / 9.39 GiB.
[Next-receiver receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-next-receiver-20261216/native-f5/next-receiver.json) · [Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-next-receiver-20261216/native-f5/tables.md)

`3e724178a` uses the measured 28 permission rows
in a reduced native loop. Both arms complete the same 12 queued
actions, 64 loop statement pops, and eight retained completions.
Each arm creates three keys and performs four ordinary child
starts. The fixture creates zero PJ or PR work. All 18 tests pass.
The live CURRENT rows and later receiver closure remain open.
[Loop continuation tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-loop-continuation-20261216/receipts.txt)

`71132f705` connects the guarded caller to these native operations
in a focused test. It verifies the complete current ROOT DATA fiber
for each existing FLOW key, with budgets `3, 4, 4`. The exact
site guard uses the existing producer epoch and physical ports.
It keeps the typed work pending for the counted continuation.
All 19 focused tests pass with the reference routed-fiber setting.
[Active ingress tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-active-ingress-20261216/focused/summary.txt)

The live `71132f705` trial registers the mixed DEMAND subscriber
and binds four RAW = NZ1 origins. It creates three keys at delivery
and gives four fresh first-leaf completions at port 18. The next
caller offer is a separate NORMAL FLOW offer at the same dispatch
site. Its first strict key is already scheduled. The guard rejects
that offer before the first receiver pop. The full second offer
remains open. B4 takes 24.36 s / 9.47 GiB. The rejected F5 takes
1.36 s / 9.46 GiB with the same 29 partial fingerprints.
[Live active ingress](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-active-ingress-20261216/active-f5/ingress.json) · [Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-active-ingress-20261216/active-f5/tables.md)

`32fc5f87f` records the full follow-on FLOW offer. It has zero
ordinary keys and two strict keys in order: `User.username` is
executed and `User.authenticationType` is scheduled with an exact
port-18 completion. The new caller has no existing subscription.
Its one CURRENT NORMAL row matches the username request through
the native projected read. It has zero current targets. This
gives a subscriber-only candidate with zero additional starts.
The probe preserves the F5 rejection and all 29 partial
fingerprints. B4 takes 24.95 s / 9.44 GiB. F5 takes 1.64 s /
9.45 GiB at rejection.
[Whole FLOW offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-flow-20261216/native-f5/follow-on-flow.json) · [Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-flow-20261216/native-f5/tables.md)

The candidate uses native subscription alone if ordinary C2 is
empty and each strict rank has exact current authority plus
either executed service or a counted pending continuation. The
Stirling pending rank has its native port-18 completion. The
subscriber reads current results in native order. The book keeps
the pending rank until its receiver and counted work complete.

`14d5ebe21` attaches both ranks in the live F5 offer with zero
new ROOT keys or starts. It reads username inline. Four port-18
completions reach receiver `2/18`, target 0. Receiver C2 gives
five ordinary incidences and four fresh keys. The authentication
type CURRENT reply then reaches the new subscriber. A separate
UserController offer triggers the next `family_scoped_caller`
rejection. The request book does not reach joined completion.
All 19 focused tests pass. B4 takes 25.28 s / 9.54 GiB and the
rejected F5 takes 1.73 s / 9.54 GiB with the same 29 partial
fingerprints.
[Live attachment and receiver receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-attach-20261216/active-f5/follow-on-attachment.json) · [Per-run comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-attach-20261216/active-f5/tables.md)

`c365396ee` tests settlement in two native units. The fixture
supplies the recorded Auth packets at the ROOT boundary.
The book keeps both ranks scheduled while the DATA event and
then the caller's ordinary work remain counted. At healthy
quiescence, it settles one C5-empty rank and one rank with an
accepted DATA delivery. The rejected-delivery control leaves both
ranks scheduled. All 20 focused tests pass. Live receipt
production and target settlement remain open.
[Two-unit test and scope](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-saved-root-drain-receipt-20261216/README.md)

`d2c15de10` locates the next offer at UserController `2/48`,
instruction 16, stage 3, to changeRole ROOT in another unit.
The ordered ordinary and strict keys and the four strict DATA
permissions match the earlier live `2/45` offer. The strict
key changes from absent at `2/45` to recorded native admission
at `2/48`. An owning-unit read of exact actor membership
remains open. The observer retains the original rejection and
the same 29 partial fingerprints. All 21 focused tests pass.
The live global key inventory changes during the capture, so
the verifier marks the receipt partial. B4 takes 25.57 s /
9.36 GiB and the rejected F5 takes 1.60 s / 9.40 GiB.
[Typed offer and verifier result](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-usercontroller-rejection-20261216/native-f5/usercontroller-rejection.json) · [Per-run comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-usercontroller-rejection-20261216/native-f5/tables.md)

A focused replay verifies the same 236 typed authority rows in the
two F5 launches. Across 1,128 queries, the packed C5 plan matches
native output order and first-row identity. All 236 rows contribute
before union. The two whole-geometry fixture packets take 65 packed
pair evaluations against 285 native. For 65 singleton packets, the
counts are 2,113 and 1,748. Live RAW packet sharing and the cost gate
remain open.
[C5 replay and measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-native-c5-replay-20261216/README.md)

The sparse C5 trial uses the existing exit index for a non-root
singleton packet. On the 65 fixture packets it reduces packed
pair evaluations from 2,113 to 289. Charged row slots rise from
15,340 to 16,229, and field visits rise from 546 to 770. The
two whole-geometry packets keep 65 evaluations and use no index
query. The native output order and first-row identity match in
all 75 fixture packets. Project cost remains open.
[Sparse C5 tests and work counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f5-sparse-c5-20261216/README.md)

A scoped Map replay keeps two contributing permission factors
when they produce one output. The second factor has empty
first-result support. The native store records an empty delta
for the repeated offer. A provider at the same exit in another
scope stays separate. The compact snapshot uses two contributor
slots, one disposition slot, and zero initial-key requests. All
ten focused tests pass. The fixture uses synthetic source roots
and native handoff projection.
[Contributor and store replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-covered-factor-20261216/README.md)

The sparse filter on the same custody branch (`10a332cb1`)
matches all 1,285 pre-union D contributions, including 311
with an output already seen at that origin. It keeps both
provider identities at a covered Map offer. The 65 singleton
packets still take 289 pair evaluations and use 889 index
postings. Whole packets use the existing scan. All 12 focused
tests pass. Live actor use and project cost remain open.
[Combined sparse and custody replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-sparse-c5-custody-20261216/README.md)

The B4 engine takes 24.83 s with KEEP and 17.25 s with PJ/PR/K8.
Their barriers take 1.16 s and 1.41 s. Nine of 2,350 sampled KEEP
stacks contain archive frames. Within the engine samples,
474 KEEP stacks and six PJ/PR/K8 stacks have instruction or
method-entry equality as the first analyzer caller of the sampled
JVM equality frame. The runs differ in service and diagnostic flags.
The profile does not isolate archive cost.
[B4 profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-ranked-effect/b4-profile-callers.json)

With numeric trace paths, the same KEEP revision completes B4 in
24.63 s / 9.58 GiB. With field-name formatting, B4 takes
25.98 s / 9.28 GiB. Both retain 6,106 outgoing rows and the same
29 partial fingerprints. The archive offer counts are 18,968 and
18,961. The numeric trace run reaches a different F5 rejection.
B4 exceeds PJ/PR/K8 time and memory in that run.
[Ablation and flag audit](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-effect-diagnostic-ablation-20261216/README.md) ·
[Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-var18-ranked-active-20261215/witness-license-ranked-effect-rendering-only/tables.md)

The root-membership cache at `f4d2018b7` reduces B4 from
25.98 s to 20.59 s, against 18.65 s for PJ/PR/K8. B4 RSS is
9.38 GiB. It records 191,827 enqueues and pops with zero pending
tokens at seal. B4 keeps 6,107 outgoing rows and the same 29
partial fingerprints. The sampled root equality stacks within the
four token callbacks fall from 539 to zero. F5 still stops at the
scoped dispatcher.
[B4 replay and timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-source-token-owner-check-20261216/native-stirling/tables.md) ·
[Root-list call stacks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-source-token-owner-check-20261216/native-stirling/b4-profile.json)

`f3247ad65` coalesces the five deeper alias branches at node 117
on their exact typed origin. The focused replay reduces transfers
from 50 to 26, leaf decodes from 30 to 6, and CALL cuts from 15 to 4.
Both paths give the same four successors in native order and zero
starts. A different origin or a reached child uses the native handler.
Project cost remains unmeasured.
[Coalescing replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-above-source-coalescing-20261216/README.md)

Revision `43c20e209` replays two recorded raw inputs in the native actor
at `2/80 → 20`. Both produce the same D coordinate and an empty
publication delta. The B4 archive keeps one coordinate and two raw
receipts through the F5 handoff. All 13 native checks pass. The fixture
uses the captured paired input and a reduced resident cover. Original F3
provider links and later service for the offered-only edge remain open.
[Native regression and raw-support census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-b4-many-to-one-20261215/README.md)

A separate F7 trace reaches the reverse ingress `2/20`, target 19,
with NORMAL `var(23).[any-taint]` and the same two-mark mask. The
recorded exit-80 effects include 96 ordinary outputs and 256 saved
NORMAL applications. The trace lacks the current paired C5 input
for this request. A same-launch authority snapshot is necessary to
test whether it needs the retained B4 coordinate.
[F7 request](/drive-testcomp/opentaint-go-rules/sapp-20261208/pj/census-pjtrace-Stirling-PDF/trace7.jsonl:1222)

In a native PJ/PR/K8 launch at `a05ffc777`, the one-shot observer
reaches the exact F7 request and records all 423 frames. Its carried
B4 archive contains the typed coordinate in both the offered and
published sets. Current F7 authority has 404 data pairs at `2/20`.
None is the exact reversed pair. At exit 80, 12 rows with the same
typed input have PD5 WO and deeper `Matcher.input:Object` output paths.
One row to `var(21).Matcher.group:String` uses the root `var(23).ANY`
entry. The snapshot establishes the distinct scopes of publication
and current membership. Authorization still needs a native check of
the complete request fiber and service.
[Same-launch archive and F7 authority](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-scope-observation-20261215/native/f7-authority.json)

A native replay reconstructs the 404 pairs and all 13 joined PD5
entries. Bind the projected B4 pair to this request. All six C2
admissions keep their order. The joined PD5 of the exact entry changes
from WO to RW. At exit 80, C5 on the existing field start goes from
zero to one admitted `Matcher.group:String` probe packets. The root
start gives one in both arms. Exit 93 gives zero for the field start.
The replay supplies the probe directly to C5.
Live activation and its service effect remain open.
[Native C2/C5 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-c5-replay-20261215/README.md)

A reduced descendant offer in the same scope gets three raw starts
with the current input and four after an ambient PD5 join. The extra
start is the EXACT FLOW companion. Its NZ1 alias already exists.
Both projection modes give this result. Keep the extra authority in
the authorized request's view.
[Native PD5 counterexample](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-pd5-guard-20261215/README.md)

The live shadow at `e2e2b9950` finds the B4 coordinate in both archive
sets and lacks its exact opposite projection in the 436-row F7 input.
It observes six native C2 admissions and one delivery of the fresh
field start at rank 3. F7 times out at 495.06 s / 9.94 GiB before a
raw C5 call for that start reaches the observer. The recorder emits
all 458 frames. The partial report matches all 33 confirmed reference
fingerprints. The three provisional fingerprints are absent.

Native saved replay appears in 18,081 of 23,836 F7 Bidi sample stacks.
The prior launch has 404 authority rows before the observer runs.
The actual C5 and caller-service effects remain open. The shadow
supplies no live permission.
[Live F7 observation and comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-c5-shadow-20261215/README.md) ·
[F7 execution samples](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-c5-shadow-20261215/native/f7-profile.txt)

The earlier `a05ffc777` diagnostic reaches the F11 run limit and matches all 36 pinned
fingerprints. Driver time and launch peak RSS are 793.83 s / 9.75 GiB,
against 748.12 s / 9.64 GiB for PJ/PR/K8. B6 takes 538.45 s before the
observer runs. The combined diagnostic fails the cost gate.
[Per-run timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-scope-observation-20261215/native/tables.md) ·
[Confirmed and provisional fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-scope-observation-20261215/native/fingerprints.md)

A join across the archived B4 and F7 traces finds 22 absent pairs with
an exact existing F7 C2 entry. Five share the field start delivered at
rank 3. Revision `0c8224cac` checks those five pairs against the B4 tree
and native F7 request in one launch. It tests the exact typed geometry,
current C5 permission, native C2 rank, and ownership. An optional C5
shadow preserves native authority. All 13 focused tests pass.
[Candidate census and same-launch observer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-offered-only-20261215/README.md)

In the pinned launch at `0c8224cac`, all five field geometries occur in
both B4 archive sets. `Matcher.pattern` has an offered RO coordinate
and published WO and RW coordinates at the same path and mask. All
three kinds give the same RW guidance pair. F7 lacks all five exact
pairs. Native C2 admits the fresh field key at rank 3 of 6. The shadow
stays dormant because every selected geometry has a publication.
The recorder emits all eight frames. F7 times out at 458.88 s /
9.50 GiB. The partial report retains all 33 confirmed fingerprints
and misses three provisional fingerprints. Native saved replay occurs
in 18,369 of 23,522 F7 Bidi samples.
[Same-launch archive and C2 trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-offered-only-20261215/native-shadow/offer-join.json) ·
[Iteration time, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-offered-only-20261215/native-shadow/tables.md) ·
[Confirmed and provisional fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-offered-only-20261215/native-shadow/fingerprints.md) ·
[Native F7 profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-offered-only-20261215/native-shadow/native-profiles.txt)

`10701c9c8` queries the archive at the exact paths of all six native
C2 admissions. The cross-launch census gives 17 additional absent
pairs at these keys. A six-key native fixture visits seven archive
roots and makes 30 child probes. It distinguishes a wholly unpublished
geometry from an offered-only kind on a published path. All 14 focused
tests pass.
[Native admission probe and rank census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-archive-20261215/README.md)

In the pinned launch, all six F7 starts are fresh. The probe reads 643
FLOW roots, matches 241 headers, and makes 1,205 exact child probes.
It finds 244 typed coordinates. Of these, 113 have no B4 publication
and 97 also lack an exact current F7 pair. The 97 include 12 of the
17 additional cross-launch candidates. The `Matcher.input:CharSequence`
start has joined RW with an empty exclusion. Its missing
`Matcher.group:String` pair gives one live service candidate with the
same projected PD5. The probe leaves permissions unchanged.
[Same-launch geometry and counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-archive-20261215/native/geometry.md) ·
[Rank and point receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-archive-20261215/native/offer-join.json)

The launch completes F7 in 7.80 s / 9.47 GiB and reaches the F11 run
limit with all 33 confirmed and three provisional fingerprints. Driver
time and launch peak RSS are 743.39 s / 9.59 GiB. PJ/PR/K8 takes
748.12 s / 9.64 GiB. This launch uses PJ/PR/K8 and the read-only
archive probe. C5 and caller service for the 97 pairs remain open.
[Per-run time, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-archive-20261215/native/tables.md)

`a16724a9c` prepares an opt-in C5 shadow for the unpublished
`Matcher.input:CharSequence` pair. A replay uses the 404 recorded
F7 permission rows and a controlled raw exit packet. It keeps all
six C2 starts and the joined PD5. The shadow agrees with native C5
on one added packet and detects both a fresh and a covered owner
result. All 15 focused tests pass.
[Shadow, tests, and launcher](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-c5-shadow-20261215/README.md)

`578a174e1` prepares candidates at each fresh native start for the same
F7 request. It checks that the current and joined PD5 give the same
ordered emissions for the exact caller. The probe tests one archived
pair at a time on an actual C5 input. The reduced fixture passes for a
WO-to-RW join and one additional C5 result. All 15 focused tests pass.

In the live Stirling-PDF shadow, four of six F7 starts qualify. Each
retains its native C2 emission. Three entries join WO with RW, and
one entry stays RW. The probe selects 97 B4 offer-only pairs after
643 root inspections and 1,205 child probes. All four starts reach
target 19. The recorder emits all 11 frames. None of the four starts
reaches raw C5 before F7 times out at 439.80 s / 9.57 GiB. All 33
confirmed fingerprints match. The three F11 provisional fingerprints
are absent.
[Candidate counts and probe](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-f7-live-fiber-observe-20261215/README.md) · [Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-f7-live-fiber-observe-20261215/focused/gradle.log)
[Live F7 recorder](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-f7-live-fiber-observe-20261215/native-shadow/verification.json) · [Per-run time, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-f7-live-fiber-observe-20261215/native-shadow/tables.md)

The pinned shadow finds the exact unpublished RW pair again. The
local C5 view can add it at ordinal 404 with the same joined PD5.
Native C2 binds a fresh key at rank 4 of six and delivers it at
target 19. The complete four-frame trace has no raw C5 event for
that start. F7 times out at 501.05 s / 9.80 GiB. All 33 confirmed
fingerprints match both controls. Three provisional results from F11
are absent. Native saved replay occurs in 19,940 of 25,324 Bidi
execution samples in F7. The live C5 and caller effects remain open.
[Shadow observations](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-c5-shadow-20261215/native-shadow/shadow-summary.json) ·
[Iteration time, RSS, end, and findings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-c5-shadow-20261215/native-shadow/tables.md) ·
[Fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-c5-shadow-20261215/native-shadow/fingerprints.md) ·
[Native F7 profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-admitted-c5-shadow-20261215/native-shadow/native-profiles.txt)

`588f23526` skips the native TAINT self-cover scan when a root has
only exact marks. In the pinned PJ/PR/K8 shadow launch, the guard
skips 20,550 scans in B6 and 855,544 in F7. F7 still starts
4,909,095 scans on roots with ANY marks. The meter gives F7 a
structural bound of 12.1 billion node occurrences in skipped roots.
Shared subtrees and native memo hits reduce actual visits.

B6 takes 510.91 s / 9.50 GiB. F7 times out at 468.25 s / 9.71 GiB
after the archived pair reaches its F7 entry. It has no raw C5
event for that key. The report matches all 33 confirmed fingerprints
and lacks the three F11 provisional fingerprints. The metered launch
does not pass the end or time gate.
[Per-run time, RSS, end, and findings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-self-scan-20261215/guard-meter/tables.md) ·
[Scan counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-self-scan-20261215/guard-meter/self-scan.tsv) ·
[F7 receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-self-scan-20261215/guard-meter/shadow-summary.json)

`0c3e08e08` can also skip an exact-only subtree in a mixed root.
It requires the original subtree and an empty inherited exact mask.
An inherited MAY cover that can remove an exact descendant still
uses the native scan. Both meter-only and guard-and-meter arms pass
50 focused tests. The native regression skips one subtree with a
two-node upper bound. This variant has no project measurement.
[Subtree guard and tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-self-subtree-20261215/README.md)

Both recursive stress cases rejected a reader family in F5. The deep
route returned zero confirmed findings. The combined build has no
OWASP or Stirling-PDF measurements. General scoped family execution,
certified activation of older opposite demand, and the complete
materialized work bound remain open. No KEEP rule passes the project
gate. [Stress results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-composed-20261214/r1-stress/results/TEST-org.opentaint.dataflow.bidi.PjRecursionFieldEnumerationTest.xml:44)

### Guarded recursive stress with retained history

`15dde85ab` runs the existing guarded two-owner executor with native
KEEP enabled. The F3 handoff supplies 10 pairs. The B4 input represents
them with two graph roots. Each later handoff retains the same compact
authority object that it supplies to the next run. The test checks
each producer and history link, including the B4 input lease.

| Route | F31 active pairs | First confirmation | End |
| --- | ---: | --- | --- |
| Deep | 522,064 | F11 | F31 run limit |
| No route | 815,539 | None | F31 run limit |

Across 112 late case-run cells, the tests observe zero native PJ links,
fresh nonzero native starts, and graph member expansions. The largest
sampled scalar demand count is 51. The sample leaves the complete
physical bound open. The separate F15 scalar oracle matches typed
demand, PD5, summaries, saved records, targets, reports, and end.
The guarded executor remains in the test harness. The general project
executor and activation of older demand remain open.
[F31 retained history run](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-recursive-integration-20261214/composed-stress-results/TEST-org.opentaint.dataflow.bidi.EfsActiveR1Test.xml:670) ·
[F15 native oracle](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-recursive-integration-20261214/exact-oracle-results/TEST-org.opentaint.dataflow.bidi.EfsActiveR1Test.xml:192)

### Older opposite demand lookup

`2c00a5369` observes actual native FLOW STAR offers. It reads a
previously selected singleton pair by owner and producer direction.
It inspects earlier opposite generations and keeps their original
PD5. It queries current C5 before it records a candidate. The shadow
creates zero starts and applies zero historical summaries.

The late-off `g10` reduction finds one B6 candidate from F3, at the
actual recursive offer. Both current admission and the current
raw/NZ1 fiber are empty. The late-off report still has zero confirmed
findings. Under composed KEEP, `g10` confirms at F7 and `g4` at F11.
Their 173 supported historical matches all have current or saved
service evidence. The run leaves 235 `g4` archive probes outside its
singleton capability. The observer tests neither complete child
service nor the necessity of a particular historical match.
[Natural B6 candidate](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-lookup-20261214/natural-shadow-final-results/TEST-org.opentaint.dataflow.bidi.WordChunkGapSearchTest.xml:16) ·
[Composed KEEP comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-lookup-20261214/composed-shadow-results/TEST-org.opentaint.dataflow.bidi.WordChunkGapSearchTest.xml)

`fdec8d0a5` checks current admission and saved service before it
walks history. It preserves the same candidate receipts, reports,
and observed frontiers in all three reduced tests. Opposite-generation
checks fall from 5,199 to zero for composed `g4` and from 7 to zero
for composed `g10`. The one late-off candidate takes one check.
An offer without current or saved service can still scan history.
[Matched lookup counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-gate-20261214/comparison.txt)

OWASP reaches F7 with the same 2,633 confirmed fingerprints. None of
its 433 B6 offers or 55 F7 offers enters this plain FLOW STAR query.
The launch takes 268.84 driver seconds and peaks at 9.38 GiB. Most of
the time difference from original KEEP occurs in F1–F3, before the
observer runs. [OWASP lookup counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-lookup-20261214/project-OWASP-keep/OWASP/bidi/console.log:1549) ·
[Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-lookup-20261214/project-OWASP-keep/tables.md)

### Demand tree at native handoff

The F3 handoff starts the tree for B4. From B4, this prototype captures
the final admitted roots before handoff cover. `H_r` is the native
handoff. The retained generation stores selected roots and the source
roots of HZ, H1S and compaction, with their original premises and
ports. These roots recover that demand even if `H_r` has no demand for
that owner. Use the same `H_r` for the next run's active index.

The capture shares one HZ basis per store and premise, one H1S basis
per lane, and one final compactor basis per group. It stores roots
and residuals. It adds no leaf or pair traversal. Prototype
`47009ad85` uses `OPENTAINT_R1_KEEP_COVERED_DEMAND=true`.
All 24 focused tests pass, including the F3 boundary, later history,
compaction, partial H1S cover and recovery of both physical ports.
[Core tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/native-rule-results/TEST-org.opentaint.dataflow.bidi.HandoffCompactorTest.xml) ·
[Scoped native test](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/native-rule-results/TEST-org.opentaint.dataflow.bidi.HandoffCoverTest.xml)

The audit finds that the final basis preserves the native order for
both winning witness queries. C2 can use a provider at a different
exit. C5 uses the exact exit and its ordered alternatives. One B4
fixture drops the only D root and needs the NORMAL provider even
when the owner has no selected D. A late tree must keep that cover
basis as well as the removed membership.

`e8fc4e474` attaches the bases to the B4+ archive behind one flag.
The native HZ and H1S stages keep their original roots. Compaction
keeps the ordered union of final winning providers. The reduced
compactor fixture recovers a cross-port C2 witness and an exact-port
C5 witness with two of the three roots in the earlier basis. The
archive keeps covered target-only and DATA owners by physical port.
All 29 focused tests pass. Project time and RSS remain open.
[Archive attachment and native tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mandatory-cover-bases-20261215/README.md)

`1303e0a7b` uses distinct provider references during native selection.
The focused case uses four references for ten witness positions. It
rechecks a removed C5 winner and keeps native exact-before-ANY
priority. On request it recovers the original C2 and C5 witness rows
in order. All 34 focused tests pass. The real Conductor F5 compactor
previously had 14,298 final witness positions. The new selector has
no project measurement.
[Provider references and exact witness replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-compact-handoff-witness-20261215/README.md)

Conductor F5 gives a scoped case. In `ParametersUtils#replaceVariables`,
block 2 entries 29, 55 and 9 reach exit 98. Each has one stored demand
and one same-premise NORMAL cover. The prior unfiltered handoff emits
three pairs. The cover arm emits zero. The new capture reports the
three fully covered physical routes at the F5 barrier.
[Stored rows](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/mcdiag/conductor-native-d/store-run5.txt:3283) ·
[Unfiltered handoff](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/mcdiag/conductor-native-d/handoff-run5.txt:25546) ·
[Cover handoff](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/msgate/conductor-U-d/handoff-run5.txt) ·
[New capture](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/project-conductor-pj-cover/conductor/bidi/analyzer.log:1050)

| Conductor barrier | HZ sources | H1S sources | Compactor sources | Shared basis refs | Final provider refs |
| --- | ---: | ---: | ---: | ---: | ---: |
| B4 | 0 | 382 | 229 | 767 | 3,584 |
| F5 | 1,244 | 349 | 1,293 | 2,509 | 14,984 |

One PJ/PR/K8 launch with capture enabled gives these counts. A source
can appear at more than one stage. The F5 barrier takes 1.31 s.
[Conductor barrier counts and time](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/project-conductor-pj-cover/conductor/bidi/analyzer.log:1070)

| Project | End | Confirmed / provisional | Capture launch s / GiB | PJ/PR/K8 launch s / GiB |
| --- | --- | ---: | ---: | ---: |
| Conductor | B6 timeout | 7 / 0 | 1,165.55 / 9.94 | 1,142.28 / 10.10 |
| OWASP | F7, no outgoing demand | 2,633 / 0 | 284.82 / 9.62 | 290.97 / 9.57 |
| Stirling-PDF | F7 timeout | 33 / 0 | 1,122.97 / 10.03 | 817.68 / 9.64 |

All three launches match the archived PJ/PR/K8 confirmed fingerprints.
OWASP retains 208 compactor sources and has no HZ or H1S reductions.
Stirling-PDF times out in F7 and misses the three provisional
fingerprints of the archived F11 result. Its capture-on run fails the
time, memory and end gates. The same-revision capture-off run reaches
F11 and matches all 36 fingerprints. It takes 796.56 s and peaks at
9.73 GiB. Its F7 takes 4.26 s. Capture-on times out after 495.80 s in F7.
[Conductor iteration times and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/project-conductor-pj-cover/tables.md) ·
[OWASP iteration times and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/project-OWASP-pj-cover/tables.md) ·
[OWASP barrier counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/project-OWASP-pj-cover/OWASP/bidi/analyzer.log:523) ·
[Stirling-PDF capture on](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/project-Stirling-PDF-pj-cover/tables.md) ·
[Stirling-PDF capture off](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/project-Stirling-PDF-pj-no-cover/tables.md)

The F7 profile has 21,754 of 21,965 Bidi samples in native loop saved
replay. An earlier native PJ control times out in the same path. The
cause of the timing difference in this pair remains open. This archive
prototype stays experimental.
[F7 full-window profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-cover-history-20261214/stirling-capture-f7-jfr.txt) ·
[Prior F7 comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/f7-stall.md)

#### DemandTarget roots

The earlier tree omitted selected DemandTarget edges when an owner had
no selected DEMAND data. Conductor B4 has three scoped entries with
only Target permissions, two exits per entry. F5 has 143 entries with
only Target permissions. The three B4 entries also occur in B6.
[Conductor handoff counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-tree-20261214/conductor-terminal-owners.txt) ·
[B4 dispatcher routes](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/msgate/conductor-U-d/handoff-run4.txt:29664)

The native regression emits one admitted Target with no data summaries.
It checks each producer from F3 through B6, including a repeated edge
under the same owner. The cover test keeps both sibling demand paths
when their one stored root has no active result. KEEP now enables that
cover capture from B4 with its main flag in `c021054a0`. The 25 control
tests and four KEEP boundary tests pass.
[Native regression before the fix](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-tree-20261214/test-before.log) ·
[Control tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-tree-20261214/test-control.log) ·
[KEEP tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-tree-20261214/test-keep-boundary.log)

`b218df154` records the successful stored control during the native
DemandTarget check. A reduced Conductor case preserves the same ordered
two targets and adds two receipts. One uses the physical incoming port.
The other uses borrowed ZERO. Both retain their original producer port
and remain in the B4 archive through an empty F5 handoff. All 14 focused
tests pass. Original F3 contributors and the live project winner remain
open.
[Native Target receipt and project evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-target-support-20261215/README.md)

`035892c0e` links the selected native control row to the exact handoff
roots that supply it. The reduced B4 DATA-to-ZERO case keeps two F3
roots for one winning permission, including the duplicate builder
offer. The F5 archive still has both roots. A separate handoff test
keeps the original ports of two Targets that use one remapped address.
All 26 focused tests pass. The original Conductor contributor roots
remain unobserved.
[Native control contributors](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-target-control-factors-20261215/README.md)

`ebd4c2fb7` integrates these control receipts with scoped C5 spans and
the native cover bases. The eager and compact selectors recover the
same exact winning control with two distinct physical source ports.
A native boundary test records two admitted targets from three distinct
checks. Both receipts remain available through an empty F5 handoff.
All 40 focused tests pass. The project launch at `2c15cd2b2` measures
target membership. Live winning-control receipts remain unmeasured.
[Integrated target receipts and tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-target-control-integrated-20261215/README.md)

At `2afef8594`, native Conductor F5 seals 12 selected `startWorkflow`
targets, each with a winning DATA→ZERO row and its B4 source. The
receipts share seven projected contributor slots across three TAINT
roots with ZERO premises. One root is NORMAL and two are DEMAND.
They preserve the physical ports `3/52 → −2` and `3/−2 → 52`.
The STAR and ANY_TAINT `workflowDefinition` targets share one ANY
permission. The earlier exact `correlationId` target is absent from
this sample. The shadow stops after F5 at 28.40 s / 9.57 GiB with
seven frontier findings. Its complete result is the selected target
lineage through the F5 seal.
[Native sealed controls](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-target-native-winner-20261215/README.md)

`c8a0286a4` replays the recorded B4 and F5 control order for a
`startWorkflow` owner with no DATA rows. B4 admits ZERO through
Target→ZERO. In F5 the first ZERO→ZERO control wins with both
B4 Reach contributors. The archive keeps the B4 Target receipt.
Reversing the F5 controls makes Target→ZERO win and gives the
same outgoing target. All 27 focused tests pass. The replay
supplies the F3 producer. Its original identity and B4 actor
chronology remain unobserved.
[Ordered target replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-target-native-competition-20261216/README.md)

The live native shadow confirms this ordering at the five-argument
`startWorkflow` root. B4 admits ZERO using the selected F3
Target→ZERO row. F5 uses the first ZERO→ZERO row, with two B4 REACH
contributors. The archive seals one receipt at each barrier. This
late-no-PJ run stops by design after F5. Active KEEP recall remains
open.
[Live B4 and F5 receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-target-root-native-shadow-20261216/native-f5/target-receipts.json)

`9bc84cf3c` attaches the winning ROOT control and its source
roots to the KEEP archive. The native replay preserves both
winning receipts. Contract checks leave contributor lineage
unknown if the authority comes from a different I snapshot.
Both flag states give the same admitted targets. All 20 focused
tests pass. Scoped controls and project cost remain open.
[ROOT lineage prototype](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-target-lineage-20261216/README.md)

One launch per project used the same updated KEEP prototype and pinned
inputs. Driver seconds / launch peak GiB follow.

| Project | CURRENT | PJ/PR/K8 | KEEP tree update | KEEP end and reports |
| --- | ---: | ---: | ---: | --- |
| OWASP | 172.28 / 9.52 | 173.66 / 9.57 | 183.91 / 9.57 | F7, 2,633 confirmed, all fingerprints equal |
| Conductor | 1,039.74 / 10.03 | 1,039.72 / 10.10 | 100.02 / 9.58 | B4 family rejection, 5 of 7 confirmed |
| Stirling-PDF | 732.13 / 9.78 | 748.12 / 9.64 | 52.45 / 9.53 | B4 family rejection, 29 of 33 confirmed, 0 of 3 provisional |

OWASP B4 takes 6.93 s / 9.50 GiB against 2.31 s / 9.54 GiB for
PJ/PR/K8. At that barrier the tree captures 199 compactor sources and
134 selected Target roots. Of the owners with Target roots, 95 have no
selected demand data. Conductor retains 4,608 selected Target roots
from 16,605 kept origins at F3. The two B4 rejections leave partial
reports. The updated prototype fails the project gate.
[Per-run timings, RSS, end conditions and report deltas](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-tree-20261214/comparison.md) ·
[Capture counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-complete-tree-20261214/capture-verification.txt)

#### Demand replaced inside an actor

Stirling-PDF B4 `AdminSettingsController#getNestedProperty` has 912
typed demand coordinates after C5, 863 published and 468 in the final
actor store. Of the published coordinates, 392 WO and 3 RO disappear
after a later RW at the same premise and path. Another 49 C5-accepted
WO coordinates never enter the store.
[Typed coordinate counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/stirling-b4-flow-summary.txt) ·
[RO publication](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-complete-trace/live-B4.tsv:25046) ·
[RW replacement](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-complete-trace/live-B4.tsv:77256)

All 444 older coordinates have a nonempty FLOW mark exclusion. Native
projection gives each the same paired endpoints and PD5 payload as its
surviving RW coordinate. The extra roots preserve raw history at this
site. The complete native F5 trace has zero offers for this owner.
[Cross-generation projection check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/f5-projection-verification.txt) ·
[Native F5 trace check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-f5-trace/live-F5.verify.txt)

In the recorded raw relation, eight WO premise paths share the same 49
output paths. The root premise has three RO outputs. The two exact
output trees share five nodes and 18 arcs. This count covers geometry.
It excludes producer links and order. The live capture still stores
individual root references.
[Geometry census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/stirling-history-factor-shape.txt)

Prototype `6a167422b` keeps prior FLOW roots touched by a native
header or geometry replacement. Diagonal cover keeps its prior
geometry, residual and affected plain mark mask. Neither operation
decodes the root into paths or marks. Root and scoped stores attach
the physical producer ports at handoff. The capture has no read
authority. This arm uses native PJ/PR/K8 to isolate capture.

In the Stirling-PDF rerun, B4 retains 395 prior FLOW roots for the
selected method. Across the project it retains 1,344 canonical roots
and 28 diagonal factors in 80 owners, with 577 roots at scoped
ports. `appendAttachmentsSection` gives a real scoped diagonal case.
[Live B4 capture](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/project-Stirling-PDF-pj-actor-history/Stirling-PDF/bidi/analyzer.log:794) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/native-tests.log)

Replaying the 1,800 recorded C5 demand packets through the native
store gives equal publication deltas with capture off and on. The 468
final coordinates and 395 retained coordinates give exactly the 863
published coordinates. At most two prior headers are present at any
offer in this replay.
[Native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/actor-request-replay-results/TEST-org.opentaint.dataflow.bidi.StirlingActorHistoryReplayTest.xml) ·
[Measured source fingerprint](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/commit-fingerprint.txt)

| Project | B4 retained actor roots | B4 seconds / GiB, PJ/PR/K8 | B4 seconds / GiB, with capture | End with capture |
| --- | ---: | ---: | ---: | --- |
| OWASP | 12 | 2.31 / 9.54 | 2.43 / 9.46 | F7, 2,633 confirmed |
| Conductor | 16,393 | 288.68 / 9.83 | 302.49 / 9.81 | B6 timeout, 7 confirmed |
| Stirling-PDF | 1,372 | 18.65 / 9.51 | 19.42 / 9.49 | F7 timeout, 33 confirmed |

All confirmed fingerprints match. The Conductor tree holds 24,731
replacement roots across B4 and F5, of which 18,313 are scoped. Each
barrier counts references and diagonal factors. It does not expand
their geometry for retention. [Capture counts by barrier](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/capture-verification.txt) ·
[Full comparisons by run](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/comparison.md)

Stirling-PDF times out in F7. It matches the 33 confirmed fingerprints
and misses three provisional ones from the pinned F11 result. Its F7
profile has 22,420 of 22,640 Bidi samples in native saved replay and
zero in the capture functions. Earlier capture-off launches also stall
in that path. The current launch does not pass the time or end gate.
[Per-run timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/project-Stirling-PDF-pj-actor-history/tables.md) ·
[F7 profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/stirling-f7-jfr.txt) ·
[Earlier F7 replay stall](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/f7-stall.md)

Separate TAINT canonicalization and already-covered C5 candidates
still need a retention check. A borrowed backward ZERO Target also
needs its physical ingress in addition to the native handoff address.

A plain FLOW reduction gives a counterexample to using actor cover as
a general service certificate. B4 C5 accepts `x.f.[wo]`, and the actor
covers it with `x.[rw]`. Under F5's native handoff, `x.f.g.*` gets the
shallow `x.f.*` start and its companion. With the covered WO pair in
the comparison index, C2 also emits `x.f.g.*`, and C5 accepts its
output. The reduced test establishes a difference in service. No live
request has yet established a report that requires this covered pair.
[Native reduced test](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-actor-replacement-20261214/covered-post-c5-passed.xml)

#### All-demand custody from B4

Prototype `e7d364a9f` records post-C5 offers before actor cover.
It also records actual publications and admitted DemandTargets at
their producer ports. The B4 archive starts with selected F3 demand.
Each completed late run adds an immutable generation. The native
handoff still selects the next active input.

The focused tests keep an offer that did not publish, a displaced
publication, a target-only owner, and TAINT that HZ removes from the
entire active handoff. They also check the RO and WO inputs to an RW
join and distinct physical exits of the same scoped entry. Four archive
tests pass with late PJ and PR disabled. This measures edge membership.
Contributor support and authorized history reads remain separate gates.
[Native tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-custody-20261215/focused.log) ·
[Late no-PJ control](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-custody-20261215/late-no-pj.log) ·
[Mandatory KEEP capture](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-custody-20261215/keep.log)

The first test-only family seal keeps 24 selected B4 D pairs across
two owners. Covered family offers use a separate producer path. The
Conductor project configuration uses the native actor store.
[Family seal](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/retained-family-archive/tests/results/TEST-org.opentaint.dataflow.bidi.EfsActiveR1Test.xml:23)

`a862b9b1f` adds exact pre-cover and published FLOW roots from the
two test family producers to the handoff archive. Through F15, both
routes match the native results and the independent producer receipts.
B14 keeps 568 and 512 pairs that never published in the deep and
no-route cases. Through F31, each case seals 56 port snapshots.
The deep case uses 83 offer and 83 publication roots. The no-route
case uses 104 of each. The seal expands zero pairs. The F31 control
matches active root counts, reports and end. Eight focused tests pass.
The graph contributor receipts still use a separate test archive.
Project lineage, request activation and isolated project cost remain open.
[Exact F15 comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-graph-seal-20261215/tests/results/TEST-org.opentaint.dataflow.bidi.EfsActiveR1Test.xml:2903) ·
[F31 stress comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-graph-seal-20261215/tests/results/TEST-org.opentaint.dataflow.bidi.EfsActiveR1Test.xml:1324) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-graph-seal-20261215/tests/gradle.log)

`f007a7b53` attaches the same detached C5 receipt roots to the two
graph producers' frozen demand snapshots. F15 matches the complete
parent relations against the actual incoming relations. F31 seals
56 port snapshots per route with zero pair expansion. The deep
route keeps 5,738 lineage slots. The no-route case keeps 4,534.
Both match active demand counts, findings and end conditions.
All eight focused tests pass. The coverage is the two reduced family
producers. General project lineage and request activation remain open.
[Lineage attachment and measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-graph-sealed-lineage-20261215/README.md) · [Verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-graph-sealed-lineage-20261215/verification.json)

A replay of 1,800 recorded Stirling-PDF B4 offers preserves the native
ordered publications at each offer. It recovers 912 offered and 863
published coordinates. The final store has 468. The 49 offered-only
coordinates all remain in the archive. Capture and freeze use 37 root
slots, 230 distinct trie nodes and 1,631 arcs. They visit 41,781 merge
arcs and enumerate zero leaf paths. They issue zero C5 queries,
initial-key requests or start offers. This replay covers one owner.
[Native Stirling-PDF custody replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-custody-20261215/stirling-replay-results/TEST-org.opentaint.dataflow.bidi.StirlingDemandCustodyReplayTest.xml)

With the exact path check at `a3e2e0f60`, the same replay matches
all 506 publication packets in order and all archive coordinates.
Merge arc visits fall from 41,781 to 17,900. The check adds 3,171
trie child probes and 9,224 binary field comparisons. Both arms
retain 37 roots and enumerate zero leaf paths. Six tests pass.
Whole-project time and memory remain open.
[FLOW archive replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-archive-flow-spine-20261215/README.md)

`cb6f71da3` adds paired provider factors for DATA C5 at a selected
producer port. A native F3-to-B4 test keeps the F3 parent of a B4
archive receipt. Native and prepared C5 keep both providers of an
equal output and preserve distinct budgets. Sealing the receipt list
keeps the factor references without expanding them. The 13 focused
tests pass. The native fixture records one receipt with the selected
port and zero with a different port. Controls, targets, and graph C5
still need lineage.
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-custody-providers-20261215/focused-final.log) ·
[Selected-port tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-custody-providers-20261215/selected.log) ·
[Other-port control](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-custody-providers-20261215/other-port.log)

`df7deb46a` shares equal C5 proof objects in the License ROOT
replay. Five B4 receipts keep their raw inputs and actor order,
including two with empty publication. Seven support links use six
proof objects from two F3 roots. The F5 input keeps three ordered
pairs. Fifteen focused tests pass across the two policy arms.
Live F5 history use and project cost remain open.
[License custody evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-license-root-custody-20261216/README.md)

`bd0e65e80` shares equal ordered support lists for protected TAINT
in the Eml replay. Both arms keep nine exact offers, five deltas,
four covered offers and ten parent links. Seven lists replace nine
after seven comparisons. Reversing two parents prevents reuse.
Both arms pass all 17 tests. The full recorded Eml tape reduces
30 lists to 28 in 26 comparisons. Project cost remains open.
[TAINT custody evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-support-vector-20261216/README.md)

#### Shared geometry for actor replacement history

At handoff, the packed archive assigns one ordered token to each
recorded replacement. Native FLOW headers and geometry roots go in
shared tables. A bottom-up pass visits each input node by identity and
shares only equal nodes. A separate table holds the exact diagonal and
scalar records. Owner ranges retain physical ports, order and repeated
occurrences. Packing runs after native handoff selection and gives no
active query authority.

The recorded Stirling-PDF B4 replay preserves all 506 ordered native
publication packets and all 395 ordered replacement records. Packing
changes 395 geometry roots to 52, 791 physical nodes to 61 and 4,153
arcs to 357. Nine complete headers serve the 395 tokens. These counts
apply to the canonical FLOW graphs. The original actor lists and
construction indexes coexist during packing.
[Ordered replay and packing counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-actor-history-20261214/replay-results/TEST-org.opentaint.dataflow.bidi.StirlingActorHistoryReplayTest.xml) ·
[Native round-trip tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-actor-history-20261214/native-tests.log)

The same B4 owner admits 912 distinct typed FLOW coordinates in
1,800 C5 packets. The actor publishes 863 and keeps 468. The 49 WO
coordinates that never publish have one typed header and a geometry
of three nodes and 14 arcs. The full admitted relation has 19 typed
headers, three geometry roots, seven nodes and 33 arcs. This offline
count uses graph union and subtraction. It measures the exact relation
shape. The native FLOW shadow `333c8cba5` reproduces the 49 coordinates
and all 506 publication packets. It measures the admission gap. The
tree still needs to keep the corresponding producer links and TAINT
admissions. The B4 `generateEnhancedEmailHtml` trace has 16 admitted
protected TAINT coordinates that never publish.
[Admitted and published FLOW roots](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-actor-history-20261214/stirling-admitted-roots.txt) ·
[Native admission replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-post-c5-flow-shadow-20261214/native-replay-results/TEST-org.opentaint.dataflow.bidi.PostC5FlowShadowReplayTest.xml) ·
[TAINT membership census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-lane-trace/post-c5-typed-membership-census.txt)

`949464957` keeps exact offered and published TAINT membership by
producer port. The Eml replay matches all 36 ordered native publication
packets. The two TAINT relations share 27 trie nodes and 60 arcs. They
keep the 16 protected ANY coordinates that never publish. A second test
keeps the RW publication that the native store joins from RO and WO
offers. The prototype retains packet references until the freeze.
Producer dependencies, read authority, and project cost remain open.
[TAINT replay and physical counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-post-c5-taint-shadow-20261214/README.md)

`29710aa75` accumulates offered and published roots as the actor runs.
It uses no packet lists. On Stirling-PDF it replaces 395 FLOW history
slots with 37 exact membership slots and matches all 506 ordered native
publications and final rows. It performs 2,269 FLOW unions and visits
41,781 merge arcs. The Eml replay uses 16 slots and visits 417 merge
arcs. Both replays count zero leaf-path visits. This ablation covers
membership. Live RSS and the contributor receipts remain open.
[Online membership replay and counters](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-inline-post-c5-membership-20261214/README.md)

Live Stirling-PDF `e8f9a2f0d` enables inline capture for both measured
owners with PJ/PR/K8 active. B4 takes 21.26 s and peaks at 9.48 GiB.
The pinned run takes 18.65 s and peaks at 9.51 GiB. B4 keeps the same
468 and 35 native outgoing edges at the two owners. The collector
records 49 offer-only FLOW coordinates at `getNestedProperty` and 14
offer-only TAINT coordinates at Eml. The Eml native footer still has 20
protected TAINT members. Capture records zero leaf-path visits and
38.78 ms across its callbacks. The diagnostic ends at the B4 handoff
and does not pass the time gate.
[Live archive volume, timing, and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-inline-post-c5-stirling-live-20261214/README.md)

`5854f87b0` extends dormant membership capture to all native producer
ports from B4. It retains admitted D targets at their producer ports,
including target-only owners. It carries each frozen generation into
the next run. The native tests cover offers hidden by actor cover,
displaced publications, an F5 owner with no surviving outgoing data,
and distinct scoped exits. All 26 focused tests pass. The archive
stores membership. Exact contributor links and certified historical
reads still need a native implementation.
[Native tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-full-d-archive-20261214/focused-native.log)

With PJ/PR/K8 active, the Stirling-PDF archive records 18,888 offers
and 6,309 publications at 869 B4 summary ports. B4 retains 6,030
directory slots, including 304 target premises. After F5 the archive
has 9,136 slots across both runs. B4 takes 19.16 s / 9.38 GiB against
18.65 s / 9.51 GiB pinned. F5 takes 3.96 s / 9.39 GiB against
3.45 s / 9.52 GiB. Both launches count 33 findings at F5. The native
handoff totals differ by one row in B4 and F5. The archive diagnostic
stops after the F5 handoff, before final fingerprints or convergence.
[All completed timings, RSS, and capture volumes](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-full-d-archive-20261214/README.md)

#### Parent support before C5 result union

In the recorded Stirling-PDF Eml B4 trace, F3 roots `29/0` and `33/0`
supply different entry patterns for the same `arg0.textBody.*` exit.
Both use budget 2. Three actual C5 calls produce four typed results
from both providers. Native result union keeps one copy of each result.
The actor publishes three deltas. The fourth result remains in the
required pre-cover membership.
[Exact F3 projection and B4 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-c5-provider-links-20261214/archived-witness.txt)

`634cb1d27` replays Conductor `getHistory` at block 11, entry 392 with
the same 20 frozen permissions in both policy arms. It matches 41 C5
calls, 25 actor offers, and 24 ordered publications and CURRENT
replies. At exit 172, rows 12 and 13 with budgets 1 and 2 contribute
one deduplicated offer. Native FLOW admission covers the whole offer
with an earlier committed root. The receipt keeps both contributors,
the actual cover operand, and the empty publication delta. It uses
142 receipt slots and 26 PD5 lookups, with zero additional instrumented
row, field or leaf visits. The replay covers the local FLOW group.
Raw F3 ancestry and live archival of these receipts remain open.
[Native C5 and producer transaction replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-c5-transaction-20261215/README.md)

Stirling-PDF Eml replay `cefd09246` joins the same launch's F3 handoff
and B4 FLOW transactions. It restores all 18 active pairs in order and six
PD5 entries. It matches 27 C5 calls, 13 offers, and nine deltas. Both
selected offers link to the exact F3 handoff roots 29 and 33. The
later WO offer at event 29707 has an empty publication delta. Its
native cover includes the RW coordinate published at event 27664.
Provider lookup uses eight member visits, four trie child probes,
and zero leaf walks. The same replay retains both contributors and
the covered child. The F3 evidence starts after lane normalization.
[Same-launch source and cover replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-source-transaction-20261215/README.md)

`cce2aa621` records the native FLOW C5 occurrence, output rank, observed
parent factors, cover operands, and publication delta at a selected
physical port. A focused B4 actor test records three D transactions.
It publishes one and keeps both fully covered occurrences across an
empty F5 handoff. The active handoff matches the control. Eight tests
pass in each of the exact-port, capture-off, and missing-port arms.
Capture costs one receipt per materialized D output at that port,
plus references to its factors and operands. Wider lineage, later
activation of a covered-only offer, and project cost remain open.
[Native fixture and limits](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-flow-receipts-20261215/README.md) ·
[Selected-port results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-flow-receipts-20261215/transaction.xml:9)

`a74c2c5ea` captures the TAINT input, output rank, exact C5
providers and native publication delta at a selected port. In the
Stirling-PDF Eml tape, F3 roots 42 and 5 produce one protected B4
offer at budget 2. Native replay matches five calls, nine offers,
ten provider incidences, and five deltas. Four offers with an empty
delta retain their C5 support through F5. The receipt gives the actual
delta. The identity of the earlier actor cover root remains open.
All 16 focused tests pass with TAINT alone and with FLOW capture.
[Eml tape, reproduction and tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-c5-occurrence-20261215/README.md)

In the protected TAINT replay at `ddec64107`, native merge adds each
of the four offered-only descendants. C2T then restores the prior
root. The receipts keep the earlier geometry and exact C5 parents.
Both arms give five ordered publication deltas and equal handoffs.
The nine RW offers retain ten provider incidences. Seventeen tests
pass. The tape has no RO or WO offers.
[TAINT cover replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-taint-actor-cover-20261215/README.md)

`b0f1329ac` combines selected FLOW, TAINT, and target-control receipts
in the same archive with scoped C5 spans and the native cover bases.
All 41 focused tests pass. The tests keep exact contributing roots
for deduplicated and covered offers and carry the receipts through
an empty active handoff. The combined revision has no project data.
[Integrated receipt tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-full-receipts-20261215/README.md)

`e55dee253` traces the native g4 budget-4 F5 child to the same retained
H4 root and its B4 publication receipt. The B4 receipt has budget 1
and resolves to the exact F3 writer source. The authorized lease
uses one F5 start and restores the depth-4 D child and native order.
Six focused tests pass per arm. The fixture supplies the H4 rank of a
published source. An offered-only branch still needs a native witness
and exact authorization.
[Producer and consumer receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-g4-flow-transaction-20261215/README.md)

`bf16901a5` combines the guarded native leases and the packed KEEP
policy on one revision. The g4 lease matches full input at 338 steps
and 398 deltas. The older opposite F3 lease restores g10 at F7. The
same-direction control matches the residual arm. With KEEP active,
g10 uses complete current service and the historical lease stays dormant.
The F5 archive has one summary port at the selected writer and zero
compatible ROOT FLOW entries for the prospective B6 key. The 24 checks
cover separate native fixtures. Project-scale interaction remains open.
[Combined native results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-composed-history-lease-20261215/README.md)

`62b6539f0` records the selected producer and projection slot at native
handoff. It links each C5 packet to its accepted pairs before result
union. The prepared-plan test keeps two providers in one program and
excludes a row from another port. The unequal-budget test keeps the
budget-3 and budget-4 children with their own providers. All 26 focused
tests pass.

The live Eml B4 diagnostic records 64 child occurrences and 57 distinct
receipts. Six receipts have two paired permissions. Both F3 sources
are present for the abstract equal-exit case. The live owner uses
reference C5. B4 completes in 19.65 s / 9.52 GiB against 19.16 s /
9.38 GiB with the archive alone. Both have 6,107 outgoing rows and 29
findings. The diagnostic stops after B4. This verifies selected DATA
admission support for the observed owner. Compact storage, transfer
ancestry, cover receipts, and historical activation remain open.
[Live samples, timings, tests, and limits](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-c5-provider-links-20261214/README.md)

`d4f874de2` indexes selected source roots by physical port and projected
premise. It resolves a provider at the exact requested path in the
source trie. The Eml archive check has 16 provider incidences behind
two equal seven-program sets. A provider rectangle adds two false
incidences. A native test retains 262,144 result paths through one
source root. The live Eml run resolves all 57 distinct receipts, as in
the scalar-link run. Both keep 35 outgoing Eml edges. A same-runtime
archive-only control takes 19.77 s / 9.47 GiB in B4, against 18.36 s /
9.35 GiB with Eml provider factors. The whole-project row totals first
differ in B2, before provider capture.

The separate product launch gives `getNestedProperty` nine source roots
for 468 logical pairs, with zero scalar pair rows at B4 handoff. Its
live F5 has no C5 calls at that owner. The 52-by-9 native replay in
`40744d3a0` matches the scalar and product receipts for direct and
prepared C5. The product launch takes 18.89 s / 9.58 GiB at B4 and
4.46 s / 9.60 GiB at F5. Both exceed the prior product launch. These
diagnostics give no whole-project KEEP gate or historical read result.
[Factorization, native tests, and timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-c5-provider-factors-20261214/README.md)

The live shadow launches keep PJ/PR/K8 active. Each cell gives driver
seconds / launch peak GiB.

| Project | Pinned PJ/PR/K8 | Raw archive | Packed archive | Packed result |
| --- | ---: | ---: | ---: | --- |
| OWASP | 173.66 / 9.57 | 176.44 / 9.53 | 189.23 / 9.59 | F7, 2,633 confirmed |
| Conductor | 1,039.72 / 10.10 | 1,038.69 / 9.99 | 1,038.94 / 10.27 | B6 timeout, 7 confirmed |
| Stirling-PDF | 748.12 / 9.64 | 1,052.99 / 9.91 | 747.59 / 9.85 | F11 limit, 33 confirmed and 3 provisional |

All packed fingerprints match the pinned PJ/PR/K8 results. Stirling-PDF
completes F7 in 6 s. The raw launch timed out there. One launch per
archive gives no causal result for this timing difference. Conductor
B4 keeps 16,325 positions and packs 19,253 canonical FLOW nodes into
559 in 33 ms. Its B4 RSS peak occurs before packing. The packed archive
fails the pinned peak-RSS gate on all three launches.
[Per-run timings, RSS, and packing volumes](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-actor-history-20261214/packed-history-comparison.md) ·
[Conductor RSS timeline](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-actor-history-20261214/conductor-rss-timeline.txt)

The Conductor and Stirling-PDF finding deficits follow B4 capability
rejection. Their partial reports contain the F3 findings. In native
`g10`, late no-PJ misses one finding and ends at F7. One B6 request
from retained opposite F3 demand restores the finding with the same
DATA pair counts and F7 end. General authorization, earlier actor
cover and the full KEEP project gate remain open.
[Late-off result](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/native-dormant-activation/tests/results/TEST-org.opentaint.dataflow.bidi.WordChunkGapSearchTest.xml:153) ·
[One request from F3](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/native-dormant-activation/tests/results/TEST-org.opentaint.dataflow.bidi.WordChunkGapSearchTest.xml:289) ·
[Activated result](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/native-dormant-activation/tests/results/TEST-org.opentaint.dataflow.bidi.WordChunkGapSearchTest.xml:347)

`4a4f7829a` uses the retained F3 root in the current archive branch.
The nominated B6 offer has no active C2 or C5 support and gives no
saved reply. A local lease gives one native start, one C5 query, and
one NORMAL publication. B6 work changes from 34 steps and 36 deltas
to 46 steps and 55 deltas. The ordered typed input and seeds match
through B6. F7 gets one fresh root `Target → ZERO` and one fresh source
seed. The NORMAL record persists and confirms `word observer` at F7.
The same-direction B4 nomination gives the exact late-off result.

In the ranked KEEP control, both arms confirm at F7 and end at F9.
The nomination issues zero leases. Both arms have equal ordered
typed inputs, seeds, and native step and delta counts. This experiment
uses the one nominated native g10 offer. Automatic authorization and
the project gates remain open.
[Native lease and current-service control](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-historical-lease-20261214/README.md)

The automatic F3 trial `977a06861` uses the native offer in g10. In
B6 it finds one unresolved match and checks two current keys with
zero posting visits. The callee claims one key, makes one C5 query,
and publishes one NORMAL delta. Work, typed inputs, and 156 ordered
probe events match the nominated lease. The finding returns in F7.
Keeping only the B4 same-direction source
gives the exact residual run. With complete current KEEP service the
trial makes no history query or lease. The saved-service g10 trace
shows that zero C2 alone is insufficient.
[Native automatic and control results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-automatic-singleton-20261214/README.md) ·
[Native saved-service trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/native-k-service/README.md:24)

With automatic selection enabled, OWASP matches all 2,633 confirmed
fingerprints and ends at F7. It takes 192.09 driver seconds and peaks
at 9.49 GiB RSS, against 173.66 s and 9.57 GiB for pinned PJ/PR/K8.
B6 and F7 inspect 433 and 55 offers and make zero older lookups or
leases. The launch fails the total driver time gate. It gives no
isolated timing result for executing a historical request.
[Per-iteration timings, RSS, and report equality](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-automatic-singleton-20261214/project-OWASP/tables.md)

The project archive gives no equivalent unserved request. Conductor
has three F3 paths absent from the covered F5 handoff at child `2/98`.
A separate B6 trace shows 24 saved replies on those paths. Seven
Stirling runs show 14 empty scoped F7 C2 probes and zero matches to
an older-only entry at the measured scope. These traces give no cost
or coverage result for automatic historical use on a project.
[Conductor F3 paths](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/msgate/conductor-U-d/handoff-run3.txt:17581) ·
[Conductor B6 replies](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/covered-opposite-six-20261214/b6-covered-scope.txt:105) ·
[Stirling F7 probes](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/stirling/launches/d01/analyzer.log:238078)

The integrated Stirling revision `a07b959e6` also passes all three
reduced g10 tests. One separate Stirling F7 trace finds an older B4
opposite-direction occurrence with an empty publication delta and
three linked F3 providers. The F3 providers give lineage. The trace
leaves the older B4 permission and its ordered position at the F7
request unverified.
[Integrated g10 tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-shared-root-history-regression-20261216/xml/TEST-org.opentaint.dataflow.bidi.WordChunkGapSearchTest.xml) · [F7 and B4 lineage](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-shadow-recorder-fixed/receipts.log:423)

#### Retained C5 permission on an active start

`ddec21208` detaches one actual selected B4 row in native g4. All
three F5 arms start the same ordinary key once. The residual drops the
depth-4 D child. A request-local lease restores the retained budget 4
before the start runs. It matches the full native ordered events,
outputs, H5 and seeds. Full, residual, and restored F5 steps/deltas are
338/398, 278/328, and 338/398. The restored arm confirms at F11 and
reaches the native run limit at F101. The three prior g10 lease and
current-service tests also pass.
[Native g4 replay and regressions](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-c5-lease-20261214/README.md)

`fc47b82a0` recovers the budget-4 row from the retained B4 selection
at the live F5 call. The fixture supplies the authorized rank. The
lease reconstructs both typed permissions and checks the ordered
residual before the ordinary start. It uses one start and four C5
queries, matches all full-input results, and retains the NORMAL
record in F6. This trial uses one uniform ROOT DATA fiber. The three
archive custody tests pass in both policy arms, and three g10 tests pass.
[Tree lookup and native comparisons](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-tree-mixed-lease-20261215/README.md)

`8aab36e06` carries g4's two selected B4 permissions as one compact
entry with uniform RO PD5 and two ordered exits. The native driver
test verifies zero explicit pair rows for the writer and budgets 3
and 4 in F5. The compact replay matches the full F5 execution and
handoff. Both driver arms confirm in F11 and end at F101. All 476
recorded demand and fact summaries match in order after removing
timing and heap gauges.
[Native F5 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-indexed-b4-fiber-20261215/g4-replay.log) ·
[Driver comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-indexed-b4-fiber-20261215/g4-native-comparison.txt) ·
[Native driver assertion](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-indexed-b4-fiber-20261215/g4-native-check/TEST-org.opentaint.dataflow.bidi.WordChunkGapSearchTest.xml)

Stirling-PDF B4 with PJ off completes in 18.48 s / 8.67 GiB and
records 29 findings. The shadow selects zero whole-owner products
and stops after B4 handoff.
In the archived no-PJ trace, `getNestedProperty` has ten raw roots
for nine distinct exits. The bare exit has separate 49-path RW and
3-path RO packets. Their projected paths are disjoint, and their
union matches the 52 paths of each of the other eight exits. Native
projection gives uniform RW PD5. The shape has 468 projected pairs.
A single shared entry order changes 48 of the bare exit's 52 ranks.
The earlier split-header seal preserves these ranks and matches 240
ordered C2 and 1,872 ordered C5 queries at F5.
[B4 shadow](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-indexed-b4-fiber-20261215/native-Stirling-PDF/Stirling-PDF/bidi/analyzer.log:790) ·
[Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-indexed-b4-fiber-20261215/Stirling-PDF-timing.md) ·
[Projected path census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-indexed-b4-fiber-20261215/late-no-pj-projected-product.txt) ·
[Native split-header seal](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/late-actual-b4/README.md)

`aab7c525b` gives the current product the native fragment order. It
keeps both raw roots and shares their projected entry language with
the other exits. The 468-row replay matches every typed row and
ordinal, C2 order, and direct and prepared C5 results with provider
support. Construction has zero projected rows and zero leaf path
visits. A collision test also checks the changed native C2 order when
the first exit is split. All 17 focused tests pass.
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fragmented-handoff-20261215/final-fragment-tests.log)

The live late-no-PJ pair selects `getNestedProperty` in B4. It keeps
ten raw roots and 468 logical pairs with zero scalar pair rows. Both
arms end the diagnostic after F5 handoff with 33 findings. Whole-project
demand counts differ from F3, before product selection. Neither F5
frontier lists the owner as analyzed. The diagnostic has no final SARIF.
The separate shadow compares all 468 compact rows in order against
its own native B4 handoff and reports an exact match.

| Iteration, seconds / GiB | Scalar | Compact |
| --- | ---: | ---: |
| B4 | 19.00 / 9.21 | 19.38 / 9.36 |
| F5 | 3.49 / 9.22 | 3.70 / 9.37 |

[Paired launch and archive counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fragmented-handoff-20261215/comparison.md) ·
[Live selected product](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fragmented-handoff-20261215/active/Stirling-PDF/bidi/analyzer.log:793) ·
[Same-run row comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fragmented-handoff-20261215/shadow/Stirling-PDF/bidi/analyzer.log:794)

In native Conductor B4 replay `e7e7842d2`, a borrowed view for one
key at exit `172` restores one F3 permission at its original rank.
The three arms start the same three keys and make 41 C5 queries.
Removing the permission reduces ordered C5 outputs from 25 to 24 and
CURRENT callbacks from 24 to 23. The view restores both and leaves
the other exits on the resident index. Both policy arms pass. This
uses a captured detachment. Live historical authorization stays open.
[Conductor one-row replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-row12-20261215/README.md)

### B6 reads at the covered Conductor ports

B6 reaches block 2, entry 98, after F5 covers the three recorded
DEMAND roots. Four original caller premises each offer a protected
MAY point twice. For each offer native saved NORMAL replay gives the
exact DEMAND point at exits 9, 29 and 55. Each exit accepts four
fresh points and rejects four duplicates. The first offer is at target
11. These replies give no evidence of an unresolved caller result.
The trace records 4,096 of 193,244 events for this method. The launch
ends at the B6 timeout with the same seven confirmed fingerprints.
[Live first offer and replies](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/covered-opposite-six-20261214/conductor-trace/conductor/bidi/analyzer.log:1205) ·
[Counts by port](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/covered-opposite-six-20261214/b6-covered-scope.txt) ·
[Trace limit and report](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/covered-opposite-six-20261214/conductor-trace/conductor/bidi/analyzer.log:5192)

The archived unfiltered run analyzes this exact premise in B6 and
emits the same point at all three physical exits. Its F7 report has
the same seven fingerprints as the archived cover run. The two
archives use different revisions. The live trace gives the covered
arm's saved replies. It leaves full service and later activation open.
[Unfiltered B6 rows](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/mcdiag/conductor-native-d/store-run6.txt:44243) ·
[Covered run reports](/drive-testcomp/opentaint-go-rules/cycle-stall-20261126/msgate/conductor-U-d/summary.json)

The reduced native test restores the three permissions from F5
roots. C2 gives one ordinary start with PJ disabled. C5 gives one
DEMAND row per exit. Removing one permission leaves C2 equal and
removes its C5 row. The three saved replies equal the three current
caller packets in the test. The complete request must retain each
physical exit even when several exits share one start.
[Scoped fiber test](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/covered-opposite-six-20261214/TEST-org.opentaint.dataflow.bidi.CoveredScopedDemandFiberTest.xml)

## Native scoped oracle

`dededa1a5` traces the same Conductor request with native PJ/PR/K8.
It captures all 2,240 events through the B4 handoff with zero drops.
The request follows feedback route 392 from instruction 52 to 364.
The original `var(36).[Iterable#Element].*` offer receives four demand
results from saved opposite-direction records before the new starts
enter the loop. The current link matches zero of 92 fresh candidates.
[Native trace and counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/decoded.md)

| Field of `ChatMessage` | C5 queries | NORMAL publications | DEMAND publications | F5 demand rows |
| --- | ---: | ---: | ---: | ---: |
| `toolCalls` | 119 | 0 | 36 | 28 |
| `role` | 23 | 20 | 0 | 0 |
| `message` | 107 | 8 | 16 | 8 |
| `media` | 27 | 0 | 8 | 8 |

Each of the four physical exits has the same 22 ordered publications
and the same 11 selected FLOW rows from these starts. The handoff can
represent this relation as `exits × rows` for this trace. The replay
also reproduces the original event order. The body published fresh
NORMAL deltas and the handoff selected 44 FLOW rows.
The four immediate results alone cannot certify complete service.
The trace covers the scoped actor and its ports. The operations in its
descendant actors remain unmeasured. [Full handoff evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/decoded.md)

## Native descendant trace

`9b571f4af` follows the four `getHistory` starts through native child
admissions. B4 completes and advances to F5. All 2,392 boundary
events are present. The 56 rendered handoff rows match the first
oracle as a multiset. The descendant trace contains 28,672 of 48,679
attempted events. Its counts describe this prefix.
[Trace counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/history-descendants-conductor-20261214/oracle-summary.txt) ·
[Handoff comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/history-descendants-conductor-20261214/oracle-handoff-comparison.txt)

| Observed operation | Count |
| --- | ---: |
| Work pops across eight scopes | 1,028 |
| Statement and call-stage operation results | 2,527 |
| Call offers across 27 callees | 556 |
| CURRENT call returns | 7 |
| Saved opposite call returns, including leaf views | 678 |
| Child seed offers with fresh / owned keys | 20 / 18 |

At block 6, entry 219, instruction 92, `TaskModel#getTaskType`
receives the same FLOW DEMAND input from the `message` and `media`
origins. The same saved opposite view returns the same WO packet.
Each return must keep its caller premise and native rank. The prefix
also records an actual CALL cut from RW to WO. Full descendant order
and transfer coverage remain open.
[Exact descendant events](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-descendants-20261214/descendant-prefix.txt) ·
[Route and cut evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/history-descendants-conductor-20261214/oracle-focus.txt)

At entry `6/219`, the `media` return reuses `var66.$` at rank 0
and admits a new field origin at rank 1. Its early saved delivery
gives zero parent C5 rows. A later CURRENT delivery gives a fresh
DEMAND publication at `5/392`. Entry `6/223` has independent
ownership of the rank-0 key. The family actor must keep the entry
and original recipient for each delivery.
[Actual media admission](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/history-descendants-conductor-20261214/conductor/bidi/oracle-history.jsonl:28665) ·
[Parent publication](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/history-descendants-conductor-20261214/conductor/bidi/oracle-history.jsonl:29650)

At child `11/392`, `role` gets zero C2 starts and eight saved replies.
It needs a recipient for saved service. `9cd7e093e` applies the native
saved NORMAL view to one relative FLOW packet. The replay matches all
28 recorded replies from 10 typed views, in order for each of the four
origins. Six views reuse the full suffix graph. Four select one origin.
The test covers the saved operation. Live recipient routing still needs
a native check.
[Child boundary](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/scoped-relative-saved-20261214/next-conductor-boundary.txt) ·
[Native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/scoped-relative-saved-20261214/native-replay-results/TEST-org.opentaint.dataflow.bidi.ConductorScopedSavedFlowReplayTest.xml)

Live diagnostic `5295e2b76` captures the frozen F3 authority at the B4
offer to `11/392`. It has five C2 entries, including two concrete-mark
entries, and 20 ordered C5 rows. Six typed rows repeat across exits 165
and 172, with two extra rows at 172. Three repeat across exits 219 and
223. The reconstruction matches all 20 rows and budgets in order. The
physical and borrowed control indexes are empty at this scope. The
diagnostic ends after the completed B4 handoff.
[Frozen authority and native outcomes](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-20261214/joined.json) ·
[Ordered factor check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-20261214/ordered-port-factors.txt)

`640feaa25` rebuilds that authority in the native demand store. Both
policies match the four C2 offers, all three raw and NZ1 start keys,
and the 41 ordered C5 results with 25 output rows. Late KEEP disables
PJ and issues zero family requests at child `11/392`. The concrete
static test includes four physical exits and the empty exit 154.
[Native C2 and C5 replay for both policies](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-20261214/replay-late.md)

`5fc813261` removes eight of the captured F3 rows at physical exit 172.
The five C2 entries, three starts, and 41 C5 calls stay equal. Full,
residual, and request-local composition give 25/17/25 ordered C5 rows
and 24/17/24 native CURRENT callbacks. Both policy arms pass. The test
replays the captured C5 queries and CURRENT callbacks. Live CFG work,
saved replay, reports, and project time and RSS remain open for this rule.
[Conductor scoped composition](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-scope11-port172-20261214/README.md)

`be61d08ec` reads the live saved NORMAL index in one family query for
the four origins. It scans 12 output positions, skips two concrete
positions and returns 10 packets. The shadow matches all 28 native
reply occurrences in order for each origin. The native run supplies
the four outer starts and all deliveries.
[Live saved read](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-local-read-20261214/saved-flow-comparison.txt)

`9ebf6eaa0` uses the shared read in the native delivery path. Each
actual offer gives the selected replies to native completion before
C2. The completed B4 diagnostic matches the three raw and NZ1 keys,
25 C5 rows, 24 publications, and 49 routed data packets. It skips
the per-offer saved data scan at all four offers. This run still uses
native outer starts and scalar completion. It ends after B4.
[Live delivery comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-local-delivery-20261214/delivery-comparison.txt)

`fd78ef77e` uses two family requests at the parent scope `5/392` in
Conductor B4. The first takes four FLOW origins. The later request
reuses those four keys and takes three concrete origins. Neither
request adds a scalar start at `5/392`. Seven scalar recipients remain
at the native child boundary. The completed diagnostic with PJ/PR/K8
active elsewhere matches all 56 typed handoff rows and all 12 data
replies to the parent. The ordered F3 and B4 traces factor into four
ports with seven and fourteen typed payloads, respectively. These
products are measured in the trace.
[Native counts and equality checks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-parent-route-20261214/parent-comparison.txt) ·
[Ordered products](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-parent-route-20261214/port-products.txt)

With KEEP active from B4, the same revision enters the FLOW family
at `5/392`. B4 then rejects two unresolved FLOW origins at
`ParametersUtils#replace`, link `0/-1 → 2/40`, target 36. It retains
the five confirmed F3 findings. B4 ends before handoff. The two pinned
controls have seven findings. Time and RSS at the rejection measure
partial work.
[Per-run timings, RSS, and findings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-parent-route-20261214/integrated-keep/tables.md) ·
[Exact unresolved request](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-family-parent-route-20261214/integrated-keep/conductor/bidi/scoped-evidence.log) ·
[Scoped loop trigger and native comparator](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-scoped-trigger-20261214/README.md)

The scalar diagnostic at `3d1087b01` reaches the same physical
feedback route. The leaf has 384 DATA permissions at exits 7 and 40.
It gives one ordinary rank and 18 requests, 16 of which are owned.
The two fresh origins are `HttpHeaders#headerValue` and
`Bindings#entries` in that order. A separate `getDynamicTasksSimple`
offer at `2/93`, target 81, has three requests under one FLOW prefix.
It rejects before the queued `replace` body work. B4 fails in 1.77 s
with the five F3 findings. The trace gives admission, authority, and
the feedback route. The paired body and C5 results remain open.
[Live offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-oracle-20261215/integrated-scalar/conductor/bidi/analyzer.log:1545) ·
[Next request](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-oracle-20261215/integrated-scalar/conductor/bidi/console.log:4333) ·
[Next rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-oracle-20261215/integrated-scalar/conductor/bidi/analyzer.log:3459)

Replay `66b2199cb` uses the 384 captured permissions, the two selected
origins and 39 observed packets from the same link. The packets came
from other service. At the two exits, 118 shared slices reproduce all
220 scalar packets in native order. Setup reads 62 index postings.
The shared query evaluates 270 programs and applies 103 cuts. The
scalar queries attempt 1,298 pairs and apply 340 cuts. This measures
the C5 operation per actual packet and exit. It leaves paired body
execution and project cost open.
[Native C5 replay and counters](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-c5-replay-20261215/README.md)

The local Conductor diagnostic `d3cf0edc7` completes native late-no-PJ
B4 in 209.95 s at 9.48 GiB and stops at the barrier. With global KEEP
off, the same offer has 18 requests, 15 owned and three unresolved.
The third is `var(3).MapValue.Element.*`. The guard requires the
earlier two-origin set, so it leaves native admission in place. The
trace records zero selected starts or C5 results and drops zero events.
This establishes the three-origin request in this run. Final report
fingerprints and KEEP cost still need project measurements.
[Exact request and stop](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-local-oracle-20261215/README.md)

`2700b45b4` admits the three exact scalar comparison keys. All three
route to `result.put` at statement 35. The recorded first calls for
`Bindings.entries` and `HttpHeaders.headerValue` each execute 11
ordered transfers, give five point candidates, and publish three
fresh deltas. The capped prefix has entry delivery for all three
origins and body work for two. It contains 408 selected C5 queries at exits 7 and 40.
They give 612 packets. Of 296 distinct pairs of exit and raw packet,
104 occur for both selected origins. The diagnostic completes B4 in
229.11 s / 9.74 GiB and stops at the barrier.
[Native order, C5 fixture, and timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-three-origin-20261215/README.md)

Replay `27ef81659` runs the reached `result.put` plan over both
origins. It matches all five ordered outputs and three fresh deltas
per origin with 11 shared moves versus 22 scalar moves. Replay
`6bf3feadb` matches all 612 observed C5 outputs in order and keeps
586 DEMAND permission incidences in 425 support records. It evaluates
1,518 output programs versus 2,083 scalar pair attempts. These are
local transfer and query counts. Native scheduling across origins
and full KEEP execution remain open.
[Native call replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-first-call-20261215/README.md) ·
[Native C5 body replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-lineage-20261215/README.md)

`8d1fd2843` carries the two origins through one shared point cut and
the observed path-preserving moves. It reproduces both origins' native
C5 rows at exits 7 and 40. The cut visits 12 limit nodes versus 22
scalar limit nodes. All 17 focused tests pass on the combined revision.
[Composed point cut and C5 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-composed-components-20261215/README.md)

#### First call at its native pop

Two Conductor diagnostics at `f53e5fe55` complete the B4 handoff.
Both admit three exact origins. The first call gives five ordered
outputs and three fresh deltas for each single-field origin. The
`MapValue.Iterator.Element` origin gives six outputs and four deltas.
Its extra output is `var(30).Iterator.Element.*` at rank 2.

The selected origin order differs between launches. Each launch
pops its tagged inputs in its own native LIFO order. All 16 typed
output occurrences and ten fresh deltas match by origin. The
authority preamble and downstream trace differ. Both recordings
reach their cap. The shared arm rejects the plan and falls back
for all three calls. Both arms execute 35 accepted scalar edge
operations. B4 takes 218.23 s / 9.49 GiB in scalar mode and
227.35 s / 9.80 GiB in fallback mode. These launches measure the
diagnostic through B4 and stop before final reports.
[Typed comparisons](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-live-first-call-20261215/paired-compare.txt) ·
[Scalar iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-live-first-call-20261215/scalar-tables.md) ·
[Fallback iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-live-first-call-20261215/shared-tables.md)

Replay `de90f1422` includes the third origin. Its 13 shared moves
produce six ordered slices and all 16 native output occurrences.
Only the depth-two origin belongs to the extra rank-2 slice. Native
scalar execution in this replay attempts 37 edges. The replay
also matches the ten fresh point deltas in native order.
[Three-origin native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-three-origin-first-call-replay-20261215/focused-replay.log)

The checked live arm at `221ab7d94` evaluates the actual reached plan
once with 14 shared moves. It reuses the result for the other two
native pops. At each pop the native scalar walk gives the same typed
output vector and identity flags before point admission. Validation
records 35 accepted scalar edge operations. The checked arm keeps
the three native scalar starts and uses the native publication path.
It completes B4 in 224.28 s / 9.78 GiB and stops at the barrier.
The recorded first-call lanes and ten fresh point deltas match the
earlier scalar launch. The authority and downstream streams differ,
and both traces reach the recorder cap. The timing includes scalar
validation. This diagnostic covers one call.
[Checked trace comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-live-first-call-20261215/checked-comparison.txt) ·
[Checked iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-live-first-call-20261215/checked-tables.md)

#### Compact entry at native ranks

Conductor `4fcee4828` uses the scoped C2 graph at the actual B4
offer. It checks 59 resident admissions. Subtracting owned paths
leaves three of the 18 requests. One cursor supplies the three
missing origins at native ranks. The one ordinary start follows
native admission. The graph owns its exact region before the first
pop and suppresses 29 duplicate start offers. It evaluates 14 shared
moves and performs zero scalar validation operations. Native
continuations bind a raw premise when each rank reaches the call.

The recorded first calls match all 16 ordered output packets, ten
fresh point deltas, and their C5 lanes. Both launches pop the same
typed origins in the same order, 290 actor steps apart. Their source
C2 snapshots have 64 and 63 entries. Return and CURRENT streams
differ beyond the first-call comparison. Both recordings reach the cap.
The tested scope uses native scalar continuations after the first call.
[Typed B4 comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-packed-start-20261215/b4-snapshot/packed-comparison.txt) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-packed-start-20261215/focused-r2.log)

The launch matches both pinned controls' seven fingerprints and B6
timeout. B4 takes 236.52 s / 9.83 GiB. F5 takes 38.98 s / 9.80 GiB.
Driver time and launch peak RSS are 1,037.99 s / 9.96 GiB, against
1,039.72 s / 10.10 GiB for PJ/PR/K8. Both reach the same analysis
deadline. Harness wall time is 50.33 s higher. The arm disables late
PJ/PR across the project and packs one scoped entry.
[Per-iteration timings, RSS, end and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-packed-start-20261215/packed-tables.md)

Native loop output restriction appears in 66.4%, 68.8%, and 62.1%
of B6 Bidi execution sample stacks for CURRENT, PJ/PR/K8, and the
packed launch. The sampled frame is `LoopOutputRestriction.restrictScalar`.
[CURRENT profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-packed-start-20261215/current-b6-profile.txt) ·
[PJ/PR/K8 profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-packed-start-20261215/pj-b6-profile.txt) ·
[Packed profile](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-packed-start-20261215/packed-b6-profile.txt)

`4ea605390` composes the packed entry, B4 archive and selected
DATA C5 provider capture. Twenty focused tests pass on that revision.
They cover native cursor order, scoped C2, covered and target-only
retention, and one selected F3 provider receipt in B4.
[Combined focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-20261215/focused.log)

`ed23663d3` skips scalar key creation for later native C2 offers
already owned by the packed region. The native collector test reduces
key requests from two to zero for a wholly owned offer, and from four
to two for a mixed offer. Both offers keep their native admission.
The mixed offer keeps its unowned STAR start and EXACT companion in
native order. The borrowed ZERO control also matches.
[Native admission tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-ordinary-20261215/README.md)

Combined revision `e39271c19` adds this filter and checks exact
actor ownership at reservation. With late PJ/PR disabled and
archive capture active, 21 tests pass and four KEEP-specific cases
skip. With KEEP active, 24 pass and the late-no-PJ filter case skips.
Both runs record the selected F3 provider receipt in B4.
[Late-no-PJ and archive tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-20261215/integrated-late-no-pj.log) ·
[KEEP tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-20261215/integrated-keep.log)

`33ce97678` enables the guarded packed entry in the scoped KEEP policy.
The native fixture reuses three owned packed starts and keeps the separate
EXACT companion. Fourteen late-no-PJ tests and 15 KEEP tests pass.
[Focused results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-active-policy-20261215/README.md)

The pinned Conductor launch at `43c20e209` uses the scoped KEEP policy
with the packed entry. The B4 `replace` offer has 18 requests, two
unresolved origins, and one ordinary start. Reservation takes 13 shared
moves. The next three ordinary offers reuse four packed keys. Before
the packed first call, `getDynamicTasksSimple` rejects three unresolved
STAR requests under `arg(1).MapValue` at block 2, entry 93, target 81.
B4 takes 1.42 s and peaks at 9.36 GiB up to rejection. The partial report
has five confirmed fingerprints. Both controls have seven.
[Per-run timings, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-active-policy-20261215/live-conductor/tables.md) ·
[Packed reservation and next refusal](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-active-policy-20261215/live-conductor/gate.md)

`66ac26625` adds a read-only probe at the `getDynamicTasksSimple` offer.
It records the typed frozen C2 and C5 authority and the native ranks
and ownership of the requests. The reduced fixture gives the same four
callbacks and three unresolved requests with observation on or off.
Nineteen focused tests pass and one late-no-PJ case skips.
[Native ForkJoin probe and launcher](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-scope-trace-20261215/README.md)

The pinned capture reaches the same leaf offer and emits all 527
frames. One ordinary key precedes three unresolved STAR keys. Their
suffixes are `MapValue`, `WorkflowTask.inputParameters`, and
`WorkflowTask.subWorkflowParam` in that native order. The frozen scope
has 138 C2 entries and 376 paired C5 rows, 180 at exit 59 and 196 at
exit 93. The borrowed control scope is empty. B4 rejects at the same
offer after 1.20 s / 9.57 GiB and returns the same five confirmed
fingerprints. This run captures the input for a body replay.
[Typed scope and native ranks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-scope-trace-20261215/native-active/scope-summary.json) ·
[Iteration time, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-scope-trace-20261215/native-active/tables.md)

`3ca6f458f` restores the full typed scope and the native C2 order.
At each exit, the ordinary key and the three unresolved keys have
2, 5, 5, and 3 compatible C5 rows, respectively. Their complete fibers
require different origin support. On eight packets, a test-only
correlated query matches all 58 ordered native C5 results. It shares
66 applicable scalar row evaluations in ten program evaluations.
The packets include the actual ingress as a negative exit probe and
seven controlled cases. All eight focused tests pass. Body execution
and live result delivery require a separate native check.
[Frozen scope replay and query results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-fiber-replay-20261215/README.md)

`5a2998725` prepares compact C2 for the exact `arg(1).MapValue`
prefix. It keeps the ordinary query native and gets the same three
WO requests in the captured order. Removing an owned key keeps the
other two native ranks. An independent RO prefix still rejects.
Nineteen focused tests pass and one late-no-PJ case skips. The query
has no live call site for this scope.
[Scoped C2 prototype and focused results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-prefix-c2-wo-20261215/README.md)

`b64379394` enables the three native scalar starts at this offer in a
late no-PJ diagnostic. The same 376 C5 rows appear in the same order.
The three C2 birth ranks reverse relative to the refusal capture.
All three starts reach statement 78 from target 81. Two observed pops
enter `getInputParameters`, receive a native opposite reply, and
give zero C2 starts at that call. Their later work offers 116 D and
36 NORMAL packets after C5 at exits 59 and 93. The actor publishes
22 D and 26 NORMAL packets. This is a case where unresolved body service
creates deeper demand even with zero new starts at its first nested call.

The B4 handoff completes in 225.51 s / 9.52 GiB and captures 256,398 D
offer packets, 69,079 D publication packets, and 54,920 archive slots.
The launch stops at the completed handoff. The recorder emits 8,192
frames out of 12,317 attempts. It captures the frontier of the third
origin before the limit. The third body, complete lineage, and packed
delivery remain open.
[Native body, per-iteration timings, and trace limit](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-body-oracle-20261215/README.md) ·
[Ordered body and C5 counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-body-oracle-20261215/native-b4/body-summary.json)

`71b53014b` replays all 138 captured native C5 calls. It matches each
ordered result vector and links the 116 D incidences to 16 projected
F3 row ordinals before result union. It keeps the 48 observed
publication packets separate. Across 64 exact packets, the replay
uses 106 shared output-program evaluations for 220 scalar row-base
evaluations. Three of the 64 packets occur at both observed origins.
Compact C2 preserves the different native orders in both captures.
All ten focused tests pass. This replay covers projected row support.
The original producer roots and live packed delivery remain open.
[Native packet and C2 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-body-c5-replay-20261215/README.md) ·
[Projected contributor counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-body-c5-replay-20261215/counts.json)

`b055c7c05` matches 36 events across the first two native visits at
node 78. The replay uses three shared FLOW moves and one saved-view
application, for six moves and two applications in the scalar trace.
It delivers saved service before the C2 receipt. The third visit is
outside this capture. At node 59, a later call has two ordinary C2
starts before CURRENT returns with NORMAL and D. Seven focused tests
pass. The native actor still owns child offers and replies.
[First-call replay and later call evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-first-call-20261215/README.md)

`bc9790fcb` runs the scoped query at the actual normalized C5 calls
and compares its results with native C5 before publication. The
pinned Conductor B4 run records all 12,301 frames. All three origins
reach both exits. The 188 calls match 198 ordered output packets.
They use 146 restriction-and-cut evaluations for 292 applicable
rows. All 158 D incidences have original provider-group references.
The actor publishes 40 D and 26 NORMAL packets for the three origins.
The largest cache holds two programs and three output packets.

B4 takes 217.73 s / 9.51 GiB through handoff. The scope captures
5,112 FLOW transactions across all its origins. The launch uses
native scalar body starts, differential C5 checking, and provider
observation. It stops after B4. It has no final project report or
isolated production cost result. Twenty-two focused tests pass and
two skip.
[Live C5, time, RSS, and receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-scoped-c5-20261215/README.md) ·
[Complete actor comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-live-scoped-c5-20261215/native-b4/summary.json)

A read of the complete capture reconstructs all 376 ordered C5 rows.
The 336 FLOW rows use four ordered entry lists with 132 entry
positions, six output descriptors, and 12 physical exit and rank
references. Forty concrete rows have a separate exact order. The
reconstruction matches all 188 observed C5 vectors. Each physical
exit still needs its own source groups. This counts the representation
after freeze. Native projection and compactor work still need a gate.
[Ordered authority and native ranks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-ordered-exit-language-20261215/README.md)

`2c15cd2b2` stores the native scoped C5 authority in 14 ordered spans
at two physical ports. The frozen scope holds 670 slots for the same
376 typed rows. The scalar index holds 1,504 row, port and posting
slots. This count excludes C2, PD5, provider roots and JVM overhead.
The builder still materializes scalar rows and grouped triples at seal.
Native replay matches all 188 ordered C5 vectors, their 198 packets,
and all 158 ordered contributor rows. Twenty-nine tests pass and two
skip.
[Frozen storage and native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-authority-spans-20261215/README.md)

`2704f819d` shares the plain alias at the first native call pop.
It projects the FLOW result at the native stage callback. The
reduced actor test uses all three traced inputs and one equal
ordinary input. The scalar arm uses 12 native edges. The packed
arm uses nine native edges and one shared evaluation, with three
projections. Native saved replies, C2 and cuts match in order.
The equal ordinary input uses the native edge. All 15 focused
tests pass. This alias flag has no project measurement.
[Native worklist differential](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-live-prefix-20261215/README.md)

`5e017a176` combines the alias, scoped C5, native handoff cover
bases, and distinct provider selector. All 60 focused tests pass.
The scope includes masked C5 packets, field cuts and covered offers
with two parents.
[Integrated focused results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-receipt-integration-20261215/README.md)

The pinned Conductor launch at `2c15cd2b2` uses these components
and installs the 670-slot C5 index at F3. The B4 actor matches
188 C5 vectors and 198 packets. It retains all 158 scoped D
provider references and delivers one checked packed alias at
three native work pops. All 12,327 selected frames are present.

| Iteration | Seconds / sampled peak GiB | Admitted D offers | Empty publication deltas | D target slots | Cumulative archive slots |
| --- | ---: | ---: | ---: | ---: | ---: |
| B4 | 216.09 / 9.68 | 257,171 | 187,841 | 39 | 71,378 |
| F5 | 36.01 / 9.74 | 184,315 | 123,507 | 6,095 | 124,042 |

F5 carries the B4 generation and the selected F3 roots. The archive
slot count excludes the separate 16,817 F3 demand and support roots.
The engine counts seven findings at F5. The launch stops at that
barrier. It uses native late-no-PJ body starts and differential checks.
Final fingerprints, general family service and production cost remain open.
[All iteration timings, frozen counts and receipt checks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-live-tree-20261215/README.md)

`1003dd556` reserves the three ForkJoin origins at one active KEEP
offer. It uses the frozen scoped rank index and prepares the shared
alias before reservation. A second offer of `var(31).*` reaches the
same scope and target. The ninth outstanding request hits the width
limit before any of the three reserved ranks can pop. The nine
sampled requests include six STAR and three EXACT keys.

B4 takes 1.63 s / 9.33 GiB up to rejection. The partial report has
five of the seven reference fingerprints. The F3 tree seed completes.
The B4 producer generation never seals in this launch. Twenty-two
focused tests pass and one skips.
[Per-run time, RSS, end, and report](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-active-fork-join-20261215/live-conductor/tables.md) ·
[Packed reservation and first rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-active-fork-join-20261215/live-conductor/observation.json)

`9653f54e0` runs the packed entry in the native late-no-PJ control.
All three reserved ranks execute. One alias evaluation gives three
checked projections. Across the three origins, 334 ordered work
inputs, 138 call offers and C2 results, 188 C5 vectors, and 66
publication deltas match the scalar reference. The actor retains
158 C5 provider references. All 11,805 selected frames are present.

At the second offer, the complete `var(31).*` scan gives two STAR,
11 EXACT, then four STAR requests at statement 78. No request is
already owned and ordinary C2 emits zero keys. The scan starts no
analysis. The older frozen authority has the same 17 typed paths at
six bases, with a different traversal order. Use the current native
rank and raw tail when sharing the field geometry.

| Iteration | Seconds / sampled peak GiB | Cumulative archive slots |
| --- | ---: | ---: |
| B4 | 234.50 / 9.58 | 71,660 |
| F5 | 34.56 / 9.69 | 123,038 |

The engine counts seven findings at F5. The diagnostic stops at the
F5 barrier. B4 takes 18.40 s more than the earlier checked scalar
launch. The width probe and differential checks are in the measured
interval. This leaves the isolated production cost gate open.
[Native control timings, width and continuations](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-width-native-20261215/README.md) ·
[Older frozen width and rank census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-width-census-20261215/README.md)

`9ae87fe2d` uses one scoped rank trie for STAR and EXACT raw
terminals. Against the 138-entry frozen reference scope, it matches
all 17 native `var(31)` packets and request ordinals without creating
an initial key. Ownership matches the raw tail. Two correctly typed
owned keys leave 15 requests with their original ordinals. Wrong-tail
admissions leave the requests in the relation. Twenty focused tests pass
and two skip. Whole-body execution for the wide region remains open.
[Native mixed-tail rank tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-typed-scoped-ranks-20261215/README.md)

The scalar reference `ef79661f5` and ranked trial `569163641` execute
the 17 wide origins. In both runs, all first calls use saved opposite
service and emit zero C2 starts. Their continuations still publish 62 N
and 110 D deltas. The ranked trial reserves one region and uses two
checked alias images for 11 EXACT and six STAR premises at the first
call. All 17 premises still pop in reverse order of the native C2 scan.

Both captures complete. They match the typed request and permission
membership, the C2 effects, and the per-origin C5 and publication
occurrences. Native scan order differs across launches. Some C5 and
publication sequences also differ. The ranked trace has six additional
STAR work items at node 52. The trace binds origins at different times
in the two arms. The difference of 5,206 recorded local relation events
cannot measure saved work. Whole-body order and pre-union provider
equality remain open.
[Typed event comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/native-f5/scalar-comparison.json)

| Iteration | Scalar seconds / GiB | Ranked seconds / GiB | Scalar / ranked cumulative archive slots | Findings at handoff |
| --- | ---: | ---: | ---: | ---: |
| B4 | 225.62 / 9.61 | 222.86 / 9.55 | 70,654 / 70,432 | 5 |
| F5 | 35.57 / 9.67 | 37.19 / 9.58 | 121,286 / 121,595 | 7 |

The ranked C5 cursor makes 378 program evaluations for 952 queries and
records 440 D provider receipts at the selected scope. Nineteen focused
tests pass and two skip. Both launches use native late-no-PJ outside the
selected region and stop after F5. The checks still execute scalar alias
and C5 queries. These timings include the recorders and checks.
[Scalar tree and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-body-20261215/native-f5/tree-check.json) ·
[Ranked tree and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/native-f5/tree-check.json) ·
[Cursor counters](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/native-f5/conductor/bidi/console.log:58332)

Active KEEP `569163641` reserves the narrow ForkJoin region. The wide
guard then rejects the live C2 selection. B4 ends at the width limit
after 1.41 s / 9.57 GiB and reports five of the seven reference
fingerprints. The F3 tree seed completes. The B4 generation never seals.
The diagnostic guard covers the recorded late-no-PJ region. The active
run still fails the project gate.
[Active results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/live-active/tables.md) ·
[Wide guard rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/live-active/conductor/bidi/analyzer.log:2373)

The follow-up enables the passive C2 scan. It finds 17 unowned requests
and zero ordinary starts. Their typed request and frozen permission
membership match the ranked control. Active KEEP reserves the wide
region. Another actor reaches a root C5 fiber whose premise base is
outside the prototype's argument/return check. The engine fails before
any ForkJoin rank pops and before the B4 generation seals. This run
ends B4 at 1.59 s / 9.47 GiB with the same five fingerprints. The first
active launch lacks the C2 counts at its width rejection.
[Live C2 selection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/live-active-c2-shadow/width-summary.json) ·
[Typed authority comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/live-active-c2-shadow/authority-comparison.json) ·
[Root fiber failure](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-fork-join-wide-ranked-20261215/live-active-c2-shadow/conductor/bidi/analyzer.log:2823)

`9e223de31` passes 13 focused tests on the captured 16-rank region.
The replay preserves rank order and all 128 ordered C5 queries.
The native launch prepares the 17-rank offer and rejects at
`ScriptEvaluator#getObject`. The tape has no ForkJoin FIFO insertion
or pop receipt. The separate reject has three fresh typed requests
from self-call scope `2/56`, node 43, stage 3. Conductor stops in B4
after 4.69 s / 9.62 GiB with five partial fingerprints. Live use of
the 16-rank rule remains open.
[Focused replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-width-structural-20261216/README.md) · [Live scoped-owner audit](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-width-structural-20261216/live-b4/script-owner-audit.md) · [Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-width-structural-20261216/live-b4/tables.md)

The route observer `28c439983` passes 11 focused tests. Its native
launch reaches a HashMap width rejection first, at 5.01 s / 9.69 GiB
in B4. The three ScriptEvaluator child routes and scoped permissions
remain unobserved on that launch.
[Route observer and tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-script-owner-route-20261216/README.md) · [Live receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-script-owner-route-20261216/live-b4/script-route-receipt.json)

The failure-only observer at `9a943f14d` reserves the 17 wide ranks.
Another offer at the same physical entry uses `var(41).MapValue.*`.
Three unresolved STAR paths extend `MapValue` with `inputParameters`,
`MapValue`, and `subWorkflowParam`. This offer hits the body capability
guard before any packed rank pops. The root premise check does not fail
in this launch. B4 ends at 1.56 s / 9.65 GiB with five fingerprints.
[Typed offer and frozen authority](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/root-c5-observation/var41-authority.json) ·
[Active results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/root-c5-observation/tables.md)

A scoped C5 check at `0541e9bed` reads native contributors in a temporary
query at the same physical port. Compare `(output, budget, paired input,
provider factor)` before the live query seals its receipt. The check
reads the factor identity without expanding its providers. A focused
test rejects a missing contributor when the output stays equal. The
other focused checks verify native output, durable receipts, covered
offers, and target-only owners. All 11 pass.
[Focused results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/support-focused.log)

The live native diagnostic at `8fd31bb7d` passes all 1,140 support checks
at ForkJoin's two physical exits. It records 158 D provider receipts
for `arg(1)` and 440 for `var(31)`. The passive `var(41)` probe finds
statement 78, one ordinary key, and three unresolved requests after that
key. B4 takes 233.56 s / 9.69 GiB and seals 70,073 archive slots. F5
takes 40.55 s / 9.84 GiB, carries the B4 generation, and counts seven
findings. The launch stops at F5. These times include the trace and
shadow C5 reads. The result verifies the selected DATA/FLOW support
relation. Complete tree support and active project validation stay open.
[Live support counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/native-support-f5/conductor/bidi/console.log:57460) ·
[Passive `var(41)` probe](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/native-support-f5/var41.jsonl) ·
[Tree and RSS checks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/native-support-f5/tree-check.json)

### Compact scoped C5 demand history

`f5708ea08` records support before C5 output deduplication and stores the
actual ordered actor delta with each admitted D offer. Each physical
ForkJoin exit at entry `2/93` has the same counts.

| Measure per exit | Exit 59 | Exit 93 |
| --- | ---: | ---: |
| Contributor occurrences / roots | 79 / 75 | 79 / 75 |
| Admitted D offers / disposition roots | 79 / 73 | 79 / 73 |
| Offers with an empty delta | 59 | 59 |
| Missing provider references | 0 | 0 |

All 188 native pre-union support checks pass. The independent replay
matches all 376 ordered permission rows and the typed C5 and publication
sequences within each of six origin and exit lanes. The origin delivery
order differs between launches. The archive adds 296 descriptor slots.
The Map reduction checks two permissions for one output and a wholly
covered offer. The handoff test checks that frozen physical ports stay
distinct. The focused run has 34 passed tests and two skips.
[Live comparison and scope](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/compact-scoped-demand-custody-20261215/verification.json) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/compact-scoped-demand-custody-20261215/focused.log) ·
[Handoff tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/compact-scoped-demand-custody-20261215/handoff-tests.log)

| Iteration | Scoped reference s / GiB | Scoped archive with differential checks s / GiB |
| --- | ---: | ---: |
| F1 | 33.89 / 9.35 | 33.82 / 9.48 |
| B2 | 43.66 / 9.42 | 40.98 / 9.57 |
| F3 | 27.90 / 9.44 | 27.98 / 9.59 |
| B4 | 217.73 / 9.51 | 238.71 / 9.75 |

Both launches stop after the B4 barrier. The trial includes an extra
native C5 support check at each query. The timings leave the archive cost
in isolation and the terminal KEEP findings open.

`fa54f5dab` checks two distinct raw C5 inputs at ForkJoin block `2/93`,
exit `59`. Both belong to packed rank 1 and use the same exact B3
provider. Both admit `var(31).inputContent.[wo]`. The first gives one
native publication. The second gives an empty delta. The B4 archive
keeps two contribution roots and two disposition roots, with zero
missing providers. All 14 recorder frames are present. The typed C5
receipts match both reference tapes. B4 takes 228.35 s and peaks
at 9.54 GiB sampled RSS. The diagnostic stops after its handoff.
[Typed receipt check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/packed-forkjoin-c5-custody-20261215/live-b4/verification.json) · [Archive and recorder totals](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/packed-forkjoin-c5-custody-20261215/live-b4/capture-status.txt)

The focused invocation archive `58859ea92` preserves the order of
all 188 native C5 result vectors, including 158 D offers, 40 D
publications and 118 empty D deltas. It adds 752 retained slots to
296 shared factors. Both replay arms make 146 cuts and the same
row and field visits. The full actor replay has 12 NORMAL-only
publication mismatches in both arms. The native tape lacks the
ordinary resident rows needed to verify their cover source.
[Invocation custody and replay limits](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-c5-invocation-20261216/README.md)

The Conductor observer `a3009171c` identifies the resident
`arg(1).MapValue.*` provider for all 12 NORMAL offers at exits 59
and 93. Each native offer has one effective aligned input
subtraction and gives an empty delta. The resident version
precedes each covered write. The closed tape has 188 ordered C5
queries, 158 D offers, 40 D publications, and 26 NORMAL
publications. B4 completes in 231.68 s / 9.66 GiB. The launcher
stops after the handoff.
[Typed provider and order check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-aligned-cover-20261216/native-verification.json) · [Strict coverage check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-aligned-cover-20261216/strict-native-verification.json) · [Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-aligned-cover-20261216/native-b4/tables.md)

`10b440494` replays the same launch. The unseeded replay and the
replay with the actual last write both reproduce the 12 NORMAL
differences. Four witnessed resident coordinates restore all
188 publication vectors, including 26 NORMAL and 40 D
publications, with zero new initial keys. All 24 focused tests
pass. The earlier parent writes that introduced those four
coordinates remain unobserved.
[Same-launch replay and controls](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-aligned-cover-20261216/README.md#native-result)

The 12 cover receipts refer to two distinct physical versions
with the same typed provider payload. A factorization of the
decoded tape keeps one 13-coordinate payload, instead of 156
provider coordinates repeated in the receipts, and restores
each receipt exactly in order. This measures shareable payload
geometry. Native allocation and wall-time effects remain open.
[Exact factor roundtrip](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-aligned-cover-20261216/provider-factor-census.json)

`692ac41c9` traces the original writers of the two coordinates at
each exit. Each of the four introductions has two ordered prepared
C5 contributors with budgets 1 and 2. B4 `2/93 → 59` uses F3
`2/59 → 93`. B4 `2/93 → 93` uses F3 `2/93 → 93`. The raw premise
is EXACT. The normalization gives the STAR premise. The resident
version keeps the same coordinate sources through three replacements
at each exit.

All 12 cover uses resolve to these introductions. The verifier rejects
a wrong F3 physical port, a reset at replacement, and an incomplete
source. All eight focused tests pass. The native capture preserves the
188 typed C5 result vectors within each physical origin lane. B4 seals
in 217.91 s / 9.71 GiB. Across Conductor B4, the archive holds 55,036
membership slots for 262,701 offers, of which 192,974 give an empty
delta. This launch ends after B4. The active KEEP end remains open.
[Native lineage](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-coordinate-sources-20261216/native-b4/selected-lineage.json) · [Negative controls](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-coordinate-sources-20261216/native-b4/negative-controls.json) · [Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forkjoin-coordinate-sources-20261216/native-b4/tables.md)

The native DAL shadow at `a6efbd97c` captures a receiver request at
`populateWorkflowAndTaskPayloadData` → `Iterable.forEach`, node 30.
It matches `This.TaskModel#taskDefName.[rw]`. The projected normal
STAR key has equal raw and NZ1 forms. Its root fiber has five DATA pairs with exit
budget 2. None of the seven root controls matches. The shadow adds no
start. It stops at the observation, before the B4 handoff. Seven focused
tests pass.
[Native receiver capture](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/dal-root-shadow/dal-root-c2.jsonl) ·
[Capture status](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/dal-root-shadow/capture-status.txt) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-dal-root-shadow-20261215/focused.log)

Prototype `ace41acae` permits `This` in a current root fiber under the
receiver flag. The regression first fails at the old base check. With
the flag enabled it verifies the five ordered rows, native C5 output,
and the separate target at the physical child scope. All 12 focused
tests pass. Active Conductor still rejects the `var(41)` body in B4.
The live C2 scan gives one ordinary start and three unresolved STAR
requests at statement 78. B4 ends at 1.52 s / 9.61 GiB with five of
the seven reference fingerprints. The B4 generation never seals.
[Old guard failure](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/receiver-red.xml) ·
[Receiver and archive tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/receiver-green.log) ·
[Active results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-c5-native-20261215/active-receiver/tables.md)

The scalar diagnostic at `db2514259` admits the three unowned
`var(41)` requests after their ordinary key. The first call at statement
78 has one path-preserving ALIASES edge from `var(41)` to `This` and
one separate PASS_OVER edge. The native bodies take 328 work steps and
return 46 CURRENT packets. C5 produces 26 NORMAL and 36 DEMAND
publication deltas. Demand custody alone cannot supply this service.
All six trace channels complete. B4 takes 224.20 s / 9.71 GiB and adds
70,087 archive slots. F5 takes 46.37 s / 9.73 GiB and counts seven
findings before the planned stop.
[Typed body report](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/native-scalar-f5/var41-report.json) ·
[Native recorder checks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/native-scalar-f5/capture-status.txt)

The ranked diagnostic at `1ea77aff9` admits the ordinary key and
reserves three raw STAR origins in one cursor per accepted prefix.
It evaluates the verified first alias once and projects it at the
three native work positions. The remaining operations run in the
native body. The guard accepts three new prefixes at entry `2/93`.
All 24 focused tests pass.
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/prefix-focused.log) ·
[Native selections](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/native-prefix-f5/conductor/bidi/console.log:2191)

The two launches give the same three typed `var(41)` requests,
182 C5 query results, and 62 publication deltas. Request order,
query order, and local work records differ between launches.
Native cover suppresses three narrow work items after a broad
item arrives first. One parent premise receives 294 more local
applications at the two exits. Fresh parent facts need a separate
admission trace.
The ranked launch also checks the ordered output and exact
contributors on 1,752 live C5 queries at the two exits. These
checks retain 1,114 D receipts, including 158 for `var(41)`.
[Scalar and ranked comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/scalar-prefix-comparison.json) ·
[Live output and contributor checks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/native-prefix-f5/conductor/bidi/console.log:73858)

The ranked diagnostic seals B4 with 264,479 admitted D offers,
including 194,993 empty offers, and 39 D target slots. F5 carries
the B4 generation and counts seven findings before the planned
stop. The launches include tracing, and the ranked launch covers
extra prefixes. The time and RSS values give diagnostic costs.
[Archive and iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/native-prefix-f5/tree-check.json) ·
[F5 finding count](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/native-prefix-f5/conductor/bidi/console.log:73898)

| Native diagnostic | B4 time / peak RSS | F5 time / peak RSS | B4 archive slots | Cumulative F5 archive slots |
| --- | ---: | ---: | ---: | ---: |
| Scalar | 224.20 s / 9.71 GiB | 46.37 s / 9.73 GiB | 70,087 | 119,919 |
| Ranked | 227.58 s / 9.71 GiB | 37.97 s / 9.76 GiB | 70,719 | 123,155 |

Active KEEP at the same revision reserves the `var(41)` and
`var(38)` regions. It stops before the first `var(41)` pop at a
scoped caller in `WorkflowExecutorOps#decide`. The C2 guard
rejects the caller scope before it builds a root callee request.
B4 ends at 3.01 s / 9.50 GiB with five of the seven reference
fingerprints. B4 has no sealed generation. A repeat launch with a
caller-specific trace reaches the same guard first in ForkJoin.
[Active result and per-iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-prefix/tables.md) ·
[Scoped C2 rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-prefix/conductor/bidi/console.log:8330) ·
[Repeat launch](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-scoped-caller-selective/tables.md)

The C2 shadow at `2c3574714` captures the ForkJoin offer at block
2, port 93, node 59, stage 3. The root callee is
`generateWorkflowTask`. The offer gives zero ordinary keys and two
distinct requests. The RW `MapValue` STAR has four compatible DATA
rows. The RO `MapKey` EXACT has one row and a STAR stored key.
All rows come from the current F3 input. The shadow stops at the
same guard. The caller's physical scope must remain on each recipient.
[Typed scoped caller capture](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-scoped-caller-shadow/scoped-caller-c2.json) ·
[Scoped shadow comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-scoped-caller-shadow/tables.md)

Prototype `e4aaea588` uses that caller scope with the ranked request.
The live ForkJoin offer submits two origins at the root callee. The
RO origin claims one exact start with its recorded C5 pair.
Two focused tests pass. The scoped test delivers two CURRENT rows
and one target only to the requesting port, with the same offer at
a sibling port.
The next rejection is the eight-row C5 width limit at
`DoWhile#execute`. It occurs on a ninth compatible DATA row.
B4 ends at 2.55 s / 9.43 GiB with five reference fingerprints.
[Ranked ForkJoin offer and exact start](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-scoped-caller-bridge/conductor/bidi/console.log:5708) ·
[Focused subscription tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/scoped-caller-typed-permission.xml) ·
[Root C5 width rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-scoped-caller-bridge/conductor/bidi/console.log:6740) ·
[Scoped routing comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-scoped-caller-bridge/tables.md)

The root shadow at `3fe8a8ea3` records all 44 compatible DoWhile
DATA pairs for the same raw and stored key. The `tasks` entry supplies
41 pairs. The `tasks.Iterable.Element` entry supplies three pairs
with different exits. Both entries have RW PD5. All 45 recorder
frames complete. A borrowed view can share both the stored and raw
queries over the frozen postings.
[DoWhile root authority](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-wide-root-c5-shadow/root-c5-width.json)

Prototype `c71e52175` borrows the frozen root relation at
`DoWhile#execute`. It claims one FLOW origin and two TAINT origins.
The live observer counts 44 compatible rows for the FLOW key and
40 for one TAINT key. The next root C5 width rejection occurs
inside `DoWhile#scheduleNextIteration`, outside the selected owner.
B4 ends at 2.78 s / 9.57 GiB with five reference fingerprints.
All four focused tests pass. The DoWhile replay matches both ordered
44-row views and reads zero postings to create and verify the handle.
[Borrowed live authority and claims](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-borrowed-root-c5/conductor/bidi/console.log:7946) ·
[Borrowed root project comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-borrowed-root-c5/tables.md) ·
[DoWhile authority replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/borrowed-dowhile-fixture-tests.log)

Prototype `53d8368da` borrows authority for eligible root requests.
The two DoWhile methods each borrow FLOW and TAINT views of 44 and
40 rows. The C2 admission for `DeciderService#getTasksToBeScheduled`
then rejects the ninth distinct origin of one offer. B4 ends at 2.47 s /
9.52 GiB with five reference fingerprints.
[Borrowed authority and C2 capacity rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-borrowed-root-general/conductor/bidi/console.log:6461) ·
[General borrowed root comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-borrowed-root-general/tables.md)

The C2 shadow at `903aec661` captures the call from
`WorkflowExecutorOps#scheduleNextIteration`, root node 6, stage 3.
The offered DEMAND TAINT leaf is `ret.Iterable.Element.*`.
The offer gives zero ordinary keys and 38 structural requests.
Two headers share the same 19 paths in native order.

| Header rank | Mark | Layer | Raw tail |
| ---: | --- | --- | --- |
| 0 | FLOW | NORMAL | STAR |
| 1 | Actual concrete mark | DEMAND | STAR |

`rank(path_i, header_h) = 2i + h`. The two headers and 19 ordered
paths reconstruct all 38 requests. The first nine give the same
typed keys as the live capacity guard. This check covers C2 selection.
Family execution and exact ownership subtraction remain open.
[Typed root C2 offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-wide-root-c2-shadow/root-c2-volume.json) ·
[Paired order check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-var41-body-20261215/active-wide-root-c2-shadow/root-c2-paired-order.json)

Native late-no-PJ at `92b479b80` observes two offers at this site.
The 39-key offer has one additional TAINT EXACT key at
`correlationId`. At each offer, four exact raw keys already have
owners. Ordinary C2 supplies 20 more keys later. At the B4 barrier,
14 TAINT keys from the 38-key offer and 15 from the 39-key offer
still have no owner. The two offers share 19 FLOW keys. Across both
offers, 29 of 58 distinct keys have native work. They preserve the
typed header and field suffix through the same first seven points.
At the next point the FLOW and TAINT continuations differ.
The two offers need a service check beyond ordinary ownership.
[Native ownership and timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-ownership.md) ·
[Observed body prefixes](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-ownership-f5/prefix-service-shape.json)

The shadow at `3495a99f2` borrows the actual B4 C2 entries before
the scalar guard. One 64-bit position mask refers to 19 native
children. It checks 38 terminal entries and recovers their original
typed payloads. Its ordered raw vector equals the native structural
vector. Four focused tests pass. They check zero initial-key requests,
row copies, and receipt slots for binding. The live shadow measures
selection with tracing and still ends at the original guard.
[Live comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-paired-c2-shadow/conductor/bidi/analyzer.log:8855) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/paired-c2-tests.xml)

The shadow at `f98a82b2a` uses a second position mask for entries
outside the pair. Both live offers match the original ordered C2
entries, joined PD5 payloads, and raw emissions. The 38-key offer
uses one word. The 39-key offer uses two words and keeps the extra
EXACT entry at its native position. Each offer borrows 19 children.
Six focused tests pass. The launch stops after these two comparisons.
[38-key comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-paired-residual/conductor/bidi/analyzer.log:3228) ·
[39-key comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-paired-residual/conductor/bidi/analyzer.log:3311) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/paired-residual-tests.xml)

Native reference `8ce0fc010` enables local PJ/PR at only these two
offers. All 29 previously unowned TAINT keys start and 27 give
CURRENT results. Their 7,762 work visits give 373 admitted C5 rows,
119 fresh D deltas, and 111 projected CURRENT packets. At the two
callers, 11 distinct packets first occur in the captured CURRENT lane
through these keys. B4 takes 265.16 s / 9.75 GiB and F5 takes
44.13 s / 9.87 GiB. Both barriers complete before the diagnostic
stop. These figures include tracing. The recorder emits all 24,074
attempted frames. One typed packet occurs only through these keys in
the captured CURRENT lane. [Local reference and reproducer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-local-pj.md)

The EXACT and STAR `correlationId` keys give the same typed CURRENT
packet through distinct C5 contributions. The EXACT key gives it
first. The demand tree keeps both contributions. Eight of the 119
fresh D deltas have no selected CURRENT callback. The tree keeps them
too. Full family service must match the C5 admissions, D publications,
and ordered CURRENT contributions. For the first transfer, all 29
origins reach `55 → 41 → 40`. Node 41 changes the base from `ret` to
`var(45)` and keeps the remaining packet, including the exact leaf.
[EXACT C5 and delta](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-local-pj-f5/conductor/bidi/analyzer.log:8553) ·
[CURRENT deliveries](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-local-pj-f5/conductor/bidi/analyzer.log:17837) ·
[Delta with no selected callback](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-local-pj-f5/conductor/bidi/analyzer.log:3428) ·
[Typed prefix and service join](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-local-pj-f5/prefix-effects-join.json)

The Decider producer tape has 1,229 distinct complete C5 inputs.
It records 1,108 admitted and 370 joined publication packet positions.
Their ordered payloads use 134 distinct vectors with 170 packet
positions. The tape keeps all 1,229 ordered occurrences, including 320
empty C5 results and 546 nonempty admissions with no actor delta.
Equal packet payloads can have different admission and publication
results. The tape gives payload sharing data. Exact permission links
and cover witnesses require the native producer receipts.
[Producer census and reproducer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/decider-producer-lineage.md)

The live shadow at `74e5ef6ee` compiles the reverse return form once.
It matches all 52 observed native node 41 results before the field
cut, including all 29 previously unowned origins. The shared move
keeps the existing typed field tree and changes its base. The native
scalar reference still performs each transfer. Seven focused tests
pass. The diagnostic completes B4 in 271.27 s / 9.56 GiB and then
stops. Both recorders emit every attempted frame.
[Typed rebase comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-return-shadow-b4/return-rebase-comparison.json) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/return-shadow-tests.xml) ·
[Capture status](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-return-shadow-b4/capture-status.txt)

For the 29 origins, node 40 also gives one local move per origin.
Node 39 gives two ordered packets per origin. At node 37, each
first pop and each revisit selects the same saved opposite FLOW
view, `ret.* → this.*`. Each read gives a resume and zero C2
starts. At node 34,
783 offers reach 27 mapper targets. They give 505 subscription
dispatches, 385 saved opposite reads, and 1,582 CURRENT callbacks.
The origins have the same target order and seven subscription
vectors. Of the CURRENT callbacks, 1,247 occur after the first pop
window. The family must retain the exact caller support and order
across these later callbacks.
[Complete prefix and child windows](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-return-shadow-b4/prefix-oracle.md)

Both collect packets reach the filter for all 29 origins. The
BaseStream packet reaches the filter first. The Iterable packet
takes the same saved read 3–311 local work steps later and then
gives no output at node 35. A cursor parked at the first saved read
must keep the Iterable packet pending. Active KEEP must also check
the filter's typed C2 requests on its live snapshot.
[Ordered collect and filter replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-return-shadow-b4/collect-filter-orders.md)

Guarded KEEP at `46c8c3d61` reserves two Decider requests with 38
and 39 ranks. It reuses their views for a later 19-rank offer.
The lead rank of the second request runs nodes 55, 41, 40 and 39.
The private cursor holds two ordered collect packets and parks at
node 37, before the saved filter read. B4 ends in 5.89 s /
9.74 GiB with five partial findings and no completed handoff.
Map and Graal do not reach their selected offers in this launch.
[Native cursor receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-graal-map-conductor-guarded/decider-collect-verification.json) · [Per-iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-graal-map-conductor-guarded/tables.md)

The focused node-37 continuation at `a8f132e52` matches the native
CALL cut for STAR TAINT, EXACT TAINT and FLOW. It checks both C2
admission lanes against the current permission epoch. The cursor
keeps the first collect packet pending while it moves the second
to node 35. Five focused tests pass. Conductor has no live result
for this continuation yet.
[Filter continuation tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/decider-filter-prefix-verification.md)

At `98c7b7c9d`, the typed node-35 call gives the native leading
result and routes it to the existing node 34. The held sibling
gives no result. Two focused tests pass across FLOW, STAR TAINT,
and EXACT TAINT. The active prefix parks before the first mapper
stage and keeps the held packet. This revision has no project run.
[Native call replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/typed-pure-call-verification.md)

At `f6b9a7148`, the node-34 saved lookup shares two immutable candidate
references across three JoinTaskMapper packets. The replay keeps the
ordered results `2, 1, 1`. Index root probes decrease from 12 to 2 and
posting reads from 6 to 2. All 23 focused tests pass. The native B4
tape has 335 CURRENT deliveries inside subscription calls and 1,247
later deliveries. Active node-34 dispatch still needs that order.
[Native lookup and delivery census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-return-shadow-b4/node34-child-service.md)

At `cd880ebff`, the Decider cursor reaches the real node-34 child
stage with the ordered target vector and its sibling still pending.
All 52 observed source-stage inputs give zero outputs. The guard
checks effect absence with the native transfer. A productive source
declines the prefix. Six focused tests pass. Graph-owned child
dispatch and live Conductor behavior remain open.
[Native node-34 composition](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-return-shadow-b4/node34-receiving-cursor.md)

At `e9fedeabd`, the point sink uses the native protected CALL cut
and exact point merge for one original. The focused JoinTaskMapper
reductions match the ordered native fresh deltas, including a resident
same-original scalar point. They request zero new initial keys and
enumerate zero leaf paths. The B4 tape supplies the pre-cut packets.
The focused oracle measures their fresh point deltas. Native saved
and CURRENT delivery into this sink remain open.
[Native CALL-point tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-call-point/README.md)

`76a5e404b` resumes five selected deliveries through node 34's return
suffix and call cut. Fresh point counts match native `[1, 0]` and
`[1, 1, 0]` for the two recorded origins. The held sibling stays in
place. Eleven focused tests pass with zero initial-key requests or
leaf visits. Live selection and callback registration remain open.
[Selected return replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-selected-return/README.md)

`cfb23a43d` keeps the typed return address after the rank-0 sibling
runs. Native subscription storage selects two late callbacks and one
inline callback in order. The typed address matches all three point
deltas. Earlier saved reads cover all three. Twenty-eight focused
tests pass with zero new initial keys. Active graph registration,
recipient growth, and target delivery remain open.
[Native CURRENT address replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-current-address/README.md)

`ebaa3d7db` matches eight recorded Join and ExclusiveJoin CURRENT
reads of provider 9068. The replay keeps the four typed caller
originals and callback order. It requests zero initial keys and
visits zero leaf paths. Twenty-nine focused tests pass. Live graph
registration and the other summary shapes remain open.
[Selected CURRENT FLOW replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-current-flow/README.md)

`bf4d35ab1` puts the typed recipient in the native subscription
index. In the focused witness, a publish event queues before
registration. Native catch-up supplies the fresh graph result.
The queued delivery later reaches scalar, graph, and scalar
recipients in order. The graph result then has an empty point delta.
The tests also check same-address ownership and refusal of matching
unsupported summaries and targets. Thirty-five focused tests pass.
Full Decider activation and general child service remain open.
[Native registration tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-current-registration/README.md)

`1f97b3cd7` adds checked Join and AIModel offers at node 34.
The two captured shapes pass the focused replay. One receives a
late CURRENT result. The other receives the result during
subscription and sees an empty delta on its queued repeat.
All 25 focused tests pass.

The Conductor launch enables the filter, pure call, Mapper,
and child stages. It reserves two Decider views with 38 and
39 ranks. Before either view runs, two other actors reject.
The three-origin offer for `ScriptEvaluator.getObject` reaches
the scoped-owner guard. `JavascriptEvaluator.evaluate` reaches the
ninth-origin guard. `GraalJSEvaluator.evaluate` reuses all
nine ordinary keys. B4 ends in 4.47 s / 9.45 GiB before its
handoff with five partial reports.
[Mapper tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-live-child-prefix/README.md) · [Native coverage](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-decider-node34-live/coverage.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-decider-node34-live/tables.md)

The diagnostic launch at `eb4bca6cf` reaches Decider points 37,
35, and 34. At point 34, Join has zero C2 emissions. AIModel
has one ordinary C2 emission whose key already exists. The
actor parks before Inline, the third of 27 targets. It keeps
three call frames and the filter sibling. B4 ends in 4.58 s /
9.46 GiB with five partial reports. Both evaluator observation
streams stay empty in this arrival order. The earlier evaluator
gaps remain open.
[Live Mapper coverage](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-owner-rejections/coverage.json) · [Evaluator observer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/conductor-owner-rejections/README.md) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-owner-rejections/tables.md)

`7aeaa3e86` extends the focused check through Inline, HTTP and
JDBC. Inline and HTTP have empty SAVED and C2 results. JDBC
keeps its raw EXACT key, its NZ1 STAR key and both observed
CURRENT orders. All 25 focused tests pass. The first live trial
with the wide C2 trace stops at a HashMap-context
`ParametersUtils#replace` offer before the Mapper. It reaches
the ninth unowned FLOW request and ends B4 in 4.47 s / 9.43 GiB
with five partial reports.
[Focused comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-live-jdbc-prefix/README.md) · [Live report](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-decider-jdbc-prefix/tables.md)

With the earlier flags, the same revision stops before the Mapper
in 4.72 s / 9.45 GiB at B4. Both evaluator traces are complete.
`JavascriptEvaluator` has nine strict keys. Each already has
an exact ordinary admission in this run. The offer has zero ordinary
keys of its own. `ScriptEvaluator` has two fresh graph origins and
one owned scalar key. Its root also has active scoped routing.
[Evaluator receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-decider-jdbc-matched-flags/owner-verification.json) · [Typed Script request](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-decider-jdbc-matched-flags/script-request.json) · [Timings and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-decider-jdbc-matched-flags/tables.md)

`1f39037ed` checks the JavaScript request with the existing
covered-root rule before C2 reaches the width guard. It requires
exact ordinary ownership of all nine keys and keeps the native
subscription order. The focused replay checks the nine-key
offer and refuses coverage on missing keys, wrong raw tails,
wrong supplied layers, non-ordinary provenance, or absent
actor ownership. All four tests pass.
[Ownership replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-owned-product-20261216/README.md)

The live run stops before the JavaScript request. The Decider
actor reaches node 34 with a concrete `workflowTask` path.
The trial Mapper certificate requires `startDelayInSeconds`.
B4 ends in 4.41 s / 9.44 GiB with five partial reports.
[Live stop](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-javascript-owned-product/javascript-live-verification.json) · [Typed origin](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-javascript-owned-product/decider-rejected-offer.json) · [Timing and memory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-javascript-owned-product/tables.md)

For the same path-source `workflowTask` original, the complete
native B4 trace gives 27 ordered Mapper offers, 27 opposite
SAVED reads, 31 ordinary starts and 86 CURRENT callbacks.
Fifty-four callbacks run during subscription. Join already
needs SAVED and CURRENT before the start. Both replies give
the same concrete DEMAND STAR packet. The trace used native
late-no-PJ with typed KEEP discovery disabled. Strict KEEP C2
at the live offer remains open.
[Join offer and ordered replies](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-return-shadow-b4/conductor/bidi/analyzer.log:45554) · [Both typed workflowTask traces](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-native-held-call-20261216/workflow-task-witness.json)

`e56b0cca0` checks the next Mapper target with two ordered raw C2
keys. The focused replay matches all 17 CURRENT callbacks and their
point effects. Ten use masked FLOW. Seven use concrete marks, five
with protection. It requests zero initial keys and decodes zero
leaves for the selected application. Twenty-one tests pass and two
flag-dependent cases skip. Live activation remains open.
[Typed CURRENT comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-live-forkjoin-current/README.md)

The DecisionTaskMapper shadow at `e3dfda406` borrows the exact
key that ordinary child admission already created. This gives
all 19 native CURRENT packets and their ordered CALL deltas.
Omitting that key changes six WO results to RW. All 11
focused tests pass. The Decision service remains a shadow.
[Decision native comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/node34-decision-native-shadow/README.md)

`30d342383` gives native CURRENT and opposite SAVED application
the caller's exact Pattern. The replay matches all 36 Decision
and ForkJoin CURRENT packets and the two `workflowTask` Join
replies before a parent key exists. It keeps all six WO results
and the protected ForkJoin packets. All 51 focused tests pass.
The checked native paths add zero allocation sites. Mapper
activation and project cost remain open.
[Typed application and bytecode check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-typed-original-ap-20261216/README.md)

`67a2e7bdb` resumes a held backward call with the existing
native frame loop. The focused `workflowTask` Join replay
matches SAVED, subscription, inline CURRENT, and one ordinary
start in order. The two equal replies give one point delta
and one queued successor. A branch in the held outer frame
keeps its native LIFO position. All ten tests pass. The fixture
supplies the ordinary permission and selected CURRENT publication.
Live strict C2 and the transfer of the earlier graph points
and filter sibling remain open.
[Held frame comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-native-held-call-20261216/README.md)

The same-I `workflowTask` observer at `a64107a45` passes 26
focused tests. In the live launch, both Decider views are reserved.
B4 rejects an unrelated HashMap `ParametersUtils#replace` family
before the Decider probe. That launch gives no strict-C2 result for
`workflowTask`.
[Observer tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-workflow-task-c2-shadow-20261216/README.md) ·
[Live rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-workflow-task-c2-shadow-20261216/live-b4/conductor/bidi/console.log:13146)

At `0fc1b93e3`, the detached cursor verifies the exact pending
`workflowTask` rank under the live F3 epoch. The 27 mapper targets
give 31 ordinary admissions and zero strict requests. The actor has
yet to pop this offer. B4 stops at a different `Map#replaceAll`
family, after the reservation query.
[Reservation receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-workflow-task-reservation-shadow-20261216/live-b4/workflow-task-c2.json)

`438af103b` transfers one reached Decider mapper rank to the
native actor. The focused Join replay stores the earlier point,
keeps the node-37 sibling under the call successors, and preserves
SAVED, CURRENT and the ordinary start order. It tests a reduced
prefix and passes all 24 focused tests. Full live mapper service
remains open.
[Native rank transfer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-native-rank-handoff-20261216/README.md)

The live `438af103b` trial hands 17 reached Decider ranks to that
native call path. Each transfer keeps seven prior point outputs and
the held sibling. B4 stops after 4.85 s at `createTaskModel`. At least
two strict origins remain after native ownership checks. The
`workflowTask` pop remains unverified.
It ends with five partial reports.
[Live native transfers](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-native-rank-handoff-20261216/live-b4/native-rank-handoff.json) · [Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-native-rank-handoff-20261216/live-b4/tables.md)

The `createTaskModel` observer (`ccaafe09f`) reaches a different
earlier request in B4. The HashMap `ParametersUtils#replace` offer
at scope `2/40`, target 36, rejects on its ninth pending FLOW
key. B4 takes 4.39 s to that stop. The launch gives no
`createTaskModel` header receipt or typed Decider handoff.
[Live stop and empty receipt](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-create-task-model-header-shadow-20261216/live-b4/header-shadow.json) · [Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-create-task-model-header-shadow-20261216/live-b4/tables.md)

The HashMap observer (`a6bfe9a77`) records one ordinary rank and
18 strict keys, including 13 unowned keys. It reads 519 DATA
rows and zero controls at the scoped entry. Another actor stops
B4 at `Map#replaceAll` after 4.47 s. The HashMap trace reaches
the authority section end. Its structural comparison and final
receipt are absent. The native stop leaves five partial
fingerprints.
[Verified HashMap trace prefix](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-hashmap-shadow-replay-20261216/live-b4/hashmap-unsealed.json) · [Competing native stop](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-hashmap-shadow-replay-20261216/live-b4/header-shadow.json) · [Per-iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-replace-hashmap-shadow-replay-20261216/live-b4/tables.md)

The focused replay (`07ecf6b1c`) reproduces the 18 ordered C2
keys and the ranks of the 13 unowned keys. All 364 C5 comparisons
match native output order, first-row identity and all 148 ordered
DEMAND contributions before union. The replay compares 1,740
applicable row memberships and evaluates 121 distinct programs
across the probes. The probes come from frozen exit geometry.
Live body service, publication and project cost remain open.
[Authority replay and focused results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-authority-replay-20261216/README.md)

The isolated loop-observer fallback (`c678d693b`) stops in B4 after
4.12 s at a `workflowPriority` mapper offer. The derived
`workflowTask` query still gives 31 ordinary admissions and zero
strict requests. The Map observer and the actual `workflowTask` pop
remain unobserved. Five partial fingerprints match the reservation
control.
[Isolated launch and comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-loop-observer-fallback-20261216/README.md)

The HashMap observer with the loop fallback (`9a12a10b7`) stops
in B4 after 4.23 s / 9.48 GiB at `DeciderService#decide`. The
offer at `5/235`, target 206, has three pending FLOW EXACT keys
under `MapValue`. This launch gives no direct `Map#replaceAll`
fallback receipt and no sealed HashMap receipt. Five partial
fingerprints remain.
[Native stop](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-loop-fallback-20261216/live-b4/header-shadow.json) · [Per-iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-loop-fallback-20261216/live-b4/tables.md)

The sealed-entry observer (`b17af0dec`) reads the HashMap scope
`2/40` and statement 35 from the final F3 input. It records all
519 DATA rows and reproduces the native C2 order of 18 strict keys
and one ordinary key for the captured offer. After five captured
ownership holes, the packed transfer matches all 55 ordered exit
packets across 13 origins before the CALL cut. It uses 14 family
moves and adds zero initial keys. The observer uses the live plan
and permissions. The offer and ownership holes come from the
fixture. B4 stops at a separate ForkJoin scope after 1.57 s / 9.46
GiB and keeps the same five partial fingerprints. Live HashMap
admission, point effects and service remain open.
[Sealed native plan and conditional image](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-sealed-entry-20261216/live-b4/sealed-receipt.json) · [Timings and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-sealed-entry-20261216/live-b4/measurements.json)

The competing ForkJoin scope `2/93` has six STAR and ten EXACT
unowned requests with zero ordinary starts. The earlier capture
has one additional EXACT request for `taskDefinition.executionNameSpace`.
The other typed keys match, with a different native order. The
fixed 17-request fence rejects the current selection before alias
or C5 preparation. The 16-key service needs its own ordered check.
[Typed request and rank comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-sealed-entry-20261216/live-b4/forkjoin-width-comparison.json)

The active HashMap trial (`d6cab366a`) reserves `var(9).*` in
scope `2/40`, target 36. It selects 18 requested ranks, with 13
unresolved, one ordinary start and 14 shared moves. Before the
first packed pop, the same scope rejects the sibling `var(3).*`
offer. Its width probe stops after the ninth pending key. B4 ends
after 4.87 s / 9.65 GiB with the same five partial fingerprints.
The live receipt verifies reservation. Point effects, C5 delivery,
and the cost of the full actor remain open.
[Live packed reservation](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-active-entry-20261216/live-b4/active-receipt.json) · [Sibling offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-active-entry-20261216/live-b4/conductor/bidi/console.log:14389) · [Measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-active-entry-20261216/live-b4/measurements.json)

`727b0ff3d` gives each base its own request and rank cursor. The
focused replay matches native ingress, pop, call cut, point, C5,
and CURRENT order with both cursors present. The nine witnessed
`var(3)` paths give 48 candidates and 30 fresh point packets. The
13 selected `var(9)` paths give 55 and 29. Reservation creates zero
new initial keys. All 25 focused tests pass. The replay supplies
the unobserved `var(3)` residents and the downstream copy as
controlled inputs.
[Two-lane replay and fixture limits](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-two-lane-20261216/README.md)

The live two-lane run admits both offers under the same NORMAL
`ret.*` caller premise. Each selects 18 requests and one ordinary
start. `var(9)` has 13 unresolved ranks and 14 shared moves.
`var(3)` has nine unresolved ranks and 15 shared moves. Both
reservations create zero projected scalar starts. A later offer
stops at the C2 guard before either cursor pops. The trial has
the same five partial fingerprints as `d6cab366a`, with B4
4.88 s / 9.65 GiB at rejection. The guard receipt leaves the
later offer's native C2 results open.
[Live lane receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-two-lane-20261216/live-b4/two-lane-receipt.json) · [Paired measurement](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-two-lane-20261216/live-b4/measurements.json) · [Three-configuration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-two-lane-20261216/live-b4/three-configurations/tables.md)

The `77a5489af` focused probe distinguishes empty, already owned,
ordinary, and strict work with zero new initial keys. Its Conductor
launch stops at the JavascriptEvaluator and ScriptEvaluator guards
before it reaches HashMap. B4 takes 4.53 s / 9.64 GiB and retains
the same five partial fingerprints. The later HashMap C2 offer
remains unclassified.
[Probe and live measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-c2-outcome-20261216/README.md)

In that launch, the nine JavascriptEvaluator keys are interned.
The actor owns none of them at the observed cut. The earlier
capture has the same typed keys and permissions, with all nine
owned and a different request order. The ownership test uses
the live actor at the query. Existing nine-fiber C5 receipts
belong to `GraalJSEvaluator`. Work and C5 at the fresh
`JavascriptEvaluator` request still need a native receipt.
At the ScriptEvaluator self-call
`2/56`, node 43, stage 3, the `ret.Element.*` offer has two fresh
ranks (`MapKey`, `MapValue`) and one scalar-owned rank (`Element`).
The first physical child route and its C5 authority remain open.
[Two native Javascript ownership cuts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-owned-product-20261216/ownership-cuts.json) · [Script ranks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-c2-outcome-20261216/live-b4/conductor/bidi/console.log:13539)

`b831b57c2` captures the actual JavascriptEvaluator B4 body in the
native late-no-PJ oracle. At the offer, all nine strict keys lack
ownership and native C2 gives zero ordinary keys for that caller.
The actor later receives nine fresh ordinary admissions. Their
source caller is unavailable. Each rank has eight work pops, two
child C2 decisions and one positive C5 publication at exit −2.
All 109 semantic events per rank through first publication agree
after substitution of the two typed field coordinates. Eight later
CURRENT replies arrive in rank order `5, 6, 7, 0, 1, 2, 3, 4` and
give empty point deltas. The launch stops after joined B4 at
222.50 s / 9.56 GiB sampled peak RSS.
[Native Javascript body](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-native-body-20261216/native-b4/receipt.json)

`611b83b89` measures the same typed offer after all nine keys have
ordinary ownership. Two handled batches each carry the same nine
raw keys from `SwitchTaskMapper` ROOT node 23, stage 3, across the
counted unit queue. Their caller premises end in `inputData.*` and
`inputPayload.*`. The broad query has the `inputData.*` caller
identity and emits zero ordinary keys at its observed cut. At that
cut zero matching keys are pending or in handling. The 52 pending
keys elsewhere in the run supply no authority for this query.
The launch stops after joined B4 at 237.86 s / 9.52 GiB. The F3
demand count differs from `b831b57c2`. KEEP must check exact
ownership at the live query. A native admission owns the start.
Its counted work and subscription still supply the results. The
earlier unowned case requires a separate service check.
[Typed queue and ownership receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-ordinary-queue-20261216/native-b4/receipt.json) · [Per-run timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-ordinary-queue-20261216/native-b4/iterations.tsv)

`7912519e2` replays the first unowned rank through nodes 8, 6,
and 5 with one counted queue delivery and one actor work
reservation. It parks before the node-3 call with zero
new initial keys and two new path nodes. Separate slices
match all 27 ordered point deltas across the nine selected
ranks and create 12 path nodes. All nine focused tests pass.
The actor's earlier unrelated work, child service, and native
CURRENT order after the parked call remain open.
[Counted prefix replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-prefix-replay-20261216/README.md)

At the native node-3 call, all nine ranks replay a CURRENT
`ScriptEvaluator#eval` result for their exact ordinary child key
before they send that key. The earlier opposite SAVED reply
already added the same caller point packet. The 17 CURRENT
replies give covered point candidates. The parent tape leaves
child ownership at park, ordinary receiver admission, and child
C5 and target service open.
[First native child query and reply](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-native-body-20261216/native-b4/conductor/bidi/analyzer.log:1975)

`a77a63057` shares one prepared C5 output program across the nine
observed input rows. The replay keeps nine entry checks, nine
actor writes, and eight covered CURRENT echoes in order. All 14
tests pass. Nine native C5 restrictions take 153 materialized row
slots and 45 field slots. The shared build and evaluation take 29
row slots and 36 field slots. Borrowed authority validation adds
36 row slots and 144 field slots. Actual child work remains outside
the replay.
[Javascript C5 replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-c5-replay-20261216/README.md)

`095d5cf6d` indexes each concrete input by its existing base and
path. The nine cold writes create zero FLOW companion keys. The
native control creates nine. When a later FLOW admission runs
cover at these inputs, the candidate creates the nine keys then.
Both arms keep the exact static rows and remove a covered STAR
sibling. Both pass 15 focused tests.
[Concrete input index comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-raw-concrete-index-20261216/README.md)

Both native tapes replay existing CURRENT results before admission.
The two offers replay four and four packets in the first tape, and
five and six in the return-shadow tape. In the return-shadow tape,
420 earlier work pops occur before the first new entry pop. Each
tape later admits a FLOW EXACT key whose NZ1 key equals an earlier
STAR key. The live cursor must preserve replay order, native work
priority, and raw ownership through NZ1 aliases.
[Typed queue and replay witnesses](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/decider-entry-stack.md)

The first ownership launch at `3487c8d80` reaches a ForkJoin offer
with 16 unresolved scoped requests, zero ordinary requests, and both
raw tails. The packed trial requires 17 requests. The scoped guard
rejects the ninth, before the launch reaches the Decider offer.
B4 stops with five partial fingerprints.
[Scoped C2 shadow](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-paired-ownership-shadow/conductor/bidi/analyzer.log:2694) ·
[Iteration timings and partial report](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-paired-ownership-shadow/tables.md)

The retry reaches the 38-key Decider offer. The borrowed view visits
17 actor keys and matches the four exact owners found by the native
point check. Two are FLOW and two are TAINT. The remaining 34 have no
owner at this offer. The shadow emits all 89 attempted frames. Seven
focused tests pass. B4 still stops at the scalar origin guard in
3.74 s / 9.60 GiB with five partial fingerprints.
[Live ownership comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-paired-ownership-retry/conductor/bidi/analyzer.log:10110) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/paired-ownership-tests.xml) ·
[Iteration timings and partial report](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-paired-ownership-retry/tables.md)

The borrowed cursor at `5b76bef3c` gives the native ranks in both
admission and stack order. In each 38- and 39-entry fixture, a first
stack pop visits one child and one terminal and requests zero
initial keys. The cursor keeps the extra EXACT entry at its native
rank. The permission epoch closes the cursor and point reads.
All nine focused tests pass. Active family scheduling remains open.
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/ranked-root-c2-tests.xml)

The active trial at `3db0a2c98` passes the backward start form.
It has six sink rules and no Return transfer. Native backward
entry ignores those sinks for a nonzero packet. The trial replays
six CURRENT matches before the 38-rank reservation and five before
the 39-rank reservation. It finds four existing owners at each
offer. It inspects one rank and selects rank 37 and rank 38,
respectively. Each scalar point probe visits 18 premise rows. B4
stops in 3.11 s / 9.45 GiB with five partial fingerprints. All 29
focused tests pass.
[Live reservations and rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-root-prefix-boundary/conductor/bidi/console.log:8530) ·
[Iteration timings and partial report](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-root-prefix-boundary/tables.md)

The cap trace finds a third offer at the same call site before
either cursor pops. The added `ret.Iterable.Element.*` fact is
NORMAL FLOW. It gives 19 distinct FLOW STAR requests and zero
ordinary starts. Those raw keys are the FLOW coordinates of the
two earlier reservations. The caller still needs its own CURRENT
capability.
[Third offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-root-prefix-width/conductor/bidi/analyzer.log:7946) ·
[Native C2 totals](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-root-prefix-width/conductor/bidi/analyzer.log:7987)

At `b733425da`, the FLOW caller reuses the 19 reserved keys and
registers its own CURRENT capability. It reads two CURRENT matches
and adds no body cursor. The two concrete offers read six matches
in total before their reservations. The actor advances rank 38 at
nodes 55 and 41, rebases the packet to `var(45)`, and parks before
node 40 with both request views. This trial executes one leading
rank without a scalar initial key. Thirty focused tests pass. The
diagnostic stops in B4 after 4.69 s / 9.47 GiB.
[FLOW reuse](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-root-prefix-flow/conductor/bidi/console.log:7421) ·
[Rank and park verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-root-prefix-flow/prefix-outcome.json) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/live-root-prefix-flow-tests.log) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-root-prefix-flow/tables.md)

The collect trial `84f3cb0ab` accepts the directed forms at nodes 40
and 39 for the two Decider reservations. A separate B4 offer reaches
the scalar cap before either cursor pops. At `SwitchTaskMapper` node
23, one `ret.*` DEMAND TAINT packet to `GraalJSEvaluator#evaluate`
selects nine strict keys and zero ordinary starts. The nine paths
form the ordered product `{MapValue, Iterable.Element, MapKey}²` with
one concrete mark. The trace measures selection before ownership.
B4 rejects after 4.49 s / 9.51 GiB and leaves five partial findings.
[C2 trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-collect-prefix/conductor/bidi/analyzer.log:12658) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-collect-prefix/tables.md)

The isolated late-no-PJ probe `039713703` reads that offer from the
native B4 input without interning a key. Each of the nine requests has
one distinct RW DATA permission. All share one exact static exit with
budget 1. The native vectors are both `(Iterable.Element, MapKey,
MapValue)`, in a different order from the active run. The shared exit
can have one stored representation. Retain all nine row identities.
[Native C2/C5 probe](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-graal-c2-c5-b4/graal-c2-c5-outcome.json)

The late-no-PJ ownership probe `7297cd35b` finds nine exact matching
callee admissions before the caller's C2. All nine are scalar
admissions. The snapshot gives the admission state at that cut. The
active KEEP coverage check and CURRENT delivery remain unverified.
[Ownership probe](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-graal-ownership-b4/graal-ownership-outcome.json)

Three focused product tests pass. The captured 3 × 3 fixture checks
13 frozen nodes and nine terminals to certify the geometry. Its first
stack pop reads two trie fields and one terminal and creates no native
initial key.
[Product tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/graal-root-product-tests.log)

The C2/C5 probe completes B4 in 221.66 s / 9.43 GiB and then stops as
planned.
The native archive records 261,284 D offers, of which 192,653 yield no
publication delta. This run measures native archive membership and a
read-only request probe. The active KEEP cost and findings gates remain
open.
[Archive counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-graal-c2-c5-b4/conductor/bidi/analyzer.log:74603) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-graal-c2-c5-b4/tables.md)

The repeat again accepts the Decider reservations. A separate scoped
family at `DeciderService#decide` rejects B4 before either cursor pops.
Child `5/235`, target 206, has three unresolved NORMAL FLOW EXACT
keys under one `MapValue` prefix. The earlier full-PJ census for this
scope gives three such keys that still lack ordinary owners at the B4
barrier.
B4 takes 4.63 s / 9.55 GiB and leaves five partial findings. Two focused
tests match the native scalar call outputs for FLOW, concrete STAR and
the exact correlation leaf. The live collect work remains unverified.
[Scoped rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-collect-prefix-retry/conductor/bidi/console.log:12910) ·
[Full-PJ census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/conductor-census.txt:36) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-live-collect-prefix-retry/tables.md) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/collect-image-tests.log)

The native PJ control observes all three scoped C2 projections.
Each has an ANY entry with PD5 RO and produces a raw EXACT seed at
target 206. The first recorder reaches its cap. With a larger bound,
the tape completes with 92,636 events and no loss. Each origin has the
same node order across 650 work pops. It has 88 C5 results, 50 admitted
D packets, 27 D publication deltas, and three NORMAL publication deltas. B4
completes in 320.47 s / 9.48 GiB with the recorder enabled.
The ordered typed point and C5 results match with the observed field
map. Eight downstream key occurrences differ in each pair of call
traces. The 18 local CURRENT candidate checks all reject.
[Complete native tape summary](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-decider-complete-tape-b4/body-outcome.json) ·
[Typed comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-decider-complete-tape-b4/typed-body-comparison.json) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-decider-complete-tape-b4/tables.md)

The active Graal product build `4a436831b` rejects B4 at `Map#replaceAll`
child `2/16`, target 14. It has two unresolved NORMAL FLOW STAR keys.
The trial stops before the Graal ownership route runs. B4 takes 5.00 s /
9.69 GiB and leaves five partial findings.
[Scoped rejection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-owned-graal-product/conductor/bidi/console.log:13463) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/active-owned-graal-product/tables.md)

The native PJ control for that Map scope completes its tape with
12,975 records. Both origins reach node 13 and each has nine work pops,
26 C5 results, and five publication deltas. One `put` edge removes
the outer `MapValue` in both paths and keeps either `MapValue` or
`Bindings.entries` as the suffix at `arg(1)`.
[Native Map transfer and counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-replaceall-b4/body-outcome.json)

The live Map shadow `d266a1f67` shares the first `put` evaluation across
both real pops. Its projection matches 23 stage outputs and seven raw
exits and point candidates per origin. The shadow also executes the
native work and its two starts. It completes B4 in 294.57 s / 9.50 GiB.
[Live shadow comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-put-cursor-shadow-b4/shadow-outcome.json) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-put-cursor-shadow-b4/tables.md)

`a3639f1ec` replaces the two selected scalar `put` evaluations with one
17-move cursor evaluation. It keeps both native pop positions and calls
the native point admission with each projected output. The completed
B4 tapes match the order of seven point candidates, four deltas, all
26 C5 queries, and five publications per origin. The reference reports
30 scalar operations at the selected pops. The trial reports zero there
and still makes both starts. B4 takes 307.56 s / 9.71 GiB. Both runs
include tracing and stop after B4. This verifies the selected replacement
and leaves its project cost and terminal findings open.
[Ordered comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-put-cursor-held-out-b4/held-out-comparison.json) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-put-cursor-held-out-b4/tables.md)

With ranked ingress, `c26001d71` matches the seven ordered `put`
exits at each of the two native pops. The shadow checks one
17-move region against 30 native scalar operations. Two keys
materialize at the pops. The scoped tape matches all four lanes in
order. B4 takes 314.40 s / 9.86 GiB against 297.42 s / 9.74 GiB
in the ranked ingress trial. Both stop after B4. This shadow
establishes local equality. The cost and terminal findings of the
combined replacement remain open.
[Native equality](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-packed-put-shadow-b4/packed-call-verification.json) · [Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-packed-put-shadow-b4/tables.md)

`616781017` evaluates the next Map C5 slice on one relative input trie.
The two `var(7)` input paths keep their distinct suffixes. The native
budget-2 cut gives one shared D packet. Each exit retains its own
permission, origin support, and first-result mask. The replay matches
both scalar outputs at exits 8 and 16. It checks an empty result and
checks that an unsupported later exit leaves no partial support receipt.
All 21 focused tests pass.
[Native input](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-replaceall-b4/conductor/bidi/analyzer.log:12816) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/compact-scoped-demand-custody-20261215/relative-c5-tests.log:201)

The live shadow `477db253d` captures 68 F3 provider roots. It compares
the four actual C5 queries at the two exits. Two compact support slices
match all four native outputs and provider receipts. All four publish.
Eight later native offers of the literal D packet have empty publication
deltas. The tape has 12,980 records with zero drops. B4 takes
306.02 s / 9.75 GiB and the diagnostic stops after its handoff. The
native actor still evaluates C5 and publishes all results.
[Live checks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-shadow-b4/relative-c5-verification.json) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-shadow-b4/tables.md)

`1702fa671` uses one cut for all four selected calls at their native
positions. The trial has zero fallbacks. All 52 ordered C5 vectors and
10 publications match within the four origin and exit lanes. The eight
covered offers stay native and match. All four selected typed permissions
and physical producer ports agree. The trial has four fewer unrelated
frozen permission rows. The exit 16 row keeps its port-local rank and
has a different run-local ordinal. All 21 focused tests pass. B4 takes
292.49 s / 9.62 GiB and the diagnostic stops after its handoff. The
trial verifies cut reuse in this slice. Isolated cost and the full KEEP
gate remain open.
[Ordered lane comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-held-out-b4/ordered-lane-differential.json) ·
[Frozen authority comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-held-out-b4/authority-differential.json) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-held-out-b4/tables.md)

`bc5fc1a48` seals the relative roots in the native B4 demand archive.
Each exit stores one Raw/NZ1 key, one contributor root, one disposition
root, and two ordered suffix arrivals. All four reconstructed inputs
match their native operands. The eight later offers with empty deltas
stay visible in the native capture. The selected permissions and all
52 C5 and 10 publication records match in typed lane order. C2 scan
order differs. All 21 focused tests pass. B4 takes 312.17 s / 9.79 GiB
with full native archive and tracing enabled. The launch stops after
the B4 handoff. This result measures explicit arrivals in two physical
ports. Graph-only producer capture and project gates remain open.
[Relative seals and covered offers](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-archive-b4/archive-verification.json) ·
[Ordered lane comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-archive-b4/ordered-lane-differential.json) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-archive-b4/tables.md)

`3655632d4` attaches four selected Map shadow results to their native C5
occurrences and result ranks. The archive keeps eight separate covered
occurrences with empty deltas. The two sets share exact demand geometry
where it agrees. Eighteen focused tests pass and two are skipped.
[Native occurrence bridge](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-map-c5-occurrence-shadow-20261215/README.md)

`896121a3c` checks the same typed Map lanes in a reduced loop CFG.
All 12 native occurrences cross the B4 handoff in order, and all four
graph links point to their original positive occurrences. The eight
covered offers keep distinct receipts. F5 reads the original producer
port and rejects the crossed sibling port. Ordered active authority,
PD5, C2, and C5 match with archive capture on and off. Twenty-one
focused tests pass. Live historical service and project cost remain open.
[B4–F5 custody replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-map-f5-custody-20261215/README.md)

The native F5 census records 1,071 C2 observations and 196 owned
ingresses at Map `2/16`. This is the reverse entry of the B4 feedback
port `2/16 → 16`. The census groups C2 across exits and gives no
matching C5 operand, PD5, or callback sequence. It gives no typed
request at `2/8`. Neither boundary has evidence of missing service
that the archived Map pair would supply.
[Native F5 census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/conductor-census.txt:608) · [B4 feedback-port authority](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-relative-c5-archive-b4/archive-verification.json)

`45096b510` replays the separate relative NORMAL case at exit 16. The
reduction uses four native permission rows. Two relative paths pass
with an empty fact prefix. With a `MapValue` prefix, only the matching
`MapValue` origin passes. The replay matches the ordered scalar C5
outputs and native summary-store deltas for both inputs. It declines
overflow, mixed output, and input masks before returning results. All
22 focused tests pass. This arm has no live actor use.
[Native selective query](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-replaceall-b4/conductor/bidi/analyzer.log:12668) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/map-relative-normal-c5-tests.log:131)

The Map ingress shadow at `f21144553` matches all five native Raw/NZ1
emissions in order. The first three are ordinary. The last two form
one ranked request. The active trial replaces the two fresh PJ starts
with that request. It still creates two raw keys at their native work
pops. The physical target and the ordered results match across both
origins and both exits. The comparison covers 30 child call events,
52 C5 calls, 10 publications and 10 parent CURRENT checks. Both trials
stop after the B4 handoff. B4 takes 298.03 s / 9.51 GiB in shadow and
297.42 s / 9.74 GiB active. The trial leaves project cost open.
[Typed service comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-packed-scoped-active-b4/family-verification.json) ·
[Iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-packed-scoped-active-b4/iteration-table.md)

`2c585d62f` uses the ranked Map ingress with the relative C5 cut. The
first cut runs before the second origin pops. One evaluation supplies
all four origin and exit pairs with zero fallbacks. Each of the two
ports seals one input, one contributor root, one disposition root,
and two ordered arrivals. Reconstructed Raw and NZ1 inputs match the
native inputs. All 52 C5 calls and 10 publications match the reference
in lane order. B4 takes 302.45 s / 9.80 GiB against 297.42 s / 9.74 GiB
with ranked ingress alone. Both diagnostics stop after B4. This verifies
the selected service and lineage. The trial misses the time and memory gates.
[Early cut and sealed ports](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-packed-relative-b4/combined-cut-verification.json) · [Typed service comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-packed-relative-b4/combined-family-verification.json) · [Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/native-map-packed-relative-b4/iteration-table.md)

The isolated native trial `039cc45a0` keeps PJ elsewhere. At the Graal
offer, all nine keys have ordinary ownership and the caller registers
without projected starts. It matches nine CURRENT rows before the
callee verifies the same nine keys, then matches nine more deliveries.
The launcher requests shutdown after the callee receipt. Full active
KEEP remains open.
[Native caller and callee receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-decider-paired-root-c2-20261215/graal-owned-native-trial-b4/trial-outcome.json)

The Conductor launch of `e39271c19` keeps the F3 roots and adds the
native B4 and F5 demand generations. The provider receipt count is
for the selected DATA provider port `2/40/7`. Archive slots count
roots and target coordinates.
[Native B4 and F5 archive counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-native-20261215/custody/conductor/bidi/analyzer.log:25409)

| Producer | Post-C5 D offers | D publication packets | Empty D offers | Cumulative archive slots | DATA provider receipts |
| --- | ---: | ---: | ---: | ---: | ---: |
| B4 | 265,704 | 70,148 | 195,556 | 55,426 | 18,655 |
| F5 | 179,485 | 58,053 | 121,446 | 82,287 | 0 |

The B4 trace gives 16 matching first-call packets and ten matching
fresh point deltas across the three packed origins. The C2 authority
preamble and the ordered C5 and return records differ.
Both reach the recorder limit. Across 313 recorded later offers at
the packed entry, the filter skips 631 scalar initial-key requests.
The actor still offers the CURRENT link for each offer.
[Typed B4 comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-native-20261215/b4-snapshot/comparison.txt) ·
[Admission counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-native-20261215/b4-snapshot/admission-counts.txt)

The launch matches both controls' seven fingerprints and B6 timeout.
B4 takes 225.72 s / 9.56 GiB and F5 takes 29.93 s / 9.60 GiB.
PJ/PR/K8 takes 288.68 s / 9.83 GiB and 47.43 s / 9.85 GiB at those
iterations. Driver time and launch peak RSS are 1,038.54 s / 9.76 GiB,
against 1,039.72 s / 10.10 GiB for PJ/PR/K8. Harness time is 59.41 s
higher. Analyzer startup takes 63.24 s with a cold Kotlin build, against
4.08 s for the pinned control. This launch combines archive capture,
provider capture, the packed entry, and late PJ/PR suppression.
Loop output restriction appears in 60.3% of the B6 Bidi samples.
General KEEP selection and project cost remain open.
[Per-iteration timings, RSS, end, and fingerprints](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-native-20261215/tables.md) ·
[Combined startup](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-native-20261215/custody/conductor/bidi/manifest.json) ·
[Control startup](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/conductor/bidi/manifest.json) ·
[Execution samples](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-packed-custody-native-20261215/phase-profiles.txt)

### Scoped seed omission and shared body work

The Conductor B4 `role` request to block `6/219`, target 200, has
four compatible F3 permissions. They have joined kind RO, no field
exclusion and budget 2. C2 gives one ordinary EXACT FLOW start. NZ1
stores STAR. The physical exits are 56, 66, 103 and 392.
[Live permission rows](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/role-scoped-seed-20261214/observe/conductor/bidi/analyzer.log:1247)

| B4 response | Observe | Omit the `6/219` seed |
| --- | ---: | ---: |
| Local NORMAL publications at `6/219` | 20 | 0 |
| Local NORMAL publications at `6/223` | 20 | 20 |
| Fresh deeper replies to the parent from `6/219` | 16 | 0 |
| Fresh deeper replies to the parent from `6/223` | 0 | 16 |

Parent `5/392` receives the same 20 ordered NORMAL rows in both
arms. Its completion store shares a key for the two sibling entries.
The local NORMAL records use separate physical entry keys. A later
read through `6/219` still needs the service of that entry. Both arms
reject all 40 current `role` matches at the rootward link.
[Verified local comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/role-scoped-seed-20261214/role-verification.txt)

The observed bodies at 219 and 223 have 440 matching ordered trace
records each, including 19 work pops, 44 operation results and 24 C5
queries. Both first reach point 61 with the same raw fact. Entry 219
delivers the `participants.MapValue` result at event 24897. Entry
223 first computes that raw result at event 25313. A mirror from
223 to 219 at the native rank would deliver it late.
[Ordered body comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/role-scoped-seed-20261214/observed-body-comparison.txt)
[Earlier delivery](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/role-scoped-seed-20261214/observe/conductor/bidi/oracle-history.jsonl:24897)
[Later raw result](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/role-scoped-seed-20261214/observe/conductor/bidi/oracle-history.jsonl:25313)

Both launches stop at the diagnostic F5 limit with the same seven
confirmed fingerprints. The selected scoped F3 permission rows
agree. The project F3 frontier counts differ between launches. The
descendant trace is bounded. Shared execution and later scoped
record use remain open.
[Observe launch](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/role-scoped-seed-20261214/observe/tables.md) ·
[Omit launch](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/role-scoped-seed-20261214/omit/tables.md)

## Shared FLOW C5 prototype

`cdfe3c7e2` builds one C5 plan for the normalized STAR origin language
at a scoped entry. For a common single-leaf FLOW packet it evaluates
each compatible output program once. It keeps the origin support,
physical exit, and native row order for each result.

The Conductor boundary replay checks 268 captured queries in 64
groups. Direct C5, prepared C5, and the family plan reproduce all 88
admitted packets in native order. Prepared C5 reuses 16 plans for
the full replay. The family operator interns zero initial keys.

| Count for the replay | Native prepared C5 | Family C5 |
| --- | ---: | ---: |
| Entry postings read to build the plans | 112 | 28 |
| Field cut calls during the queries | 88 | 18 |
| Result occurrences by origin and physical exit | 88 | 88 |

Seven focused tests passed. One test also reproduces the saved
opposite `getTaskType` read for both native caller origins. Eight
multi-leaf queries remain outside the C5 capability. The prototype
uses the native materialized row index. Actor integration, target
service, and project gates remain open.
[Counted replay results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-descendants-20261214/counted-replay-results.xml) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/scoped-flow-c5-tests-rerun.log)

## Whole FLOW packets at scoped exits

`d8fa006b4` adds whole-packet packing before C5 cuts. Each origin in
the support must own the complete FLOW packet. Keep the physical exit,
origin support, and row order on each output. Of the 276 captured
queries, eight use five-leaf packets. Direct C5, prepared C5, and
family C5 reproduce all 104 ordered admissions. Family C5 makes 20
field cuts. Each native path makes 96. Family C5 reads 28 postings at
setup. Prepared C5 reads 112. The family operator interns zero initial
keys.

A WO/ANY leaf above the admitted exit can become RW. A WO/ANY leaf
below the prefix keeps its kind. The packet test checks both ordered
headers against native C5. The descendant trace also shows a cut that
removes the shared `LLMResponse#result` suffix from two leaves and emits
one two-leaf WO/ANY packet at exit 56 of block 6, entry 219.
[Replay and counters](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/scoped-flow-c5-packet-tests/TEST-org.opentaint.dataflow.bidi.ScopedFlowC5NativeReplayTest.xml) ·
[Descendant trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/history-descendants-conductor-20261214/conductor/bidi/oracle-history.jsonl:21679)

## Scoped publication experiment

The ordered replay of `e4c940910` reproduces all 88 FLOW deltas from 104 C5
admissions. The final basis has 24 FLOW rows. The DEMAND subset
matches at each exit, origin, and conclusion base. An offline grouping
of equal packet heads reduces 104 offers to 97 slices. The 97 slices
still require 104 updates to distinct prior states.

Withdraw grouping by complete origin state. Let the origins be all
binary words of length `n`. For slice `i`, add `q_i` to the origins
with bit `i = 1`. There are `n` compact output supports. Grouping by
the full set of outputs produces `2^n − 1` nonempty regions. The
reduced test gives 7, 31, and 127 regions for 3, 5, and 7 slices.

Rank belongs to the event that uses the packet. In the descendant
trace, the same packet at exits 56 and 66 gives fresh CURRENT
deliveries at events 24814 and 24912. Three other fresh deliveries
occur between them. A second pair of equal packets publishes at
17118 and 17123. A child delivery at 17119 supplies the second
publication. The retained basis also needs the native order
across conclusion bases when a consumer can observe it.
[Publication replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-flow-publication-20261214/TEST-org.opentaint.dataflow.bidi.ScopedFlowPublicationNativeReplayTest.xml) ·
[CURRENT delivery trace](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/history-descendants-conductor-20261214/conductor/bidi/oracle-history.jsonl:24814)

## Output-first scoped publication

`52f66838d` stores one origin language per output path in an isolated
STAR FLOW header at one physical exit. An offer has origin support `S`
and output language `T`.

```text
Δ = (S × T) − R
R := R ∪ (S × T)
```

Keep `Δ` and its native rank together. The test reproduces 20 Conductor
NORMAL STAR publication deltas and two CURRENT reads at distinct exits.
For 20 binary fields, the reduced test stores 10,485,760 pairs in 20
output columns and 401 origin trie nodes. It creates zero scalar
origins. The NORMAL rule requires prefix-free origins. The captured
boundary has zero DEMAND STAR publications.
[Publication tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-flow-columns-20261214/TEST-org.opentaint.dataflow.bidi.ScopedFlowColumnsTest.xml)

`a61a6e254` shares the pure CURRENT FLOW image without interning the
premise. The replay matches 60 captured candidates, including 40
positive applications. Exact sharing within each scope uses 15
evaluations. Native exit and recipient ranks stay with the callbacks.
The focused suite passes 102 tests. Combined actor use, record
persistence, and project cost remain open.
[CURRENT replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-current-20261214/final-results/TEST-org.opentaint.dataflow.bidi.ScopedCurrentNativeReplayTest.xml) ·
[Focused suite](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-current-20261214/final-tests.log)

## Scoped DEMAND ANY publication

`7b7c19f0f` accepts one offered output path from an isolated
prefix-free language at one physical exit. The kind is RW or WO.
The mark exclusion is empty or one fixed mask. For each affected
origin at that path, join the kinds and intersect the masks. Keep
the exact support of each changed label at the offer rank.

The Conductor boundary has 76 such offers at seven paths. The
replay matches 60 ordered native deltas and 44 final cells. The
native tests also compare 16,384 offers across short traces.
Incomparable masks can make a native delta depend on a sibling path.
The native order of final headers can depend on offer order. The
component covers single-path delta and member reads. Ordered
handoff and general mixed-header publication remain open.
[Native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-demand-any-columns-20261214/TEST-org.opentaint.dataflow.bidi.ScopedDemandAnyNativeReplayTest.xml) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-demand-any-columns-20261214/TEST-org.opentaint.dataflow.bidi.ScopedDemandAnyColumnsTest.xml)

### Stirling-PDF growth trigger

At the B4 method root, C5 admits 1,800 DEMAND ANY packets on 52
prefix-free paths. Of these, 173 have multiple paths and six use RO.
All have the same mark mask. Thirty-six final RW pairs require a
multi-path RW offer. The singleton capability misses these updates.

`c8085f749` joins kinds on the fixed-mask output columns. The native
replay matches all 506 DEMAND deltas and 468 final pairs. This
includes 62 wide deltas. One rank can give different origins different
kinds. An offer is atomic and requires at most one delta header per
origin. The same owner also has masked NORMAL rows and a raw EXACT/STAR
collision at NZ1.
[Wide RW witness](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-complete-trace/live-B4.tsv:47445) ·
[Native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-any-publication-20261214/TEST-org.opentaint.dataflow.bidi.FixedMaskAnyNativeReplayTest.xml)

`9e293a9ca` makes a frozen handoff product when each output supports
the complete origin language and every final kind is RW. Its two
roots reproduce all 468 projected pairs from the nine native
providers. The constructor emits zero scalar pair rows. A reduced
test counts `2^80` logical pairs without opening them. The 26 focused
tests pass. Native provider selection, retained producer metadata,
and ordered queries still need a live driver adapter.
[Native handoff replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-any-publication-20261214/handoff-product-results/TEST-org.opentaint.dataflow.bidi.StirlingFrozenHandoffNativeReplayTest.xml) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-any-publication-20261214/handoff-product-tests.log)

### Native handoff shadow

`390828344` checks the complete B4 ROOT handoff input before
compaction. In a Stirling-PDF PJ/PR/K8 control, the shadow recognized
one owner. Its nine providers gave the exact 468 native rows, in
native insertion order. F5 completed and B6 started before the
diagnostic stop. The shadow compared the built snapshot and left
current C2/C5 reads on the native index.
[Live shadow](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/shadow-stirling/Stirling-PDF/bidi/analyzer.log:793)

`85e1fc2a8` installs this product behind a flag. Native C2 walks the
entry language. C5 matches the entry prefixes and selects the exits
in native provider order before the native restriction and cut. The
Stirling-PDF run installed 52 entries and nine providers at B4 with
zero scalar pair rows. It completed B6. F7 reached the deadline after
472.40 s at 9.90 GiB sampled RSS. The launch returned 33 of the 36
reference fingerprints. This launch tested the handoff under PJ/PR/K8.
[Live installation](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/product-on-stirling/Stirling-PDF/bidi/analyzer.log) ·
[Iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/product-on-stirling/tables.md)

F7 stayed at 5,667 events with seven in flight for 462 s.
The same-revision flag-off control also timed out in F7 and returned
the same 33 fingerprints. Both profiles spend more than 98% of Bidi
execution samples in `offerChild → replaySaved`. The archived native
PJ stall has the same hot path.
[Profile comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/f7-stall.md)

| Stirling-PDF measure | Product off | Product on |
| --- | ---: | ---: |
| B4 handoff seconds | 1.323 | 1.221 |
| B4 seconds / peak GiB | 20.16 / 9.61 | 18.58 / 9.43 |
| F5 seconds / peak GiB | 3.55 / 9.63 | 4.41 / 9.48 |
| Driver seconds / launch peak GiB | 1054.57 / 10.06 | 1056.16 / 9.90 |

The two launches show exact finding equality at the timeout. The
reference launch reached F11 with 36 findings. The product test leaves
the full time, memory, and completion gates open.
[Matched timings and RSS by iteration](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/paired-stirling.md)

The saved-match shadow `1fbf4af65` uses the pinned product-off settings.
It completes F7 in 3.61 engine seconds. The archived product-off F7
timed out after 474.46 engine seconds. All 38 observed `2/80` offers in
the shadow fall outside the exact-input selector. The stalled replay
class has no measurement in this launch. The shadow reaches the F11
run limit with the same 36 fingerprints as CURRENT and PJ/PR/K8.
B6 still takes 516.13 s / 9.63 GiB with handoff.
[Counter check and matched pins](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-f7-replay-match-shadow-20261215/native/verification.json) ·
[Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-f7-replay-match-shadow-20261215/native/tables.md)

The native C2 and C5 tests passed in both policy modes. The F5 replay
matches native order, PD5, exit cut budgets, and direct and prepared C5
results. The scalar typed request limit still rejects a nine-row fiber.
The complete native F5 trace had zero offers for this owner. The replay
measures query equivalence and local work.
[PJ/PR/K8 tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/active-tests.log) ·
[KEEP tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/active-keep-tests.log) ·
[F5 trace check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-f5-trace/live-F5.verify.txt)

### B6 TAINT point admission

`aa5c3a2bb` observes the native admission at
`SettingsController#updateConnectionsSettings` in the late-no-PJ arm.
B6 has 6,164,964 point offers at this owner and 33,612 eligible singleton
adds at method entry. All eligible adds publish exactly their offered
delta. No header rewrite occurs. The 33,612 self-cover and 67,224
cross-cover checks leave the rows intact. The largest RW row has 19,607
logical trie positions.

A bounded check on the captured first-pass transaction visits 12 nodes
and follows nine edges, including the offered singleton path. Both old
paths miss before the descendant check. This verifies the check on one
actual admission. The native run still executes every cover operation.
[Native counts and typed transaction](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-b6-taint-admission-shadow-20261215/native/Stirling-PDF/bidi/analyzer.log:920) ·
[Bounded check on the captured transaction](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-b6-taint-admission-shadow-20261215/predicate-replay.md)

The shadow reaches the F11 run limit and matches all 36 fingerprints
of its pinned late-no-PJ reference. B6 takes 517.30 s / 9.59 GiB
with the observer and 492.49 s / 9.38 GiB in the reference. The bounded
check remains an offline replay.
[Matched report and B6 measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-b6-taint-admission-shadow-20261215/native/verification.json) ·
[Iteration timings and RSS](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-b6-taint-admission-shadow-20261215/native/tables.md)

The bounded check at `7929db6bc` matches all 33,612 native ordered
admissions and deltas. It makes 285,252 prefix probes and visits zero
descendant nodes. The late-no-PJ shadow reaches F11 with all 36 pinned
fingerprints. B6 takes 496.21 s / 9.56 GiB.

The active arm commits all 33,612 certified offers and skips their
canonical cover passes. It reaches the same F11 end with all 36
fingerprints. B6 takes 513.52 s / 9.39 GiB against 492.49 s / 9.38 GiB
in the native control. Driver time rises from 707.95 s to 737.95 s.
Launch peak RSS falls from 9.66 GiB to 9.63 GiB. The rule fails the
wall-time gate and is withdrawn. Each arm has one launch.
[Per-run timings, RSS, and verifier results](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-b6-singleton-cover-20261215/measurements.md)

### Current request region

`933ec1784` reads one bounded FLOW STAR leaf from the current ROOT
snapshot. Let `A` be the native entry language, `q` the caller path,
`E` the caller exclusion, and `L` the field limit.

```text
S(q,E,L) = { q·f·s ∈ A | f ∉ E and countedDepth(q·f·s) ≤ L }
```

For each selected path, the raw and NZ1 keys are the same plain
NORMAL STAR. Read local C2 rank from the source graph. The source order
can change if a new index uses only the filtered fields. Preserve the
caller's mask for the recipient. The query requires the current
opposite-direction epoch and stops at epoch close.

The two captured Stirling-PDF B4 offers each select eight of the nine
entry paths. The replay matches their ordered origins and all 14 C5
permissions per origin, including seven root permissions. The reduced
test selects one rank from 2³¹ exact origins with 128 field probes and
zero leaf walks or initial keys. All nine focused tests passed.
Live family execution and rank across ordinary and family offers
remain open.
[B4 offers and native C2 order](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-complete-trace/live-B4.tsv:24842) ·
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-native-product-handoff-20261214/request-tests-results.log)

### F3 product and already admitted work

`a545a5107` recognizes the forward handoff for Stirling-PDF
`getNestedProperty`. The masked RO return has one root and eight
field paths. The seven providers project to RW under PD5. The live
shadow matches all 63 selected pairs in native order. The active
store installs them with zero scalar pair rows. The KEEP fixture
also preserves each producer's original mask and RO kind.
[Native shadow](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forward-product-20261214/shadow-stirling/Stirling-PDF/bidi/analyzer.log:779)

`5b9d18525` checks `S ⊆ O`, where `S` is the strict request
support and `O` is the callee's already admitted raw NORMAL STAR
origins on the same runner. The graph read shares the native MAY
application and preserves the ordinary C2 ranks. The control
observes two B4 offers. All eight projected starts were duplicates
at each offer. The isolated test uses PJ/PR/K8 for other work.
[Ownership observations](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forward-product-20261214/active-stirling/Stirling-PDF/bidi/console.log:1648) ·
[Fourteen focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forward-product-20261214/owned-tests.log)

The reuse launch omits those 16 duplicate starts. Both launches
complete B4 and F5 with equal handoff and target counts. In each
launch, the B4 shadow matches the 468 native pairs. B4 takes
19.17 s / 9.66 GiB in the control and
19.73 s / 9.52 GiB with reuse. Both diagnostics stop after F5.
The result verifies live admission reuse at these offers. Full
report equality and a time or memory improvement remain open.
[Matched request launches](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-forward-product-20261214/owned-comparison.md)

## OWASP root token lookup

`adc125845` reuses the actor's root membership in KEEP. Before the
change, 377 of 440 B4 stack samples reached one of four token
callbacks that scanned the immutable root list. After the change,
zero of 49 B4 samples reached those callbacks. The actor keeps the
same token checks and records. [Original samples](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/owasp-b4-samples/results.txt) ·
[Cache samples](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/owasp-b4-samples/cache-results.txt)

| OWASP measure | Original KEEP | KEEP with cached membership | PJ/PR/K8 |
| --- | ---: | ---: | ---: |
| B4 engine seconds | 7.05 | 1.95 | 1.64 |
| B4 seconds with handoff | 7.76 | 2.53 | 2.31 |
| Driver seconds | 185.96 | 183.00 | 173.66 |
| Launch peak GiB | 9.56 | 9.63 | 9.57 |

Both KEEP runs ended at F7 and matched all 2,633 fingerprints.
B4 recorded 31,619 token events before the change and 31,606
after it. Each run recorded 2,766 eligible events and zero pending
tokens at the barrier. The cache reduced B4 time. The full launch
still exceeded the PJ/PR/K8 time and memory. This flag has project
data for OWASP only. [Full timings, memory, and findings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-project-comparison/root-token-owner-owasp-20261214/tables.md)

All 36 focused tests passed. The native source proof and its two
receipts match original KEEP. The acyclic outcomes, ESS records, and
220 delayed g4 and g10 checkpoints also match.
[Focused tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/token-owner-tests/summary.txt) ·
[Semantic comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-history-oracle-20261214/token-owner-tests/semantic-comparison.txt)

With the root-limit gate at `ced94d529`, OWASP proves that nine
distinct roots exceed the source proof's limit of eight in B4 and
B6. Both iterations omit all source planner descriptors. OWASP reaches
F7 with no demand and the same 2,633 fingerprints. B4 takes
2.390 s / 9.472 GiB. The driver takes 180.720 s and peak RSS is
9.529 GiB. PJ/PR/K8 takes 173.661 s / 9.571 GiB. Of the 7.058 s
driver difference, 6.622 s occur in F1–F3. This trial passes the
finding, end, and memory gates. It fails the time gate. The cached
control predates the full archive, so this comparison leaves the
gate's isolated wall-time effect open.
[Per-iteration timings](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-owasp-transitive-root-gate-20261215/measurements.md) · [Verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-owasp-transitive-root-gate-20261215/native-active/verification.json)

`5e8e0b174` checks source planner activation before it searches the
root list. The focused trace matches all 32 control lines. F1–F3
execution samples in the root-list search fall from 619 of 7,496
to zero of 6,993. Their combined time falls from 173.780 s to
167.614 s in the two launches. The archive has 1,086 slots at F7 in
both launches. OWASP again reaches F7 with no demand and matches
all 2,633 fingerprints. The driver takes 174.309 s and launch
peak RSS is 9.539 GiB. This exceeds PJ/PR/K8 driver time by
0.647 s and uses less peak memory. It exceeds both CURRENT
measures. The timing comparison uses one launch per revision.
[Per-iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-owasp-root-check-order-20261216/native-active/tables.md) · [Profile counts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-owasp-root-check-order-20261216/profile-comparison.json) · [Verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-owasp-root-check-order-20261216/native-active/verification.json)

## Reduced case scalar slot peaks

`4b5fb80ac` caches the imported path relation by taint trie root.
The request still uses the typed header of its live packet. This
removes the cache's native fact keys. The deep case peak falls from
71 to 54 scalar slots in B6 and from 94 to 70 in B10. All 112
measured cells fit the existing caps. Three native tests pass and
all 14,228 ordered events match. Conservative bounds still exceed
the cap in some cells. This trial has no project timings or RSS.
[Measured slots, bounds, and work](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-geometry-cache-20261215/README.md)

At B4, B6, and B10, the barrier bound adds three overlapping
reserves of 38, 18, and 66 slots. The remaining counted slots are
20 at B4 and 23 at B6 and B10. The next measurement needs actual
simultaneous rows and postings at origin construction, group
selection, and proof replacement. The F5 engine bound has a
separate 16-slot reserve for a TAINT lane.
[Measured owners, reserves, and caps](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-root-geometry-cache-20261215/inventory.tsv)

`ae86feb56` measures the containers at projection, native provider
selection, and export in all 112 selected cells. The B4 selection
sample peaks at 40 slots against a cap of 54. The B6 and B10
samples peak at 43 against caps of 66 and 90. All 14,228 ordered
events and ten end receipts match the previous suite. The
conservative maximum remains 145 until the source bound covers
the intervals between samples. The engine bounds also exceed
their caps in B4, F5, and B6.
[Phase inventory](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-handoff-slot-phases-20261216/phases.tsv) · [Exact comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-handoff-slot-phases-20261216/comparison.txt)

`04ad8e8d3` records independent engine and barrier peak vectors.
The deep-route engine peaks at 83, 67, 104, and 112 in B4, F5,
B6, and B10. Each peak includes 32 reserved point, conclusion,
and TAINT lane slots. At B6, 20 registered query-group slots
and 18 native point slots also coexist. All 112 selected
estimates and 14,228 ordered events match the prior audit.
[Engine and barrier peaks](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-engine-slot-peak-20261216/README.md)

The guarded point-reserve shadow `cf767bf26` keeps the same 14,228
ordered events. Its F5 engine estimate is 51 slots for the deep
route and 59 for the no-route case, against a cap of 60. B4 still
estimates 67 against 54. The deep B6 estimate is 88 against 66.
The shadow leaves the original upper estimate available for comparison.
[Joint reserve shadow](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-joint-point-slot-shadow-20261216/shadow.tsv)

`ed71b7f4d` releases each group after its ordered inputs become
graph relations and before native callbacks. It releases 20
group slots across B6 and 28 across B10 in the deep route.
The engine upper estimates fall from 104 to 97 and 112 to 103.
All 14,228 ordered events match. The measured lower peaks stay
at 54 and 70. The full scalar cap remains open.
[Group release comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-release-query-group-20261216/comparison.txt) · [Slot estimates](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-release-query-group-20261216/inventory.tsv)

`58882b7e9` measures both changes in one native run. The combined
shadow fits the engine cap in 104 of 112 cells and preserves
all 14,228 ordered events. B4 still estimates 67 against 54.
B6 estimates 81 on the deep route and 75 on the no-route case
against 66. The original barrier estimate stays open.
[Combined engine evidence](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-joint-point-and-release-20261216/README.md)

### Active reduced memory and work

| Component | Native evidence |
| --- | --- |
| Point owner | The one-root census exposes a two-slot B6 margin. Three base-directory posts exceed it. Direct base columns remove those posts. The active point owner lowers the B4 engine estimate from 83 to 50, deep B6 from 97 to 60, and no-route B6 from 91 to 54. [Census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-compact-point-census-20261216/README.md) · [Direct columns](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-zero-point-base-columns-20261216/verification.json) · [Active point](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-zero-point-active-20261216/verification.json) |
| Outgoing builder | Finish preparation before freezing the builder. The B4 builder checkpoint falls from 59 to 25 slots, with 51 at transfer. B6 falls from 62 to 28, with 54 at transfer. [Builder phases](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-handoff-export-release-20261216/builder-phase.tsv) |
| ROOT control selector | For up to three unit origins, use the last native origin in each ordered control class for both witnesses. The active mask keeps certificate order in all 112 handoffs and restores the native key allowance. The B4 and B6 barrier estimates fall from 142 and 145 to 54 and 57. [Ordered selection](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-unit-root-order-mask-20261216/selection-phase.tsv) |

The combined active pair meets the `M` and `A` caps in all 112
selected cells. The native control meets 76 memory caps and all
112 key caps. All 14,228 effect events agree by typed content and
order. The graph shares equal subtrees in 626 events, so the
serialized node IDs differ there. The larger untraced native
F14 case has one more offer and two more productive offers, with
identical compared lineage fingerprints.
[Integrated reduced trial](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-point-root-mask-20261216/README.md)

| Reduced run | Native M upper | Active M upper | Cap | Active A upper |
| --- | ---: | ---: | ---: | ---: |
| B4 deep route | 142 | 54 | 54 | 14 |
| B6 deep route | 145 | 60 | 66 | 36 |
| B6 no-route | 145 | 57 | 66 | 46 |

`0e23c5d65` charges the point graph and source import and decode
operations in the frozen work units. Total work rises 4.71%.
Maximum active `W/(r+1)²` is 2,397.06 against the cap of 8,192.
`a5e2a248f` reuses the offered packet when the fresh typed header
and subtree agree. All 1,916 emitted packets qualify in the 112
selected cells. The experiment saves 18,902 decoded node visits and
29,636 arc visits, and cuts work by 1.70% from reuse-off. Work stays
2.94% above the native baseline. Both arms pass 20 tests and keep
the memory estimates, key estimates, and ordered effects.
[Source work verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-point-source-meter-20261216/verification.json) · [Packet reuse verification](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-point-reuse-input-20261216/verification.json)

`bc00a6b58` measures the B6 `SettingsController#updateConnectionsSettings`
ROOT store in Stirling-PDF. All 6,164,964 offers have nonzero premises.
Of these, 6,127,715 are plain DEMAND ANY TAINT. The measured store
has zero candidates for the ZERO point owner. B6 takes 501.79 s /
9.56 GiB, compared with 492.49 s / 9.38 GiB in the pinned control.
The launcher stops after joined B6. Other stores and the terminal
project gates remain open.
[Store census and iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-b6-zero-point-census-20261216/native-b6/verification.json)

## Stirling-PDF F7 requests for B4 demand

The native late-no-PJ shadow completes F11 with the same 33 confirmed
and three provisional fingerprints as CURRENT and PJ/PR/K8. B6 takes
504.46 s / 9.53 GiB and F7 takes 7.71 s / 9.65 GiB. The driver takes
712.62 s and the launch peaks at 9.78 GiB. The pinned late-no-PJ arm
takes 707.95 s / 9.66 GiB. The shadow adds archive capture and the
F7 probe in the same launch.
[All iteration measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-f7-live-fiber-observe-20261215/native-late-no-pj-shadow/tables.md)

All 36 frames reach the recorder. The probe binds 76 B4 offered-only
candidates absent from current input to four ordinary F7 starts.
All four starts deliver. Two reach C5 at exit 80. The shadow tests
the candidates one at a time on native raw inputs. It finds 18
additions that resident actor results do not cover, across 12 native
queries. Five queries have multiple additions. All added packets
have distinct typed values within their query. The shadow gives
13 DEMAND packets and five NORMAL packets. Three NORMAL packets
come from the start whose PD5 stays RW. The native run publishes
its regular results.
[Native receipt check](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-f7-live-fiber-observe-20261215/native-late-no-pj-shadow/verification.json)

At one of these starts the joined PD5 stays RW with an empty exclusion.
The offered-only RO branch from `var(21).Matcher.pattern.*` to
`var(23).Matcher.input.[ro-any]` matches the earlier B4 trace with
the same types, mask, and physical port. Appending this branch in
shadow gives one additional result after one native C5 result.
Same-launch B4 producer factors and combined C5 service remain open.
[Cross-launch typed match](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/eml-f7-live-fiber-observe-20261215/native-late-no-pj-shadow/earlier-b4-support.json) · [Earlier B4 input](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-leaf-flow-20261215/scalar/Stirling-PDF/bidi/console.log:10717)

The reduction at `b7bfc9884` replays three observed permission rows
from one F7 C5 query. The shallow exit first gives one publication.
The deep exit first gives three. Both orders give the same final
store and offered membership. All 19 focused tests pass. Retained
membership supplies no order for a later combined read. The live
probe checks both orders against the same native resident state.
[Focused order and cover tests](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/focused/results/TEST-org.opentaint.dataflow.bidi.StirlingF7ScopedFiberTest.xml)

The capture at `ba535022e` reaches F11 with all 36 reference
fingerprints. It records all 382 F7 DATA rows and 13 C2 entries at
`2/20`. One old B4 offer has three observed F3 parents with exit
budgets 1, 2 and 2. Duplicate packet-kind fields cause nine recorder
errors. The native run completes, but the incomplete C5 and actor
frames fail the combined replay gate. B6 takes 659.24 s / 9.44 GiB
in this instrumented run.
[Retained authority and parent receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-shadow/partial-receipts.json) · [Per-iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-shadow/tables.md)

The corrected capture at `fd37d8e4` seals F7 with all 442 frames.
It links the retained B4 offer, its empty publication delta, its actor
cover, and its three F3 providers. At native rank 2, physical C5 query
35 has one baseline result and three retained candidates. The detached
oracle matches scalar and prepared C5 for all three explicit orders.
Current and joined PD5 are RW. In the scratch actor, shallow first
gives one publication and deep first gives three. Both orders give the
same final packets. A live read still needs a rule for publication
order and exact request authority.
[Native F7 receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-shadow-recorder-fixed/verification.json) · [Detached native replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-replay-recorder-fixed/results/TEST-org.opentaint.dataflow.bidi.StirlingF7NativeOverlayReplayTest.xml)

At physical query 20, the replay includes the candidate with the
observed B4 cover and all three F3 parents. One native baseline and
both retained candidates replay in both orders. Shallow first gives
one publication and deep first gives two. The final packets match.
[Replay of the linked offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-replay-linked-offer/results/TEST-org.opentaint.dataflow.bidi.StirlingF7NativeOverlayReplayTest.xml)

`b1379e7e7` indexes archived FLOW occurrences by producer port,
normalized premise and typed offer header. It borrows the offer
roots and tests the requested path. The reduced F7 query 20
replay keeps the covered B4 occurrence and its three F3 providers.
The index and the scan return the same occurrence objects in the
same order. The reduced fixture visits four of eight occurrences
and probes four trie children. All 14 focused tests pass. The
original native trace scanned 4,338 transactions. The native
indexed bucket size, time and memory remain unmeasured.
[Exact occurrence lookup](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-b4-occurrence-index-20261216/README.md)

Two full-PJ snapshots contain 404 and 436 ordered rows at the
same F7 physical scope. Each contains the 382 late-no-PJ
coordinates. Each matches zero of the 18 proposed extra rows
from the changed C5 queries. The tested B4 query-20 offer stays
in history. Its archive membership and a guessed trailing rank
both fail the ordered-reference test. The Conductor row-12
control restores 25 ordered C5 results and 24 CURRENT callbacks.
All six tests pass.
[Typed reference comparison and test](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-order-authority-20261216/README.md)

The full F7 replay matches scalar and prepared C5 for all 18
additions across 12 changed queries and 21 candidate orders. At four
queries PD5 changes from WO to RW while the C2 emission stays equal.
At query 35, six orders give four publication sequences and one final
state. The evidence supports a request-local PD5 join and an explicit
publication order check. It includes actor state for two queries and
a same-launch parent receipt for one addition.
[Full changed-query replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-replay-complete-queries/results/TEST-org.opentaint.dataflow.bidi.StirlingF7NativeOverlayReplayTest.xml)

The request-local C5 suffix at `70f010c2b` uses the frozen current
view and prepares only the supplied extra pairs. It matches all
21 explicit orders. For one order per query, charged operations
decrease from 3,458 to 2,107 against separate single-pair appends.
Builder offers decrease from 18 to zero and leaf paths from 36 to
12. This measures C5 with supplied order. Historical authority and
live publication order remain open.
[Native suffix replay and counters](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-scoped-c5-suffix-20261215/README.md)

At `3758ef2af`, the Conductor B4 replay restores a selected F3 row at
its original rank inside the C5 prefix walk. The local plan copies
zero current DATA rows. It matches 41 C5 queries, 25 ordered results,
24 publications and 24 CURRENT callbacks. Appending row 12 after row
13 changes publication and CURRENT order. All five focused tests
pass. The fixture supplies the original selection ranks.
[Native ranked replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-ranked-scoped-c5-overlay-20261215/README.md)

The corrected shadow reaches F11 `RUN_LIMIT` with all 36 fingerprints.
The driver takes 748.50 s / 9.79 GiB against 748.12 s / 9.64 GiB
for PJ/PR/K8. It adds no active historical delivery.
[Per-iteration comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-eml-f7-lineage-20261215/native-shadow-recorder-fixed/tables.md)

## Open validation

| Gate | Current evidence and remaining check |
| --- | --- |
| Demand custody | Selected tests preserve post-C5 offers, including empty deltas, publications, and target-only owners. Complete parent links and occurrence order across all native and compact producers remain open. |
| Historical use | Reduced g4 and g10 restore the missing service with a request-local opposite permission. Project traces lack a complete older-opposite authorization and ordered delivery. |
| Family service | Selected native replays match C2, body, C5, and publication order. Stirling attaches both AuthController ranks and receives both replies. The next UserController scope rejects before joined completion. Conductor still rejects scoped requests. |
| Physical work | The reduced F31 executor measures bounded samples and no PJ starts. The conservative scalar slot cap and the broader executor work remain open. |
| Project gates | OWASP matches the findings and end condition and exceeds the driver time gate. Conductor and Stirling-PDF have partial findings. Full KEEP end, time, and memory comparisons remain open. |
