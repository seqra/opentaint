# Summary application project performance

## Configuration legend

| Configuration | Summary application | Demand at the handoff |
| --- | --- | --- |
| CURRENT | Pinned head `74d6b63a0`. EA1 emits a broad start above the entry. IA permits that start in the C5 restriction. | Pass the selected demand to the next run. Drop older demand. |
| PJ/PR | PJ projects a STAR caller above an entry to the entry path. PR reads the new rows and targets of that start through its PJ link in MAY form. | Pass the selected demand to the next run. Drop older demand. |
| PJ/PR/K8 | Use PJ and PR. K8 also permits a STAR leaf to read a same-direction saved normal record that lies below it. The read gives D. K8 applies at call replay, loop replay, and loop observation. | Same handoff as PJ/PR. |
| KEEP | Use native PJ/PR/K8 through F3. From B4, disable PJ and PR. Read current D. Read opposite D directly when a certificate covers the required service and order. Use an exact family operation for unresolved service. Continue K8 for saved normal records. | From B4, retain exact D and its lineage. Retained D requires authorization for the current request. |

See the [summary application spec](../../spec/summary-application.md) and [KEEP design](../design/r1-reversible-refinement-forest-20261210.md).

The full PJ/PR/K8 runs use `b9b525623` with `OPENTAINT_PJ_Y1R=true`,
`OPENTAINT_PJ_K8=false`, and `OPENTAINT_PJ_DIAG=false`. The `PJ_Y1R`
switch enables the K8 rule in the landing spec. The `PJ_K8` switch
controls the earlier experimental rule. The native driver uses `FULL`
mark mode and the `REPEAT_RUN1` field-limit schedule.

## Iteration stop and measurement

The earlier Conductor and Stirling-PDF census launches had an explicit
external stop after the F5 handoff. Those runs were set up to observe
F5 and then send `SIGTERM` to the analyzer. The ordinary driver returns
`NO_DEMAND_EDGE` after a complete forward iteration whose handoff has
no outgoing demand. It can also stop at the run limit or time out
inside an unfinished iteration. The stop reason is part of each
comparison. See the [census launch script](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/launch.sh:21).

Each completed iteration time includes the engine and handoff. A failed
iteration shows its engine time to the stop. RSS is the highest observed
process sample inside the iteration. The new launches sample about
every 0.1 s. The archived launches sample about every 1 s. RSS includes
analyzer heap and other resident memory. Launch peak RSS uses the
benchmark harness samples. A dash means no usable measurement.

The OWASP pair uses fresh launches. The Conductor and Stirling-PDF
comparisons use the archived pinned CURRENT launches. The model hash,
test revision, heap, timeout, mark mode, and field schedule match
within each project pair. Each PJ/PR/K8 project has one full launch
on the shared host.
The [iteration data](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/iterations.tsv)
also give engine time, handoff time, the number of RSS samples, and
the largest heap sample after a GC pause in each iteration.

## OWASP

| Iteration | CURRENT s / GiB | PJ/PR/K8 s / GiB |
| --- | ---: | ---: |
| F1 | 120.46 / 9.39 | 120.78 / 9.49 |
| B2 | 31.32 / 9.46 | 32.93 / 9.54 |
| F3 | 13.84 / 9.47 | 13.45 / 9.54 |
| B4 | 2.52 / 9.47 | 2.31 / 9.54 |
| F5 | 2.39 / 9.48 | 2.43 / 9.54 |
| B6 | 0.99 / 9.48 | 0.89 / 9.54 |
| F7 | 0.74 / 9.48 | 0.87 / 9.54 |
| **Driver total / launch peak** | **172.28 / 9.52** | **173.66 / 9.57** |

Both arms completed F7 with zero outgoing demand and the same 2,633
sink fingerprints. Driver time rose 0.8% and sampled launch peak RSS
rose 0.58%. IFDS wall was 224.16 s for CURRENT and 224.31 s for PJ/PR/K8.
[CURRENT log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/current-owasp/OWASP/bidi/analyzer.log) · [PJ/PR/K8 log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/OWASP/bidi/analyzer.log)

## Conductor

| Iteration | CURRENT s / GiB | PJ/PR/K8 s / GiB |
| --- | ---: | ---: |
| F1 | 31.71 / 9.51 | 31.84 / 9.55 |
| B2 | 47.38 / 9.59 | 39.48 / 9.65 |
| F3 | 50.63 / 9.62 | 27.06 / 9.70 |
| B4 | 397.79 / 9.71 | 288.68 / 9.83 |
| F5 | 246.40 / 9.85 | 47.43 / 9.85 |
| B6 | 265.82 (timeout) / 9.82 | 605.23 (timeout) / 9.93 |
| **Driver total / launch peak** | **1039.74 / 10.03** | **1039.72 / 10.10** |

Both arms timed out in B6 and reported the same seven sink fingerprints.
PJ/PR/K8 reduced the completed F3–F5 iterations from 694.82 s to
363.16 s. It reached B6 with more of the deadline remaining and spent
605.23 s there before the timeout. The driver totals are nearly equal.
[CURRENT log](/drive-testcomp/opentaint-go-rules/sapp-20261208/pj/launch-head-conductor/conductor/bidi/analyzer.log) · [PJ/PR/K8 log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/conductor/bidi/analyzer.log)

## Stirling-PDF

| Iteration | CURRENT s / GiB | PJ/PR/K8 s / GiB |
| --- | ---: | ---: |
| F1 | 27.56 / 9.30 | 27.15 / 9.42 |
| B2 | 20.21 / 9.40 | 17.57 / 9.50 |
| F3 | 4.53 / 9.41 | 5.46 / 9.50 |
| B4 | 18.49 / 9.41 | 18.65 / 9.51 |
| F5 | 2.83 / 9.44 | 3.45 / 9.52 |
| B6 | 535.07 / 9.45 | 490.28 / 9.58 |
| F7 | 7.14 / 9.64 | 5.49 / 9.61 |
| B8 | 36.28 / 9.63 | 49.43 / 9.71 |
| F9 | 4.86 / 9.67 | 5.23 / 9.62 |
| B10 | 70.18 / 9.76 | 113.08 / 9.62 |
| F11 | 4.99 / 9.68 | 12.32 / 9.62 |
| **Driver total / launch peak** | **732.13 / 9.78** | **748.12 / 9.64** |

Both arms reached the F11 run limit with the same 36 sink fingerprints.
PJ/PR/K8 completed F7 in 5.49 s in this launch. The archived PJ/PR
launch timed out in F7. The earlier series shows that the stall
depends on row order. The new launch leaves its frequency open.
Driver time increased 2.2% and sampled launch peak RSS fell 0.14 GiB
against the archived CURRENT run.
[CURRENT log](/drive-testcomp/opentaint-go-rules/sapp-20261208/pj/launch-head-Stirling-PDF/Stirling-PDF/bidi/analyzer.log) · [PJ/PR/K8 log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/pj-k8-project-comparison/Stirling-PDF/bidi/analyzer.log)

## KEEP component measurements

The complete KEEP configuration has no project runner. It requires a
family executor for mixed, scoped, static, and child-call work and the
integration of retained D with current permissions. The eligible pure
executor is installed by the reduced test fixture. The ranked prototype
uses current permissions and has a restricted family scope.

| Project | Measured scope | Result |
| --- | --- | --- |
| OWASP | The nominated owner was absent. The driver used native PJ/PR/K8 for every iteration. | Same 2,633 confirmed reports and F7 stop as the paired PJ/PR/K8 control. IFDS wall 224.77 to 226.01 s. Launch peak RSS 9.63 to 9.66 GiB. |
| Conductor | The archived F5 census used PJ/PR/K8. | Full KEEP measurements unavailable. |
| Stirling-PDF | Activate the `getNestedProperty` family at B4. Other late owners use the PJ-off diagnostic. Stop after the F5 handoff. | B4 18.75 s / 9.44 GiB. F5 3.49 s / 9.45 GiB. The selected owner uses two grouped requests and 2,518 physical D-body steps. |

See the [OWASP paired diagnostic](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/nominated-b4-project/nominated-OWASP-compare.txt),
[Conductor census](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/project-typed-group-census/README.md),
and [Stirling-PDF selected-owner measurements](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/late-b4-refinement-project/README.md).

Each cell gives seconds / GiB.

| Iteration | OWASP paired PJ/PR/K8 | OWASP nomination, zero activations | Stirling-PDF PJ/PR/K8 trace | Stirling-PDF one-owner activation |
| --- | ---: | ---: | ---: | ---: |
| F1 | 116.46 / 9.02 | 124.41 / 9.61 | 26.98 / 7.93 | 26.80 / 9.34 |
| B2 | 38.15 / 9.54 | 31.68 / 9.62 | 16.49 / 9.31 | 17.32 / 9.42 |
| F3 | 13.63 / 9.56 | 14.07 / 9.63 | 5.16 / 9.41 | 5.41 / 9.43 |
| B4 | 2.44 / 9.56 | 2.27 / 9.63 | 18.53 / 9.43 | 18.75 / 9.44 |
| F5 | 2.38 / 9.56 | 2.32 / 9.63 | 2.81 (engine) / 9.43 | 3.49 / 9.45 |
| B6 | 0.98 / — | 0.94 / — | — | — |
| F7 | 0.69 / — | 0.74 / — | — | — |

The Stirling-PDF trace recorded F5 engine completion before its
diagnostic stop. The same trace supplies the B4 control at 18.53 s
and 9.43 GiB. The one-owner activation supplies 18.75 s and 9.44 GiB
in the corresponding iteration. The process measurements cover all
owners in each launch.
[Stirling-PDF B4 control](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/stirling-complete-trace/live-B4/Stirling-PDF/bidi/analyzer.log) · [One-owner activation](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/late-b4-refinement-project/live-B4/Stirling-PDF/bidi/analyzer.log)

