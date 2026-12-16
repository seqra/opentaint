# R1 KEEP investigation handoff

Paused on 16 December 2026. KEEP is a prototype. Demand membership capture works for native producers. Complete support capture, request service, and the project acceptance gates remain open.

## Current state

`RetainedDemand` keeps selected handoff roots and available support from F3. This includes removed DATA roots that can contribute to the joined entry permission, PD5. From B4, `FullDemandArchive` keeps three native relations per completed producer: post-C5 offers, including empty deltas, published DEMAND deltas, and admitted `DemandTarget` premises. FLOW and TAINT use shared access-path DAG roots indexed by typed premise and output header. REACH and targets use typed premise sets. The producer's physical ports identify archive records. The reversed consumer ports identify handoff roots. An empty active handoff can still seal an archive generation.

The archive preserves native demand membership. Complete ordered parent links before C5 result union, including distinct support for equal offers, still need coverage across all native and compact producers. Related tests preserve contributors at selected ports. [Implemented tree and evidence](/drive-testcomp/opentaint-go-rules/opentaint-w3/docs/reports/summary-application-project-performance-20261211.md:60)

| Area | Verified result | Evidence |
| --- | --- | --- |
| Retained service | In g4, binding the retained budget-4 permission to the same F5 start restores its depth-4 child. In g10, a request-local opposite F3 permission restores the F7 finding. General authorization and delivery remain open. | [g4](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-g4-flow-transaction-20261215/README.md) · [g10](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-automatic-singleton-20261214/README.md) |
| Reduced work bounds | The combined point and handoff prototype meets the memory and new-key caps in 112 selected cells. It matches 14,228 ordered effects. The packet reuse variant charges 2.94% more work than the native control and stays within the reduced work cap. Project-wide bounds remain open. | [Memory and keys](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-point-root-mask-20261216/README.md) · [Work accounting](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-point-reuse-input-20261216/verification.json) |
| Conductor | One native B4 capture finds nine unowned JavascriptEvaluator keys. Another finds the same nine keys already owned through ordinary admission. A focused replay parks the first unowned rank before its child call with one counted delivery, one owner Work reservation, and zero new initial keys. The child service gate remains open. | [Unowned body](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-native-body-20261216/native-b4/receipt.json) · [Owned and queue receipts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-ordinary-queue-20261216/native-b4/receipt.json) · [Prefix replay](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-prefix-replay-20261216/README.md) |
| Stirling-PDF | Active `14d5ebe21` delivers both AuthController replies and reaches the next receiver. The attachment adds zero ROOT keys or starts. The receiver makes four fresh ordinary admissions. A UserController offer at `2/48` stops F5. The same strict ROOT permission occurs at `2/45` before admission. The `2/48` observer has a partial receipt because global key inventory changed during capture. | [Live attachment and receiver](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-attach-20261216/active-f5/receiver-and-next-stop.json) · [UserController offer](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-usercontroller-rejection-20261216/native-f5/usercontroller-rejection.json) |
| Saved-service completion | `c365396ee` passes 20 focused tests. The two-unit fixture keeps the requests scheduled through remote DATA and its descendant Work. Healthy quiescence settles the accepted and C5-empty cases. A rejected delivery leaves both pending. The live Auth trace shows two ROOT origins can share a child key, so that child key alone cannot certify ROOT settlement. Production receipt binding remains open. | [Two-unit fixture](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-saved-root-drain-receipt-20261216/README.md) · [Live receipt scope](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-saved-root-live-drain-20261216/receipt-scope.json) |

The partial Conductor and Stirling-PDF reports follow capability rejections before the baseline findings appear. The g4 and g10 tests identify separate missing-service mechanisms. Full KEEP soundness remains open.

### Worktrees at pause

The campaign is under `/drive-testcomp/opentaint-go-rules/sapp-20261208`. The comparison artifacts remain available for the committed pins. The unfinished changes below stay in their worktrees.

| Worktree | Revision and state | Artifacts |
| --- | --- | --- |
| [Stirling active attachment](/drive-testcomp/opentaint-go-rules/sapp-20261208/wt-keep-mixed-static-follow-on-attach-20261216) | `14d5ebe21`. 19 focused tests pass. Live F5 remains partial. | [Run bundle](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-attach-20261216/active-f5) |
| [Generic scoped ROOT authority](/drive-testcomp/opentaint-go-rules/sapp-20261208/wt-keep-native-scoped-static-root-20261216) | Based on `14d5ebe21`. Uncommitted changes in `BlockRunState.kt`, `FamilyVisibility.kt`, `RunMethodCallServices.kt`, and new `ScopedStaticRootAuthority.kt`. Build and tests have yet to run. The variant checks the actual caller scope and native ROOT authority, then uses the existing counted transport. | [Port comparison](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-usercontroller-rejection-20261216/native-f5/same-run-port-comparison.json) |
| [Saved-service ROOT projection](/drive-testcomp/opentaint-go-rules/sapp-20261208/wt-keep-saved-root-live-drain-20261216) | Based on `c365396ee`. Uncommitted test in `ScopedOrdinaryContinuationTest.kt`. Interrupted after test compilation, with no test result. | [Receipt scope and partial test log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-saved-root-live-drain-20261216) |
| [Conductor node-3 observer](/drive-testcomp/opentaint-go-rules/sapp-20261208/wt-keep-javascript-node3-child-receipt-20261216) | Clean at `b20e9889a`. All 23 focused tests pass. The native diagnostic stopped during the build, before the analyzer started. | [Observer artifacts](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-node3-child-receipt-20261216) · [Partial build log](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-javascript-node3-child-receipt-20261216/native-b4/conductor/bidi/console.log) |

## Specifications

The specification defines the run boundary and application rules. Idea II and the KEEP design give the model. The design guide defines the acceptance process. [Summary application, §6.1](/drive-testcomp/opentaint-go-rules/opentaint-w3/spec/summary-application.md:258) · [Idea II](/drive-testcomp/opentaint-go-rules/opentaint-w3/demand-idea.md) · [KEEP design](/drive-testcomp/opentaint-go-rules/opentaint-w3/docs/design/r1-reversible-refinement-forest-20261210.md) · [Design guide](/drive-testcomp/opentaint-go-rules/opentaint-w3/spec/design-guide.md)

| Runs | Analysis | Demand history |
| --- | --- | --- |
| F1–F3 | Native PJ/PR/K8 policy and field limits. F1 uses the unrestricted native start. | Replace active demand at each handoff. Seed B4 with selected F3 demand and its support. |
| B4 onward | Disable PJ and PR. Keep K8. Use one exact family refinement when required service remains unresolved. | Add every admitted demand relation and its exact support. Retention adds zero analysis starts. |

```text
I_4     = H_3.demand
K_4     = tag(3, selectedDOrigins(H_3), support)
D_r     = offeredD_r ⊎ publishedD_r ⊎ admittedDemandTargets_r
I_(r+1) = H_r.demand
K_(r+1) = K_r ∪ tag(r, D_r, exact ordered support)       for r ≥ 4
```

`H_r` is the native handoff. `I_r` is the active input. `K_r` is the retained history. Each edge keeps its paired field chains, producer, direction, and physical ports. For `x.* → y.f.[rw]` and `x.* → y.g.[rw]`, the caller `y.*` can receive one `x.[rw]` result while both branches and their support stay available for future exact refinement.

Apply current DEMAND through native publication visibility. Apply older DEMAND only from an opposite-direction producer, with exact request authority and a certificate that the service and its order match native behavior. Older same-direction DEMAND supplies lineage only. The native handoff determines whether the driver continues.

## Comparisons

**CURRENT** is the pinned implementation at `74d6b63a0`. **PJ/PR/K8** is `b9b525623` with PJ above-entry projection, PR on projected links, and K8 for saved NORMAL records. **Active KEEP** uses the three committed trial pins below. The project inputs match within each row. Each time and memory pair is driver seconds / launch peak GiB.

| Project | CURRENT | PJ/PR/K8 | Active KEEP | End and findings |
| --- | ---: | ---: | ---: | --- |
| OWASP | 172.28 / 9.52 | 173.66 / 9.57 | 174.31 / 9.54 | All arms end at F7 with no demand and the same 2,633 confirmed fingerprints. KEEP `5e8e0b174` exceeds the time gate. |
| Conductor | 1,039.74 / 10.03 | 1,039.72 / 10.10 | 106.88 / 9.67 | Both controls time out in B6 with the same seven confirmed findings. KEEP `727b0ff3d` rejects in B4 with five partial findings. |
| Stirling-PDF | 732.13 / 9.78 | 748.12 / 9.64 | 79.05 / 9.55 | Both controls reach the F11 limit with the same 33 confirmed and three provisional findings. KEEP `14d5ebe21` rejects in F5 with 29 confirmed and zero provisional. |

Iteration cells below give seconds / sampled peak GiB. Completed times include handoff. Rejection and timeout times cover the observed prefix. A dash means the arm did not reach that iteration. Launch and iteration peaks use separate samplers. The older CURRENT samples for Conductor and Stirling-PDF use about one second between samples. Most other iteration samples use about 0.1 seconds.

| Project | Iteration | CURRENT | PJ/PR/K8 | Active KEEP |
| --- | --- | ---: | ---: | ---: |
| OWASP | F1 | 120.46 / 9.39 | 120.78 / 9.49 | 120.61 / 9.44 |
| | B2 | 31.32 / 9.46 | 32.93 / 9.54 | 33.01 / 9.49 |
| | F3 | 13.84 / 9.47 | 13.45 / 9.54 | 14.00 / 9.49 |
| | B4 | 2.52 / 9.47 | 2.31 / 9.54 | 2.44 / 9.48 |
| | F5 | 2.39 / 9.48 | 2.43 / 9.54 | 2.49 / 9.49 |
| | B6 | 0.99 / 9.48 | 0.89 / 9.54 | 0.92 / 9.49 |
| | F7 | 0.74 / 9.48 | 0.87 / 9.54 | 0.83 / 9.49 |
| Conductor | F1 | 31.71 / 9.51 | 31.84 / 9.55 | 32.54 / 9.50 |
| | B2 | 47.38 / 9.59 | 39.48 / 9.65 | 41.45 / 9.59 |
| | F3 | 50.63 / 9.62 | 27.06 / 9.70 | 27.98 / 9.60 |
| | B4 | 397.79 / 9.71 | 288.68 / 9.83 | 4.88 / 9.65 rejected |
| | F5 | 246.40 / 9.85 | 47.43 / 9.85 | — |
| | B6 | 265.82 / 9.82 timeout | 605.23 / 9.93 timeout | — |
| Stirling-PDF | F1 | 27.56 / 9.30 | 27.15 / 9.42 | 28.22 / 9.42 |
| | B2 | 20.21 / 9.40 | 17.57 / 9.50 | 18.09 / 9.51 |
| | F3 | 4.53 / 9.41 | 5.46 / 9.50 | 5.72 / 9.52 |
| | B4 | 18.49 / 9.41 | 18.65 / 9.51 | 25.28 / 9.54 |
| | F5 | 2.83 / 9.44 | 3.45 / 9.52 | 1.73 / 9.54 rejected |
| | B6 | 535.07 / 9.45 | 490.28 / 9.58 | — |
| | F7 | 7.14 / 9.64 | 5.49 / 9.61 | — |
| | B8 | 36.28 / 9.63 | 49.43 / 9.71 | — |
| | F9 | 4.86 / 9.67 | 5.23 / 9.62 | — |
| | B10 | 70.18 / 9.76 | 113.08 / 9.62 | — |
| | F11 | 4.99 / 9.68 | 12.32 / 9.62 | — |

PJ/PR/K8 and CURRENT have the same end iteration on all three projects. PJ/PR/K8 reaches Conductor B6 sooner and spends more of the same deadline there. Earlier census launches had an external F5 cutoff. The shortened active KEEP times on Conductor and Stirling-PDF measure partial work. [OWASP bundle](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-owasp-root-check-order-20261216/native-active/tables.md) · [Conductor bundle](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-hashmap-two-lane-20261216/live-b4/three-configurations/tables.md) · [Stirling-PDF bundle](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-mixed-static-follow-on-attach-20261216/active-f5/tables.md)

The native late-no-PJ ablation on Stirling-PDF reaches F11 with all 36 fingerprints at 707.95 s / 9.66 GiB. The native archive arm with selected FLOW receipts also reaches F11 with all 36 at 690.13 s / 9.69 GiB. These arms use native active authority. They measure disabling late PJ/PR and selected archive capture. [Late-no-PJ ablation](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/late-no-pj-terminal-stirling-20261215/README.md) · [Native archive arm](/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/keep-stirling-live-demand-tree-20261215/demand-tree/tables.md)

## Goal

Complete a sound KEEP design that preserves all required demand and service without the field enumeration caused by PJ. The logical relation can be exponential. Keep its exact compact representation and bound materialized rows, starts, and field visits. From B4, retaining demand must cause zero PJ starts and PR links. An exact family refinement supplies genuinely unresolved service.

Acceptance requires complete typed membership and ordered support, equivalent findings and end conditions, bounded physical work on the R1 tests, and wall time and peak memory no worse than the pinned baseline on each reference project. Native measurements precede proof and WI classification. The campaign is paused with those gates open. [Full campaign report](/drive-testcomp/opentaint-go-rules/opentaint-w3/docs/reports/summary-application-project-performance-20261211.md)
