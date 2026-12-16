# R1 KEEP: reset to a trusted base

Status: RUNNING, 16 Dec 2026. Process: `spec/design-guide.md`. Handoff state: `docs/reports/r1-keep-handoff-20261216.md`
(snapshot `d98a2d7dd`). Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/reset/`.

## 1. Why a reset

The KEEP prototype of 11-16 Dec was made with a model whose implementation we cannot trust. Its tip (`14d5ebe21`) adds
14,652 lines in 144 main files to the landing arm. Its status lists about 75 component steps; the cost gates fail;
Conductor rejects in B4 and Stirling-PDF in F5. The rule count grew while the real failure stayed: design guide rule
7 says stop and go back to rule 1.

What we keep from it: the user decision and the direction (below), and the base facts that we re-measure in §3. We do
not reuse its engine code.

## 2. The decision and the direction (user)

* Runs 1-3: native PJ, PR, K8; the native hand-off replaces the demand.
* From B4: no PJ and no PR; keep the demand edges; do not fall back to PJ or EA1; keep the other C2 cells, N, field
  cuts, targets and reports.
* Direction (`demand-idea.md`): the engine already applies an opposite N summary with deeper field chains (a view read
  from above). A similar mechanism is needed for the demand edges: keep the demand edges (transitively for all
  callees) and do not analyze the code again to keep them.

## 3. The trusted base

Branch `proto/keep-reset-20261216` (`4e4ef608c`): the landing arm (PJ + PR + K8, `b9b525623`) + the R1 test + the
gap-search tests and re-pins (`proto/r1-20261210`) + ONE switch: `OPENTAINT_R1_LATE_NO_PJ=true` makes `pjApplies`
false from run 4 (3 lines, `RestrictedInitialPolicy.kt`, taken from `011b51c00`).

Facts to re-measure on it (claims of the handoff):

| # | Claim | Re-measured |
| --- | --- | --- |
| B1 | late no-PJ keeps every report of the reduced sets (110 ES-S5 programs, 26 acyclic variants), with earlier ends | RUNNING |
| B2 | late no-PJ cuts the deep-route R1 growth (1,184 → 52 pairs); the no-route growth (1,734, CURRENT) stays | RUNNING |
| B3 | late no-PJ loses the confirmed finding of g4 and g10 (`WordChunkGapSearchTest`) | RUNNING |
| B4 | late no-PJ on Stirling-PDF reaches F11 with all 36 findings (707.95 s) | RUNNING |

## 4. Plan

| Step | Content | Rule |
| --- | --- | --- |
| R0 | re-measure B1-B4; the full dataflow suite with the switch | 1, 6 |
| R1 | trace g4 and g10: which demand edge goes at B4+, which earlier demand edge (run, direction, method, rows) would keep it, and how a caller fact reads it (position, role) | 1, 3.1 |
| R2 | the smallest rule in the user direction, test first (g4, g10 are the tests); a native prototype that a reviewer can read in full | 2, 3 |
| R3 | gates: the battery, the suites, OWASP, Stirling-PDF, Conductor; acyclic convergence | 4-6 |
| R4 | review against the code; the trivial alternative | 10 |
| R5 | decision (WI), spec text, Lean | 11-13 |
