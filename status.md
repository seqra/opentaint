# Status, 10 Dec 2026

## Current task

R1 campaign: mitigate the field enumeration explosion of the demand in recursion (user request, 10 Dec). Key
observation of the user: the only goal of PJ is to keep the demand edge for the later runs, where it can be refined.
Process: `spec/design-guide.md`. Campaign note: `docs/design/r1-field-enumeration-20261210.md` (last commit
`af394c95e`). Data: `/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/`.

STOPPED on user request. No agent and no project launch is running.

## Progress

| Step | State | Result |
| --- | --- | --- |
| S0 the R1 test | DONE | `PjRecursionFieldEnumerationTest` on `proto/r1-20261210` (`28b2661b0`), a known-failing reproduction. Bound pairs(r) <= 30 + 6r; the deep route must stay confirmed. Landing arm: 1,828 pairs at run 14 (no route), 1,184 (deep route), deep route confirmed. Head: 9-21 pairs, deep route lost |
| S1 census on the projects (real trace) | STOPPED, partial | OWASP: PJ fan-out 1 (negligible). Stirling-PDF (to run 7): max fan 26 per added leaf, no PJ start at a recursive call. Conductor (to run 4 of 5): max fan 56 in recursive SCC methods (`Function#apply` lambdas); one recursive method grows 8 → 63 entries (runs 2 → 4). No README; verdict on H4 not written. Tables: `r1/census/tables-*.md`; branch `proto/r1-census-20261210` (`2a776a3ff`), head port `proto/r1-census-head-20261210` (`5e3b33144`) |
| S2 mechanism | DONE | `r1/mech/README.md`. No-route growth is CURRENT (one D row for each exit and child field; NZ5c budget = exit depth + 1); the head hid it with its IA4 cycle. Deep-route growth comes from PJ through the PR read. The route itself needs 1-6 pairs per run |
| S2 ablations | DONE | `r1/abl/README.md`, switches on `proto/r1-abl-20261210` (`150d40b4a`). H2 confirmed, H1 only for the deep route, H3 refuted. `cap1` (one PJ start per added leaf in one C2 query) bounds the deep route (max 36 pairs) and keeps all measured recall; the no-route growth stays (1,771). Every arm that ends R1 in both tests cuts the refinement back and loses the deep route |
| S3 design and native prototypes | NOT STARTED | planned candidates: (A) PJ1 = native `cap1` with a canonical entry choice, plus adversarial tests (two entries below one added fact that lead to different sinks); (B) for the CURRENT enumeration: a demand merge at the hand-off that keeps the budget of the deepest merged entry + 1 (`exitB` is a measured start point) |
| S4 review, trivial alternative | NOT STARTED | |
| S5 decision, spec, Lean | NOT STARTED | |

## Open decisions for the user

* Scope of P2: the no-route growth is outside PJ (it exists without PJ and appears when IA is dropped). D1: restate
  P2 for the PJ part only; D2: a separate design round for the CURRENT enumeration; D3: both, D1 first. (Note: the
  landing drops IA, so the landing exposes the CURRENT enumeration whatever form PJ takes.)
* Earlier: risk R1 accept or measure; the name of `RepeatedDemandHiddenRenameTest`; the project gate of the landing
  arm `proto/pj-y1r-20261210`.

## Branches and worktrees (none pushed)

* `saloed/bidirectional`: spec `spec/summary-application.md`, notes `docs/design/dataflow-test-changes-20261210.md`,
  `docs/design/r1-field-enumeration-20261210.md`.
* Landing arm `proto/pj-y1r-20261210` (`b9b525623`, worktree `sapp-20261208/wt-pjy1r`).
* Campaign `proto/r1-20261210` (`06eb17e86`, worktree `sapp-20261208/wt-r1`): landing arm + R1 test + gap-search tests
  and re-pins.
* `proto/r1-mech-20261210`, `proto/r1-abl-20261210`, `proto/r1-abl-head-20261210`, `proto/r1-census-20261210`
  (worktree `wt-r1-census`, clean), `proto/r1-census-head-20261210` (worktree `wt-r1-census-head`, clean).

## Next step when resumed

Finish S1 (the Conductor census to run 5 and the H4 verdict), then S3 with the two candidates above, after the user
answers the scope question (D1/D2/D3).
