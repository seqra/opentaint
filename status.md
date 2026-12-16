# Status, 16 Dec 2026

## R1: reset to a trusted base (WAITING FOR THE USER DECISION)

The KEEP prototype of 11-16 Dec (`docs/reports/r1-keep-handoff-20261216.md`, snapshot `d98a2d7dd`; the earlier status
of that work is in `git show d98a2d7dd:status.md`) was made with a model whose implementation we cannot trust. It is
set aside. Its engine code is not reused.

Current note: [r1-keep-reset-20261216.md](docs/design/r1-keep-reset-20261216.md). Data:
`/drive-testcomp/opentaint-go-rules/sapp-20261208/r1/reset/`.

| Step | State | Result |
| --- | --- | --- |
| R0 base facts | DONE | late no-PJ (ON): projects keep all findings, Stirling-PDF F11 665-681 s; tests lose 8 findings (g4, g10, 6 family S) |
| R1 trace g4, g10 | DONE | the late PJ-only start keeps the callee's input pair for one more run |
| R2 arms | DONE | KD (keep, no analysis): family S lost; NOPR: family S lost; NPRN (PJ starts + PR of N rows only from run 4): 0 reports lost, R1 deep 1,184 -> 174; NPRN-ALL: 144 programs lost |
| R3 gates (NPRN) | DONE | full dataflow suite: no NPRN-only failure; projects = landing arm; Stirling-PDF KI1 F7 stall needs the late PJ start (5/5 with, 0/3 without) |
| R4-R5 | WAITING | the user chooses: 1 land NPRN; 2 land ON (accept 8 test losses); 3 more design (bound a late start) |

## Branches (none pushed)

| Branch | Content |
| --- | --- |
| `proto/keep-reset-20261216` (4e4ef608c) | trusted base: landing arm + R1 tests + `OPENTAINT_R1_LATE_NO_PJ` |
| `proto/keep-reset-trace-20261216` | trace prints (`R1_RESET_TRACE=1`) |
| `proto/kd-20261216` | KD prototype (`OPENTAINT_R1_KD=keep|keepread`), 74 lines |
| `proto/nopr-20261216` | `OPENTAINT_R1_LATE_NO_PR` |
| `proto/nprn-20261216` | `OPENTAINT_R1_LATE_PR_N_ONLY` (3 code lines on top of NOPR) |
| `proto/nprn-all-20261216` | `OPENTAINT_R1_PR_N_ONLY_ALL` |
| `proto/keep-reset-{battery,proj}-20261216` | test and launch scripts, no engine change |
