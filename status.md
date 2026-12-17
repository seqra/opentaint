# Status, 17 Dec 2026

## Landing spec: PJ + PR + K8 in every run (SPEC rev 2, 17 Dec)

User decision of 17 Dec: option B. Keep PJ and PR in every run (the landing arm); KI1 is a separate core issue; R1
needs a separate design round on the demand representation. The complete landing spec is
[spec/summary-application.md](spec/summary-application.md) rev 2: the semantic scope (§1.3), the run rule and its
evidence (§5), the cost (§6), the landing list L1-L7, the code to remove D1-D8, the tests, the pre-landing checks C1-C6
and the withdrawal condition (§9). Next: the landing commit (engine work, on the user's go).

## R1: reset to a trusted base (DONE: decision B, 17 Dec)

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
| S1 NPRN soundness | DONE | NOT sound: CEX1 `m(x){ret.h.g.k=x}`, `k(x){r=m(x); c.f=r; ret=c}`; 3,916-program corpus: NPRN loses 1,434, ON 1,620, NOPR 1,548 |
| S2 family S | DONE | needs no late analysis: keep the reversed pair with the dual kind + caller read + KD-T (KDX) |
| S3 census | DONE | late PJ-only work 0.08-7.4 % of late steps; most late PJ keys are twins; KI1 associated (7/8 vs 0/4) |
| KDX, KDX-TC, KDL | DONE | KDX loses 725/3,916 (not transitive); KDX-TC 0 lost but keeps 20,019 rows on Conductor B4; KDL (start-level lineage) loses 12 |
| Decision | DONE | user, 17 Dec: option B (keep late PJ and PR; land the spec; KI1 and R1 separate) |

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
| `proto/s1-nprn-cex-20261217` | counterexample tests `S1NprnCexTest` (CEX1-3, corpus families) |
| `proto/s2-family-s-20261217` | KD dual kind, KD-T, injection (`OPENTAINT_S2_*`) |
| `proto/s1-kdx-20261217`, `proto/s1-kdx-tc-20261217`, `proto/s1-kdl-20261217`, `proto/s1-kdl-carry-20261217` | KDX, call-graph closure, start-level lineage, carry |
| `proto/s3-pj-census-20261217` | census counters |
