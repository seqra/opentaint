# Loop emission design progress

Session of 21 December 2026. The baseline is `550bd4dd9` with engine `d0f518c6e`.
The prototype branch is `proto/loop-emission-20261221`. The experiment directory is
`../loop-emission-20261221` relative to the repository.

## Trigger

The two hot Conductor B6 `ParametersUtils.replace` contexts returned no local delta on
5,463,971 of 5,590,184 kept completion attempts. Stirling F7 `decodeMimeHeader` returned
none on 1,943,294 of 2,551,187. Stirling B6 has a different hot path in the call transfer
of `updateConnectionsSettings`. See the [edge census](../../reports/bidirectional-late-run-propagation-20261221.md).

## Ideas and checks

- A driver stop at a small input frontier would discard new edges. Stirling B6 alone
  added 1,628 handoff edges and 2,344 data summaries. The Conductor input shrank from
  45,905 to 34,218 rows before the slow phase. These counts give no safe stop condition.
- A run-wide table of all saved offers previously added 0.7–1.16 GB on Conductor.
  The earlier test also lost a finding when its key omitted the exit port.
  [Earlier review](../summary-application-strategy-20261208.md#85-the-review-of-rev-1-design-guide-rule-10)
- Test repeated bounded outputs of growing loop rows. Check the original premise,
  parent scope, loop, exit and full packet. Compare each proposed skip with native work.
  A repeated packet can see a different completion store. Check this case before selection.

## Review and ablation plan

- Two reviewers broke the proposed live skip in the native `ScopedEdgeStore`.
  Use the same point and premise for four DEMAND FLOW offers (ANY, RW).
  Offer A at path p with mark exclusions {x,y}, then B at its parent with {x},
  then C at p with {z}, then A again. B removes A. C survives. The last A joins
  with C before the coverage test and emits p with no exclusions. This also
  occurs after native loop restriction with a nonempty observer. This is a
  reduced store test. There is no claim that this order occurred on a project.
  Keep the live completion, cover subtraction and routing on every offer.
- The [deep relay](../../reports/bidirectional-demand-row-campaign-20261112.md)
  loses a confirmed result when the driver drops repeated FLOW demand.
  The [no-trial experiment A3](../next-iteration-l1-loop-restriction-20261201.md)
  made Conductor B4 take 145.0 s against 99.7 s on that engine. Keep the trials.
- Test one part of the [earlier observation design](../next-iteration-l1-loop-restriction-20261201.md).
  Count exact repeated queries in a single method work quantum. Reuse only full
  answers to the frozen loop consumer query. This can prevent the repeated creation
  of admissions and the propagation of facts through saved records in the query.
  The earlier test combined two tables. Here the ordered restriction result stays live.
- `ccddb206c` is the diagnostic on the prototype branch. It times all full observations,
  checks the four sets on each hit, clears at 4,096 entries or quantum end and stops
  after B4. Measure Conductor with the bypass by hand before the isolated gate.
- Stirling B6 needs a separate check. An independent experiment will measure the
  terminal call outputs that already have exact current TAINT membership.

## Results before selection

The `KI1_FOCUS` records in `../sapp-landing-20261217/ki1/launches` have counts
per run. For `c-on` B4, the proposed site covers 5,873,188 baseline observations
and 7,679,607 completed trial observations. The recorded distinct counts are
929,974 and 73,777. For `s-on` B6 the pairs are 122,400 / 28,837 and
159,099 / 3,338. These are fingerprints over a run. The records omit the
quantum and key sequence. They cannot replay individual hits. Use a native
shadow to compare each decision.

The shadow made no query in run 1. In B2 it found 84,447 hits in 104,245 calls.
In F3 it found 170,802 hits in 266,685 calls. There were 72,505 hits on the
completed trial path in F3. All four observation sets agreed at every hit.
The hand bypass is `a05b01c5e`. The reduced counterexample is
`LoopReplayCounterexampleTest` at `aa69b0741`. Its Gradle test passed.

The second review found no break for the narrower draft. Use separate keys
for a completed probe and a plain query. Keep every rejection and run the
probe on each trial. Keep a cancellation check on hits. Cap the number of
members per answer as well as the number of entries. Measure retained memory.
The two paths use the same frozen demand emitter. The prepared plan and
native lookup must still agree when the small scratch tables clear.

## Conductor ablation

| Arm through B4 | Full query sites | Hits | Of which after a completed probe | B4 engine s | GC freed GiB | Peak after GC in B4, MiB | Launch peak RSS, MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Shadow | 13,592,119 | 11,112,150 | 7,307,671 | 629.74 | 467.0 | 5,460 | 9,862 |
| Hand bypass | 13,593,325 | 11,148,168 | 7,299,844 | 389.65 | 279.7 | 5,418 | 9,679 |

These are B4 counts. Both diagnostics stop at the B4 barrier. The GC
work window covers only the engine, in GiB. The two five-result SARIF files
are byte identical. The shadow compared all four sets on each hit. It spent
249.84 of 297.99 aggregate observer seconds on repeated calls. These timers
include scheduling delays. B4 mean host load was 37.4 and 47.2 respectively.
The [19 December report](../../reports/bidirectional-focused-canonicalization-landing-20261219.md)
gives 476.5 to 480.2 in the same units for B4 without this diagnostic.

## Isolated prototype

Commit `8957e0789` removes the diagnostic stop. Enable it with
`-Dloop.emission=on` on the analyzer JVM. Use `shadow` to check and return
the native answer. An absent switch selects the original observer. The
prototype uses the existing work quantum scratch. It splits plain and
completed keys. It declines to retain a result with more than 128 set
memberships in total or an original with more than 2,048 members. It
clears before insertion at 4,096 entries and releases all entries in
`work`'s existing `finally` block.

The loop tests passed (89). The two new observer tests cover scratch
replay, protection, layer, premise, observer choice, a completed bundle,
empty results, clear, capacity and large answers. The separate store
counterexample also passed.

The rule run used the source-built project from
`../sapp-landing-20261217/final/rule-suite/prepared` after a SHA-256
check and a check for changes to `rules/`. All result lists matched that
campaign as multisets. There were 585 Java and 201 Go successes, no FP,
FN or skips, and 22 disabled. The 585 Java analyses completed in runs
1 / 3 / 5 / 7 / 9 / 11 (468 / 110 / 3 / 2 / 1 / 1). The 847 Java
engine runs made 4,517 queries with 3,233 hits, including 1,190 after a
completed probe. Neither size cap fired.

## Separate Stirling B6 measurement

The `proto/stirling-b6-point-emission-20261221` worktree tests whether
the current output cell has all offered marks under the same header.
It limits the experiment to the hot method. In shadow, 3,859,822 of
5,986,721 terminal call outputs met the guard. All 1,730,123 hits gave
no fresh packet on native insertion. The first hit was a call to
`saml2.get("provider")`. See `../stirling-b6-emission-20261221`.
The first active launch failed in the prescan catalog check in run 1,
before the hook was enabled. This launch cannot measure B6.

The retry skipped the same 1,730,123 outputs. B6 CPU seconds were 217.69
against 228.24 off and 204.47 in shadow. GC freed 141.60 GiB against 155.56
and 146.03. All three produced the same 36 fingerprints at the artificial
run limit. They had 33 confirmed findings. Do not select a general rule
from this ablation. The experiment paid for checks on one method only.
The host ran out of swap while the retry was in progress. The JVM continued.
The process sampler resumed before B6. There was no inside-store run.
The diagnostic commit is `f47d8d881`. Its worktree was removed.

## Project gate

The prototype runs in sequence after loss of two benchmark wrappers under
host memory pressure. The OWASP control JVM continued and wrote its SARIF.
It had a 90 s sampler gap. The recovered JVM high-water mark was 9,231 MiB.
OWASP completed run 7 with 2,633 confirmed findings in both builds. The
results and flows match. The prototype made 3,890 full query lookups, with
2,634 hits. Peak RSS was 9,094 MiB. Peak after GC was 6,721 MiB against
6,547 MiB. Driver time was 340.58 s against 415.40 s. Run 1 alone accounted
for 65.20 s of the gap. It made no query.

Conductor timed out in B6. The seven results and code flows matched. Peak
RSS was 9,736 MiB and peak heap after GC was 6,579 MiB. B4 used 285.9 GiB
of GC work against 476.5 to 480.2 in the landing. The B4 hit count was
11,280,430 / 13,859,316, with 7,364,632 completed probe hits. The B6 count
to timeout was 7,681,190 / 10,250,842 with 5,677,110 completed probe hits.
There were 268 table clears at capacity in B4 and 532 in B6. No answer
failed the membership cap. The late B6 profile had 20.8% of engine
samples in the full observer and 35.3% in the admission probe. The previous
edge census had 43.4% and 24.6%. These inclusive shares measure different
parts of a partial run. They cannot establish a full B6 speedup.

Stirling B6 used 137.7 GiB of GC work. It had 145,121 hits in 184,481
queries. The slow F7 completed in 662.55 s and used 441.5 GiB. It had
3,634,018 hits in 6,798,726 queries. B8 timed out with 33 confirmed
findings. SARIF matched the saved 33-result report byte for byte.
The [design report](../loop-emission-20261221.md) gives whole-run JFR
shares and the residual work.

The ThingsBoard prescan took its entire 324 s budget. The driver never
started. Retry with unchanged settings. The 19 December raw bundles are
absent, so run one clean control each for Stirling and Conductor to obtain
process peaks on this host. Execute the retry after the controls.

The clean Stirling control ended in F7 at 762.51 s for that run, with
537.9 GiB freed to that point. The prototype finished F7 and timed out
in B8. Both SARIF files were identical. Peak RSS was 9,733 MiB in the
control and 9,638 MiB in the prototype. The clean Conductor control
used 606.04 s and 452.7 GiB for B4. The prototype used 365.53 s and
285.9 GiB. B6 had 76.42 s remaining in the control and 315.36 s in the
prototype. Both launches used the full analysis budget, with the same
seven findings and flows. Control peak RSS was 9,780 MiB.

The ThingsBoard retry finished prescan in 310.97 s. It reached run 1.
It stopped there with the existing OOM and zero observation queries.
The clean control also had an OOM. Its peak RSS was 13,652 MiB before
run 1 and then fell as the live heap grew. There were 134,041 major
page faults against 16,230 on the prototype. The heap peaks after GC
were 11,079 and 11,078 MiB. The prototype peak RSS was 14,274 MiB.
Repeat the clean control once to measure the effect of this paging.

The second control had 88,406 major faults. Peak RSS was 13,752 MiB
near the end of the launch. The heap peak after GC was 11,088 MiB.
The last event count was 4,409,882. The prototype peak RSS exceeded
both controls. There is no evidence that lookup or retention caused
the difference in run 1. This measurement cannot pass the memory gate.

## Decision

Withdraw the observation rule under design rules 6 and 7. It is not WI.
Reject the live seen set on the native counterexample. Leave the point
check as a local ablation, also not WI. No rule proceeds to proof or
production. Both prototype branches are committed. Both worktrees are
removed. The [report](../loop-emission-20261221.md) lists the measurements,
reproduction steps and open questions.

## Follow-up on PJ and duplicate emission

The attribution study covers Stirling-PDF and Conductor. The question is
whether PJ is necessary for the repeated work. The previous observation
experiment measured reuse. It did not trace the cause of the work.

- Check the pre-PJ censuses, the runs with PJ disabled from B4 and the
  trace of the three exact starts in the slow Stirling F7 loop. The late
  switch leaves PJ active in B2 and F3.
- Trace a complete trial in the native loop restriction. The shorter
  input is DEMAND ANY. It cannot satisfy the STAR test of PJ. In the
  observation experiment, completed trials accounted for 71.16% of
  hits in Stirling F7 and 73.91% of hits in Conductor B6.
- Use branch `proto/pj-emission-20261221` from the point diagnostic
  `f47d8d881`. Disable PJ at every admission from B2. Keep saved
  replay. This also removes the call links for PR. Run the existing
  Stirling B6 shadow check. Separate the terminal offers by call path.
- In the two Conductor B6 contexts of `ParametersUtils.replace`,
  classify each loop completion by the row that produced it. Compare
  the packet with recent offers at the same store and premise.
  Limit B6 to 150 s. Use this sample for counts only.

This is a diagnostic ablation. Disabling PJ loses recall in prior tests.
There is no proposed semantic change or new WI rule.

The Stirling ablation at `ab5426117` matched all four local counters of
the earlier PJ shadow, including 1,730,123 hits. Handoff rows fell from
2,618 to 1,088 and the report lost one confirmed finding. At `get`
and `containsKey` alone, 833,213 hits repeated a result within one
call to `flow`. The two UNRESOLVED stages share a name and the earlier
PJ shadow had no producer labels. Run one PJ-enabled control with
separate labels for the identity and pass stages. Count the pairs of
paths that produce equal results in one invocation.

The control at `67c99a671` reproduced the local counts. Of the 833,213
repeats, 833,195 went through identity first and pass second. The other
18 repeated the pass path. The pass rule adds a keep edge on the source
base. The default identity stage already retains bound positions. Both
stages run on the same input. A whole-stage deletion would also remove
transfers. The selective overlap needs its own native check before any
change. The control reported all 33 confirmed and three provisional
findings.

In the 150 s B6 sample with PJ off, both Conductor contexts together
had 1,883,788 empty completions in 1,931,705 attempts. All attempts
in these contexts came from saved replay. Of 1,702,669 exact repeats,
1,087,372 still had different packets before loop restriction.
All seven confirmed findings and flows matched. See the [PJ analysis](../../reports/bidirectional-late-run-propagation-20261221.md#does-pj-cause-the-repeated-emissions).
Keep PJ. The diagnostic commits are `ab5426117` and `67c99a671`.
The raw files are in `../pj-emission-20261221`.
