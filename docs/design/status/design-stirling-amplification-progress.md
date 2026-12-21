# Stirling work amplification

21 December 2026. Trace the first large increase in work in Stirling-PDF.
Compare consecutive runs in the same direction. The engine is
`d0f518c6e` at documentation head `550bd4dd9`.

## What needs an explanation

- B4 and B6 have two explicit incoming rows each for
  `SettingsController.updateConnectionsSettings`. B6 still makes
  over six million TAINT group calls there.
- In the two December 18 traces, the B6 handoffs reach the same 102
  method keys. The slow F7 has fewer rows for `decodeMimeHeader`.
  Its loop already sees exact NORMAL packets in F5.
- The [PJ ablation](../../reports/bidirectional-late-run-propagation-20261221.md#does-pj-cause-the-repeated-emissions)
  identified repeated results. The question here is how the analyzer
  gets enough distinct inputs to produce that volume.

## Native checks

Use the isolated branch `proto/stirling-amplification-20261221`. Collect
the incoming rows, fresh starts, depth distribution and transitions that
lead to fresh packets. For the regex loop, record the trial results and
the saved records or reversed views that extend a path.

Run a fresh engine for each diagnostic on the same incoming run
configuration. Only one unchanged result can enter the barrier. The
other results cannot add records, handoffs or findings. The diagnostic
runs share caches and scheduling can differ. Compare counts.

- F5 — Check whether repeated runs from the same B4 snapshot differ
  in the exact NORMAL offers at the loop. Use an order that exhibits
  them for the investigation if available.
- B6 — Change the field limit at local transfer cuts in the settings
  method only. In a separate test, omit its reversed saved call reads.
- F7 — Change the field limit after loop application in the decoder
  only. In a separate test, omit its saved loop replay.

These are cause tests. No production rule is proposed.

## First launch

The diagnostic commit is `c892b4244`. Its first of four F5 runs gave
the exact input. All four gave 655 distinct concrete exact NORMAL
patterns at loop inputs. The B6 demand for the settings controller
moves one field deeper than in B4. The sender now asks for `oauth2`
and `saml2` under `security`. The two starts cause 2,089,432 steps.

The first depth-five path under the OAuth2 premise crosses
`setUseAsUsername`, `get("useAsUsername")`, the calls that save
`issuer` and `enabled`, their two getters, and `get("oauth2")`.
The transfer can add seven different fields. The fresh paths contain
all 392, 2,744 and 19,208 combinations at depths three, four and five.
At local limits 3, 4 and 5, the same B6 configuration gives 67,660,
424,897 and 2,089,432 local steps. Removing reversed call reads in
this method gives 1,363. B4 has 608 steps and only RW packets.

## Follow-up tests

The first launch did not distinguish the roles of the alias transfer,
the saved identity reads, the read-only kind and the map models. All
four F5 repeats also had the same order signature. A second native
launch on `proto/stirling-triggers-20261221` separates these effects.

- B6 — Change non-identity RO results of reversed setter views to RW.
  Separately omit the alias stage, keep one map field for growing
  multi-output getters, or omit only identity views.
- F5 — Try the two replay orders at `EmailAttachment.getFilename`
  from the December 1 trace. Record actual inputs to `safeMimeDecode`.
- F7 — Test the concrete NORMAL exact root start with no field suffix.
  Record the family of the first unexpected admission for failed
  prefix trials. Sample full observations for early rejections.

Keep each diagnostic change out of the main engine. None has a
semantic or performance gate.

## Results and decisions

The second diagnostic commit is `20a7a8816`. Its native B6
reproduced the exact step, offer and fresh packet counts of the
first launch. With two starts and a five-field limit the independent
tests gave the following controller step counts.

| Test | Steps |
| --- | ---: |
| Native | 2,089,432 |
| Change 26 reversed setter results to RW | 1,684 |
| Skip caller aliases | 282 |
| Keep one getter field | 3,231 |
| Skip reversed identity views | 11,192 |

The actual setter rows in the third trace confirm the switch.
The B4 receiver is ANY/RO. The output excludes a field, so the ANY
becomes RW. B6 has a STAR at the same alias. RR1 reads a field
below it using RO. An unqualified RO mark cannot cover descendants.
The reversed identity at the save call carries a suffix from the
map back to the local at an earlier getter. This closes the causal
chain for B6.

The first native F7 timed out at 210 seconds. It had 30,006
distinct exact taint inputs at the loop. Bypassing saved loop replay
alone still timed out at 140 seconds. A four-field limit completed
in 57.4 seconds with 17,224 such inputs. The second launch
completed F7 in 10 seconds with the one exact decoder start
suppressed. With that start, F7 timed out at 100 seconds.
Counts of admitted loop starts agreed at both ports.

The first launch grouped adjacent and enclosing trial differences.
The second identified the early rejection family but could not
separate those full trials. Use the third diagnostic commit
`5b7089381` for the split and a test at the repeat input itself.
The third launch also gave the other F5 signature. All three native
orders on its B4 snapshot gave zero exact loop inputs. Adding the
observed exact start at the decoder root gave 655. Carry that
diagnostic result across B6. In F7 broad caller demand then
reproduced the exact initial. Omitting it gave 6.3 seconds. Keeping
it and skipping only exact NORMAL taint packets at the repeat entry
gave 7.4 seconds.

The [report](../../reports/bidirectional-stirling-amplification-20261221.md)
contains the traces, counters and limits. Retain the prototype
commits for reproduction. No diagnostic is WI. The tests identify
the operations that cause growth. They give no evidence that losing
the corresponding paths preserves confirmed reports. No engine,
specification or proof change is part of this investigation.

The unchanged F7 on the third snapshot timed out at 120 seconds.
It had 18,288 exact loop inputs. For 50,004 of 50,371 growing
exact results kept at full length, the last trial changed the
enclosing results and left both start sets equal. The repeat
input is where growth occurs. The enclosing comparison usually
prevented the final cut in this trace.
