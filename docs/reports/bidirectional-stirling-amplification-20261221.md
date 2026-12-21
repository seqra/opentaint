# Why Stirling-PDF slows down in B6 and F7

**B6** turns two settings requests into a product of map fields.
The more specific demand changes which paths a broad fact can cover.
Aliases send the surviving paths through earlier getters. Each extra
field permits seven times as many map sequences.

**F7** has a separate trigger in the email decoder. One exact
taint input from an attachment filename reaches a loop that
repeatedly adds fields to an exact path. Suppressing that one
start in a diagnostic run lets F7 finish in 10 seconds. The
driver still supplies all the saved records and demand rows.
The main obstacle to shortening the paths in the measured case
is a change to the result of the surrounding block.

## What demand restricts

Compare B4 with B6, and F5 with F7. The direction changes at each
barrier. In the first diagnostic launch the driver sent **fewer**
explicit rows to each later run. A small input can still make a large
set of different local paths.

| Run | Incoming rows | Method and context keys | Counted field limit | Local observation |
| --- | ---: | ---: | ---: | --- |
| B4 | 1,988 | 445 | 3 | 608 steps in the settings method |
| B6 | 1,631 | 106 | 5 | 2,089,432 steps in the settings method |
| F5 | 6,107 | 427 | 4 | 655 distinct exact NORMAL taint inputs at the decoder loop |
| F7 | 2,502 | 102 | 6 | 30,006 such inputs in 210 seconds, still growing |

The [driver](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/IterationDriver.kt)
constructs a new demand store at each barrier. It also supplies seeds,
targets and saved records. Demand checks restrict which inputs can
start work and which results can leave a scope. They do not bound how
many different intermediate paths the engine can build. The
[field limit](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/driver/IterationPolicy.kt)
increases by two between these runs in the same direction.
[The specification](../../spec/ap.md#112-other-limits) leaves narrowing
between rounds open. Even a strict subset of the previous method keys
would give no bound on work per key.

## B6 multiplies paths in a sequence of map reads

`SettingsController.updateConnectionsSettings` has two explicit
incoming rows in each run. Its work accounts for 2,089,432 of
2,651,981 steps in B6 (78.8%). The SAML2 premise accounts for
1,355,691 and the OAuth2 premise for 733,741. No application loop is
necessary.

### Why the map paths stay short in B4

Follow the first fresh SAML2 path in each run. T79 and T91 are mark
identifiers in this trace. A STAR keeps a path suffix. ANY is a
region, with a kind that controls which other facts it covers.

| At the controller | B4 | B6 |
| --- | --- | --- |
| Incoming static demand below the Spring registry | `ApplicationProperties.security` with marks T79 and T91 | `ApplicationProperties.security.saml2` and `.security.oauth2`, both T91 |
| Admitted starts | 1, under `security` | 2, one for each subobject |
| Static SAML2 path at SAML2 `setProvider` | `ANY/RW` | `STAR` with field exclusions |
| Receiver on the reversed saved `this.provider.* → arg(0).*` view | `ANY/RW` | `ANY/RO` |
| Value that reaches `saml2.get("provider")` | `ANY/RW` | `ANY/RO` |

The first difference appears before a map read. Going backwards
through `setBlockRegistration`, the B4 demand ends **above** the
receiver's alias path. The alias stage supplies an RO ANY receiver.
The saved backward setter record maps `this.*` to `this.*` with
`blockRegistration` excluded. With an ANY input at the same
position, the [row transfer](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/EdgeApplication.kt)
preserves RO only for an empty exclusion. It returns RW here. The reads
`getSaml2` and `getSecurity` carry it back to the registry. This
value reaches `setProvider` before a later RO read.

The narrower B6 demand reaches the alias path **at** the receiver.
It preserves a STAR. A saved forward write, read backwards, needs
a field below that STAR. The [RR1 read](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/PersistedSummaryReplay.kt)
uses [the RO form of the STAR](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/ApOps.kt).
The result reaches the value argument, then the getter.

The getter emits both an unqualified receiver and paths with fields.
At the [TAINT merge](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Groups.kt),
an RW ANY can cover descendants. An RO ANY can cover equal RO ANY
marks at the same position only. Thus in B6 the deeper paths stay
available to the next transfer. The unqualified result alone does
not represent those paths. B4 has no fresh taint path with two
consecutive fields from the map models. Both runs can attempt both
kinds. In B4 all 495 fresh packets have kind RW.

### How the method builds a five-field path

The first recorded depth-five path under OAuth2 follows this route
backwards through `SettingsController.java` in the Stirling model.
The table shows only the fields of the path. Each row ends at the
receiver of the named read.

| Source line | Backward step | One surviving field sequence |
| --- | --- | --- |
| 303 | The reversed setter view reaches the cast of the value of `get("useAsUsername")`. The getter maps it to `oauth2`. | `Get.MapValue / Iterable.Element` |
| 253 | The call that saves `issuer` sends this suffix to its value argument. Its defining `get("issuer")` adds a field. | `Get.MapValue / Get.MapValue / Iterable.Element` |
| 246 | The call that saves `enabled` and the read that supplies its argument do this again. | `Get.MapValue / Get.MapValue / Get.MapValue / Iterable.Element` |
| 244 | The cast and `settings.get("oauth2")` move the result to the method argument. | `Map.MapValue / Get.MapValue / Get.MapValue / Get.MapValue / Iterable.Element` |

A reversed unresolved pass at a getter can put any of seven fields
before the same suffix. They are `Map#MapValue`, `Get#MapValue`,
`Put#MapValue`, `Bindings#entries`, `LRUMap#entries`,
`HttpHeaders#headerValue` and `HttpHeaders#headerValues`.
The last field can also be `Iterable#Element`. These are modeled
fields. A sequence of five fields need not exist in the settings file.

The connection between the getters is a caller alias. At
`saveKeyToSettings` the backward alias stage maps a map path to
argument 1. A saved identity view returns the argument with its
suffix. The caller binds it to the local that holds the result of the
previous getter. This trace needs no recursion inside the YAML helper.

The trace contains **every** combination in this family, after a fresh
local admission. For length `d` from 1 through 5, the counts are
`8 × 7^(d−1)` or 8, 56, 392, 2,744 and 19,208. This counts distinct
field sequences across the method. It ignores the local variable,
instruction, premise and mark. The count excludes unrelated fields.
Different sites and premises can process the same sequence again.

### Same B6 inputs, different local transfer limits

Only the controller's transfer cut changes. The run still uses limit
5 for demand, initial admission and all other methods. Each row uses
the same two starts.

| B6 test | Processed inputs | TAINT output offers | Fresh packets | Longest map paths at the test limit |
| --- | ---: | ---: | ---: | ---: |
| Cut at 3 | 67,660 | 188,462 | 58,323 | 392 |
| Cut at 4 | 424,897 | 1,184,673 | 365,122 | 2,744 |
| Native cut at 5 | 2,089,432 | 6,093,636 | 1,836,809 | 19,208 |
| Omit reversed saved call views at 5 | 1,363 | 1,433 | 1,121 | 0 |

At the B4 limit, B6 still processes 111 times the B4 volume.
Raising the transfer limit from 3 to 5 then multiplies the B6
volume by another 30.9. Of the 6,093,636 offers, 4,256,827
(69.9%) give no local change. Another 1,836,809 give a fresh
packet. The latter work would remain with perfect rejection of
unchanged offers at this store.

### Which parts of the chain matter

The second launch changes one operation at a time in this controller.
Each test uses the same B6 configuration in that launch, with the
native limit of five. Each starts from the same two premises.

| B6 test | Processed inputs | TAINT output offers | Fresh packets |
| --- | ---: | ---: | ---: |
| Native | 2,089,432 | 6,093,636 | 1,836,809 |
| Change RO to RW on non-identity reversed setter results | 1,684 | 2,464 | 1,368 |
| Skip caller alias transfers | 282 | 280 | 228 |
| Keep one getter field | 3,231 | 5,345 | 2,722 |
| Skip reversed identity views | 11,192 | 20,295 | 9,572 |

The kind test changes 26 outputs from five setters, including one
from `setUseAsUsername`. It keeps all 566 native record applications.
The getter test keeps the outputs up to the input depth and growing
outputs that start with `Map#MapValue` at multi-output unresolved
`.get` stages. It leaves setter views and aliases in place. The number of
five-field map sequences falls to two. The identity test leaves
364 three-field sequences and 147 four-field sequences, but no
five-field sequence. Each test removes a different link in the
same chain. The reductions overlap.

## F7 multiplies paths in a regex loop

In the December 19 landing report, B6 took 76–113 seconds in all
three launches. F7 took 4.8 seconds once, 526.1 seconds once, and
timed out after 901.7 seconds once. The B6 settings cost alone
cannot predict the F7 delay. The [December 18 census](bidirectional-late-run-propagation-20261221.md#stirling-f7)
has a useful control. The fast and slow F7 launches both had
102 demand keys. The fast one had **more** rows at the decoder,
1,179 versus 1,055, but only 729 distinct local leaves across the
blocks versus 133,327 by minute six in the slow one.

### How an exact input reaches the loop

In the second launch the F5 caller
`EmlProcessingUtils.appendAttachmentsSection` has the premise
`attachments / Iterable.Element / filename / EXACT(T91)`.
At line 432 the code passes `attachment.getFilename()` through
`EmlParser.safeMimeDecode`. The latter calls
`EmlProcessingUtils.decodeMimeHeader`. The decoder admits a
NORMAL `arg(0).EXACT(T91)` start. The corresponding taint reaches
the loop at entry 20, and later at repeat entry 80. The broad
`ANY_TAINT(T91)` and the exact start have different premises.
In the first launch the broad input came first. It did not prevent
the exact path from propagating.

The first launch had these changes in the decoder's demand.

| Decoder scope | F5 rows | F7 rows | F5 distinct entry patterns | F7 distinct entry patterns |
| --- | ---: | ---: | ---: | ---: |
| Method root | 11 | 13 | 2 | 3 |
| Loop entry 20 | 148 | 404 | 5 | 12 |
| Repeat entry 80 | 148 | 443 | 5 | 13 |
| All scopes, including prefix and suffix | 585 | 1,055 | | |

In F5 the root admits the exact caller value under broad demand.
In F7 there are also three rows with the explicit
`arg(0).EXACT(T91)` entry. Now even the broad
`arg(0).ANY_TAINT(T91)` caller input gives an exact concrete
NORMAL initial as well as a broad one. Thus removing an exact
**caller offer** alone can leave a second way to start this work.

### A control with the same F5 demand

The 585 printed decoder demand rows in F5 match as a multiset across
all three launches. In the third launch the filename was broad all
the way from `convertEmlToHtml` through `generateEnhancedEmailHtml`
and `appendAttachmentsSection` to `safeMimeDecode`. There was no
concrete exact NORMAL filename premise in the sampled calls.

On the **same B4 snapshot** in that launch, the three ordinary F5
replays gave zero exact taint inputs at the loop. A diagnostic F5
then added only `arg(0).EXACT(T91)/NORMAL` at the decoder root
when the broad concrete input arrived. This is the start from the
slow trace. The exact input count went from 0 to 655. The total
number of distinct inputs went from 1,324 to 2,038. The third
launch uses the result with this extra start at the barrier.
It tests the effect of this intervention through B6 and F7.

After this F5, B6 sent 2,547 rows to F7, including 1,112 at
the decoder. The three exact root rows from the first launch
were present. F7 received a broad concrete caller value that
recreated the exact start. The log shows no incoming exact caller
value before that start. No initial was added by hand in F7.

### Suppress the exact decoder start

The second launch ran F7 twice from one B6 snapshot (2,578 incoming
rows, 1,128 at the decoder). The diagnostic run skipped only the
concrete, field-free, exact NORMAL start at the decoder root. The
two attempts both named `arg(0).EXACT(T91)`. The other inputs,
including the broad one, still reached the method.

| F7 on the second snapshot | Status and seconds | Distinct exact loop inputs | Saved applications | Completion attempts | Fresh packets |
| --- | --- | ---: | ---: | ---: | ---: |
| Omit this start | Complete, 10.0 | 0 | 26,033 | 25,907 | 2,067 |
| Native | Timeout, 100 | 11,417 | 373,236 | 260,437 | 72,210 |

Both runs admitted **25 starts at loop entry 20 and 88 at repeat
entry 80**. In the native run the engine had already emitted 35
times as many fresh completion packets at the timeout. The same
number of admitted starts can serve very different sets of inputs.
The [block engine](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/MethodBlockRuntime.kt)
tries saved replay on the actual value before it checks for new
starts. It can also apply an existing block result to a new suffix.

### Isolate the repeat input

The third launch tested the two ends of this chain on the B6
snapshot produced after the added F5 start. One test keeps the
exact decoder start and skips only NORMAL taint packets made
entirely of exact leaves at the repeat entry. All 373 skipped
packets were at port 80. The counter sees each offer before the
skip. Another test suppresses the root start as in launch two.

| F7 after adding the F5 start | Status and seconds | Distinct exact loop inputs | Saved applications | Completion attempts | Fresh packets |
| --- | --- | ---: | ---: | ---: | ---: |
| Skip exact packets at repeat entry | Complete, 7.4 | 383 | 14,368 | 16,191 | 1,414 |
| Omit the exact root start | Complete, 6.3 | 0 | 9,130 | 10,957 | 708 |
| Unchanged F7 on this snapshot | Timeout, 120 | 18,288 | 494,050 | 342,331 | 92,030 |

This separates **feeding the loop again** from the **test that decides
whether to shorten a path**. The first is necessary for the large
observed growth. The second can keep long paths for several reasons.

### What keeps growing

At line 515 the decoder loops on `matcher.find()`. A loop result
can return to the same loop. At a block boundary the analyzer
applies a saved record or view to the offered path. It can also
use the results of the current analysis of the block. The input
suffix can survive each application.

For example, the trace has the reversed view

```text
var(21).* → var(21).Matcher#pattern.Pattern#regex.CharSequence#content.*
```

With a concrete EXACT input the analyzer can prepend this three-field
sequence to the caller's suffix and retain the result in NORMAL.
In the first native F7, offer 1,546 at repeat entry 80 has **two**
copies of this sequence under `arg(0).EXACT(T91)`. Other offers
mix `Matcher#input`, `Matcher#group`, `String#bytes` and
`String#content`. Each new path can start more applications even
after the set of block initial facts stops growing.

The next table counts distinct pairs of loop scope and leaf pattern
first seen as concrete EXACT NORMAL taint. It excludes other blocks
and counts the same pattern once per loop entry. An application is
one selected saved scalar record or reversed view at the loop.
Completion attempts include results from the live block. One
attempt can add more than one packet.

| First launch | Status and seconds | Distinct exact inputs | Saved applications | Completion attempts | Fresh packets |
| --- | --- | ---: | ---: | ---: | ---: |
| F5, native limit 4 | Complete, 7.2 | 655 | 36,513 | 36,177 | 3,930 |
| F7, cut decoder loop results at 4 | Complete, 57.4 | 17,224 | 224,190 | 167,675 | 24,213 |
| F7, cut decoder loop results at 5 | Timeout, 140 | 34,145 | 607,749 | 420,914 | 84,520 |
| F7, native limit 6 | Timeout, 210 | 30,006 | 760,351 | 524,515 | 135,413 |
| F7, omit saved replay at this loop only | Timeout, 140 | 10,472 | 0 | 432,823 | 10,446 |

The F7 tests all use the same incoming configuration. Only the local
limit **after application** changes in the two cut tests. The
four-field test still has 26 times the F5 exact input count. At
repeat entry 80 alone, it has 19, 95, 513, 2,679 and 13,908 distinct
exact inputs at depths 0 through 4. The saved replay test bypasses
`MethodBlockRuntime.replaySaved` for the decoder loop. Current
block summaries still produce long exact inputs. Saved replay at
this loop is one way to amplify work. It is not required for the
slow case.

### Why a shorter prefix often fails

[LoopOutputRestriction](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LoopOutputRestriction.kt)
checks a growing scalar result before routing it. A shorter prefix
becomes a DEMAND fact. To use it, the engine must get the same
admissions at the adjacent and repeat entries and the same enclosing
results. If a candidate adds an unexpected admission, the probe can
reject it immediately.

The first native F7 tested 170,490 growing concrete exact NORMAL
results within 210 seconds. It dropped 88,104, shortened 15,772 and
kept 66,614 unchanged. The last group splits as follows.

| Last trial for a kept exact result | Count |
| --- | ---: |
| No shorter budget, depth one | 68 |
| Probe rejected before a full comparison | 267 |
| Only the repeat observation changed, with a lost NORMAL start | 28 |
| Adjacent admission or enclosing result changed, possibly with other differences | 66,251 |

One repeat-only case is
`var(23).String#bytes.CharSequence#content.EXACT(T91)`.
The shorter `var(23).String#bytes.ANY(T91)` loses a NORMAL
`var(23).String#bytes.CharSequence#content.STAR(*)` start. The
adjacent and enclosing sets agree. This confirms the
[repeat example](../../spec/next-iteration-q1-q2-q4.md#22-ki1-in-the-code)
on the project. The lost start in this example is a FLOW STAR.
The exact result at the loop is a concrete taint. Only 28 decisions
had this kind of repeat-only difference at every shorter budget.

The table classifies the **last** cut. Earlier cuts can fail for
different reasons. For example, 5,272 depth-six tests failed at
budget one with only a lost repeat start. The counts do not say
how many later results depend on any one of these starts.

In the second native F7, all 42,154 early probe rejections in
this class had an extra DEMAND admission at the **adjacent** block.
For example, a cut at `var(21).Matcher#pattern.ANY(T91)` adds
`var(21).Matcher#pattern.EXACT(T91)` there. This is a count of
trial budgets, including failed trials before a later success.

The third launch separates changes in adjacent starts from changes
in the [enclosing results](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LoopConsumerObservation.kt).
The observer applies the saved relations of the block after the loop
and checks which results reach the surrounding scope. The final
trial changed these results for **50,004 of 50,371** full-length
exact results (99.3%). The adjacent and repeat start sets stayed
equal in these trials. Of the rest, 267 had an early rejection
at the adjacent block, 28 had a repeat-only change and 72 had
no shorter budget.

For example,
the exact path
`var(21).Matcher#pattern.Pattern#regex.String#bytes.EXACT(T91)`
gave three enclosing results. A cut after `Pattern#regex` gave 15.
The same four adjacent starts and two repeat starts were present
in both trials. The shorter path would admit extra results.
This explains why the feedback can continue even when the
loop has no need for a new start. Changing the repeat comparison
alone would leave this particular cut invalid.

## What the counters say about redundancy

- The [PJ experiment](bidirectional-late-run-propagation-20261221.md#does-pj-cause-the-repeated-emissions)
  left all 1,730,123 measured Stirling point duplicates when PJ was
  off. RR1 is a read of a saved relation. It can supply an RO fact
  without PJ adding an initial. The data do not support PJ as the
  main source of B6 amplification.
- Fresh packets are local. Many may reach the same final edge.
  The [earlier edge census](bidirectional-late-run-propagation-20261221.md#exact-identities-in-an-instrumented-replay)
  found 2,344 new exact data summaries retained at the B6 barrier,
  down from 6,588 in B4. This report does not count every local
  packet as a new demand or summary edge.
- Rejecting duplicate results at the destination leaves the work
  that built them. It also leaves all the different map and regex
  paths in these traces. The useful place to investigate in B6 is
  where the pass models and caller aliases combine. For F7 it is
  where an exact completion returns to the loop and the engine
  tests shorter alternatives.

## Reproduction

The engine is `d0f518c6e` at documentation head `550bd4dd9`.
Each diagnostic commit is on a separate local prototype branch.
The runs used only Stirling-PDF, JDK 17, an 8 GiB heap and the
existing model at `../e2e-root/model-Stirling-PDF/project.yaml`.
The model manifest SHA-256 starts with `b62263d3134a`. The test
checkout was `bbdbcc5fd`.

| Launch | Commit | Reason to run it |
| --- | --- | --- |
| first | `c892b4244` | Measure local depth, remove saved reads, capture the paths and cut decisions. |
| second | `20a7a8816` | Separate the setter kind, map alternatives, aliases and identity views. Test the exact decoder start. |
| third | `5b7089381` | Identify which observation changes on full trials. Isolate the repeat input and trace the native setter row. |

Each diagnostic arm starts a fresh engine with the same run
configuration as the other arms at that run index in that launch.
The engines share caches and interned objects. The driver discards
the B6 and F7 diagnostic outputs. In F5 the driver selects one
complete run with the observed exact trigger. It uses the first
unchanged result in launches one and two, and the result with the
extra decoder start in launch three.
Use the timing of the selected F5 run. The ordinary driver timer
covers only the reuse of that result. The driver stops by F7.

Local logs are under `../stirling-amplification-20261221/`, then
`<launch>/Stirling-PDF/bidi/analyzer.log`. In the first log, see
lines 6190–6227 and 6500 for the B4 setter, 8258–8270 for the F5
inputs, 22920 for the B6 path, and 32961, 32976 and 33421 for the
F7 view, repeat-only rejection and six-field input. In the second
log, lines 9003, 16051–16055 and 24903 show the filename, setter
changes and unchanged alias suffix. Lines 29063 and 29066 show the
two attempts to start the same exact premise. In the third log,
lines 6735, 9181 and 14283 show the B4 setter row, the broad
filename and the added start. Lines 17054, 26239 and 26346 show
the B6 setter, the F7 start from the broad input and the change
in enclosing results.

To read the counters, extract the diagnostic helper from the third
commit. Its `run` mode takes the launch name, a worktree at the
corresponding commit, the test checkout, model and a new output
directory.

```sh
git show 5b7089381:scripts/stirling_amplification.py > /tmp/stirling_amplification.py
python3 /tmp/stirling_amplification.py read ../stirling-amplification-20261221/first/Stirling-PDF/bidi/analyzer.log
```

## Limits

- Timed-out counts are lower bounds at different stages of the work
  queue. Do not rank the five- and six-field cases by their partial
  input counts. The diagnostic launches overlapped on a busy host.
  Use the [landing report](bidirectional-focused-canonicalization-landing-20261219.md#41-launch-times)
  for production timings.
- The third launch adds the exact start only in F5. It does not
  run a second B6 barrier from the untouched third F5. The paired
  F7 tests share the same B6 snapshot within each launch. Their
  differences establish a local cause on those inputs.
- The traces show a sufficient local pattern. They do not identify
  the first scheduling difference between the historical fast and
  slow launches. In particular, reordering saved records at
  `EmailAttachment.getFilename` did not reproduce the
  [older split](../design/next-iteration-f1-replay-order-20261201.md).
  The sampled matching native record there was an identity. Both
  requested orders and the natural order gave 655 exact loop inputs
  in the second launch and zero in the third.
- All skips, changes of kind and smaller cuts can change analysis
  results. No test establishes preservation of findings, a safe
  stopping rule or the cost of a production fix. No rule is marked WI.
