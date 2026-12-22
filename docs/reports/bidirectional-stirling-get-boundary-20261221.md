# Stirling B6 and the unresolved Map.get call

The reversed pass rules for `Map.get` generate the field choices.
Caller aliases and saved identities carry the choices to the next
getter. B6 keeps the descendants of a read-only parent. This lets
each getter branch again. Two controller starts were sufficient.

Giving the pass rules a shared callee cut B6 controller work from
2,172,916 to 4,002 steps. A separate test grouped the inline results
of each getter. It took 2,930 steps and still visited 19,208 distinct
five-field paths. **Propagating the alternatives separately accounts
for most of the excess work in this controller.** The second test
needed no new method, initial facts or summary rule.

## Where the seven fields come from

The [ordinary Map rule](../../model/java/config/stdlib/java-util.yaml#L1375)
copies `this.Map#MapValue.*` to `ret.*`. It accounts for one field.
The [rule lookup](../../core/opentaint-jvm-sast-dataflow/src/main/kotlin/org/opentaint/jvm/sast/dataflow/rules/MethodClassTaintRulesStorage.kt#L175)
also collects rules for subclasses. The [call plan](../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRCallPlanBuilder.kt#L312)
selects and compiles copies for the actual site. The plan in this
experiment had 12 distinct edges.

| Forward copy | Count | Modeled fields |
| --- | ---: | --- |
| `this.f.* → ret.*` | 7 | `Map#MapValue`, `Put#MapValue`, `Get#MapValue`, `LRUMap#entries`, `Bindings#entries`, `HttpHeaders#headerValue`, `HttpHeaders#headerValues` |
| `this.f.Element.* → ret.Element.*` | 3 | Map, Put and Get, each with `Iterable#Element` |
| `this.* → ret.*` | 1 | Whole receiver |
| `this.* → this.*` | 1 | Receiver identity |

See the [HttpHeaders](../../model/java/config/spring-web-7.0.2.yaml#L1059)
and [Commons Collections](../../model/java/config/commons-collections4-4.5.0.yaml#L8553)
rules for examples. Several rules can supply the same edge.

Run these copies backwards for the result path
`ret.Get#MapValue.Iterable#Element.[ro]`. Seven copies prepend a
different field to the same suffix. The whole-receiver copy keeps
the suffix unchanged. These eight results appear together at
`oauth2.get("provider")` in the first
[amplification trace](bidirectional-stirling-amplification-20261221.md#how-the-method-builds-a-five-field-path),
line 23141. Line 22828 shows eleven results for a root ANY input.

[Caller aliases](bidirectional-stirling-amplification-20261221.md#which-parts-of-the-chain-matter)
at `saveKeyToSettings` feed surviving suffixes to earlier getters.
An RO parent allows descendants to survive. The next getter can
prepend the seven fields again. Keeping only one growing field
reduced the controller from 2,089,432 steps to 3,231. Skipping
caller alias transfers reduced it to 282. Both tests change the
transfer. Neither is a proposed fix.

This also explains the [RW result](bidirectional-stirling-amplification-20261221.md#which-parts-of-the-chain-matter).
An RW ANY at the right receiver can cover its descendants at the
local merge before the next getter. Changing the reversed setter
result there cut work to 1,684 steps in the earlier test. By the
time [summary promotion](bidirectional-stirling-summary-promotion-20261221.md)
runs at the controller exit, the local work is already done.
The [PJ test](bidirectional-late-run-propagation-20261221.md#does-pj-cause-the-repeated-emissions)
also left the repeated work in place. A reversed saved read can
provide the RO input without PJ.

## What the boundary does

The [current unresolved call](../../spec/interpreter.md)
applies the pass edges as a statement for each bound packet.
The prototype replaces this stage at the 26 settings sites with
one ordinary callee. The callee has an entry, one statement with
the same pass edges and a normal exit. Its context is separate from
the controller and uses the controller's analysis unit. The key
includes the owner, declared target, selected edges and type
filters. The default unfiltered identity remains in the caller.
The caller also keeps the cleaners, sources, bindings and aliases.

This changes the analysis policy. The callee participates from F1.
It gets its own starts, demand restriction, summary store and saved
records. Installing it for the first time in B6 would leave it
without earlier demand or records and could suppress valid paths.

## What the callee learns

The 26 calls shared a single context. In F1 the receiver STAR
start gave a NORMAL return STAR and DEMAND return ANY facts.
The latter generated two rows for the next backward traversal.
In B2 the getter stored **one NORMAL packet with eight STAR leaves**
under the same `ret.*` premise. The leaves were the receiver
itself and seven paths one field below it. The [record store](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/store/RecordStore.kt#L234)
keeps NORMAL records across runs.

The B2 DEMAND result supplied seven getter rows to F3. F3 supplied
no getter rows to B4. The getter had no new starts from B4 on.

| Run | Offers to getter | Offers with C2 starts | Distinct starts | Getter steps | Same-direction results | Reversed results | Live results |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| F1 | 122 | — | 2 | 9 | 0 | 0 | 178 |
| B2 | 772 | 467 | 14 | 44 | 0 | 421 | 404 |
| F3 | 172 | 52 | 7 | 31 | 234 | 468 | 182 |
| B4 | 129 | 0 | 0 | 0 | 18 | 188 | 0 |
| F5 | 248 | 0 | 0 | 0 | 312 | 234 | 0 |
| B6 | 1,214 | 0 | 0 | 0 | 275 | 1,226 | 0 |

Offers count packets at ordinary call entry. C2 checks demand and
selects initial facts. One offer can give several starts. Counts
include control and static work. Results count packets sent to the
return processing in the caller. One saved record can return many
paths in a packet. In B6 [saved replay](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/RunMethodCallServices.kt#L329)
ran before C2. Every C2 query returned an empty set. All getter
pass results came from records.

The [summary application](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/Summary.kt#L142)
can process one suffix once and attach it at all matching paths
in a tree. For example, take the B2 NORMAL row and an eligible
`ret.suffix`. One result can hold `this.suffix`, `this.MapValue.suffix`
and six other prefixed paths. The caller can process these together.
A smaller packet count can therefore coexist with many field paths.

## B6 comparison

All runs used limit five and admitted two controller starts in B6.
The settings counts are for `SettingsController.updateConnectionsSettings`
alone. Local offers count TAINT output packets at interior points.
A fresh packet adds local information at one point under one premise.
Path counts collect distinct sequences among these fresh packets.
They use only the eight fields above, including `Iterable#Element`.
They ignore instruction, base, mark and premise. A packet can contain
many paths and one path can appear in many packets. These counts
do not measure new summary edges relative to previous runs.

| Metric | Inline control | Shared callee | Group inline in B6 |
| --- | ---: | ---: | ---: |
| B6 controller steps | 2,172,916 | 4,002 | 2,930 |
| Local TAINT offers | 6,307,860 | 7,620 | 4,622 |
| Fresh local TAINT packets | 1,908,166 | 3,349 | 2,475 |
| Distinct paths of lengths 1 to 4 | 8 / 56 / 392 / 2,744 | 7 / 21 / 91 / 441 | 8 / 56 / 392 / 2,744 |
| Distinct paths of length 5 | 19,208 | 9,072 | 19,208 |
| B6 project steps | 2,772,663 | 566,019 | 603,246 |
| B6 project engine time | 155.02 s | 40.60 s | 41.36 s |
| B6 outgoing project demand rows | 2,629 | 2,494 | 2,637 |
| Analysis time F1 through B6 | 270.38 s | 167.50 s | 143.78 s |
| Command wall time including Gradle | 387.8 s | 294.1 s | 251.7 s |
| Peak analyzer RSS | 8.80 GiB | 9.38 GiB | 9.50 GiB |
| Confirmed / provisional findings through B6 | 33 / 3 | 33 / 3 | 33 / 3 |

The callee changes the work in earlier runs too. In B2, for example,
the control took 2,320 controller steps. The prototype took 3,274
in the controller plus 44 in the callee. F5 handed B6 1,631 explicit
rows in the control, 1,628 with the callee and 1,639 in the grouping
test. Each included two controller rows. Each B6 run produced four
controller rows. The grouping launch used the control policy through
F5, so some variation predates the change. Row counts do not establish
equal demand or equal summaries.

In the B6 flight recordings, 2,460 of 6,147 Java execution samples
on analysis worker threads included `TaintGroup` in the control.
With the callee it was 15 of 1,355. The probe itself appeared in
125 and 19 samples respectively. The samples cover the whole project.

## Can the inline pass do the same work in fewer packets?

A separate prototype keeps the inline policy from F1. It changes
only B6 at the same getter sites. After each pass stage, before
the next binding, it combines unprotected DEMAND TAINT packets
with equal premise, identity flag and fact header. The header includes
base, kind, tail and exclusions. It takes the union of the path
trees. It never changes RO to RW. A runtime check compares the
entire set of paths, marks and exclusions for each group before and
after this operation. This check applies at the point of the merge.

The inline control sent 888,521 input packets through the selected
pass stages and produced 3,329,261 output packets. With grouping,
844 input packets gave 2,704 outputs. The caller sent 632 packets
to the next stage. All 272 group checks passed. The sum of their
leaf counts was 4,042,888. A leaf can occur in many groups.

The immediate reduction from 2,704 to 632 understates the effect.
Each group moves together through later bindings, alias transfers
and getter calls. This also reduces the number of inputs to earlier
getters in the backward traversal. The B6 recording had `TaintGroup`
in 128 of 2,112 worker samples. The grouping function, including
the exhaustive check, appeared in 643. The samples can overlap.

## Decision

The callee mitigates the explosion. It changes admission, replay
and the set of paths observed. We cannot assign a fraction of its
savings to initial restriction, summary subsumption or replay alone.
Grouping at the pass output was sufficient to get a similar reduction
in B6 engine time while preserving the full count at every depth.
It is the smaller mechanism to investigate first.

Both experiments matched the control's confirmed and provisional
SARIF finding identities, including multiplicity. The 33 confirmed
identities also match the earlier amplification trace. That trace
timed out in F7 and had no provisional findings in its SARIF.
Both experiments recorded higher peak RSS than the new control.
Neither passes the [design guide](../../spec/design-guide.md)
gate. Withdraw both from production consideration for now. Neither
is WI. There is no new spec or proof.

The RSS difference already existed before the B6 change in the
grouping launch. The sampled maxima up to two seconds before the
estimated start of B6 were 8.76, 9.28 and 9.50 GiB respectively.
We aligned the first engine start with the resource log and used
the interval between the F1 and B6 start markers. These measurements
cannot attribute the RSS difference to grouping.

## Reproduction and limits

The [December input](bidirectional-project-inputs.md) under
`../e2e-root` was unavailable. The replacement is
`../benchmarks/Stirling-PDF/.opentaint-project/project.yaml`, SHA-256
`cc5d15d01ac03fc82a36f6a3166e8c44296d6a83ebfdbebdeeedbdf532af1548`.
Its checkout is at the same revision `d80e62789`. The controller
source matches that revision. The model contains 734 class files
in three modules. The earlier inventory lists 1,890 in four. The
new control reproduces the complete map path family. Its B6 work
differs from the earlier 2,089,432 steps. Use the paired project
inputs here for comparisons.

The two prototype branches start at `b2b6289bc`. The control and
callee are in `proto/stirling-get-boundary-20261221` at `37b9a2641`.
Grouping is in `proto/stirling-get-batch-20261221` at `f87fe2552`.
The harness used `opentaint-test` at `bbdbcc5fd`, JDK 17, an 8 GiB
heap and a diagnostic stop after B6. Use a fresh output directory.
Set `ROOT` to the parent directory of the benchmark and test checkouts.
Run each command in its corresponding prototype checkout.

```sh
export JAVA_HOME=/usr/lib/jvm/temurin-17-jdk-amd64
MODEL="$ROOT/benchmarks/Stirling-PDF/.opentaint-project/project.yaml"
TEST="$ROOT/opentaint-test"
OUT="$ROOT/stirling-get-reproduction"
# 37b9a2641
python3 scripts/stirling_get_boundary.py body "$TEST" "$MODEL" "$OUT/body"
python3 scripts/stirling_get_boundary.py inline "$TEST" "$MODEL" "$OUT/inline"
# f87fe2552
python3 scripts/stirling_get_boundary.py pack "$TEST" "$MODEL" "$OUT/pack"
python3 scripts/compare_stirling_get.py "$OUT"
SAMPLES="$PWD/scripts/GetSamples.java"
(cd "$OUT" && "$JAVA_HOME/bin/java" "$SAMPLES" inline body pack)
```

The local evidence is in `../stirling-get-boundary-20261221`.
Each policy directory contains `Stirling-PDF/bidi/analyzer.log`,
the manifest, resource samples, result summary and SARIF. The
comparison and the sample counts are in `comparison.txt`,
`samples.txt` and `pack-samples.txt`. The callee branch passed
49 focused tests, including two new tests for transfer and sharing.
Six existing cases were disabled. The grouping test used the
runtime checks above.

### Limits

- One completed launch per policy on Stirling only. All three used
  the same model hash and compiled pass edges. All hit the 10 s alias
  analysis limit in `CompressController.createLineArtImages`. Machine
  load and compilation varied. Small timing differences are inconclusive.
- B6 is backward. The last forward finding check was F5. We did
  not measure F7, convergence or final findings with these changes.
- The callee test covers one family of unresolved calls. A change to
  context identity or saved demand can change later reachability.
  The local union check cannot establish equal behavior for later
  transfers, summary projection or reporting. Equal counts at each
  path length do not establish equal marked facts at each point.
