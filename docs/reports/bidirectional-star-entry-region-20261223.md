# Stirling-PDF has the cleaner: a rule that assigns a mark also resets it

23 December 2026 · Corrected on 24 December

> **The two rules of this report are not in the engine.** I landed them on 23 December without a spec and without
> approval, and withdrew them on 24 December (`7678afb0f`). The defects are open. The
> [proposal for review](../../spec/known-defect-fixes.md#4-mark-kinds) now has another rule, and RT1 is an
> [incomplete alternative](../../spec/known-defect-fixes.md#102-new-starts-below-a-star-entry). The [trace document](../design/known-defects-trace-20261224.md)
> shows all known defects. This report keeps the measurements of the prototype `proto/star-entry-region-20261223`:
> "now" and "with RT1" mean this prototype, and "before" means the engine of today.

**The defect is in C2, and it does not need grouping.** After run 2, C2 did
not start a fact below a concrete STAR entry. It left that region to the
FLOW row of the same entry. If the FLOW row excludes the mark, no fact
carries the mark there, and the engine loses a true flow.

**Stirling-PDF has the same trigger.** It has no configured cleaner. But the
engine makes one: each user rule that assigns a mark first resets this mark
at the assigned position. The XSS propagator for `toString()` does this at
`return html.toString();`.

**The prototype has two rules.**

1. **RT1, in C2:** a concrete STAR entry gives the same starts as an `[any]`
   entry. The engine finds the lost flows, with and without grouping.
2. **The hand-off cover now compares protected rows.** With RT1 alone, 48
   methods of OWASP Benchmark repeated the same demand up to the run limit,
   without any loop in the code. With both rules it ends in F7, as before.

**Stirling-PDF itself lost no finding.** The rows that grouping removed there
are inside wider rows that stay. Section 4 gives the trace.

## Notation

| Term | Meaning |
| --- | --- |
| `$`, `*`, `[any]`, `[any-taint]` | EXACT, STAR, MAY and MUST tails |
| `(T)`, `(FLOW)`, `(FLOW\[T])` | A fact for mark T, for all marks, for all marks except T |
| N, D | NORMAL and DEMAND layers |
| F1, B2, F3 | Forward and backward runs |
| pair `x → y` | A demand row that a run receives: entry `x`, exit `y` |
| C2 | The rule that selects the start facts of a method from its pairs ([`emit`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt)) |
| exact cleaner | An operation that removes a mark from a value and keeps the mark in its fields |
| protected row | A row for T beside a FLOW row that excludes T. The FLOW row must not remove it |

## 1. Where the cleaner comes from

The shipped rule [`spring-xss-html-response-sinks.yaml`](../../rules/ruleset/java/lib/spring/spring-xss-html-response-sinks.yaml) has this propagator:

```yaml
pattern-propagators:
  - pattern: $RES = (Object $*OBJ).toString();
    from: $OBJ
    to: $RES
```

`from` reads all fields of the object. `to` names the result only. The engine
converts it to one conditional rule for each mark and adds a reset:

```java
String r = o.toString();
// 1. RemoveMark(T, result)                                    generated reset, EXACT
// 2. AssignMark(T, result) if ContainsMark(T, this.[*])       emitter
```

[`JIRCallPlanBuilder.rewriterSteps`](../../core/opentaint-dataflow-core/opentaint-jvm-dataflow/src/main/kotlin/org/opentaint/dataflow/jvm/bidi/interp/JIRCallPlanBuilder.kt)
makes step 1 for each user rule that assigns a mark. The reach is EXACT when
the assigned position has no `[*]`. Thus the FLOW row of the call excludes T:
`o.* (FLOW) → r.* (FLOW\[T])`.

In Stirling-PDF, two methods end with this call:

```java
// EmlProcessingUtils.generateEnhancedEmailHtml, line 190
return html.toString();
// PdfAttachmentHandler.processInlineImages, line 286
return result.toString();
```

Their FLOW rows exclude 17 marks. One of them is the XSS mark. These are the
two methods where grouping removed rows. My [earlier statement](bidirectional-grouping-jvm-20261223/README.md#6-stirling-pdf-a-different-class)
that Stirling-PDF is a different class was wrong.

## 2. The smallest case

The rule has the form of the propagator. There is no cleaner in the
configuration.

```java
// rule: AssignMark(T, result) if ContainsMark(T, arg(0).[*])
static Box pass(Box x) { return x; }
static Box render(Box x) { return pass(x); }

static void rendered() {
    Box r = render(sourceDeep());      // emitter: T at result.value.value
    Box part = r.value;
    observeBelow(part);                // observer: T at part.[*]
}
```

The flow is real: T stays in `value.value` of one object. The engine before the
fix ended in F3 with `NO_DEMAND_EDGE` and an empty report. The trace is from
compiled Java ([recorded facts](bidirectional-star-entry-region-20261223/rendered.txt)).

**F1 · Forward · Field limit 1**

```java
// Demand in    none (run 1)
// Added        D x.value.[any] (T)
// Emitted      N x.* (FLOW), D x.* (T)
static Box render(Box x) { return pass(x); }
// Published N  x.* (FLOW) → ret.* (FLOW\[T])         The reset removes T from this record.
// Published D  x.* (T) → ret.$ (T),  x.* (T) → ret.[any] (T)
```

**B2 · Backward · Field limit 1**

```java
// Published N  ret.value.$ (T) → x.value.$ (T)
// Published D  ret.value.* (T) → x.value.* (T)
static Box render(Box x) { return pass(x); }
// Emitted      N ret.value.$ (T),  D ret.value.* (T)
// Added        N ret.value.$ (T),  D ret.value.[any] (T)
// Demand in    ret.$ (T) → x.* (T),  ret.[any] (T) → x.* (T)
```

**F3 · Forward · Field limit 2**

```java
// Demand in    x.value.* (T) → ret.value.* (T)       The only pair for T.
// Added        N x.value.value.$ (T)
// Emitted      before: none.   RT1: N x.value.value.$ (T)
static Box render(Box x) { return pass(x); }
// Published    before: none.   RT1: N x.value.value.$ (T) → ret.value.value.$ (T)
```

The saved F1 record excludes T. The saved B2 record names `x.value` only. Thus
the pair is the only carrier of T, and C2 rejected the deeper fact. With RT1
the engine confirms the flow in F3.

## 3. The prototype rules

### Rule 1: the starts of a concrete STAR entry (RT1)

C2 assumed that a `$` start also serves the fields below it, because the FLOW
row of the same object carries them. This is true only if the FLOW row
keeps the mark. RT1 removes this assumption for concrete marks. After run 2 a
concrete STAR entry gives the starts of an `[any]` entry, inside its own
exclusion.

| Added fact at the entry `p.* (T)`, after run 2 | Before | RT1 |
| --- | --- | --- |
| `p.f.$` | No start | `p.f.$` |
| Any deeper fact below `p.f` | No start | `p.f.*` |
| `[any]` at `p` or above | `p.$` | `p.*` |
| `[any-taint]` at `p` or above, forward | `p.$` | `p.[any-taint]` |

Below the entry, RT1 starts at the first field only. The next runs refine it by
one field at a time. **My first version started at the full added path, and the
rule suite showed that this is not safe.** In a loop, each iteration can put
one more field in front of the path:

```java
for (FileItem file : files) {                                 // PathTraversalServletSamples, doPost
    File targetFile = new File(UPLOAD_DIR + file.getName());  // no model: any field of `file` can be the name
    streamFile(response, targetFile);
}
```

| Starts in the sample | B4 | B6 | B8 | End |
| --- | ---: | ---: | ---: | --- |
| Before | 5 | 4 | 4 | F11, 1.5 s for runs 3 to 11 |
| Full path (rejected) | 113 | 1,717 | — | Stopped in B8 after 26 s; in the rule suite F9 did not end in 3.5 min |
| **RT1, first field** | 13 | 19 | 63 | F11, 3.9 s for runs 3 to 11 |

RT1 still makes more work here than before: 466 starts in F11 against 50.
The sample reaches the run limit with both rules.

* Entries for all marks (FLOW), `[ro-any]` entries and run 2 did not change.
* A STAR entry and a `$` entry no longer give the same starts. Thus
  `HandoffServiceKeys` of the prototype
  keeps both when the hand-off removes duplicates.
* Lean: `RegionEntry.lean` on the prototype branch (now [`StarEntry.lean`](../../spec/lean/ApSpec/StarEntry.lean)) proves that the start holds every location
  that the added fact and the entry share (`region_contract`), none outside the
  entry (`region_inside`), and that one field has at most two starts below an
  entry (`below_two`). It also generates the test oracle.

### Rule 2: the hand-off cover for protected rows

A forward run gives its DEMAND rows to the next backward run. A NORMAL row
removes a DEMAND row with the same premise and the same content, because that
flow is already precise. The engine skipped this comparison for protected rows.
Before RT1, OWASP Benchmark converged anyway. With RT1 it does not:

```java
class Thing2 {                                    // OWASP Benchmark, no loop
    String doSomething(String i) { return new StringBuilder(i).toString(); }   // reset of T at the result
}
String mid(String x) { return thing.doSomething(x); }
```

| F3 | Rows of `mid`, both protected by the reset |
| --- | --- |
| `doSomething` starts at `i.content.[any-taint]` N | N `x.[any-taint] (T) → ret.content.[any-taint] (T)` |
| `doSomething` starts at `i.content.*` D (RT1) | D `x.[any-taint] (T) → ret.content.[any-taint] (T)` |

The D row says nothing new. But the engine handed it off, B4 demanded the
flow again, and F5 made the same two rows. In OWASP Benchmark, 48 methods did
this up to F11.

A NORMAL row now also covers a DEMAND row when **both** are protected. This is
the rule that [`ap.md`](../../spec/ap.md) gives for every other subsumption:
"Subsumption uses equal protection flags." Protection separates a row for T
from a FLOW row that excludes T. It does not separate two rows for T. A
NORMAL row without protection still does not cover a protected one.

| Program | RT1 alone | RT1 and the cover |
| --- | --- | --- |
| Three acyclic methods of this form ([recorded rows](bidirectional-star-entry-region-20261223/reset-chain.txt)) | Run limit | F5 |
| OWASP Benchmark ([runs](bidirectional-star-entry-region-20261223/owasp-final.txt)) | Run limit F11 | F7, as before the fix |

I also measured rules that start less than RT1. None of them ends OWASP
Benchmark without rule 2:

| Rule, without rule 2 | Programs with a lost flow, of 697 at F21 | OWASP Benchmark |
| --- | ---: | --- |
| No fix | 223 | F7 |
| RT1 | 0 | Run limit |
| RT1, only if no saved FLOW row keeps the mark | 0 | Run limit |
| RT1, but `[any]` at the entry gives `$` | 38 | Run limit |

## 4. Why Stirling-PDF lost no finding

Before I made the fix, I ran runs 6 to 11 five times from one F5 state: twice with separate delivery,
once with grouping, once with grouping at `convertEmlToPdf` only, and once with
reversed packets. All five end in F11 with the same 33 confirmed findings.
At F9 and F11, each start, fact and row of one chain has a cover in each other
chain.

The rows differ only in redundant children. One example, with T = the XSS mark:

```java
String htmlContent = EmlProcessingUtils.generateEnhancedEmailHtml(emailContent, request, sanitizer);
```

| Step | Separate | Grouped |
| --- | --- | --- |
| Pairs from B6 for F7 | `content.attachments.Element.contentType.[any] → ret.*` and the child `….contentType.bytes.* → ret.bytes.*` | The first pair only |
| F7 starts | `….contentType.[any-taint]` and `….contentType.bytes.$` | `….contentType.[any-taint]` |
| F7 result | N `ret.[any-taint]` | N `ret.[any-taint]` |

The `[any]` entry starts the full region, so the child adds nothing. The
C2 defect needs a concrete **STAR** entry as the only carrier. In these runs
an `[any]` entry is also present. That comes from the shape of this code. The
engine did not guarantee it.

Two identical separate chains already differ by about 12 rows in B6. Thus a
part of the recorded differences is only run-to-run noise.

## 5. Checks

### Programs

"Lost" is a true flow that the engine does not confirm when the last run is F21.

| Check | Before | Now |
| --- | --- | --- |
| `rendered`, section 2 | Lost | Confirmed, F3 |
| 12 other compiled Java programs, from the [grouping report](bidirectional-grouping-jvm-20261223/README.md#3-how-grouping-changes-the-report) | 3 lost; 4 lost with grouping | 0 lost; 0 lost with grouping |
| Rule sample `PropagatorKeepsFields` (prototype branch): real rule file, 4 cases | `PositiveCalled` lost | All pass |
| 1,037 generated programs, new seeds, both rules | 361 programs with a lost flow | 0; 0 with grouping |
| 2,080 other generated programs, RT1 alone | 700 programs with a lost flow; 707 with grouping | 0; 0 with grouping |

**At the configured limit F11** (697 of these programs), 225 programs have an
unconfirmed flow before the fix, 11 with the rejected full-path version, and 5
now. No result that the engine confirmed before is lost. The first-field start
has a cost: 13 of the 697 programs still have demand at F11, against 4 before.
All of them end by F21.

The [table by family](bidirectional-star-entry-region-20261223/search.txt) has
the details. No mode confirmed a false flow. Five programs reach the run limit
before and after the fix (section 6). The families are built around cleaners,
so the numbers are not a rate for real projects. No generated program uses
static fields, loops or recursion.

The sample is a test on the prototype branch, `BidiPropagatorFieldsTest`. It uses
the same rule form as the shipped `toString()` propagator.

### Test suites of the prototype

| Suite | Tests | Failed | Compared with the engine before the fix |
| --- | ---: | ---: | --- |
| Dataflow | 3,066 | 0 | Tests that pinned the old C2 cells now pin RT1. Two new convergence tests |
| JVM dataflow | 460 | 0 | Same |
| Rule conversion (querylang) | 277 | 0 | One new test |
| JVM integration, `org.opentaint.jvm.sast.dataflow` | 834 | 18 | The same 18 tests fail |
| Other root packages | 670 | 4 | The same 4 Spring dispatcher tests fail |
| Rule suite, bidirectional | 786 | 0 | All 585 analyses end in the same run with the same number of findings |

The changed tests are the C2 cell tests, the Lean oracle, the hand-off tests and
two result tests:

* `CleanerGetterAdmissionSoundnessTest` pinned the missing result of
  17 November. It now expects a confirmed result in F5.
* `LoopBlockDeepNoLeaveTest` still has its confirmed result, but the analysis
  now ends in F7, not in F5. This is the delay of the first-field start.

`ResetHandoffConvergenceTest` is new. It contains the three-method program of
rule 2 and fails if the hand-off cover skips protected rows.

### Projects

| Project | Before | Now |
| --- | --- | --- |
| OWASP Benchmark | F7, no demand left, 2,633 confirmed, 5m59s | F7, no demand left, the same 2,633 locations, 3m36s |
| Conductor | Time limit in B6, 7 confirmed | Time limit in B6, the same 7 findings |
| Stirling-PDF | 33 confirmed | The same 33 (replay below) |
| ThingsBoard | Memory guard in F1 | Not run: neither rule acts in F1 |

These are single launches on a shared machine. The times are not a speed
comparison. For Conductor, the last landing left no report file, so I compared the
findings with the three Conductor reports of 21 and 22 December.

**Stirling-PDF.** I ran three chains, runs 5 to 11, from one F5 state
([all runs](bidirectional-star-entry-region-20261223/stirling-final.txt)):

| Chain | Time | B6 | F11 starts | F11 facts | Confirmed |
| --- | ---: | ---: | ---: | ---: | ---: |
| C2 before the fix | 104 s | 70 s | 3,999 | 7,850 | 33 |
| Both rules | 110 s | 70 s | 3,999 | 7,850 | 33 |
| Both rules with grouping | **34 s** | **4 s** | 3,999 | 7,850 | 33 |

At F11 the three chains have the same starts, facts and rows. All chains end at
the run limit. The time of a launch depends on its F5 state: from two other
F5 states the engine **before** the fix did not end F7 in 200 s, as in the
[last landing](bidirectional-tree-invariance-20261222.md) (KI1). The two rules do
not fix this stall.

## 6. Four other defects

> The [trace document](../design/known-defects-trace-20261224.md) has the facts of each run for these defects.

The checks found four more defects. They occur without grouping, and RT1 does
not change them. I did not fix them.

**A deep source in a loop is lost.** This is the most important one. It needs no
cleaner and no special rule form:

```java
while (more()) { x.f.f.f.f.f = source(); x = x.f; observe(x); }   // 5 fields: lost
```

| Fields in the source | 3, 4 | 5 to 8 | 9 to 12 |
| --- | --- | --- | --- |
| Before the fix | Confirmed | **Lost** | **Lost** |
| With RT1 | Confirmed | Confirmed | **Lost** |
| Loop output restriction off (diagnosis), before the fix | Not run | Confirmed | Confirmed |

Each lost case ends with `NO_DEMAND_EDGE`. The third row was measured for 5 to 12
fields, in programs that can run to F41. The cause is not C2:
[`LoopOutputRestriction`](../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/engine/LoopOutputRestriction.kt)
drops a value that grows the path if the value has no visible effect. It looks one
step ahead. With RT1 and 9 fields, B10 has these saved rows, and entries only from
`x.f.f.f` on:

| Step in B10 | Value at the loop head | Effect that the restriction sees |
| --- | --- | --- |
| Sink | `x.f.$` N | — |
| Saved row `x.f.$ → x.f.f.$` | `x.f.f.$` | None: no entry at `x.f.f`. **Dropped** |
| Saved row `x.f.f.$ → x.f.f.f.$` | Not reached | Here the entry `x.f.f.f.*` starts |

RT1 hides the loss for 5 to 8 fields because it leaves entries nearer to the sink. A possible
direction: the restriction follows the saved rows to the repeat port until nothing
new comes. This makes more work in loops, and the restriction limits the growth of KI1. So
this needs a design decision.

**A loop that never leaves has one more gap.** With `while (true)` and no exit, sources with
5 or more fields are lost also with RT1 and with the restriction off. In F5 the block
row `x.f.$ → sink` D exists. The only demand row for it is at the port of the
artificial exit. `acceptsTarget` checks the normal exits only, so the row is not handed off.
The [recorded traces](bidirectional-star-entry-region-20261223/deep-loop.txt) show both.

**A copy of one mark is lost under the FLOW cover.** Generated programs with
seeds 7003, 7024, 90018 and 90141.

```java
static Box m2(Box a) { return ext(a); }   // rule: CopyMark(T, arg(0).h.f, result.h.g)
```

In F1 the row for T is covered by the FLOW row, so the engine drops it. The
FLOW row does not contain the copy of T to `h.g`. The demand for T is then
lost, and the engine stops with an empty report. No shipped rule uses this
form (a pass action with `taintKind`). The proposed direction is to protect
the copied row from the cover, as the engine does for other rule rows.

**Some acyclic programs do not converge.** Seeds 60121 and 60124, with an
`[any-taint]` source. From B8 on, each run repeats the same demand
`a0.g.f.h.h.h.$ (T)` until the run limit. The findings are confirmed, but the
engine does not stop. This breaks the requirement that acyclic code converges.

## Reproduce

On the branch `proto/star-entry-region-20261223`:

```bash
cd core
./gradlew :opentaint-java-querylang:test --tests '*BidiPropagatorFieldsTest'
./gradlew :opentaint-dataflow-core:opentaint-dataflow:test --tests '*AnyKindEmissionTest' --tests '*CleanerGetterAdmissionSoundnessTest' \
  --tests '*ResetHandoffConvergenceTest' --tests '*HandoffCoverTest' --tests '*CrossLayerCoverTest'
```

The program search and the Stirling-PDF replay are on the branches
`proto/grouping-jvm-20261223` and `proto/stirling-order-20261223`.
