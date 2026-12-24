# Grouping loses a confirmed result on compiled Java

23 December 2026 · Prototype branch `proto/grouping-jvm-20261223` at `4cb0c079b` · No production file changed

**The JVM interpreter can produce the failing demand pair.** I compiled
12 small Java programs and ran them through the real interpreter. In
`fields`, separate delivery confirms the flow. Grouping gives an empty
report at the same run. Every rule in the program is a legal JVM rule.

**The cause is an older defect that does not need grouping.** After a
cleaner removes T from a value, only a concrete STAR row carries T in the
fields of that value. After run 2, C2 cannot start a deeper fact at such
an entry. The [root cleaner report](../bidirectional-cleaner-getter-soundness-gap-20261117.md)
documented this gap on 17 November, and `CleanerGetterAdmissionSoundnessTest`
pins it. Grouping removes the extra child row that sometimes hides it.

**Update, 24 December: the defect is open.** Rule RT1 changes C2 for concrete
STAR entries. With the prototype, all 12 programs confirm the flow, with and
without grouping. The rule was landed for one day without approval and is
withdrawn. The [proposal](../../../spec/known-defect-fixes.md#4-mark-kinds) now repairs the
FLOW row and does not change C2. The
[prototype report](../bidirectional-star-entry-region-20261223.md) also
corrects section 6: Stirling-PDF has the same trigger.

**The repair selected in November is not sufficient.** It closes the
November program. It does not close `scrubbed`, `stored` or `fields`.
With that repair active, grouping loses more programs than before.

## Notation

| Term | Meaning |
| --- | --- |
| `$`, `*`, `[any]` | EXACT, STAR and ANY tails |
| `(T)`, `(FLOW)`, `(FLOW\[T])` | A fact for mark T, for all marks, and for all marks except T |
| N, D | NORMAL and DEMAND layers |
| F1, B2, F3 | Forward and backward runs |
| pair `x → y` | A demand row that a run receives: entry `x`, exit `y` |
| C2 | The rule that selects the start facts of a method from its pairs ([`emit`](../../../core/opentaint-dataflow-core/opentaint-dataflow/src/main/kotlin/org/opentaint/dataflow/bidi/ap/RestrictedInitialPolicy.kt)) |
| exact cleaner | `RemoveMark` at a position without `[*]`. It cleans the value and keeps its fields. |

## 1. The smallest case, with grouping off

The source marks `x.value.value`. The cleaner removes T from `x` only.
The observer has the two alternatives that the rule converter writes
for `$*X`: T at the argument, or T in any field below it.

```java
static Box scrub(Box x) { clean(x); return x; }   // rule: RemoveMark T at arg(0)

public static void scrubbed() {
    Box r = scrub(sourceDeep());                  // rule: T at result.value.value
    Box part = r.value;
    observeBelow(part);                           // T is at part.value
}
```

The flow is real. [`CleanerDslAnalysisTest`](../../../core/src/test/kotlin/org/opentaint/jvm/sast/dataflow/CleanerDslAnalysisTest.kt)
also requires a mark below a value to survive a plain cleaner. The current
engine stops at F3 with `NO_DEMAND_EDGE` and an empty report. If `clean`
is called in `scrubbed` itself, or if it is removed, the engine confirms.

An exact cleaner is the usual form. For a sanitizer without a star the
converter [cleans only the base position](../../../core/opentaint-java-querylang/src/main/kotlin/org/opentaint/semgrep/pattern/conversion/taint/composition/TaintCleanCompositionStrategy.kt#L48-L78).

### Per-run trace

[Recorded facts](scrubbed.txt). The compiled Java program has the same
pairs and starts in `scrub`. Facts carry T unless marked.

**F1 · Forward · Field limit 1**

```java
// Demand in    none (run 1)
// Emitted      N x.* (FLOW), D x.* (T)
Box scrub(Box x) {
    clean(x);        // FLOW: x.* (FLOW\[T]) N.   T: x.[any] D.
    return x;
}
// Published N  x.* (FLOW) → ret.* (FLOW\[T])     This record does not carry T.
// Published D  x.* → ret.[any],  x.* → x.[any]
```

**B2 · Backward · Field limit 1**

```java
// Published N  ret.value.$ → x.value.$
// Published D  ret.value.* → x.value.*
Box scrub(Box x) {
    clean(x);        // x.value is below x. The cleaner does not apply.
    return x;
}
// Emitted      D ret.value.*,  N ret.value.$
// Added        D ret.value.[any],  N ret.value.$
// Demand in    ret.[any] → x.*,  x.[any] → x.*
```

**F3 · Forward · Field limit 2**

```java
// Demand in    x.value.* → ret.value.*           The only pair for T.
// Added        N x.value.value.$
// Emitted      none                              C2 rejects the deeper field.
Box scrub(Box x) { ... }
// Published    nothing. No demand remains. The report is empty.
```

The saved F1 record excludes T. The saved B2 record starts at
`ret.value.$` and does not match `value.value`. Thus no other pair and no
record answers the call. This is the case that the [status report](../bidirectional-grouping-status-20261223.md)
asked for.

## 2. C2 narrows the same entry in two more places

`stored` puts the cleaned value in a new object. [Recorded facts](stored.txt).

```java
static Box scrubInto(Box x) { clean(x); Box r = new Box(); r.inner = x; return r; }
```

In B4 the pair is `ret.inner.value.* → x.value.*`. The caller adds
`D ret.inner.value.[any]`. C2 emits the **exact** start `ret.inner.value.$`.
The F5 pair is then `x.value.$ → ret.inner.value.$`. It cannot match the
mark at `x.value.inner.value`.

| Added fact at a STAR entry `p.*` for T, after run 2 | C2 gives | Result |
| --- | --- | --- |
| Exact fact below `p`, forward run | No start | `scrubbed` F3 |
| MAY fact at `p`, or at a prefix of `p` | `p.$` | `stored` B4 |
| Exact fact below `p`, backward run | No start | Search seed 7046, B4, after the other two cells were changed |

C2 assumes that a `$` start also serves the fields below it by object
identity. This is the "covered or served" contract
[C2K](../../../spec/any-kinds.md#L659). It holds when a FLOW row carries the
mark. The exact cleaner removes T from that row. Question
[B23 (2)](../../../spec/any-kinds.md#L2255) of the kinds specification asks
if a `$` start for a concrete mark serves such a region. These programs
answer: **not when the FLOW row excludes the mark**.

## 3. How grouping changes the report

```java
Box tmp = split(wrap(sourceDeep()));   // wrap: clean(x), result.outer.inner = x
Box result = right ? tmp.right : tmp.left;
result.other = null;
observeFields(result);                 // rule position arg(0)[*] only
```

One rule of `split` has two copy actions: the child
`arg.outer.inner.value.value → result.left` and the parent
`arg.outer → result.right`. [Recorded facts](fields.txt).

| Step | Separate delivery | Grouped |
| --- | --- | --- |
| B4 facts added at `wrap` | `ret.outer.[any]` and `ret.outer.inner.value.[any]` | `ret.outer.[any]` only |
| B4 starts for T | `ret.outer.inner.*` and `ret.outer.inner.value.*` | `ret.outer.inner.*` only |
| B6 starts for T | `R.*` and `R.value.*`, `R = ret.outer.inner.value` | `R.*` only |
| F7 start for `arg.value.value.$` | Exact | None |
| End | Confirmed, F7 | Empty, F7, `NO_DEMAND_EDGE` |

The parent covers the child, so the point sends only the parent. That is
correct within the run. The child was the only source of a pair that
names the deeper field.

All results below come from compiled Java ([full output](java-runs.txt)).
"Yes" means that the true flow is confirmed.

| Program | Separate | Grouped | FLOW fix, separate / grouped | Repair, separate / grouped | Star | Wide, separate / grouped |
| --- | --- | --- | --- | --- | --- | --- |
| `unscrubbed`, `scrubbedInline` | Yes | Yes | Yes / Yes | Yes / Yes | Yes | Yes / Yes |
| `scrubbed` | **No** | **No** | No / No | No / No | Yes | Yes / Yes |
| `stored` | **No** | **No** | No / No | No / No | No | Yes / Yes |
| `fields` | Yes | **No** | Yes / No | Yes / No | Yes | Yes / Yes |
| `fieldsSwapped`: parent action first | **No** | **No** | No / No | No / No | Yes | Yes / Yes |
| `joined`, `joinedSwapped`: converter observer | Yes | Yes | Yes / Yes | Yes / Yes | Yes | Yes / Yes |
| Four `*Plain*` programs: no cleaner | Yes | Yes | Yes / Yes | Yes / Yes | Yes | Yes / Yes |

* `fields` and `fieldsSwapped` differ only in the order of two actions in
  one rule. The current engine confirms one of them.
* `fields` needs an observer with only the `[*]` position. The converter
  writes both positions. With both, `joined` keeps the result in both modes.
* *Repair* is the [November change](../../design/bidirectional-disjoint-cleaner-flow-20261117.md)
  for exact cleaners. *Star* is the [earlier experiment](../bidirectional-star-grouping-20261223.md#can-the-parent-alone-serve-the-original-example)
  that starts exact facts. *Wide* also keeps the STAR start for MAY facts.

## 4. Search over JVM rule forms

I generated programs from the forms that the interpreter can emit. An
independent exact evaluator gives the true flows. The table counts true
flows that are **not confirmed** ([full table](search.txt)). The seeds
were not used to develop the switches. The last run is F21 to separate a
loss from a delay. Each cell gives separate / grouped.

| Family | Programs | Current | Repair | Star | Wide |
| --- | ---: | ---: | ---: | ---: | ---: |
| `joined`: observer `[*]` only | 520 | 328 / **333** | 258 / **317** | 63 / 63 | 0 / 0 |
| `joined2`: converter observer | 520 | 319 / 319 | 225 / **230** | 63 / 63 | 0 / 0 |
| `clean2`: random shapes with an exact cleaner | 484 | 201 / 201 | 142 / **143** | 90 / 90 | 0 / 0 |
| `write2`: random shapes, cleaner in some | 490 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |

1. **Grouping alone.** Five programs lose the result permanently. With the
   converter observer the current engine shows no permanent grouping loss.
2. **Repair and grouping.** The repair makes separate delivery confirm more.
   Grouping then loses 59, 5 and 1 of those results.
3. **FLOW fix.** It changed no report in any batch. The switch works: it
   restores `PassGroupingSiblingTest` with grouping on. A family with the
   shape of that test (546 programs) also showed no difference.
4. **Configured limit F11.** With star or wide, grouping still delays some
   results. Between 0 and 7 programs per family are provisional at F11 and
   confirmed later. This agrees with the [field limit result](../bidirectional-star-grouping-20261223.md#a-field-limit-can-still-change-the-report).
5. **No false result.** No mode confirmed a flow that the evaluator rejects
   in 26,572 program runs. Some seeds occur in more than one batch.

**Limits of the search.** The families are built around cleaners, so the
rates say nothing about real projects. Sources are exact; there is no
`[any-taint]` source, loop or recursion. Two of 107 programs in the
general family (seeds 7003 and 7024) miss a flow in every mode without
a cleaner. The [prototype report](../bidirectional-star-entry-region-20261223.md#6-four-other-defects)
traces them to a copy of one mark.

## 5. The wide rule is a diagnosis, not a fix

The [withdrawn rule RT1](../../../spec/known-defect-fixes.md#102-new-starts-below-a-star-entry) gives
starts in the same region, but only at STAR entries, inside their exclusion,
and at the first field below the entry. It does not have the problems below.

I ran the 2,866 tests of `org.opentaint.dataflow.bidi` with each switch.

| Switch | Failed | What failed |
| --- | ---: | --- |
| Star | 7 | Tests that pin C2, the Lean C2 table and the handoff keys |
| Wide | 30 | The same kind of tests, and four behavior tests below |

With wide, both cleaner cases of `CleanerGetterAdmissionSoundnessTest`
**do not converge in 15 runs**. They are acyclic and have an `[any-taint]`
source. This breaks the requirement that acyclic code converges.
`LoopBlockDeepNoLeaveTest` stops at F7 instead of F5, and one case of
`MustCoverApplyTest` has a different row. With all switches off, the 298
tests of the affected classes pass.

The wide run was made before the November repair switch existed. That
switch was off in it.

## 6. Stirling-PDF: a different class

> **Corrected on 23 December.** "A different class" is wrong. The engine
> generates an exact cleaner for each user rule that assigns a mark, so the
> two Stirling-PDF methods have the same trigger. I also ran Stirling-PDF
> again: all lost starts are inside starts that stay. See the
> [prototype report](../bidirectional-star-entry-region-20261223.md#4-why-stirling-pdf-lost-no-finding).

I checked the 37 demand rows that [grouping removed](../bidirectional-grouping-safety-20261222.md#what-changed-when-only-those-rows-were-removed)
against the recorded rows that remained ([all rows](stirling-rows.txt)).

| Rows | What remains |
| ---: | --- |
| 28 | The same entry with the wider exit `X.*` in place of `X.bytes.*` |
| 7 | A wider **`[any]`** entry with the wider exit |
| 2 | No single covering row. Both are FLOW rows of a loop block in `processInlineImages`. |

The log names four of the eight missing starts. All four are exact starts
at a `bytes` field for one concrete mark. In each case the remaining pair
has an `[any]` entry at or above the added `[any-taint]` fact. For that
pair C2 gives the `[any-taint]` start, which contains the missing location.
No remaining pair in these cases has the STAR entry of section 1.

This explains why the report did not change in F7. It is a check of the
recorded rows against the C2 rule. I did not run Stirling-PDF again. The
log does not name the other four starts, and I did not trace the
replacements of the four summary facts and the B8 row.

## Reproduce

In the prototype worktree, with JDK 17 and the usual Gradle setup:

```bash
git worktree add ../grouping-jvm proto/grouping-jvm-20261223
cd ../grouping-jvm/core
./gradlew :test --tests '*GroupingJvmTest'     # the failures are the losses in section 3
```

`scripts/grouping-probe/README.md` on that branch describes the search,
the switches and the trace command.
