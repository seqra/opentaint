# Raw engine output for the known defects

One file per program. [The trace document](../known-defects-trace-20261224.md) explains them.

| Folder | Engine |
| --- | --- |
| `current/` | `saloed/bidirectional` at `7678afb0f`. The files `boxedTwice`, `loop4Throw`, `thrown5` and `twoInspectsDeep` come from `proto/defect-fixes-20261224` without flags, which has the same rules. `recursion5`, `nestedDirect`, `continueBeforeLoop`, `thenThrow` and `nestedForever` come from `proto/demand-renewal-20261224`, also without flags without flags |
| `fixed/` | `proto/demand-renewal-20261224` with all rules of the [proposal](../../../spec/known-defect-fixes.md) except loop readers: `-Dprobe.rootx=true -Dprobe.fix=XTPvdyoe`. `loop5`, `forever5` and `thrown5` stay lost there. `nestedDirect`, `continueBeforeLoop`, `thenThrow` and `nestedForever` have the flags of version 5: `-Dprobe.rootx=true -Dprobe.fix=XPvdyoe123 -Dprobe.graph=one -Dprobe.deadExit=true -Dprobe.plainHandoff=true` |
| `rule1/` | the withdrawn prototype with rule 1 (STAR entry starts) and the old hand-off cover |

## Reproduce

The programs, the rules and the printer are on the branch `proto/known-defects-20261224`:

- `core/samples/src/main/java/test/samples/bidi/KnownDefectsSample.java`
- `core/src/test/kotlin/org/opentaint/jvm/sast/dataflow/KnownDefectsTraceTest.kt`

The branch `proto/star-entry-region-trace-20261224` has the same test and rule 1. Set `probe.oldcover=true` there for
rule 1 without rule 2. `probe.gradle` sends the flags to the test process:

```bash
cd core
mkdir -p /tmp/defects
./gradlew -I ../docs/design/known-defects-trace-20261224/probe.gradle -DprobeArgs=defects.out=/tmp/defects \
  :test --tests '*KnownDefectsTraceTest' -x :opentaint-ir:go:buildGoServer
```

## Lines

| Line | Meaning |
| --- | --- |
| `ADDED m L/L fact from c:line premise` | a caller delivers a fact to `m` (layer of the caller fact / of the link) |
| `START m fact` | a start fact of `m` |
| `[i Lline] statement` | the facts before the statement in the direction of the run, as `premise -> layer fact` |
| `ROW`, `HANDOFF`, `NEXT_PAIR` | a published row, a row for the next run, a pair of the next run (entry, exit) |
| `TARGET` | an observer (or, in a backward run, a source) that a premise reaches |
| `APPLY m kind callee: input, row => result` | a row applied at a call. `current`: a row of this run; `same`, `opposite`: a saved record |
| `COVERED`, `NO_EXIT_DEMAND`, `LOOP_DROP` | a row that the store cover, the exits of the demand, or the loop restriction dropped |
| `BLOCK_*` | the same for a loop block; `in` and `out` are ports, -1 is the source target and -2 the observer target |
