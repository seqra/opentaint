# PROPOSED: the starts of a concrete STAR entry, and the hand-off cover of protected rows

24 December 2026 · Status: **proposal for review. The engine does not have these rules.**

| Item | Where |
| --- | --- |
| Defect, with traces | [known-defects-trace-20261224.md](../docs/design/known-defects-trace-20261224.md), sections 1 and 7 |
| Lean model | [`StarEntry.lean`](lean/ApSpec/StarEntry.lean): constructive, axioms `propext` and `Quot.sound` only |
| Prototype | `proto/star-entry-region-20261223`. It was landed on 23 December without a spec and without approval, and it is withdrawn (`7678afb0f`) |
| Measurements | [report of 23 December](../docs/reports/bidirectional-star-entry-region-20261223.md), all on the prototype |

**The problem.** C2 gives no start below a concrete STAR entry. It assumes that the FLOW row of the same object carries
the mark there. After an exact reset of the mark, the FLOW row does not carry it, and a real flow is lost. The engine
adds such a reset for each user rule that assigns a mark. The loss does not need grouping. Grouping only makes it more
frequent.

**The proposal** has two rules:

1. **RT1.** After run 2, a concrete STAR entry gives the starts that an `[any]` entry gives, inside the exclusion of
   the STAR entry.
2. **HZ1-P.** At the hand-off of a forward run, a protected N row covers a protected D row of the same premise. Now
   the hand-off skips protected rows.

**Why two rules.** RT1 finds the lost flows. It does not need HZ1-P to be sound. But with RT1 alone, OWASP
Benchmark and small acyclic programs repeat a demand up to the run limit. HZ1-P stops these repeats.

**The weak point.** The model proves that no flow of one call is lost. It does **not** prove that acyclic code
converges with RT1. This rests on measurements only (§6).

**Parts.** [Notation](#notation) · [1. The broken assumption](#1-the-broken-assumption) ·
[2. Semantic scope](#2-semantic-scope) · [3. Rule RT1](#3-rule-rt1-the-starts-of-a-concrete-star-entry) ·
[4. Rule HZ1-P](#4-rule-hz1-p-the-hand-off-cover-of-protected-rows) · [5. Proofs](#5-proofs) ·
[6. Convergence](#6-convergence-not-proved) · [7. Cost](#7-cost) · [8. Alternatives](#8-alternatives) ·
[9. If the proposal is approved](#9-if-the-proposal-is-approved) · [10. Questions](#10-questions-for-the-review)

## Notation

> Names for all parts. No run behaviour.

| Term | Meaning |
| --- | --- |
| `$`, `*`, `[any]`, `[any-taint]` | EXACT, STAR, MAY and MUST tails. `*/{g}`: not through the field `g` |
| `(T)`, `(FLOW)`, `(FLOW\T)` | a fact for the mark T, for all marks, for all marks except T |
| N, D | NORMAL and DEMAND layers |
| F1, B2, F3 | forward and backward runs. "After run 2" is F3 and each later run, in both directions |
| pair `entry → exit` | a demand row that a run receives |
| added fact | a fact that a caller delivers to a method |
| start | a fact that C2 selects for an added fact at an entry. The method is analyzed for each start |
| record | an N row that is saved and applied at calls in later runs |
| protected row | a row for T beside a FLOW row that excludes T. The FLOW row must not remove it (`nonSubsumable`) |
| exact reset | `RemoveMark(T, result)`: removes T from the value `result`, not from its fields |
| CURRENT, NEW | the engine at `7678afb0f`, this proposal |

## 1. The broken assumption

> Why C2 has the gap, and why no check found it.

```java
static Obj pass(Obj x) { return x; }     // RemoveMark(T, result)                                 generated reset
                                         // AssignMark(T, result) if ContainsMark(T, arg(0).[*])  user rule
static Obj render(Obj x) { return pass(x); }
```

In F3 the caller adds N `x.f.g.$ (T)` to `render`, and the only pair for T is `x.f.* (T) → ret.f.* (T)`.

| Carrier of T to `ret.f.g` | CURRENT |
| --- | --- |
| a start at the pair | none. `RestrictedInitialPolicy.kt:43` gives a start below a STAR entry in run 2 only |
| the record of F1 | `x.* (FLOW) → ret.* (FLOW\T)`. It excludes T at each location, also at `f.g`, where the reset does nothing |

The contract C2K of [any-kinds.md](any-kinds.md) permits this gap. It says that each common location of the added
fact and the entry "lies in a start, or a `$` start at a moved entry **serves it by object identity**". Object identity
is right for a value: when `x` moves, `x.f.g` moves with it. For a mark it is right only if the FLOW row keeps the mark.

| Check of 2026 | Why it did not find the gap |
| --- | --- |
| `c2_contract_new`, `dollar_serves_moved` (Lean) | the model has no marks at `Serves`. It is an assumption of the theorem, not a result |
| `Exempt` in the same theorem | excludes the cell "below a STAR entry after run 2" from the contract |
| the census of `SubsumptionDelay.lean` | its entries are `[rw-any]` only ("the widest entries"), so it never met a STAR entry |

`StarEntry.lean` closes this hole in the model:

| Result | Statement |
| --- | --- |
| `current_loses`, `current_loses_at` | two witnesses with a reset: a real flow, and CURRENT carries nothing. Below the entry (`rendered`) and at the entry (`[any]` gives `$`) |
| `current_serves_without_reset` | without a reset the FLOW row carries every location. This is why the gap is hidden |
| `#guard` checks, §4 of the file | a STAR entry `x.*(T)`, 1,736 forward and 1,064 backward cases (a caller fact and a flow of the callee). **Without a FLOW row for T, CURRENT loses 1,041 and 633. With the FLOW row it loses 0.** The FLOW row is the exact condition |

## 2. Semantic scope

> What changes, what stays, and which hidden changes I looked for.

### Selected changes

| # | Change | CURRENT | NEW |
| --- | --- | --- | --- |
| S1 | C2 at a concrete STAR entry, after run 2 | `x.p.$` at or above the entry; nothing below it | the starts of an `[any]` entry inside the exclusion of the entry (§3) |
| S2 | the service key of the hand-off | the entries `x.p.*(T)` and `x.p.$(T)` have one key, so one of two pairs is dropped | two keys (§3.3) |
| S3 | the hand-off cover, forward runs | a protected D row is always handed off | a protected N row of the same premise covers it (§4) |

S2 is not an independent choice. It must change with S1, and it was not named in the landed version.

### Unchanged

- FLOW entries, `$`, `[any]` and `[ro-any]` entries, and group marks: the same starts (`emitRt_off`).
- Run 1 and run 2, sources, observers, transfer rules, summary application, the summary stores.
- SA. It has the same cover function for TAINT rows, but S3 is in the hand-off read only (`RunSummaries.demandEdges`).
- Rows with premise ZERO, targets, seeds, premise sets: HZ1-P does not compare them.
- The field limit and the caps of the field index. No switch, no new flag, no new field in a data class.

### Hidden changes that I looked for

| Possible change | Result |
| --- | --- |
| Equality and hashing | `HandoffC2Key` and `HandoffC5Key` have the same fields. Their values differ for a concrete STAR entry (S2). No other key changes |
| Premise matching | no change. But new premises appear: `x.p.f.*(T)`, `x.p.f.$(T)`, `x.p.*(T)`, `x.p.[any-taint](T)` for a STAR entry |
| Layers | no change in the rule. A TAINT STAR start is always D. So an N fact two or more fields below the entry gives a **D** start, and its result can be provisional for some runs |
| C5 (the filter of the published rows) | it must admit the new starts as premises. `canEmitInitial` changes with `emit`; otherwise the rows are dropped |
| Reports | HZ1 and HZ1-P remove requests. A request can be the only reason for a **provisional** entry (class B in [htp-handoff-cover.md](htp-handoff-cover.md)). HZ1-P has no proof for provisional entries (§5) |

## 3. Rule RT1: the starts of a concrete STAR entry

> Entry `x.p.*(T)/E` with a concrete mark, after run 2. Added fact with a mark that the entry admits.

`f` is the first counted field after `x.p`, and `q` is a longer rest. An added fact through a field of `E` gives no
start, as now. A fact above the entry must admit the first field of the rest of the path, as now. The build of
`StarEntry.lean` checks these cells on the entry `x.f.*(T)/{h}` (`cellsExpected`).

### 3.1 Forward runs

| Added fact | CURRENT | NEW | Layer |
| --- | --- | --- | --- |
| `x.p.$(T)` | `x.p.$(T)` | same | of the added fact |
| `x.p.*(T)`, `x.p.[any](T)` | `x.p.$(T)` | **`x.p.*(T)/E`** | D |
| `x.p.[any-taint](T)/G` | `x.p.$(T)` | **`x.p.[any-taint](T)/(E ∪ G)`** | of the added fact |
| above the entry, `[any]` | `x.p.$(T)` | **`x.p.*(T)/E`** | D |
| above the entry, `[any-taint]` | `x.p.$(T)` | **`x.p.[any-taint](T)/E`** | of the added fact |
| above the entry, `*` (PJ projects it to the entry) | `x.p.$(T)` | **`x.p.*(T)/E`** | D |
| above the entry, `$` | none | same | — |
| `x.p.f.$(T)` | none | **`x.p.f.$(T)`** | of the added fact |
| `x.p.f.q` with each tail; `x.p.f` with a tail other than `$` | none | **`x.p.f.*(T)`** | D |

### 3.2 Backward runs

| Added fact | CURRENT | NEW |
| --- | --- | --- |
| `[any-taint]`, at or above the entry | `x.p.$(T)` | **`x.p.*(T)/E`**: a backward run has no MUST start |
| each other row | as 3.1 | as 3.1 |

### 3.3 The service key

> The hand-off removes one of two pairs that ask for the same starts.

CURRENT gives `x.p.*(T)` and `x.p.$(T)` one key. This is correct today: the two entries give the same starts for every
added fact (`point_key_current`; [retained-demand-service-basis.md](retained-demand-service-basis.md) §4). With RT1
they do not (`point_key_region`). NEW: only `x.p.$(T)` is a point. A STAR entry has its literal key.

### 3.4 Why the first field only

A start could keep the full path `x.p.f.q.$(T)`. It is more precise, and it confirms earlier. But in a loop each
iteration can put one more field in front of the path. The prototype with full paths had 1,717 starts in B6 of one
sample servlet, against 4 today and 19 with the first field. With the first field, one field gives at most two starts
below an entry (`below_two`), and one run adds at most one field to the path (`region_depth`).

## 4. Rule HZ1-P: the hand-off cover of protected rows

> Forward runs after run 1, at the hand-off. It replaces the words "and not protected" in HZ1 of
> [must-cover-apply-implementation.md](must-cover-apply-implementation.md) II.2.

For a D row and the N rows with the same store and the same premise (not ZERO):

| D row | N row | CURRENT | NEW |
| --- | --- | --- | --- |
| not protected | not protected | the N row covers it by the law N.6 | same |
| protected | protected | no cover | **the N row covers it by the same law N.6** |
| protected | not protected | no cover | no cover |
| not protected | protected | no cover | no cover |
| a tree with protected and other leaves | each | no cover | no cover. For an N tree of this form, only its protected leaves can cover |

`ap.md` already states the principle for the other covers: "Subsumption uses equal protection flags." Protection
keeps a row for T beside a FLOW row that excludes T. Two rows for T with the same premise do not need it against each
other.

HZ1-P is the rule CL-P of [must-subsumption-points-20261129.md](../docs/design/must-subsumption-points-20261129.md) §7.
It was proposed on 29 November and not prototyped then.

**"No cover beyond SA".** This is a new instance of HZ1, not a new cover point. HZ1 is accepted, and its comparison stays:
one store, one premise, the same law. But it does extend a cover outside SA, so it is question 2 for the review.

### The case that needs it

```java
static native Obj hold(Obj x);                     // result = x,  result.c = x,  AssignMark(T, result) if T at x
static Obj wrap(Obj x) { return hold(x); }
static Obj mid(Obj x)  { return wrap(x); }
```

With RT1, `wrap` has two starts for one added fact `x.c.[any-taint]` N: `x.c.[any-taint]` N at the entry `x.c.*`, and
`x.c.*` D below the entry `x.*`. So `mid` has two equal rows:

```text
x.[any-taint] (T) → ret.c.[any-taint] (T)    N, protected
x.[any-taint] (T) → ret.c.[any-taint] (T)    D, protected      handed off in each forward run
```

F9, F11 and F13 are equal; the program ends at the run limit. With HZ1-P it ends in F5, as today. In OWASP Benchmark
48 methods with `new StringBuilder(i).toString()` have this form.

## 5. Proofs

> PROVED: a kernel theorem for all inputs of the model. CHECKED: evaluated on a finite set. ASSUMED: neither.

### RT1

| Claim | Status | Where |
| --- | --- | --- |
| Each location that the added fact and the entry share lies in a start. No "serves", no exemption | PROVED | `region_contract` |
| With a reset at any location: each kept common location is carried | PROVED | `region_serves` |
| A start has no location outside the entry | PROVED | `region_inside` |
| RT1 is the CURRENT rule of an `[any]` entry (the cell of a `*` fact above the entry is not in this theorem) | PROVED | `region_eq_any` |
| Each entry other than a concrete STAR entry after run 2 keeps its starts | PROVED | `emitRt_off` |
| At most two starts for each field; at most one new field in each run | PROVED | `below_two`, `region_depth` |
| The two service keys: equal starts today, different starts with RT1 | PROVED | `point_key_current`, `point_key_region` |
| The cells of §3.1 and §3.2, with `E` | CHECKED | `#guard` on `cellsOf` |
| One call, STAR entry, no FLOW row for T: no loss | CHECKED, 2,800 cases, 0 losses | `#guard`, §4 of `StarEntry.lean` |
| The contract with the exclusion `E` of the entry, field limits, group marks, static anchors | ASSUMED: the theorems have no `E`. The executable `emitRt` has it. The prototype used `emitRt` as the test oracle for the engine | — |

### HZ1-P

| Claim | Status | Where |
| --- | --- | --- |
| Each CURRENT cover stays | PROVED | `hzp_extends` |
| Only rows with the same flag cover each other | PROVED | `hzp_same_class` |
| Each location of a removed row is in the covering row | PROVED from the law N.6 | `hzp_sound`, `Leaves.xcov_sound` |
| No new demand; a D location is handed off or an N row of the same premise has it | PROVED | `hzp_sub`, `hzp_covers` |
| If N rows cover all D rows, the method gives no demand | PROVED | `hzp_ends`; the trace: `repeat_current`, `repeat_new` |
| Which rows are protected | ASSUMED: the flag is an input of the model | `FlowBackedProtection.lean` has its algebra |

### Obligations of the [subsumption guide](guide/subsumption-invariant.md)

| # | Obligation | RT1 (a change of the emission) | HZ1-P (a cover between layers) |
| --- | --- | --- | --- |
| P1 | the cover keeps the claims | not applicable | PROVED: `hzp_sound` |
| P2 | an insert keeps every edge | not applicable: no store change | not applicable: the store keeps the row; only the hand-off read changes |
| P3 | no order dependence | not applicable | the read is after the end of the run, and each D row is compared with all final N rows |
| P4 | a dominated row adds no claim | not applicable | as P2 |
| P5 | the composition is monotone, one fact is sound | CHECKED for one fact (H3). Monotone (hF) is a property of the callee flows and does not change | not applicable |
| P6 | kinds are true | no kind is made | no kind is made |
| P7 | no call site is LOSS | **not run**: the census of families I and II has no STAR entry. Only H3 was run | not applicable to one call |
| P8 | no source/sink pair is lost across runs | no edge is dropped | ARGUED: the same argument as HZ1. The covering row has the same premise, thus the same sources (`hz_same_origin`, relative to A-ORIGIN), and all locations. The next backward run needs demand only for what is not precise yet |

**Not proved for both rules:** provisional entries, and the end of the analysis (§6).

## 6. Convergence: not proved

> The main acceptance criterion: acyclic code must reach zero demand. This is the risk of the proposal.

RT1 makes more D starts. A D start beside an N start of the same fact can repeat the demand. This is not a theory: it is
defect 6 of the [trace document](../docs/design/known-defects-trace-20261224.md#6-the-same-end-with-two-entries), and it
occurs today with `[any]` entries. RT1 gives STAR entries the same behaviour.

HZ1-P stops the repeat only when both copies meet in one summary store with one premise. It does not act on:

- a D start whose rows have their own premise, such as `x.c.*` in `wrap`;
- a D target of such a start (defect 6);
- a D copy of a call result (defect 5).

| Evidence (prototype, both rules) | Result |
| --- | --- |
| 1,037 generated programs, run limit F21 | 2 at the run limit, with C2 of today also 2 |
| 697 generated programs, run limit F11 | **13 still have demand at F11, today 4.** All end by F21 |
| Rule suite, 585 analyses | each ends in the same run as today |
| OWASP Benchmark | ends in F7, as today. With RT1 alone: run limit |
| Stirling-PDF, replay of runs 5 to 11 | run limit, as today. F11 has the same starts and facts |
| Conductor | time limit in B6, as today |
| ThingsBoard | not run |
| KI1 (the Stirling stall) | not changed |

So the measured programs do not get a new repeat, but some converge later. A proof would need a measure that decreases
with each round for D starts beside N starts. I do not have one. It would also be the proof for defects 5 and 6.

## 7. Cost

> Where the rules run, how often, and what they add.

| Rule | Site | How often | Added work |
| --- | --- | --- | --- |
| RT1 | `RestrictedInitialPolicy.emit`, `canEmitInitial` | for each added fact and entry | a constant test. The cost is the new starts, each with its own analysis of the method |
| S2 | `HandoffServiceKeys` | for each pair at the hand-off | none; more pairs stay |
| HZ1-P | `crossLayerRemainingAny` | for each protected D row at a forward hand-off | one tree subtraction for each protected N row of the same premise |

| Measured on the prototype | Today | Both rules |
| --- | ---: | ---: |
| `UnsafeFileUploadServlet#doPost` (a loop), starts in F11 | 50 | 466 |
| `PathTraversalServletSamples#doPost` (a loop), starts B4 / B6 / B8 | 5 / 4 / 4 | 13 / 19 / 63 |
| the same sample, runs 3 to 11 | 1.5 s | 3.9 s |
| Stirling-PDF replay | 104 s | 110 s |
| OWASP Benchmark, one launch each | 5m59s | 3m36s |

The times are single launches on a shared machine. They are not a speed comparison. **Peak memory was not measured.**
RT1 costs most in loops that already run to the limit.

## 8. Alternatives

> Each one was run on 697 generated programs up to F21 and on OWASP Benchmark, without HZ1-P.

| Alternative | Programs with a lost flow | OWASP | Judgment |
| --- | ---: | --- | --- |
| No change | 223 | F7 | loses real flows |
| RT1 | 0 | run limit | complete; needs HZ1-P |
| RT1 only if no saved FLOW row keeps the mark | 0 | run limit | complete, but depends on the saved rows, and it does not avoid HZ1-P |
| RT1, but `[any]` at the entry still gives `$` | 38 | run limit | loses flows |
| the cleaner repair of November | not in this set | — | does not close `scrubbed`, `stored`, `rendered` |

Two more designs are possible, and I did not build them:

- **A FLOW row with a mark exclusion for each location.** The reset is exact, but `ret.* (FLOW\T)` excludes T everywhere.
  The exact row would be `ret.$ (FLOW\T)` and `ret.f.* (FLOW)` for each field, or a new form for "T is excluded at the
  root only". This removes the cause, not the effect, and C2 could stay. But it changes the FLOW representation, its
  joins and its keys, so it is a much larger change.
- **RT1 with the full path below the entry.** Rejected: it explodes in loops (§3.4).

## 9. If the proposal is approved

> What would change, and what must be shown before a landing. Nothing here is started.

Edits of the specs: any-kinds.md (C2K without "serves" for a concrete STAR entry; the column `x.p.*(markT)/demandExcl` of
the two TAINT matrices; DK3, IM1, EM1; EE1 for a concrete entry; B23 (2) answered: no), ap.md (C2),
must-cover-apply-implementation.md (HZ1), must-cover-rules.md (N.6 and the word "protected"),
retained-demand-service-basis.md §4. In Lean: `Serves` and `Exempt` without the concrete STAR cells after run 2.

An implementation proposal would come next, for its own review. The gates I would put in it:

1. The census of families I and II with STAR entries (P7), before code.
2. `rendered`, `wrapped` and the 13 programs of the [grouping report](../docs/reports/bidirectional-grouping-jvm-20261223/README.md)
   as tests, and `emitRt` as the oracle.
3. All suites; OWASP, Conductor, Stirling-PDF and ThingsBoard, solo, with peak memory.
4. Equal confirmed **and** provisional results, except for the flows that are lost today.

## 10. Questions for the review

1. **RT1: accept it with the open convergence question of §6?** My recommendation is yes: a lost real flow without any
   warning is worse than a late end, and no measured program gets a new repeat. The other choice is to solve the repeated D copies
   (defects 5 and 6) first, because one rule for all of them could replace HZ1-P.
2. **HZ1-P: is it inside your rule "no cover beyond SA"?** I read it as a correction of HZ1, which you accepted. If you
   do not accept it, RT1 cannot land alone.
3. **The later end at F11** (13 programs against 4) and the later confirmation of facts two or more fields below an
   entry: is this acceptable?
4. **The other five defects** have traces and no proposal. I would take defect 2 next: it is a plain loop, without a
   reset or a special rule.
