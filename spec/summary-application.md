# Start emission and summary application at a call

Status: SPEC, 10 Dec 2026, branch `saloed/bidirectional`. It is the rule set to land next. It is built on top of the
head (commit 74d6b63a0, the any-kinds rules round 43), and it replaces the EA1 start and the IA rules of the head.
History, analysis and the full evidence: `spec/pj-pr.md` rev 5, `docs/design/summary-application-strategy-20261208.md`,
`docs/design/pj-demand-and-stall-20261209.md`. You do not need them to read this spec.

In short:

* **Start emission (§2).** A STAR added fact above a demand entry of the callee gets the start that the entry gives
  to the part of the fact inside the entry (PJ). Example: the added fact `x.f.*` and the entry `x.f.g.[ro-any]`.
  The head gives the start `x.f.*/∅` at the path of the fact (EA1); PJ gives `x.f.g.$` at the path of the entry.
* **Summary application (§3).** A caller leaf reads every summary source that the head reads, at every position. Two
  reads are added: a STAR leaf reads a same-direction record below it as a view (K8), and a STAR leaf reads the rows
  of its PJ starts in the same way (PR). Both reads give D facts. No read is skipped.
* **Known issue (§6).** A regex loop in Stirling-PDF stalls forward run 7 with PJ. The investigation is planned for
  the iteration after the next one, after this spec lands.

## 1. Notation

Bases are `x`, `y`, `a`, `r`, `ret`, `static.C`. Fields are `f`, `g`, `h`, `k`: different letters are different
fields. Every rule is written on these concrete paths; a longer path behaves in the same way (§2.1 says how).

| Name | Meaning |
| --- | --- |
| run | run 1 is forward (F) and unrestricted; runs 2, 3, ... are restricted and alternate backward (B) and forward. A restricted run analyzes a method only from its starts |
| fact | for example `x.f.*(T)/{h}`: base `x`, path `f`, tail `*`, mark `T`, exclusion `{h}` (the fields that the fact does not hold right below its path; `∅` is the empty set) |
| tail | `x.f.*/{h}` (STAR): the value at `x.f` and every location below it (`x.f.g`, `x.f.g.k`, ...) except `x.f.h` and below. `x.f.$` (EXACT): the value at `x.f` only. `x.f.[ro-any]`, `x.f.[wo-any]`, `x.f.[rw-any]` (MAY, with the kind `ro`, `wo` or `rw`): some locations at or below `x.f`. `x.f.[any-taint]` (MUST): a must claim at or below `x.f` |
| mark | `*` (FLOW): the abstract mark; a concrete mark such as `T` (TAINT) |
| layer | N (normal): the fact can give a confirmed report. D (demand): the fact gives demand for the next run and never a report |
| above, below, apart | `x.f` is **above** `x.f.g` and `x.f.g.h`; `x.f.g` is **below** `x.f`; `x.f` and `x.g` are **apart**. "Strictly" excludes the same path |
| first field below | for `x.f` above `x.f.g.h` it is `g`. A STAR fact `x.f.*/excl` holds a location below it only if the first field below is not in `excl`: `x.f.*/{g}` holds no location of `x.f.g.h` |
| demand entry | a pattern of a callee in a restricted run, for example `x.f.g.[ro-any]`, from the pairs (entry, exit) that the previous run handed off |
| added fact | the caller fact at a call, after the call maps the base to the callee formal |
| start | a fact from which a restricted run analyzes the callee. **C2** (start emission) gives the starts of an added fact from the entries of the callee |
| C5 | the restriction: a row of a start is kept only inside the pairs (entry, exit) of the entry of the start |
| row | a summary edge `premise → conclusion` with a layer; the premise is a start. A **target row** has a target as its conclusion: a sink (`NormalTarget`, F only) or a `DemandTarget` |
| FLOW `$` re-key | the rows of a FLOW `$` start `x.f.$` are stored under the STAR premise `x.f.*/∅` |
| record | an N row of an earlier run, saved at the end of that run, per method and direction |
| view | a record of the other direction, read reversed (its conclusion is read as the premise) |
| saved target | a target row of an earlier run |
| read role | how a caller leaf reads a row: `CURRENT` (a row of this run), `SAVED_DIRECT` (a same-direction record), `SAVED_OPPOSITE` (a view) |
| position | the premise against the caller leaf, on the callee base. For the leaf `x.f.*`: the premise `x.*` is **above** the leaf, `x.f.*` is **at** the leaf, `x.f.g.*` is **below** the leaf, `x.g.*` is **apart** |
| read part | **applicable**: the leaf at or below the premise (leaf `x.f.*`, premise `x.*` or `x.f.*`). **Inside at the path**: the leaf at the premise path holds the premise (leaf `x.f.*`, premise `x.f.$`). **Inside from above**: the leaf strictly above the premise, and the first field below is not excluded (leaf `x.*/{h}`, premise `x.f.*`; not the leaf `x.*/{f}`) |
| MAY form | `mayForm(x.f.*(T)/excl) = x.f.[ro-any](T)/∅` D: what the STAR leaf `x.f.*` claims about a location below `x.f` |
| PJ start, PJ link | a start that PJ gives (§2); a PJ link is the pair (caller leaf, PJ start) that C2 made at one call |
| ZERO | the fact that holds on every path (the source of a fact that a statement creates) |
| SA cover | the subsumption step that removes a row when another row of the same store gives all its results (`RunMethodCallServices`, `BlockSummaryLinks`); no other cover is allowed |
| recall tests | `AltEa1ExamplesTest` M1-M7s and `Ea1RecallE2V1Test` (plain, wrapped): programs whose finding needs a start for an added fact above an entry |

| Label | Meaning |
| --- | --- |
| CURRENT | as the head (code cited) |
| NEW | new in this spec |
| DROPPED | a head rule that this spec removes |
| PROVED / VECTOR / MEASURED / VERIFIED / OPEN | a Lean theorem / a Lean counterexample / a count on a native prototype / a code read / not known |

The rules are the same in F and B, except where a row says F or B.

## 2. Start emission at a call (C2)

Blurb: one cell of C2 changes, the cell of a STAR added fact strictly above a demand entry. Every other cell is the
CURRENT cell (`RestrictedInitialPolicy.emit`).

### 2.1 The rule

The rule on the shape `added = x.f.*(addedMark)/addedExcl`, `entry = x.f.g.tail(entryMark)`:

```
pjApplies(entry, added) :=
      the CURRENT guards of C2: a valid entry, the same base, the ZERO test, the field budget of both facts,
        and the mark: a FLOW entry takes every added mark, a TAINT entry only its own mark
    ∧ the entry x.f.g is strictly below the added fact x.f
    ∧ g ∉ addedExcl                                       -- the added fact holds locations of the entry
    ∧ tail ≠ [any-taint]
projection(entry, added) := x.f.g.*(addedMark)/∅, in the layer of the added fact   -- the part of x.f.* inside x.f.g
startsNEW(entry, added)  := atEntryCell(entry, projection(entry, added))    if pjApplies(entry, added)   -- NEW (PJ)
                         := the CURRENT cell of (entry, added)               otherwise
```

Other path lengths: for the added fact `x.f.*/excl` and the entry `x.f.g.h`, the test is still `g ∉ excl` (the first
field below the added fact) and the projection is `x.f.g.h.*/∅`. For the added fact `x.*/excl` at the base and the
entry `x.f`, the test is `f ∉ excl` and the projection is `x.f.*/∅`.

`atEntryCell` is the CURRENT cell for an added fact at the path of the entry. One added fact gets one PJ start for
each entry below it. The PJ link of the start is recorded for PR (§3); it is a cache of a function of the inputs, not a
flag in a fact.

### 2.2 The cells

The added fact is `x.f.*/excl` with `g ∉ excl`, unless the row says otherwise.

| # | Entry | Added fact | CURRENT start (EA1) | NEW start | Lean |
| --- | --- | --- | --- | --- | --- |
| PJ1 | FLOW `x.f.g.[ro-any]` | `x.f.*/excl` | `x.f.*/∅` N | `x.f.g.$` N (rows re-keyed to `x.f.g.*/∅`) | `pja_flow`, `m1_c2` |
| PJ2 | FLOW `x.f.g.[wo-any]`, `x.f.g.[rw-any]` | `x.f.*/excl` | `x.f.*/∅` N | `x.f.g.*/∅` N | `pja_flow`, `m2_c2` |
| PJ3 | FLOW `x.f.g.*/entryExcl`, `x.f.g.$` | `x.f.*/excl` | `x.f.*/∅` N | `x.f.g.$` N | `pja_flow` |
| PJ4 | TAINT `x.f.g.[ro-any](T)` | `x.f.*(T)/excl` | `x.f.*(T)/∅` D | `x.f.g.$(T)`, the layer of the added fact | `pjb_taint` |
| PJ5 | TAINT `x.f.g.[wo-any](T)`, `x.f.g.[rw-any](T)` | `x.f.*(T)/excl` | `x.f.*(T)/∅` D | `x.f.g.*(T)/∅` D | `pjb_taint` |
| PJ6 | TAINT `x.f.g.*(T)/entryExcl`, `x.f.g.$(T)` | `x.f.*(T)/excl` | `x.f.*(T)/∅` D | `x.f.g.$(T)`, the layer of the added fact | `pjb_taint` |
| PJ7 | a FLOW entry at `x.f.g` | a TAINT `x.f.*(T)/excl` | `x.f.*/∅` N | the FLOW cell of PJ1-PJ3 | `pjc_taint_added_flow_entry` |
| PJ8 | two entries `x.f.g`, `x.f.h` | `x.f.*/excl` (`g`, `h` ∉ `excl`) | one start `x.f.*/∅` | one PJ start for each entry, at `x.f.g` and at `x.f.h` | `m3_c2` |
| PJ9 | an entry at `x.f` and an entry at `x.f.g` | `x.f.*/excl` | the cell at `x.f`, and `x.f.*/∅` | the cell at `x.f`, and the PJ start at `x.f.g` (no skip) | `pj_h` |
| PJ10 | TAINT static `static.C.f.[rw-any](T)` | `static.C.*(T)` D | none (the start `static.C.*(T)` is not legal) | `static.C.f.*(T)/∅` D | `pj_static` |
| PJ11 | an entry at `x.f.g` | `x.f.*/{g}` (`g` excluded); or a `$`, MAY or MUST added fact (`x.f.$`, `x.f.[rw-any]`, `x.f.[any-taint]`); or a FLOW `x.f.*` at a TAINT entry; or the entry `x.f.g.[any-taint]` | none | none (CURRENT) | `pjdef_none`, `pj_other_cells_unchanged` |

### 2.3 C5 and the hand-off

Each PJ start lies inside its entry, so the head rules for a start above its entry (IA) go, and C5, the pair lookup and
the hand-off are the CURRENT rules for a start at an entry.

| Item | Head | NEW | Lean |
| --- | --- | --- | --- |
| C5 image | also admits the EA1 start above the entry (`canStoreInitial`, the above image) | DROPPED: the PJ start is in the CURRENT image | `pj_in_image`, `canStoreInitialPj_cur` |
| pair lookup | `byEntry.around` | `lookupPrefixes` (CURRENT for a start at an entry) | `pj_lookup` |
| hand-off exit of a D row | the EA1 start `x.f.*/∅`, wider than the entry `x.f.g` | the PJ start, inside the entry | `pj_exit_inside` |
| field budget of the next run (`L` the field limit) | the depth of the added fact path plus 1: `min(L, 2)` for `x.f` | the depth of the entry path plus 1: `min(L, 3)` for `x.f.g` | `budget_mono`, `pj_budget_gt` |

At a loop boundary C2 uses the same cells (one policy). PR acts at calls only (§3): a PJ start of a loop boundary gets
no PR read. MEASURED: an arm with no PJ start at loop boundaries gives the same results and times.

## 3. Summary application at a call

Blurb: one caller leaf `c` at a call of `m` in a restricted run. The application reads five sources in the order of
`enterCallees`. A1-A5 are CURRENT except one read (K8); A6 is new (PR).

### 3.1 The algorithm

```
applyAtCall(c, m):                                                       -- restricted run; same in F and B
  A1  each same-direction record R of m around c:                          -- replayPersistedSummaries
        if c is STAR and premise(R) is below c:  apply(c, R, SAVED_OPPOSITE)                        -- NEW (K8)
        else:                                    apply(c, R, SAVED_DIRECT)                          -- CURRENT
  A2  each view V of an opposite record of m around c:  apply(c, V, SAVED_OPPOSITE)                 -- CURRENT
  A3  each saved target T of m around c (F):  bind(c, T, SAVED_DIRECT)                              -- CURRENT
  A4  starts := C2(c, entries(m))  (§2);  if starts = ∅: end            -- emitRestrictedInitials
      start the starts in m; subscribe c to m
  A5  each row r of m in this run (index replay, then every notice):  apply(c, r, CURRENT)          -- CURRENT
      each target row t:  bind(c, t, CURRENT)
  A6  each row r of a PJ start of c, on its PJ link:  apply(mayForm(c), r, CURRENT)                 -- NEW (PR)
      each target row t of a PJ start of c, on its link:  bind(mayForm(c), t, CURRENT)

apply(leaf, row, role):            -- applyRaw, applyNew, EdgeApplication (CURRENT)
  no result unless the role selects the leaf (read parts, §1)
  result := concat(leaf, edge(row)), the kind by callKind / moveKind of the role
  a STAR or `[any]` leaf strictly above the premise gives a D result; a must leaf keeps its layer
  B: a ZERO result of a non-ZERO premise is a source discharge (a target, no fact)
  a same-direction record with a must premise splits the leaf (nativeRecordLanes): the part that the CURRENT read
    selects keeps the role of A1; the rest is the pending lane, read with the role CURRENT, and its results are D
  F: an N must leaf over a FLOW STAR row to [ro-any] gives [any-taint]/∅ N (the key rule)
  the call cut at the field limit

bind(leaf, target, role):          -- applyTarget (CURRENT)
  B: a NormalTarget does not bind; no binding unless the role selects the leaf
  the binding is D when the leaf or the selected part is D, else N; a NormalTarget (sink) binds only N
```

The same K8 read acts at the other two sites that read same-direction records: the replay of block records at a loop
boundary (`MethodBlockRuntime.replaySaved`) and the loop observation (`LocalRelationApplication.applyRecord`). The SA
cover replays keep `SAVED_DIRECT` (no cover beyond SA).

### 3.2 Which summary edge a leaf reads

Rows: the source. Columns: the position of the premise and the tail of the leaf, for the leaf `x.f.…`: premise `x.*`
(above) or `x.f.*` (at); premise `x.f.g.*` (below). "Yes" means the edge is applied; the role is the role of §3.1. A
`$` leaf reads only inside at its path.

| Source | Premise above or at the leaf | Premise below a STAR leaf `x.f.*/excl` (`g` ∉ `excl`) | Premise below an `[any]` leaf `x.f.[ro-any]` | Premise below a must leaf `x.f.[any-taint]` |
| --- | --- | --- | --- | --- |
| same-direction record | yes, `SAVED_DIRECT` (CURRENT) | **yes, `SAVED_OPPOSITE`, D (NEW: K8)** | yes (CURRENT) | yes (CURRENT) |
| view | yes (CURRENT) | yes, D (CURRENT) | yes (CURRENT) | yes (CURRENT) |
| saved target | yes (CURRENT) | no (CURRENT) | selected, but D: a sink drops it (CURRENT) | yes, N (CURRENT) |
| row of this run | yes (CURRENT) | **only the rows of its PJ starts, D (NEW: PR)** | yes (CURRENT) | yes (CURRENT) |
| target row of this run | yes (CURRENT) | **only the target rows of its PJ starts: a `DemandTarget` binds D, a sink does not bind (NEW: PR)** | as a saved target (CURRENT) | as a saved target (CURRENT) |
| a repeated offer (the same leaf, callee and packet earlier in the run) | applied again (CURRENT) | | | |

The rows of this run are read only when C2 gives the leaf a start (A4), as at the head.

### 3.3 Why these reads, and why no read is skipped

| # | Rule | Why it is needed | Why it is sound |
| --- | --- | --- | --- |
| W1 | K8 | MEASURED: `SummaryApplicationSoundnessTest`, the two broad tests of T1 (the prefix-return program): 0 confirmed findings at the head, 1 with K8 | the read of a view, which the head already has for the other direction; the result is the D MAY-form result (PROVED `readRecordR_below`, `applyAtCallR_mem`); no other leaf changes (`applyAtCallR_not_star`) |
| W2 | PJ | MEASURED: with no start for the part of the added fact inside the entry, the recall tests M1-M4, E2V1 plain and wrapped, and the battery tests `m1`, `m4`, `c1x1`, `h3x2` lose their finding, also with K8: no callee pair, no callee record and no caller pair reach the next run | the PJ start is a CURRENT at-entry start; its locations lie inside the entry and inside the added fact (PROVED `c2_contract_pj`, `pj_locs_inside`) |
| W3 | PR | the caller reads the rows of its PJ start only by PR (PROVED `pr_current_none`, VECTOR `pr_needed`) | PR is the `SAVED_OPPOSITE` read of the row (PROVED `pr_eq_may_form`); a PR target binding is D or none (`target_pr_demand_only`) |
| W4 | no skip of saved summaries | MEASURED (ablation): without records or views at or above the leaf (also when the leaf has a start), or without views from above, the suites lose findings: records and views give N rows and identities that the run of the call gives only as D | CURRENT |
| W5 | no skip of rows of other starts below a must or `[any]` leaf | MEASURED (engine tests `SappX1cBreakTest` a5, a6, c2, c3 for must leaves, `r1`, `r1b` for `[any]` leaves): the row of another start can carry a claim that the rows of the own start do not carry | CURRENT |
| W6 | no skip of repeated offers | a memo with the loop exit in its key is correct, but on Conductor it costs +0.7-1.16 GB heap; the call-only memo saves 0.32 % of the CPU | CURRENT |

## 4. Principal examples

Calls: B `r = m(a)` (the call maps `ret` to `r`, `y` to `a`), B run 2; F `y = w(x)` (the call maps `a` to `x`, `ret` to
`y`), F run 3. The leaf is at the caller base, the edge at the callee base, the result at the caller base. Every row is
pinned in `spec/lean/ApSpec/SappExamples.lean` (`sapp_<id>_cur`, `sapp_<id>_new`).

| # | Caller leaf | Summary edge | Source | Position | CURRENT result | NEW result |
| --- | --- | --- | --- | --- | --- | --- |
| R1 | `r.*/∅` N | `ret.*/∅ → y.h.*/∅` N | record | at | `a.h.*/∅` N | `a.h.*/∅` N |
| R2 | `r.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N | record | below a STAR leaf | none | **`a.h.[ro-any]` D** (K8) |
| R3 | `r.*/{f}` N | `ret.f.*/∅ → y.h.*/∅` N | record | below, `f` excluded | none | none |
| R4 | `r.f.*/∅` N | `ret.*/∅ → y.h.*/∅` N | record | above | `a.h.f.*/∅` N | `a.h.f.*/∅` N |
| R5 | `r.[ro-any]` D | `ret.f.*/∅ → y.h.*/∅` N | record | below an `[any]` leaf | `a.h.[ro-any]` D | `a.h.[ro-any]` D |
| R6 | F `x.[any-taint]` N | `a.f.*/∅ → ret.h.*/∅` N | record | below a must leaf | `y.h.[any-taint]` N | `y.h.[any-taint]` N |
| R7 | F `x.g.[any-taint](T)` N | `a.[any-taint](T) → ret.f.[any-taint](T)` N | record, must premise | above | `y.f.[any-taint](T)` D (pending lane) | the same |
| R10 | F `x.*(T)/∅` N | `a.f.[any-taint](T) → ret.[any-taint](T)` N | record, must premise | below a STAR leaf | none | **`y.[rw-any](T)` D** (K8; the engine agrees, MEASURED `SappY1rMustRecordTest`) |
| V1 | `r.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N | view | below a STAR leaf | `a.h.[ro-any]` D | `a.h.[ro-any]` D |
| V3 | `r.[wo-any]` D | `ret.f.*/∅ → y.h.*/∅` N | view | below | `a.h.[rw-any]` D | `a.h.[rw-any]` D |
| C1 | F `x.*/∅` N (own start `a.*/∅`) | `a.*/∅ → ret.*/∅` N | run row, own start | at | `y.*/∅` N | `y.*/∅` N |
| C2 | F `x.*/∅` N | `a.g.*/∅ → ret.g.*/∅` N | run row, another start, no PJ link | below a STAR leaf | none | none |
| C3 | `r.*/∅` N; `m` has the entry `ret.f.[ro-any]` | `ret.f.*/∅ → y.h.*/∅` N (PJ start `ret.f.$`) | run row on a PJ link | below a STAR leaf | none | **`a.h.[ro-any]` D** (PR) |
| C4 | the same | `ret.*/∅ → y.h.[ro-any]` D (EA1 start) | run row of the EA1 start | at | `a.h.[ro-any]` D | no such row (DROPPED); C3 gives the same fact |
| C6 | F `x.[any-taint]` N | `a.f.*/∅ → ret.f.*/∅` N (another start) | run row | below a must leaf | `y.f.[any-taint]` N | `y.f.[any-taint]` N |
| C7 | F `x.[any-taint]` N | `a.f.*/∅ → ret.[ro-any]` D (FLOW) | run row | below a must leaf | `y.[any-taint]` N (key rule) | the same |
| C8 | `r.*(T)/∅` D | `ret.*(T)/∅ → ZERO` | run row | at | none (B source discharge) | none |
| T1 | F `a.[any-taint](T)` N | `a.f.$(T) → sink` | saved target | below a must leaf | N | N |
| T2 | F `a.[rw-any](T)` D | `a.f.$(T) → sink` | saved target | below | none (D dropped) | none |
| T3 | F `a.*(T)/∅` N | `a.f.$(T) → sink` | saved target | below a STAR leaf | none | none |
| T4a | F `a.*(T)/∅` N; `s` has the entry `a.f.$(T)` | `a.f.$(T) → sink` of the PJ start `a.f.$(T)` | run target on a PJ link | below | none | none (D dropped) |
| T4b | the same | `a.f.$(T) → DemandTarget` of the PJ start | run target on a PJ link | below | none | **D** (PR) |

One route, M1 (`m1(y) { ret = new Obj(); ret.f = y.h; return ret; }`, `k1(a) { r = m1(a); ... }`, a source in `a.h.k`
and a sink on `k1`'s result in `.f.f.k`):

| Run | CURRENT (EA1) | NEW (PJ + PR) |
| --- | --- | --- |
| 2 B | `m1` start `ret.*/∅` N: `ret.*/∅ → y.h.[ro-any]` D; `k1: ret.f.*/∅ → a.h.[ro-any]` D | `m1` start `ret.f.$` N: `ret.f.*/∅ → y.h.*/∅` N (a record); `k1` reads it by PR: `ret.f.*/∅ → a.h.[ro-any]` D |
| 3 F | `m1` runs again from its pair; `k1: a.h.*/∅ → ret.f.f.*/∅` N | `m1` does not run; `k1: a.h.*/∅ → ret.f.f.*/∅` N through the record of `m1` |
| 5 F | confirmed | confirmed |

## 5. Measured state

| Item | Result | Data |
| --- | --- | --- |
| K8 alone on the head (arm `Y1R`) | PASS: OWASP 2,633, Stirling-PDF 36, Conductor 7, all equal to the head; time and memory in the head range; suites: 3 re-pins, 0 behavior changes; T1 recovered. No project result added | `sapp-20261208/gate/README.md` |
| PJ + PR (`proto/ea1-pj-20261208`) | OWASP: equal, natural end in run 7. Conductor: equal, runs 3-5 take 327 s against 685 s at the head. Stirling-PDF: the known issue (§6). Recall tests as expected. Dataflow suite: 5 failures that are not explained yet (§7) | `sapp-20261208/pj/README.md` |
| PJ + K8 | the recall set and the T1 battery: 0 failures (the only arm with 0) | `sapp-20261208/demand/README.md` |
| the landing arm `proto/pj-y1r-20261210` (PJ + PR + K8 at the three record read sites) | suites: dataflow 8 failures = the 5 PJ re-pins + the 3 K8 re-pins of §7, no other change; jvm 474/0; root 20 = the failures of the clean head (T1 recovered); rule suite OK 786, SARIF equal to PJ. No project launch yet | `sapp-20261208/dtests/pjy1r/README.md` |
| probes for a gap (test first) | no confirmed loss: 1,746 generated programs (ES-S5 shape: a `$` PJ start at an `ro` entry), 25 + 19 K1 programs, 20 acyclic, 11 recursive (PJ confirms 4 more true routes) | `docs/design/dataflow-test-changes-20261210.md` |

## 6. Known issue KI1: the Stirling-PDF regex loop (planned for the iteration after the next one)

| Item | Content |
| --- | --- |
| Where | Stirling-PDF, `EmlProcessingUtils#decodeMimeHeader(String)`, the `while (matcher.find())` loop, forward run 7, with PJ |
| What | the loop enumerates concrete-mark EXACT leaves: 133,601 distinct leaves at the loop boundaries in 7 min 51 s, most at depth 4-6 (head: 308 leaves, all `[any]` or `[any-taint]`, depth 0-2, 7.4 s). The run hits the time limit: 33 results against 36. It depends on the order of the rows: 5 of 6 PJ launches stalled |
| Input | the run-7 N starts `arg(0).$(T91)`, `arg(0).input.$(T91)`, `arg(0).group.$(T91)`: CURRENT C2 gives them because the run-6 D rows give EXACT entries. PJ starts at call sites feed that D chain in runs 4-6 (without them run 7 takes 3.0-8.7 s); no single PJ start is necessary; every later step is a CURRENT rule |
| Class | a gap of the core. The head has it without PJ: test `StallRegexLoopTest.jAnyReal` (`proto/head-stall-20261209`) grows the N EXACT loop starts 12, 31, 116, 445, 1,471 over the forward runs |
| Not the fix | LB1 (a D EXACT start at a loop boundary becomes STAR) ends the Stirling-PDF stall with equal results, but it changes only the D input chain; it does not bound the loop and does not change `jAnyReal`. It is not part of this spec |
| Plan | the investigation in the iteration after the next one, after this spec lands, from the trace above and `jAnyReal`. One candidate: a STAR premise that refines on a read, so that an N leaf reads a row at its own path and stays N |
| Gate | for this spec the Stirling-PDF gate accepts KI1; OWASP and Conductor must give the head results |

Data: `sapp-20261208/{stall2,lb1,lb1-review}/README.md`.

### 6.1 Known risk R1: demand growth in recursion with several branch fields (OPEN, design campaign)

| Item | Content |
| --- | --- |
| Shape | a recursive method whose sink side reads k branch fields (`f`, `g`): its demand entries are the words over `{f, g}` (`ret.f.g.f`, `ret.g.g.f`, ...) |
| Goal of PJ | keep the demand edge for a later run that can refine it. Analysis of every entry in this run is not a goal in itself. A change must keep a callee pair or callee record (or the same refinement service), and a caller pair where a route needs them (N1-N3 in `spec/pj-pr.md`) |
| PJ mechanism | PJ8 can give one start and PR read for each entry below an added fact. In the R1 deep-route test the PR reads make D rows of caller starts that hand off more word pairs. The callee starts also have ordinary origins in this trace |
| Separate CURRENT mechanism | a transparent start (at the writer or reader) can give one D row for each exit and child field. The NZ5c budget is the exit depth plus 1, so a full word layer can double in one round trip, also with PJ off. The head's IA4 cycle cuts the depth back and loses deep routes |
| Synthetic measure | k = 2, original test: 72, 440, 1,930, 8,230 pairs at runs 6, 10, 14, 18; head at most 28. R1 reduction at run 14: no route 1,828 pairs (1,734 with PJ off); deep route 1,184 pairs (21 with PJ off, but other recall tests lose findings). The head loses the deep route |
| Real trace | Stirling-PDF `AdminSettingsController#getNestedProperty`: self-call fan 7 in F3, 8 in B4, 7 distinct entry paths in F3 and 52 in F5; B4 hands off 468 leaf/member pairs, 416 with PJ premise keys. Conductor has self-call fan 6 and short-cycle fan 56. These show the local trigger and word growth, not sustained exponential growth. OWASP fan at most 1 |
| Bound | the field-limit schedule; with the production run limit d is near 5. The old reduction used 30 + 6r logical pairs in run r. User decision: an exact compact logical relation can have exponential membership; bound its materialized rows, starts and field/graph visits instead. Keep the decoded pair count for equivalence. The deep route, report identities and natural completion gates stay |
| Rejected candidates | a canonical one-PJ-start cap loses confirmed reports in 24 of 72 native programs. A prefix merge with the maximum old exit depth either loses the deep route or increases pair growth and causes an abnormal end. No rule is WI |
| Exact-family evidence | the 468 native pairs of the Stirling-PDF owner in F5 are one complete relation of 52 entry paths and 9 exit paths, with the same payload. The two exact path DAGs have 4 and 2 nodes (22 and 8 arcs). This keeps all independent paths, but storage compression alone does not stop C2/PR enumeration |

Data: `sapp-20261208/dtests/wordchunk/README.md` §7, `sapp-20261208/r1/{test,mech,abl,census}/README.md`.
Campaign: [R1 investigation and design](../docs/design/r1-field-enumeration-20261210.md).
Follow-up: [direct demand carrier](../docs/design/r1-pj-demand-carrier-20261210.md). The native direct D read
and virtual-row keep preserves all 110 reduced report cases, but causes an acyclic cycle and does not
reduce the deep R1 pair count or distinct analyzed starts. No rule is WI. No change of the PJ, PR, K8
or CURRENT hand-off rules is selected by this risk note.
Idea II follow-up: [reversible demand refinement forest / exact family service](../docs/design/r1-reversible-refinement-forest-20261210.md).
An always-active retained selector bank loses a deep refinement, even with exact old pairs.
Use a reversible exact carrier separate from active permissions. Native component tests show
compact correlated path relations and exact selector replay/queries are feasible. The candidate
retains native logical semantics with family operations; direct reuse needs an exact service
certificate. The proposed physical experiment retains the 30 + 6r explicit-row/start envelope
and adds a total actual-work ceiling 128(r+1)^2, calibrated against a native one-field control.
The exact definition and required counters are in the linked design. A guarded active native R1 prototype preserves both reduced R1 reports,
F11 confirmation, cutoff, the exact paired demand with joined payload, and NORMAL records.
The current exact family design separates a fixed-origin first-side publication stream
from a bounded-output terminal return cone. It uses exact projected C2/read queries,
typed D cover, and canonical N record coordinates; the native preactivation guard
checks the actual oriented forms, full frozen service and observers before selection.
The strong R1 comparisons, including the ordered first-side waves, pass. The
native fallback also matches 110 reduced report/end cases and 26 acyclic end
traces. Packed immutable keys reduce counted physical work; the measured reduced
F19 full-driver time and heap pool peak sum also decrease. The full physical-work
gate is not met. The fuller counter audit shows that the original W0-based
ceiling is lower than the measured work of the unchanged native one-field
control; its calibration requires an explicit decision (see the linked investigation).
An exact native no-local C5 query and structural FLOW packet compaction
remove the observed preservation-only leaf lists; the latest reduced arm has
seven native leaf patterns per late run, zero fresh native nonzero starts and
zero graph expansion. These sites stay bounded in an observer-free reduced
F31 stress with more than 500,000 exact selected D members in each case
(no scalar-native oracle beyond F19, no general bound proof).
The named real Stirling owner has masked/external/observer forms outside the
pure whole-owner guard. Native D carrier handoff and NORMAL record index
preserve actual captured real pairs/positions without scalar projection.
The standalone D carrier does not pass the matched OWASP wall gate
(including one outer cost repair); withdraw its global selection, not the
exact representation as an internal family operation. A preselected storage
lease passes real reduced F1–F7 driver snapshot/order/report tests, but
fixed-exit descriptors still enumerate the reverse axis. The actual F3
selected FLOW lane gives exact detached family closure; B4 exact segmented
provider service preserves all captured full packet/recipient order.
The actual typed D/N seal uses the real next RunConfig, not a private
count-only snapshot. A mixed native uniform service prototype also
preserves native root/CP1 residuals and same/cross-unit event behavior,
but its incomplete scalar return/handoff path does not pass the local
cost gate. It stays a semantic test seam, not a selected rule. The
actual live B4 D-body and direct seal reduce local charged work and keep
all 468 demand pairs without scalar handoff rows. The nominated B4
Stirling diagnostic confirms real activation and direct compact retention
through F5. Actual F3 live body has a cost regression and stays native.
The OWASP nominated null-path gate keeps the exact reports and end, but
IFDS wall and RSS are slightly higher in the single measured launch.
Withdraw this deployment arm; the Stirling diagnostic is not a full
project pass.
The complete live mixed actor and scheduler are not certified; native
SAVED replay order can change later admitted starts. The separate late
returned FLOW cache has no charged-work gain; do not select it. Full
physical accounting, whole-owner eligibility and reference-project
gates remain open. No WI.

## 7. Landing

| # | Item | Code (head) | NEW |
| --- | --- | --- | --- |
| L1 | PJ in C2 | `RestrictedInitialPolicy.emit`, the EA1 cell | `pjApplies`, `projection`, the at-entry cell (§2.1); record the PJ link |
| L2 | C5 image | `FrozenDemandTrie.canStoreInitial` | no above image |
| L3 | pair lookup | `DemandStore` `byEntry.around` | `lookupPrefixes` |
| L4 | PR on rows | `SubscriptionManager`, `RunMethodCallServices` row application | on a PJ link, apply the row to `mayForm(c)` with the CURRENT read (or to `c` with `SAVED_OPPOSITE`: the same result) |
| L5 | PR on target rows | `RunMethodCallServices.applyTarget` | on a PJ link, bind `mayForm(c)` (a D binding) |
| L6 | K8 | `PersistedSummaryReplay`, `MethodBlockRuntime.replaySaved`, `LocalRelationApplication.applyRecord` | a STAR leaf over a premise below it: role `SAVED_OPPOSITE`; the pending lane keeps the role CURRENT; the SA cover replays keep `SAVED_DIRECT` |

Tests: new `SummaryApplicationSoundnessTest` (T1 battery), `AltEa1ExamplesTest` (M1-M7s), `Ea1RecallE2V1Test`,
`PjCellTest`, `PrLawTest`, `SappY1rMustRecordTest`, the break tests of W5 and W6. Re-pin with the PJ cell: the EA1
emission tests (`AnyKindEmissionTest`, `EmissionTest`, `RedesignedInitialEmissionTest`, `RestrictedDemandBoundaryTest`,
`AbstractDemandExclusionTest`, `RestrictionTest`), `AnyKindOracleData` (from Lean). Re-pin with K8: two
`OrdinaryAlignmentSoundnessTest` tests (the old missed witness is found), one `NestedSavedReplayCycleComponentsTest`
test (a record is read from above; the result is D). Re-pin with PJ (each explained in
`docs/design/dataflow-test-changes-20261210.md`):

| Test | Change | Why |
| --- | --- | --- |
| `AcyclicTerminationBaselineTest.nestedSavedReplay` | RUN_LIMIT run 101 → NO_DEMAND_EDGE run 19, the same report | the head cycles in acyclic code (EA1 + IA keep a shallow start under a deeper entry); PJ ends |
| `RepeatedDemandHiddenRenameTest` | helper D edges at run 3: 3 → 2 (4 → 3 with the rename) | one IA1 row goes; the report is equal |
| `AnyKindKeyRuleProgramTest` K1 | a new program: `w(a) { b.f = a; r = m(b); }`, `m(x) { ret = x.f.g; }`, entry `x.[any]` | the old program seeded an entry `x.f` while `m` reads `x.g`; a whole run never makes it |
| WordChunk "long shared-word ..." (2 tests) | 0 → 1 confirmed (one ends at run 15 by the test adapter) | a true route that the head loses in its IA4 cycle |
| WordChunk "two sided recursive writer", 2 RecursiveWrapper tests | the values stay; the comments say growth, not a repeating store | R1 (§6.1) |

New: `PjAcyclicEndVariantsTest`, `WordChunkGapSearchTest`, `DtestEss5Test`, `DtestK1FixedTest` (branches
`proto/dtest-{term,word,ess5,k1}-20261210`).

Gate before landing: the landing arm `proto/pj-y1r-20261210`, one launch per project (OWASP and Conductor equal to the
head; Stirling-PDF KI1). Its suites are done (§5).

## 8. Lean

`spec/lean`, `lake build` passes; axioms `propext` and `Quot.sound` only.

| File | Content |
| --- | --- |
| `ApSpec/PjPr.lean` | the set model: the PJ cell, C2K, the locations, the C5 image, the PR kinds, the hand-off |
| `ApSpec/PjPrOps.lean` | the executable model: `emitPj`, `c2Pj`; the PR law `pr_eq_may_form`, `pr_current_none`, `target_pr_demand_only`; the application at a call `applyAtCall`, `applyAtCallR` (K8), `readRecordR_below`, `readRecordR_excluded`, `applyAtCallR_mem`, `applyAtCallR_not_star` |
| `ApSpec/SappExamples.lean` | the 33 example rows of §4 and `spec/pj-pr.md` §3.7, CURRENT and NEW, by `decide` |

Not in the model: the loop sites of K8, the leaf protection (`retainProtection`), the store covers (inputs only), the link layer of a target
binding.
