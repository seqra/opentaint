# Start emission and summary application at a call

Status: SPEC FOR LANDING, rev 3, 17 Dec 2026, branch `saloed/bidirectional`. Rev 1 was the compact spec of 10 Dec.
Rev 2 adds the semantic scope (§1.3), the run rule and its evidence (§5), the cost (§6), the complete landing list
with the code to remove (§9), the pre-landing checks and the withdrawal condition (§9.4, §9.5), and the open points
(§11). It removes the KEEP design text of the 11-16 Dec session (untrusted, set aside on 16 Dec). Rev 3 (user, 17 Dec:
include the refactoring RR1) writes every read from above in one form, the read of the MAY form of the leaf, and
removes the read roles (§1.3 RR1, §3.1, §9.1 L8).

| Item | Value |
| --- | --- |
| Code base | the head `74d6b63a0` (the any-kinds rules, round 43). This spec replaces the EA1 start and the IA rules of the head |
| Source of the landed code | the landing arm `proto/pj-y1r-20261210` (`b9b525623`), without its diagnostics and switches (§9.2), and the test branches of §9.3 |
| Decisions | user, 10 Dec: land PJ + PR + K8. User, 17 Dec (option B): keep PJ and PR in every run; KI1 is a separate core issue; R1 needs a separate design round |
| History and evidence | `spec/pj-pr.md` rev 5, `docs/design/summary-application-strategy-20261208.md`, `docs/design/pj-demand-and-stall-20261209.md`, `docs/design/r1-keep-reset-20261216.md`. You do not need them to read this spec |

In short:

* **Start emission (§2).** A STAR added fact above a demand entry of the callee gets the start that the entry gives
  to the part of the fact inside the entry (PJ). Example: the added fact `x.f.*` and the entry `x.f.g.[ro-any]`.
  The head gives the start `x.f.*/∅` at the path of the fact (EA1); PJ gives `x.f.g.$` at the path of the entry.
* **Summary application (§3).** A caller leaf reads every summary source that the head reads, at every position. Two
  reads are added: a STAR leaf reads a same-direction record below it as a view (K8), and a STAR leaf reads the rows
  of its PJ starts in the same way (PR). Both reads give D facts. No read is skipped.
* **One read from above (RR1, §3.1).** A STAR leaf never reads a premise strictly below it by itself. Where the leaf
  may read such a premise (a view, a same-direction record, a row on a PJ link), its MAY form reads the premise. This
  gives the result of the head read role `SAVED_OPPOSITE` (PROVED), so the read roles go.
* **Every run (§5).** PJ, PR and K8 act in every restricted run. A rule that stops PJ or PR from run 4, or that lets
  PR read N rows only, loses confirmed reports (counterexample CEX1, and 1,434-1,620 of 3,916 generated programs).
* **Known issues (§8).** KI1: a regex loop in Stirling-PDF stalls forward run 7 in most launches. R1: demand growth in
  recursion with several branch fields. Both are open and are not changed by this spec.

## 1. Notation and scope

### 1.1 Notation

Bases are `x`, `y`, `a`, `r`, `ret`, `static.C`. Fields are `f`, `g`, `h`, `k`, `q`: different letters are different
fields. Every rule is written on these concrete paths; a longer path behaves in the same way (§2.1 says how).

| Name | Meaning |
| --- | --- |
| run | run 1 is forward (F) and unrestricted; runs 2, 3, ... are restricted and alternate backward (B) and forward. A restricted run analyzes a method only from its starts. "B4" is backward run 4, "F5" is forward run 5 |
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
| hand-off | the step at the end of a run that makes the pairs (entry, exit) of the next run from the D rows of this run |
| row | a summary edge `premise → conclusion` with a layer; the premise is a start. A **target row** has a target as its conclusion: a sink (`NormalTarget`, F only) or a `DemandTarget` |
| FLOW `$` re-key (NZ1) | the rows of a FLOW `$` start `x.f.$` are stored under the STAR premise `x.f.*/∅` |
| record | an N row of an earlier run, saved at the end of that run, per method and direction |
| view | a record of the other direction, read reversed (its conclusion is read as the premise) |
| saved target | a target row of an earlier run |
| read from above | a STAR leaf `x.f.*(T)/excl` and a premise strictly below it, `x.f.g…` with `g ∉ excl`: the read of the MAY form of the leaf, `x.f.[ro-any](T)/∅` D, as a second input of the same read (`ApOps.mayInputs`, §3.1). The STAR leaf itself selects no premise strictly below it |
| saved read | the read of a record, a view or a saved target (`satisfying(..., record = true)`): it also selects the applicable part of a premise with a concrete mark |
| position | the premise against the caller leaf, on the callee base. For the leaf `x.f.*`: the premise `x.*` is **above** the leaf, `x.f.*` is **at** the leaf, `x.f.g.*` is **below** the leaf, `x.g.*` is **apart** |
| read part | **applicable**: the leaf at or below the premise (leaf `x.f.*`, premise `x.*` or `x.f.*`). **Inside at the path**: the leaf at the premise path holds the premise (leaf `x.f.*`, premise `x.f.$`). **Inside from above**: an `[any]` or must leaf strictly above the premise whose exclusion admits the first field below (leaf `x.[ro-any]`, premise `x.f.*`). A STAR leaf reads from above only through its MAY form (read from above) |
| MAY form | `mayForm(x.f.*(T)/excl) = x.f.[ro-any](T)/∅` D: what the STAR leaf `x.f.*` claims about a location below `x.f` |
| PJ start, PJ link | a start that PJ gives (§2); a PJ link is the pair (caller leaf, PJ start) that C2 made at one call |
| PR | the caller leaf reads the rows and target rows of this run of its PJ starts through its PJ links, in MAY form (§3.1 A6) |
| K8 | a STAR leaf reads a same-direction record strictly below it from above, as it reads a view; this read gives D (§3.1 A1) |
| twin key, PJ-only key | in one run, a PJ start key of a callee is **twin** when C2 also gives the same start to some caller without PJ; else it is **PJ-only** |
| ZERO | the fact that holds on every path (the source of a fact that a statement creates) |
| SA cover | the subsumption step that removes a row when another row of the same store gives all its results (`RunMethodCallServices`, `BlockSummaryLinks`); no other cover is allowed |
| recall tests | `AltEa1ExamplesTest` M1-M7s, `Ea1RecallE2V1Test` (plain, wrapped), and the CEX tests of §5: programs whose finding needs a start for an added fact above an entry, or a PR read of a D row |

### 1.2 Labels

| Label | Meaning |
| --- | --- |
| CURRENT | as the head (code cited) |
| NEW | new in this spec |
| DROPPED | a head rule that this spec removes |
| PROVED / VECTOR / MEASURED / VERIFIED / OPEN | a Lean theorem / a Lean counterexample / a count on a native prototype / a code read / not known |

The rules are the same in F and B, except where a row says F or B.

### 1.3 Semantic scope

The selected changes. Nothing else changes.

| # | Change | CURRENT (head) | NEW | Affected invariants and proofs |
| --- | --- | --- | --- | --- |
| S1 | the C2 cell of a STAR added fact strictly above an entry (§2) | EA1: the start `x.f.*/∅` at the path of the added fact | PJ: the at-entry cell of the projection `x.f.g.*/∅`, one start for each entry below the added fact | C2 contract (`c2_contract_pj`), the locations of a start (`pj_locs_inside`), the field budget of the next run (`budget_mono`, `pj_budget_gt`) |
| S2 | the C5 image and the pair lookup (§2.3) | IA1 admits a start above its entry; `byEntry.around` finds the pairs at, above and below a start | no above image; `lookupPrefixes` finds the pairs at and above a start | C5 image (`pj_in_image`, `canStoreInitialPj_cur`), the pair lookup (`pj_lookup`), the hand-off exit (`pj_exit_inside`) |
| S3 | PR: the caller reads the rows of its PJ starts (§3.1 A6) | a STAR leaf reads no row of this run whose premise is strictly below it | on a PJ link the leaf reads such a row in MAY form; the result is D; a sink does not bind | the PR law (`pr_eq_may_form`, `pr_current_none`, `target_pr_demand_only`), the need (VECTOR `pr_needed`) |
| S4 | K8: a same-direction record strictly below a STAR leaf (§3.1 A1) | no read | the read from above: the D MAY-form result, as a view gives | `readRecordR_below`, `readRecordR_excluded`, `applyAtCallR_mem`, `applyAtCallR_not_star`, `SappImpl.readRecord_rr1` |

One code-form change has no semantic change (user, 17 Dec: include it):

| # | Change | Head code | NEW code | Proof and check |
| --- | --- | --- | --- | --- |
| RR1 | one form of the read from above | the read role `SummaryReadRole`. `SAVED_OPPOSITE` selects a STAR leaf strictly above the premise (`allowStarInside` in `insidePart`) and gives its kind by two ABOVE clauses (`callKind`, `moveKind`); the views read with it. `CURRENT` and `SAVED_DIRECT` give the same result everywhere | no read role. A STAR leaf selects no premise strictly below it. At each site that reads from above, the MAY form of the leaf is a second input of the same read (`ApOps.mayInputs`): views (every site), same-direction records (K8, three sites), rows and target rows on PJ links (PR) | per leaf and row, equal to the role form: PROVED (`SappImpl` IP6 `readRecord_rr1`, `readView_rr1_code`; `PjPrOps.pr_eq_may_form`). On a tree with several leaves: ASSUMED; checked by the differential test of §9.3 and the corpus check §9.4 C7 |

Unchanged behavior (CURRENT):

* Run 1: no C2, no PR, no record. Field transfer, the call cut and the FL+1 caps of every run.
* Every C2 cell other than the cell of S1 (PJ11 lists them), the EE1 and companion cells, the guards of C2, the mark
  rules, the layer of an admitted start.
* The read of every source at and above the leaf; the views; the saved targets; the read below an `[any]` or a must
  leaf; the key rule; the pending lane of a must-premise record.
* The SA covers SA1-SA7 (the SA3 and SA4 replays read no same-direction record from above; their view reads read from
  above, as at the head), HZ, the hand-off, the pair kind join (PD1, PD5), the
  driver stop conditions, the report and the trace build.

Hidden-change check (proof guide, "Semantic scope"):

| Item | Verdict |
| --- | --- |
| `KindRule.Row(rowKind, start)` | RR1 removes the field `role` and its two ABOVE kind clauses. The clauses hold only for a STAR identity leaf strictly above the edge source in the role `SAVED_OPPOSITE`. The sites that passed `SAVED_OPPOSITE` (the views, K8) take their input from `satisfying`; without `allowStarInside` it selects no STAR leaf strictly above the premise, so the clauses have no input. `Row` is a plain class: no equality or hash change. VERIFIED (`ap/EdgeApplication.kt`, `ap/Summary.kt`) |
| the read from above, per leaf | the role form selects a STAR leaf strictly above the premise only when its exclusion admits the first field below (`allowStarInside && exclusion.admits`), and then gives the MAY-form result; `mayInputs` makes the MAY form under the same test. PROVED per leaf (IP6). The selection and the kind of every other leaf do not read the role (`selects_role`, `callKind_role`) |
| the read from above, on a tree | the role form reads the STAR spine leaves together with the other selected leaves of the tree in one read. RR1 reads each MAY form in its own read, after the plain read of the same summary, and the caller takes the union of the results. The union is equal if the edge application reads the leaves of a tree independently: ASSUMED (the spec model is per leaf). Checks: the differential test (§9.3) and the corpus check (§9.4 C7). The order of the results changes; order-dependent behavior exists (KI1, §8.1). The step counter `recordCrossings` (a log value) counts each applied read, so it can grow |
| the must-premise lanes | the role form puts a STAR leaf strictly above a must premise into the pending lane (the CURRENT read does not select it); RR1 puts its MAY form into the definite lane (the CURRENT read selects it). The results are equal: a must premise gives `rw` in every role and the result is D, so the demotion is the identity (`readRecord_rr1`, through `callKind_must`, `concatProd_above_demand`). The resume of a D fact is the same in both lanes: `toDemand` keeps a D fact; the memory-effect guard admits every D fact (`Guard.MemoryEffect.admits`); the identity cover acts on N facts only (`identityNormal`), so the identity flag (false in the pending lane) has no effect. VERIFIED (`RunMethodCallServices.flow`, `interp/CallPlan.kt`) |
| the SA3 and SA4 cover replays | at the head their record reads are `SAVED_DIRECT` (no read from above) and their view reads are `SAVED_OPPOSITE` (a read from above). RR1 keeps both: the cover replays call the record read without the MAY inputs and the view read with them. No cover beyond SA. VERIFIED (`savedCoverSet`, the loop cover collector of `MethodBlockRuntime`) |
| the PR input | a transient `Subscription` (layer D, the MAY form with the protection of the offer). It is not registered and not stored. VERIFIED |
| the PJ link store | a private per-run cache with the key (callee, caller reference, leaf), cleared at the end of the run. It is a function of the leaf and the frozen entries of the run, not a field of a fact. VERIFIED |
| `InitialLinkSink` | an observer of C2: it gets each start after `emitAdmissions` and does not change the start set. VERIFIED (`store/DemandResultCoverage.kt`) |
| the order of reads | for each row that reaches a subscription (index replay and notice) the CURRENT read comes first, then the PR read; the PR read also runs when the CURRENT match is null (the head returned there). This adds events after the CURRENT results; it does not change a CURRENT result. Order-dependent behavior exists (KI1, §8.1) |
| target joins | a PR binding of a member of a multi-premise target row joins the CURRENT bindings of the other members (the CURRENT join). The join gives at most a D binding: a `DemandTarget` binds D, a sink never binds. VERIFIED (`bindTarget`, `emitTargetBinding`) |
| `lookupPrefixes` | it differs from `around` only for a start strictly above an entry. No C2 cell gives such a start after S1 (`pj_lookup`) |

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

`atEntryCell` is the CURRENT cell for an added fact at the path of the entry (`emitBase`: EE1, the primary and the
companion; the legality test applies to the PJ start). One added fact gets one PJ start for each entry below it. The
PJ link of the start is recorded for PR (§3); it is a cache of a function of the inputs, not a flag in a fact.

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
`enterCallees`. A1-A5 are CURRENT except one read (K8); A6 is new (PR). Every read from above has one form (RR1): the
read of the MAY form of the leaf.

### 3.1 The algorithm

```
applyAtCall(c, m):                                                       -- restricted run; same in F and B
  A1  each same-direction record R of m around c:                          -- replayPersistedSummaries
        apply(c, R, saved);  for a in above(c, premise(R)):  apply(a, R, saved)    -- CURRENT;  NEW (K8)
  A2  each view V of an opposite record of m around c:
        apply(c, V, saved);  for a in above(c, premise(V)):  apply(a, V, saved)    -- CURRENT (RR1 form)
  A3  each saved target T of m around c (F):  bind(c, T, saved)                    -- CURRENT
  A4  starts := C2(c, entries(m))  (§2);  if starts = ∅: end            -- emitRestrictedInitials
      record the PJ links of c (below); start the starts in m; subscribe c to m
  A5  each row r of m in this run (index replay, then every notice):  apply(c, r)  -- CURRENT
      each target row t:  bind(c, t)
  A6  each row r of m on a PJ link of c:  for a in above(c, premise(r)) on the link:  apply(a, r)   -- NEW (PR)
      each target row t of m on a PJ link of c:  the same with bind(a, t)

above(c, j):                       -- RR1: ApOps.mayInputs (NEW name; the head reads it with SAVED_OPPOSITE)
  { mayForm(c) with the protection of the offer, layer D }
      if c is STAR, has the base of j, its path is strictly above the path of j,
         and its exclusion admits the first field below it
  ∅ otherwise

apply(leaf, row, saved = false):   -- satisfying, applySummary, EdgeApplication (CURRENT)
  no result unless the read parts select the leaf (§1.1; saved: also the applicable part for a concrete mark);
    a STAR leaf strictly above the premise is never selected
  result := concat(leaf, edge(row)), the kind by callKind / moveKind
  an `[any]` leaf strictly above the premise gives a D result; a must leaf keeps its layer
  B: a ZERO result of a non-ZERO premise is a source discharge (a target, no fact)
  a same-direction record with a must premise splits the leaf (nativeRecordLanes): the part that the CURRENT read
    selects is the definite lane; the rest is the pending lane, and its results are D
  F: an N must leaf over a FLOW STAR row to [ro-any] gives [any-taint]/∅ N (the key rule)
  the call cut at the field limit

bind(leaf, target, saved = false): -- applyTarget (CURRENT)
  B: a NormalTarget does not bind; no binding unless the read parts select the leaf
  the binding is D when the leaf or the selected part is D, else N; a NormalTarget (sink) binds only N
```

The MAY form `a` of a STAR leaf is an `[any]` leaf strictly above the premise: the read parts select it (inside from
above), and its result is D. Per leaf and row, `apply(c, R)` plus `apply(a, R)` is the head read with the role
`SAVED_OPPOSITE` (PROVED IP6, `SappImpl.readRecord_rr1`, `readView_rr1_code`; `PjPrOps.pr_eq_may_form`).

The PJ links and the PR read (NEW, `RunMethodCallServices`, `SubscriptionManager`):

```
links: (callee m, caller reference ref, leaf c) -> set of start keys      -- per caller method, per run
A4:   for each start s that the PJ case of C2 gave for the leaf c:  links[(m, ref, c)] += { s, nz1Key(s) }
      the links are written before the subscription, so the index replay of A5/A6 sees them
      the links are cleared at the end of the run (freeze)
A5/A6 for each row r of m (premise member j) that reaches the subscription of ref (the index replay and each notice):
      first the CURRENT read of A5 (it can select nothing);
      then, also when the CURRENT read selects nothing, in a restricted run and for a non-ZERO subscription,
      for each leaf c of the offer near the path of j:
        c is STAR, has the base of j, its path is strictly above the path of j, and j ∈ links[(m, ref, c)]
        => input := above(c, j) (the MAY form of c, with the protection of the offer, layer D)
           apply(input, r)  with the CURRENT matcher and the CURRENT caller application
A6t   for a target row t of this run (not a saved target) with a premise member j, the same selection:
        bind(input, t)   -- a DemandTarget binds D; a sink does not bind (the leaf is D); B: no NormalTarget
      a target row with several premise members (a PremiseSet) collects its bindings in one join per (callee, premise,
      target, call, stage, scope): a PR binding joins the CURRENT bindings of the other members; a complete join with
      a D binding binds a DemandTarget D and never a sink (CURRENT join rule)
```

`nz1Key(s)`: a FLOW `$` start `x.f.$` has the key `x.f.*/∅`; every other start is its own key. C2 reports every start of
the query to the link sink with a flag `pj`; the sink keeps only the starts with `pj` = true. Run 2: C2 also reads the
static completion, and its search stops when every required start exists; a leaf then has links only for the pairs
that the search visits (user decision of 17 Dec; implementation proposal D-1).

The same read from above acts at the other sites that read records and views: the replay of block records and views
at a loop boundary (`MethodBlockRuntime.replaySaved`, `applySavedView`) and the loop observation
(`LocalRelationApplication.applyRecord`, `applyRecordView`). The SA3 and SA4 cover replays read no same-direction
record from above (no cover beyond SA); their view reads read from above, as at the head.

### 3.2 Which summary edge a leaf reads

Rows: the source. Columns: the position of the premise and the tail of the leaf, for the leaf `x.f.…`: premise `x.*`
(above) or `x.f.*` (at); premise `x.f.g.*` (below). "Yes" means the edge is applied (§3.1). A `$` leaf reads only
inside at its path.

| Source | Premise above or at the leaf | Premise below a STAR leaf `x.f.*/excl` (`g` ∉ `excl`) | Premise below an `[any]` leaf `x.f.[ro-any]` | Premise below a must leaf `x.f.[any-taint]` |
| --- | --- | --- | --- | --- |
| same-direction record | yes (CURRENT) | **yes, through the MAY form, D (NEW: K8)** | yes (CURRENT) | yes (CURRENT) |
| view | yes (CURRENT) | yes, through the MAY form, D (CURRENT; RR1 form) | yes (CURRENT) | yes (CURRENT) |
| saved target | yes (CURRENT) | no (CURRENT) | selected, but D: a sink drops it (CURRENT) | yes, N (CURRENT) |
| row of this run | yes (CURRENT) | **only the rows of its PJ starts, D (NEW: PR)** | yes (CURRENT) | yes (CURRENT) |
| target row of this run | yes (CURRENT) | **only the target rows of its PJ starts: a `DemandTarget` binds D, a sink does not bind (NEW: PR)** | as a saved target (CURRENT) | as a saved target (CURRENT) |
| a repeated offer (the same leaf, callee and packet earlier in the run) | applied again (CURRENT) | | | |

The rows of this run are read only when C2 gives the leaf a start (A4), as at the head.

### 3.3 Why these reads, and why no read is skipped

| # | Rule | Why it is needed | Why it is sound |
| --- | --- | --- | --- |
| W1 | K8 | MEASURED: `SummaryApplicationSoundnessTest`, the two broad tests of T1 (the prefix-return program): 0 confirmed findings at the head, 1 with K8 | the read of a view, which the head already has for the other direction; the result is the D MAY-form result (PROVED `readRecordR_below`, `applyAtCallR_mem`); no other leaf changes (`applyAtCallR_not_star`) |
| W2 | PJ | MEASURED: with no start for the part of the added fact inside the entry, the recall tests M1-M4, E2V1 plain and wrapped, and the battery tests `m1`, `m4`, `c1x1`, `h3x2` lose their finding, also with K8: no callee pair, no callee record and no caller pair reach the next run. From run 4 also: `WordChunkGapSearchTest` g4, g10 (§5) | the PJ start is a CURRENT at-entry start; its locations lie inside the entry and inside the added fact (PROVED `c2_contract_pj`, `pj_locs_inside`) |
| W3 | PR, on N rows and on D rows | the caller reads the rows of its PJ start only by PR (PROVED `pr_current_none`, VECTOR `pr_needed`). MEASURED (§5): without the PR read of D rows, CEX1-CEX3 and 1,434 of 3,916 generated programs lose a confirmed report | PR reads the row as a view is read from above (PROVED `pr_eq_may_form`); a PR target binding is D or none (`target_pr_demand_only`) |
| W4 | no skip of saved summaries | MEASURED (ablation): without records or views at or above the leaf (also when the leaf has a start), or without views from above, the suites lose findings: records and views give N rows and identities that the run of the call gives only as D | CURRENT |
| W5 | no skip of rows of other starts below a must or `[any]` leaf | MEASURED (gate tests `SappX1cBreakTest` a5, a6, c2, c3 for must leaves, `r1`, `r1b` for `[any]` leaves, on `proto/sapp-gate-20261209`): the row of another start can carry a claim that the rows of the own start do not carry | CURRENT |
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
| R10 | F `x.*(T)/∅` N (engine: D, see below) | `a.f.[any-taint](T) → ret.[any-taint](T)` N | record, must premise | below a STAR leaf | none | **`y.[rw-any](T)` D** (K8; the engine agrees, MEASURED `SappY1rMustRecordTest`) |
| V1 | `r.*/∅` N | `ret.f.*/∅ → y.h.*/∅` N | view | below a STAR leaf | `a.h.[ro-any]` D | `a.h.[ro-any]` D |
| V3 | `r.[wo-any]` D | `ret.f.*/∅ → y.h.*/∅` N | view | below | `a.h.[rw-any]` D | `a.h.[rw-any]` D |
| C1 | F `x.*/∅` N (own start `a.*/∅`) | `a.*/∅ → ret.*/∅` N | run row, own start | at | `y.*/∅` N | `y.*/∅` N |
| C2 | F `x.*/∅` N | `a.g.*/∅ → ret.g.*/∅` N | run row, another start, no PJ link | below a STAR leaf | none | none |
| C3 | `r.*/∅` N; `m` has the entry `ret.f.[ro-any]` | `ret.f.*/∅ → y.h.*/∅` N (PJ start `ret.f.$`) | run row on a PJ link | below a STAR leaf | none | **`a.h.[ro-any]` D** (PR) |
| C4 | the same | `ret.*/∅ → y.h.[ro-any]` D (EA1 start) | run row of the EA1 start | at | `a.h.[ro-any]` D | no such row (DROPPED); C3 gives the same fact |
| C11 | `r.*/∅` N; `m` has the entry `ret.f.[ro-any]` | `ret.f.*/∅ → y.[ro-any]` D (PJ start `ret.f.$`) | D run row on a PJ link | below a STAR leaf | none | **`a.[ro-any]` D** (PR on a D row, §5) |
| C6 | F `x.[any-taint]` N | `a.f.*/∅ → ret.f.*/∅` N (another start) | run row | below a must leaf | `y.f.[any-taint]` N | `y.f.[any-taint]` N |
| C7 | F `x.[any-taint]` N | `a.f.*/∅ → ret.[ro-any]` D (FLOW) | run row | below a must leaf | `y.[any-taint]` N (key rule) | the same |
| C8 | `r.*(T)/∅` D | `ret.*(T)/∅ → ZERO` | run row | at | none (B source discharge) | none |
| T1 | F `a.[any-taint](T)` N | `a.f.$(T) → sink` | saved target | below a must leaf | N | N |
| T2 | F `a.[rw-any](T)` D | `a.f.$(T) → sink` | saved target | below | none (D dropped) | none |
| T3 | F `a.*(T)/∅` N | `a.f.$(T) → sink` | saved target | below a STAR leaf | none | none |
| T4a | F `a.*(T)/∅` N; `s` has the entry `a.f.$(T)` | `a.f.$(T) → sink` of the PJ start `a.f.$(T)` | run target on a PJ link | below | none | none (D dropped) |
| T4b | the same | `a.f.$(T) → DemandTarget` of the PJ start | run target on a PJ link | below | none | **D** (PR) |

C11 is the shape of CEX1 (§5.2); `SappImpl.lean` pins it (`sapp_c11_cur`, `sapp_c11_new`, §10). R10: the model reads the leaf as N;
in the engine this leaf is D (a TAINT STAR fact comes only from a C2 start), and the engine result is `y.[rw-any](T)`
D (`SappY1rMustRecordTest`). The C5 of `SappExamples.lean` is the C5 of `spec/pj-pr.md` §3.7.

One route, M1 (`m1(y) { ret = new Obj(); ret.f = y.h; return ret; }`, `k1(a) { r = m1(a); ... }`, a source in `a.h.k`
and a sink on `k1`'s result in `.f.f.k`):

| Run | CURRENT (EA1) | NEW (PJ + PR) |
| --- | --- | --- |
| 2 B | `m1` start `ret.*/∅` N: `ret.*/∅ → y.h.[ro-any]` D; `k1: ret.f.*/∅ → a.h.[ro-any]` D | `m1` start `ret.f.$` N: `ret.f.*/∅ → y.h.*/∅` N (a record); `k1` reads it by PR: `ret.f.*/∅ → a.h.[ro-any]` D |
| 3 F | `m1` runs again from its pair; `k1: a.h.*/∅ → ret.f.f.*/∅` N | `m1` does not run; `k1: a.h.*/∅ → ret.f.f.*/∅` N through the record of `m1` |
| 5 F | confirmed | confirmed |

## 5. Every run: PJ and PR stay after run 3

Blurb: the rules of §2 and §3 do not read the run index. The plan of 11 Dec stopped PJ and PR from run 4 (arm ON).
The R1 round of 16-17 Dec measured this plan and four other late rules. Each one loses confirmed reports, or keeps
much more demand. So this spec keeps PJ, PR and K8 in every restricted run (user decision of 17 Dec).

### 5.1 The rule

| Item | Rule |
| --- | --- |
| PJ | in every restricted run, at calls and at loop boundaries (§2) |
| PR | in every restricted run, on N rows, D rows and target rows of this run (§3.1 A6) |
| K8 | in every restricted run, at the three same-direction record read sites (§3.1) |

### 5.2 Why PR reads D rows in every run (CEX1)

```
m(x)  { ret = new; ret.h.g.k = x }
k(x)  { r = m(x); c = new; c.f = r; ret = c }
root  { x1 = k(v) }          source v (EXACT or MUST), sink x1
```

With this spec the forward run 7 confirms `sink x1`. Runs 1-3 do not reach the deep write. In B4, `k` starts at
`ret.f.h.*`; its leaf at the call is `ret.h.*` (at the callee base), strictly above the entry of `m`, so C2 makes the
PJ-only start `m: ret.h.g.*`, with the D row `ret.h.g.* → a0.[ro-any]`. PR reads it (row C11 of §4): `k` gets the D
row `ret.f.h.* → a0.[ro-any]`. This read is the only demand of `k` at `m` in B4. Without it, `k` has no row and no
pair, the root loses its demand target, and the analysis ends at F5 with no report. No view can give the same fact in
B4: F3 cut the write of `m` at its field limit (`ret.h.g.[wo-any]`), so `m` has no N record before F5.

| Test (`PrDemandRowRecallTest`, §9.3) | Shape | What it shows |
| --- | --- | --- |
| CEX1 | above | the needed D-row PR read is in B4, at a PJ-only key |
| CEX2 | the ES-S5 family S shape: `w(x) { ret = x; if (*) { t2 = x.k; ret.g.q = t2 } }`, `m(x) { t = w(x); ret = new; ret.f = t }`, `k(x) { r = m(x); c = new; c.f.h = r; ret = c }` | the write of `w` is cut in F3, so the first PJ visit of `k` at `m` is in B4, and the needed D-row PR read is there (the sink `x1.f.h.f.g.q`) |
| CEX3 | CEX1 plus a second caller `k2(x) { r = m(x); s = r.h.g; ret = s }` on its own source | the needed D-row PR read is at a twin key: a rule "D rows only at PJ-only keys" also loses the report |

With a deeper wrap (`c.f.q.g = r`) the first needed D-row PR read is in B6. In runs 2-3, a needed D-row PR read at a
twin key occurs in 45 generated programs (family T). So neither the run index nor the key status tells which D-row
PR read is needed.

### 5.3 The measured alternatives

Corpus: 3,916 generated programs (`S1NprnCexTest` families D, R, M, T, MT, gen, Z). Data:
`sapp-20261208/r1/reset/s1/README.md` (ON, NOPR, NPRN, NPRN-ALL), `kdx.md`, `kdx-tc.md`, `kdl.md` (KD arms). "Lost"
counts the programs where the arm reports fewer entries than this spec. No arm gains an entry. ON, NOPR, NPRN and
NPRN-ALL never end later than this spec; KDX ends 2 runs later in 35 programs, KDX-TC, KDL and KDL-C in 53 (the same
report).

| Arm | Rule from run 4 | Corpus: programs that lose an entry | Other evidence | Verdict |
| --- | --- | --- | --- | --- |
| ON (plan of 11 Dec) | no PJ start, no PR | 1,620 | dataflow suite: 8 confirmed findings lost (g4, g10, family S x6); projects: equal findings, Stirling-PDF F7 completes in 3 of 3 launches (one on another commit) | rejected: not sound against this spec |
| NOPR | PJ starts, no PR | 1,548 | — | rejected |
| NPRN | PR reads N rows only | 1,434 | CEX1-CEX3 | rejected |
| NPRN-ALL | NPRN in every run | 2,215 | — | rejected |
| KDX | no late analysis of a PJ start: keep the callee input pair with the dual kind, the caller reads it, drop kept rows that a real start repeats | 725 (the methods below the callee lose their pairs) | dataflow suite: no own failure; projects: equal findings | rejected: the keep is not transitive |
| KDX-TC | KDX, and keep the pairs of every method reachable from the callee | 0 | Conductor B4: 20,019 kept rows (KDX 220), F5 2x slower; Stirling-PDF F7 stall in 1 of 2 launches | rejected: cost |
| KDL | KDX, transitive along the recorded read links of starts | 12 (a pair from a kept row has no start, so no link) | — | rejected |
| KDL-C | KDL, links also on kept rows | 0 | links grow as a cross product (590,786 in the R1 test, run 14) | rejected: cost |

Census of the late PJ starts (OFF, `r1/reset/s3/README.md`): OWASP has no PJ visit after run 3. On Stirling-PDF and
Conductor most late PJ start keys are twins (885 of 927; 701-716 of 949-964). The PJ-only starts and the work that
they cause are 1.8-7.4 % of the late steps per launch; per run at most 12.8 % (Stirling-PDF B10; B8 10.4 %, Conductor
B4 9.3-9.5 %). So the possible saving of an analysis-free late rule on
the reference projects is small; its recall needs exact derivation links (KDL-C) that this spec does not add.

## 6. Cost

Blurb: where each new operation executes, and its measured volume on the largest project (design guide rule 5). The
counts are of `proto/ea1-pj-20261208` (PJ + PR, no K8) with the `PJDIAG` counters (`sapp-20261208/pj/README.md`).

| Operation | Site | Volume |
| --- | --- | --- |
| `pjApplies` | per C2 visit (entry, added leaf) | the same visits and guards as the EA1 test of the head; no new visit |
| PJ starts | per C2 visit where PJ applies | Conductor run 3: 14,319 starts made at calls (1,366 distinct), 1,367 at loop boundaries; Stirling-PDF run 2: 1,451 / 1,450; OWASP: 1 start in run 2, none later |
| PJ link store | per PJ start at a call: one set insert; cleared per run | at most the PJ starts at calls |
| PR selection | per match of a row on a subscription: the leaves near the premise path, one map lookup each | not counted; it ends at once when the run has no PJ link |
| PR row read | per selected (leaf, row) | Conductor run 3: 17,598; Stirling-PDF run 2: 4,461; OWASP: 13 in total |
| PR target binding | per target row of this run, per selected leaf | Conductor run 5: 838 `DemandTarget` offers (they bind D), 40 sink offers (no binding) |
| K8, views (RR1 form) | per saved record or view read: one MAY form for each STAR leaf of the offer strictly above the premise (`mayInputs`: the leaves near the premise path), and one more read for each; no new candidate lookup | not counted. The role form made the same reads inside one tree read. P-6 (a STAR leaf whose only read is a record below it): Conductor run 5: 5 leaves; Stirling-PDF and OWASP: 0 |

Time and memory: §7.2.

## 7. Measured state

### 7.1 Suites

| Item | Result | Data |
| --- | --- | --- |
| K8 alone on the head (arm `Y1R`) | PASS: OWASP 2,633, Stirling-PDF 36, Conductor 7, all equal to the head; time and memory in the head range; suites: 3 re-pins, 0 behavior changes; T1 recovered | `sapp-20261208/gate/README.md` |
| the landing arm `b9b525623` | dataflow 3,069 / 8 failures = the 5 PJ changes + the 3 K8 re-pins of §9.3, no other change; jvm 474 / 0; root 835 / 20 = the 20 failures of the clean head (T1 recovered); rule suite OK 786, FP 0, FN 0 | `sapp-20261208/dtests/pjy1r/README.md` |
| the landing arm + the test branches (`proto/keep-reset-20261216`, switch unset) | dataflow 3,185 / 12 failures: the 3 K8 re-pins, the 2 "long shared-word" re-pins, the 2 R1 tests, and 5 WordChunk tests that end `FAILED/ABNORMAL` at the 30 s wall (§9.3, §9.4 C2); root 835 / 20 = the clean head | `sapp-20261208/r1/reset/battery/README.md` §6 |
| probes for a gap (test first) | no confirmed loss against the head: 1,746 generated programs (ES-S5 shape), 25 + 19 K1 programs, 20 acyclic, 11 recursive (PJ confirms 4 more true routes) | `docs/design/dataflow-test-changes-20261210.md` |
| the S1 corpus | the reference of §5.3: 3,916 programs; CEX1-CEX3 confirmed | `sapp-20261208/r1/reset/s1/README.md` |

### 7.2 Projects (one launch each, same inputs, heap 8 GiB)

Driver seconds / launch peak RSS GiB. Data: `sapp-20261208/r1/reset/projects/README.md` and `nprn/README.md` §5
(re-measured from the raw files; the head controls are of 9 Dec, the landing arm of 11 Dec, the paired launches of
16 Dec). The project launches ran with `OPENTAINT_PJ_DIAG=false`.

| Project | Head `74d6b63a0` | Landing arm `b9b525623` (11 Dec) | Landing arm, paired (16 Dec) | Findings |
| --- | --- | --- | --- | --- |
| OWASP | F7 NO_DEMAND_EDGE, 172.28 / 9.52 | F7 NO_DEMAND_EDGE, 173.66 / 9.57 | F7 NO_DEMAND_EDGE, 202.47 / 9.58 (F1 slower, the same code in F1-F3) | 2,633 confirmed in all, equal; demand edges equal in every run |
| Conductor | B6 TIMEOUT, 1,039.74 / 10.03; B6 starts at 773.92 s | B6 TIMEOUT, 1,039.72 / 10.10; B6 starts at 434.48 s | B6 TIMEOUT, 1,032.92 / 10.05; B6 starts at 484.83 s | 7 confirmed in all, equal |
| Stirling-PDF | F11 RUN_LIMIT, 732.13 / 9.78 | F11 RUN_LIMIT, 748.12 / 9.64 | F7 TIMEOUT (KI1), 1,056.06 / 10.17; a repeat: the same, 1,053.45 / 9.89 | 33 confirmed + 3 provisional when the launch completes; 33 confirmed when F7 stalls (§8.1) |

* Conductor, F1-F5: the head 773.92 s, the landing arm 434.48-484.83 s (B4 397.79 s against 288.68-327.61 s; F5
  246.40 s against 45.01-47.43 s). Heap after GC, driver max: the head 6.76 GiB, the landing arm 6.39-6.60 GiB.
* OWASP: B4-F7 take 6.50-7.10 s in all arms. Heap after GC: 6.51 GiB (head), 6.37-6.55 GiB (landing arm).
* RSS is near the cap (8 GiB heap plus native memory) in every launch; it shows little.

## 8. Known issues (open, not changed by this spec)

### 8.1 KI1: the Stirling-PDF regex loop

| Item | Content |
| --- | --- |
| Where | Stirling-PDF, `EmlProcessingUtils#decodeMimeHeader(String)`, the `while (matcher.find())` loop (loop 2:80), forward run 7 |
| What | the loop replay enumerates concrete-mark EXACT leaves: 133,601 distinct leaves at the loop boundaries in 7 min 51 s, most at depth 4-6 (head: 308 leaves, all `[any]` or `[any-taint]`, depth 0-2, 7.4 s). One worker stays in `MethodBlockRuntime.replaySavedCounted` → `TaintGroup.canonicalize` → `TrieOpsKt.subtract`. The run hits the time limit |
| Frequency | order-dependent. Launches of the landing engine code: 4 of 6 stall (11 Dec: complete; 16 Dec: 2 of 2 stall; 17 Dec, with census counters: 2 of 3 stall). Arms without a late PJ start: ON 0 of 3 (one on another commit), KDX 0 of 1, but KDX-TC 1 of 2 |
| Effect | a launch that stalls ends at F7 TIMEOUT with the 33 confirmed findings of the head and loses the 3 provisional findings (they are reported only at a RUN_LIMIT end) |
| Input | the run-7 N starts `arg(0).$(T91)`, `arg(0).input.$(T91)`, `arg(0).group.$(T91)`: CURRENT C2 gives them because the run-6 D rows give EXACT entries. The stalling start keys are real; no PJ start is on their path (it goes back to the ZERO start of `EmlToPdf#convertEmlToHtml`). 83 % of the record reads of the stalled replay (98 % of its read time) come from records that do not depend on a late PJ start |
| Correlation | the F7 start keys `AuthController#buildUserResponse(User)` and `TeamController#addUserToTeam(Long, Long)` are in all 6 stalled launches of the 16-17 Dec project rounds (OFF x2, NPRN x2, NOPR, KDX-TC; the census launches were not checked) and in none of the 3 ON or KDX launches; 2 launches with them complete. Not a mechanism |
| Class | a gap of the core. The head has it without PJ: test `StallRegexLoopTest.jAnyReal` (`proto/head-stall-20261209`) grows the concrete EXACT loop starts 13, 32, 118, 312 over the forward runs 3-9 (distinct leaves 507 to 12,572) and hits its 60 s time limit in run 10 (`sapp-20261208/stall2/README.md`) |
| Not the fix | LB1 (a D EXACT start at a loop boundary becomes STAR) ends the stall with equal results, but it changes only the D input chain; it does not bound the loop and does not change `jAnyReal`. Stopping late PJ only hides the trigger (KDX-TC stalls without it) |
| Plan | a separate core issue after this spec lands (user, 17 Dec), from the trace above and `jAnyReal` |
| Gate | the Stirling-PDF gate of this spec accepts KI1: 33 confirmed findings at least; 36 findings when the launch completes |

Data: `sapp-20261208/{stall2,lb1,lb1-review}/README.md`, `sapp-20261208/r1/reset/{s3,projects/kdx,projects/kdxtc}/README.md`.

### 8.2 R1: demand growth in recursion with several branch fields

| Item | Content |
| --- | --- |
| Shape | a recursive method whose sink side reads k branch fields (`f`, `g`): its demand entries are the words over `{f, g}` (`ret.f.g.f`, `ret.g.g.f`, ...) |
| Mechanism | PJ8 gives one start and one PR read for each entry below an added fact, and the PR reads of D rows give D rows of the caller starts that hand off more word pairs. A CURRENT mechanism adds to it: a transparent start gives one D row for each exit and child field, and the NZ5c budget is the exit depth plus 1. The head's IA4 cycle cut the depth back and lost the deep routes |
| Measured | `PjRecursionFieldEnumerationTest` (k = 2), pairs at run 14: no route 1,828; deep route 1,184. Bound of the test: 30 + 6r (114 at run 14). The head: at most 21 (no route) and 19 (deep route), and it loses the deep route. OFF, KDX, KDX-TC and KDL have the 1,184 pairs of the deep route; ON has 49, but it loses reports |
| Real trace | Stirling-PDF `AdminSettingsController#getNestedProperty`: self-call fan 7 in F3, 52 distinct entry paths in F5; B4 hands off 468 pairs (416 with PJ premise keys); F5 has 468 rows for 52 entries, which is consistent with one complete relation of 52 entry paths and 9 exit paths (not shown). Conductor: self-call fan 6. OWASP: fan at most 1. These show the local trigger, not sustained exponential growth |
| Status | OPEN. The growth comes from the PR read of D rows, which §5 shows is needed. A fix needs another demand representation (an exact compact relation with bounded materialized rows, starts and visits: user decision of 10 Dec). Separate design round |
| Rejected | a one-PJ-start cap (24 of 72 programs lose reports); a prefix merge (loses the deep route or grows); the direct demand carrier (acyclic cycle, no reduction); the arms of §5.3 |

Data: `sapp-20261208/dtests/wordchunk/README.md` §7, `sapp-20261208/r1/{test,mech,abl,census}/README.md`,
`docs/design/r1-field-enumeration-20261210.md`, `docs/design/r1-keep-reset-20261216.md`.

## 9. Landing

Blurb: the landing commit is the head plus L1-L8, the tests of §9.3, and no diagnostic code. The code of L1-L6 is
the code of the landing arm, which every measurement of §7 ran; L7 (K8) and L8 (RR1) write the reads from above of the
arm in one form, the read of the MAY form (§3.1, PROVED equal per leaf). The landed rules are plain semantics: no
switch, no counter, no census.

### 9.1 Code changes

| # | Item | Code (head) | NEW |
| --- | --- | --- | --- |
| L1 | PJ in C2 | `RestrictedInitialPolicy.emitAdmissions`, the EA1 case (`ea1`) | `pjApplies(entry, added)` (the guards of `ea1`, a boolean), `project(entry, added)`, `emitAdmissions = emitBase(entry, if pjApplies then project else added, ...)`; `emitBase` is the head `emitAdmissions` without the EA1 case |
| L2 | C5 image | `RestrictedInitialPolicy.canStoreInitial` with `aboveImage` | `aboveImage` removed; `fits = canEmitInitial ∧ insideDemand` |
| L3 | pair lookup | `DemandStore`, two sites, `byEntry.around` | `byEntry.lookupPrefixes` |
| L4 | PJ links | none | `InitialLinkSink` (`store/DemandResultCoverage.kt`), called by `InitialEmissionResults` for each emitted start with the flag `pj = pjApplies(entry, added)`; `DemandStore.initials(..., links)`, `emitRestrictedInitials(..., links)`; in `RunMethodCallServices.enterCallees` a `C2Links` sink fills `pjLinks` before `subscribe`; `pjLinks.clear()` in `freeze`; `nz1Key` |
| L5 | PR on rows | `SubscriptionManager.applyMatch`: the CURRENT read only; it returns when the CURRENT match is null | the CURRENT read when its match is not null, then `applyProjected(part, pub, member)` in a restricted run for a non-ZERO subscription, also when the CURRENT match is null (a cancellation checkpoint after each); `SummaryApplier.applyProjected` (default: nothing), routed by `BlockRunState` and `RunMethodAnalyzer`; `RunMethodCallServices.applyProjected` and `projectedParts` (§3.1) |
| L6 | PR on target rows | `RunMethodCallServices.applyTarget` | `applyTarget = bindTarget(part) + (if not saved) bindTarget(mayForm part)` for each part of `projectedParts`; `bindTarget` is the head `applyTarget` |
| L7 | K8 | the record reads with `SAVED_DIRECT` | `ApOps.mayInputs(offer, j)` (the `above` of §3.1); the record read of the offer and then of each MAY input at `replayPersistedSummaries` (records by entry), `MethodBlockRuntime.replaySaved`, `LocalRelationApplication.applyRecord` (loop observation); the SA3 cover replay (`savedCoverSet`, `recordsFromAbove = false`) and the loop SA4 cover read records without MAY inputs |
| L8 | RR1 | `SummaryReadRole` (`CURRENT`, `SAVED_DIRECT`, `SAVED_OPPOSITE`): the role parameter of `satisfying` and `KindRule.Row` (the landing arm adds it to `applySummary`, `applySummaryPart`); `allowStarInside`; the STAR clauses ABOVE of `callKind`, `moveKind`; the view reads with `SAVED_OPPOSITE` | the role goes. A STAR leaf selects no premise strictly below it; the view reads (call replay, SA3 cover, loop replay, loop observation, SA4 cover) read the offer and then each MAY input; `projectedParts` (L5, L6) uses `mayInputs`; the test oracle `Reference.satisfies` has no role |

L7 replaces the function `recordReadRole()` of the landing arm (the role form). The role form is the rule of §3.1 A1
(IP1); the MAY form is the same rule per leaf and row (IP6, the hidden-change check of §1.3). `FrozenDemandTrie`
changes one comment only (EA1 → PJ). The implementation proposal, Part V, plans the removal of the code that the
analysis never runs, as a separate commit series after the landing; it is not part of this spec.

### 9.2 Not landed (diagnostics and switches of the landing arm)

| # | Code | Action |
| --- | --- | --- |
| D1 | `store/PjDiag.kt` and every `PjDiag.*` call (`OPENTAINT_PJ_DIAG`, on by default in the landing arm; it reads records and runs `C2Links.census` at every call) | remove |
| D2 | `engine/RepeatCensus.kt` and every use: `MethodBlockRuntime` (`replaySaved` wrapper → `replaySavedCounted`, `censusFromCompletion`, `routeCompleted` wrapper, the census lines in `offerChild`, `offerStaticAnswer`, `onApplied`, the view read), `LocalRelationApplication.applyRecordView(onMatched)`, `RunManager.logProgress`, `RunMethodAnalyzer.work` (thread name), `RunMethodCallServices` (A1, A2, A3 with its loop restructure `if (row.premise.isZero) continue`, CALL_OFFER, call trace), `ScopeTraceSink` (`store/DemandResultCoverage.kt`) and the test `links !is ScopeTraceSink` in `InitialEmissionResults`, the scope trace in `DemandStore.initials`, `IterationDriver.barrier` and its `PjDiag` import; the system properties `org.opentaint.bidi.repeatCensus`, `threadOwnerName`, `pjStartTrace`, `pjScopeTrace`, `callTrace` | remove; restore the head form of each method |
| D3 | `driver/Ea1AltDiag.kt` (`opentaint.diagRows`, `pjDiagLine`) and its call in `IterationDriver.barrier` | remove |
| D4 | the `PJ_ARMS` log line in `IterationDriver.runOnce` | remove |
| D5 | `PJ_K8` (`OPENTAINT_PJ_K8`, the old K8 form, off) and its block in `replayPersistedSummaries` (`seenBelow`, the MAY-form record read), the parameter `k8` | remove |
| D6 | `PJ_Y1R` (`OPENTAINT_PJ_Y1R`) and `recordReadRole()` | remove; L7 reads from above with `mayInputs` |
| D7 | `C2Links.started` and `C2Links.census` | remove; `C2Links` keeps only the PJ link map |
| D8 | `OPENTAINT_R1_LATE_NO_PJ` (`proto/keep-reset-20261216`) and every R1 arm switch of the 16-17 Dec branches | not in the landing arm; do not port |

### 9.3 Tests

Blurb: the landed tests come from four sources: the landing arm, the dtest branches of 10 Dec, the R1 test, and the
CEX tests of 17 Dec. Some re-pins exist on no branch and must be written at landing (marked NEW EDIT).

New tests (they pass on the landing arm, with the edits named):

| Test | Suite | Source | Edit at landing |
| --- | --- | --- | --- |
| `PjCellTest`, `PrLawTest` | dataflow | landing arm | none: the PJ cells PJ1-PJ11; the PR law |
| `SappY1rMustRecordTest` | dataflow | landing arm | R10 (K8 on a must-premise record): keep only the K8 branch; remove the read of `PJ_Y1R` |
| `SummaryApplicationSoundnessTest` (T1 battery), `SappGenTest` + `SappGenSample`, `SummaryApplicationSample` | root | landing arm | remove the arm labels (`OPENTAINT_PJ_Y1R`, `OPENTAINT_PJ_K8`, `OPENTAINT_SAPP_ARM`) |
| `AltEa1ExamplesTest` + `AltEa1Sample`, `Ea1RecallE2V1Test` + `E2V1Sample` | root | landing arm | the recall tests M1-M7s, E2V1 plain and wrapped: remove the arm labels and the `opentaint.diagRows` property (D3 removes its reader) |
| `PjAcyclicEndVariantsTest` | dataflow | `proto/dtest-term-20261210` (`ddc6f55f0`) | it uses the program builders of `TermProbeTest` (`Nested`, `nested`, `rename`, `ProbeOutcome`): move them to a test fixture without the `TermProbe` dump calls; `TermProbe` and `TermProbeTest` do not land |
| `WordChunkGapSearchTest` | dataflow | `proto/dtest-word-20261210` (`0cb1c5d12`) | g1-g11; remove `RecursionDemandProbe` (and `RDP_DETAIL_RUNS`); print the end and the confirmed count only; the assert stays |
| `DtestEss5Test`, `DtestK1FixedTest` | dataflow | `proto/dtest-ess5-20261210` (`c7ea20af3`) | ES-S5 and family S; K1 families G and H: remove the arm label (`DTEST_ARM`, the reflection on `pjApplies`, `OPENTAINT_PJ_K8`) |
| `PjRecursionFieldEnumerationTest` | dataflow | `28b2661b0` | R1: assert (b) recall and (c) completion; print (a) the bound 30 + 6r, do not assert it while R1 is open (§8.2); the comment cites §8.2 |
| `PrDemandRowRecallTest` (NEW name) | dataflow | `S1NprnCexTest` (`ea19dddd2`) | CEX1-CEX3 of §5.2 with their program builder; not the batch families, not the `picked` test (`S1_PICK`), not the `DTEST_ARM` label |

Re-pins with PJ (each explained in `docs/design/dataflow-test-changes-20261210.md`):

| Test | Source | Change | Why |
| --- | --- | --- | --- |
| EA1 emission tests: `AnyKindEmissionTest`, `EmissionTest`, `RedesignedInitialEmissionTest`, `RestrictedDemandBoundaryTest`, `AbstractDemandExclusionTest`, `RestrictionTest`, fixture `SelectedDemandReference`, `AnyKindOracleData` (from Lean `emitPj`) | landing arm | the EA1 start becomes the PJ start | §2 |
| `AcyclicTerminationBaselineTest.nestedSavedReplay` | dtest-term (`ddc6f55f0`) | RUN_LIMIT run 101 → NO_DEMAND_EDGE run 19, the same report | the head cycles in acyclic code (EA1 + IA keep a shallow start under a deeper entry); PJ ends |
| `RepeatedDemandHiddenRenameTest` | dtest-term (`ddc6f55f0`) | helper D edges: run 3: 3 → 2 (4 → 3 with the rename); run 5: 3 (7 → 3 with the rename); the cut removes 2 helper origins (head: 3 and 4); the run-4 and run-6 guide pairs as listed in the test; end NO_DEMAND_EDGE run 11; the report is equal | one IA1 row goes (`helper: arg.* → ret.bytes.[wo-any]` D in F3). User, 17 Dec: rename (the name says the guide repeats; with PJ it does not), to `HiddenRenameDemandGuideTest` (implementation proposal D-2) |
| `AnyKindKeyRuleProgramTest` K1 | dtest-k1 (`3ba2bf2d8`) | a new program: `w(a) { b.f = a; r = m(b); }`, `m(x) { ret = x.f.g; }`, entry `x.[any]` | the old program seeded an entry `x.f` while `m` reads `x.g`; a whole run never makes it |
| WordChunk "long shared-word baseline diagnostic is unaffected by the certificate", "long shared-word baseline has the same pre-existing diagnostic" | NEW EDIT | `nativeExpected = false` → `true` (0 → 1 confirmed); the first ends NO_DEMAND_EDGE at run 15 (test adapter), the second RUN_LIMIT at run 101 | a true route that the head loses in its IA4 cycle |
| WordChunk "two sided recursive writer", 2 `RecursiveWrapperTerminationTest` tests | NEW EDIT | the values stay; the comments say growth, not a repeating store | R1 (§8.2) |

Re-pins with K8 (NEW EDIT, from the failure values of `sapp-20261208/r1/reset/battery/suite-dataflow-OFF.json`):

| Test | Change | Why |
| --- | --- | --- |
| `OrdinaryAlignmentSoundnessTest` "one straight-line call without overwrites still loses the broad witness" | `Result(5, 0, 0)` → `Result(5, 1, 0)` | the old missed witness is found (T1 shape) |
| `OrdinaryAlignmentSoundnessTest` "old 165 broad observation exposes the current missed witness" | `normal` 0 → 1 | the same |
| `NestedSavedReplayCycleComponentsTest` "opposite saved reader introduces MAY from wrapper STAR in both directions" | the last assert, `applyRecord` of the same-direction record below the STAR leaf: `assertFalse` → `assertTrue`, and its result is D | K8 at the loop observation |

User, 17 Dec: rename the two `OrdinaryAlignmentSoundnessTest` tests (their names say "loses" and "missed"; with K8
the witness is found), and the test "same-direction STAR replay cannot use the deeper saved premise" of the same class.
The new names are in the implementation proposal, D-3.

Edits with RR1 (L8; NEW EDIT, the values do not change). The 25 references to `SummaryReadRole` in 8 test files
(`RecordReadViewsTest` 13, `OrdinaryAlignmentSoundnessTest` 3, `SummarySelectorTest` 2, `SappY1rMustRecordTest` 2,
`PrLawTest` 1, `AnyKindKeyRuleTest` 1, `AlignedRelationCoverageTest` 1, `fixtures/NaiveClosure` 2) drop the role. An
input that is not a STAR leaf strictly above the premise reads as before. A read that selected a STAR leaf strictly
above with `SAVED_OPPOSITE` becomes the read of its MAY input (`mayInputs`), with the same expected results; the
must-premise record of `SappY1rMustRecordTest` gives its result in the definite lane, not the pending lane (the
same result, §1.3). The test oracle of the views (`NaiveClosure`) reads the MAY form of a STAR leaf strictly above.
The edits per test are in the implementation proposal (T16). `ReadFromAboveDifferentialTest` (the role read against
the MAY-form read on generated trees) runs only on a proto branch before L8 (§9.4 C7): it reads the role API.

Not landed: `DtestK1Test`, `TermProbe`, `TermProbeTest` (its builders move to a fixture, above), `RecursionDemandProbe`
and its calls in `WordChunkWriteReadTerminationTest` and `RecursiveWrapperTerminationTest` (probes); the
`S1NprnCexTest` batch families; `SappGateBreakTest`, `SappX1cBreakTest` (they need the gate arm toggles).

### 9.4 Pre-landing checks (on the clean landing commit)

The clean commit differs from the measured arm by D1-D7, the MAY form of the reads from above (L7, L8), and the test
edits of §9.3. These checks confirm that.

| # | Check | Pass condition |
| --- | --- | --- |
| C1 | build; search the main and the test code | no `PjDiag`, `RepeatCensus`, `Ea1AltDiag`, `TermProbe`, `RecursionDemandProbe`, `OPENTAINT_PJ_`, `OPENTAINT_R1_`, `OPENTAINT_SAPP_ARM`, `DTEST_ARM`, `RDP_`, `S1_PICK`, `PJ_ARMS`, `diagRows`, `repeatCensus`, `threadOwnerName`, `pjStartTrace`, `pjScopeTrace`, `callTrace`, `SummaryReadRole`, `SAVED_OPPOSITE`, `SAVED_DIRECT`, `allowStarInside`, `recordReadRole`, `recordRole` |
| C2 | dataflow suite (alone under the projects lock) | 0 failures. In particular the 5 WordChunk tests that end `FAILED/ABNORMAL` with the probe ("two sided recursive reader diagnostic", "unfused ordinary direct writer-reader diagnostic", "only the nested arm supplies the shared path in the baseline", "nested reader positive baseline", "same final field terminal chunks retain their earlier natural completion") end `TIMEOUT` or complete, as on the landing arm without the probe. If one fails, trace it before landing |
| C3 | jvm, root, rule suites | jvm 474 / 0; root: the 20 failures of the clean head, no other; rule suite OK 786, FP 0, FN 0 |
| C4 | the recall tests and `PrDemandRowRecallTest` | every case equal to the landing arm. `PrDemandRowRecallTest` ran only on `proto/nprn-all-20261216` with every switch unset (the landing engine); this is its first run on the landing code |
| C5 | OWASP, Conductor, Stirling-PDF, one launch each, alone under the lock | OWASP: F7, 2,633 confirmed. Conductor: 7 confirmed, B6 starts earlier than at the head. Stirling-PDF: at least 33 confirmed (KI1); 36 findings if F11 completes |
| C6 | `lake build` in `spec/lean` | passes; `#print axioms` shows `propext` and `Quot.sound` only |
| C7 | RR1 against the role form (proto branches, not landed): (a) `ReadFromAboveDifferentialTest` on the commit with L1-L7 in the role form; (b) the S1 corpus (3,916 programs, `S1NprnCexTest` batch families) on that commit and on the commit with L8; (c) the suites of both commits | (a) 0 differences; (b) the same confirmed reports and the same end per program; (c) the same results except the RR1 test edits. A difference that is not explained stops L8: the user decides |

### 9.5 Withdrawal and WI

* **WI:** PJ, PR and K8, together (user decisions of 10 and 17 Dec), in the RR1 form (user, 17 Dec). Each rule is
  needed for recall (W1-W3, §5), and the gate of §7 holds with KI1 accepted.
* **Withdrawal condition:** withdraw the landing commit and report if a check of §9.4 fails: a confirmed finding of
  OWASP or Conductor differs from the head, Stirling-PDF has fewer than 33 confirmed findings, a suite has a failure
  outside the lists of §9.3, or the time or the heap after GC is worse than the head beyond the launch noise (except
  the KI1 stall).

## 10. Lean

`spec/lean`, `lake build` passes (17 Dec 2026, 228 jobs); in the four files below every `#print axioms` shows
`propext` and `Quot.sound` only, or fewer; no `sorry`.

| File | Content |
| --- | --- |
| `ApSpec/PjPr.lean` | the set model: the PJ cell, C2K, the locations, the C5 image, the PR kinds, the hand-off |
| `ApSpec/PjPrOps.lean` | the executable model: `emitPj`, `c2Pj`; the PR law `pr_eq_may_form`, `pr_current_none`, `target_pr_demand_only`; the application at a call `applyAtCall`, `applyAtCallR` (K8), `readRecordR_below`, `readRecordR_excluded`, `applyAtCallR_mem`, `applyAtCallR_not_star` |
| `ApSpec/SappExamples.lean` | 33 example rows: the rows of §4 except C11, and the rows of `spec/pj-pr.md` §3.7 (its C5 is another example), CURRENT and NEW, by `decide` |
| `ApSpec/SappImpl.lean` | the obligations of the code forms ([summary-application-implementation.md](summary-application-implementation.md) §Proofs): IP1 K8 as the constant role (`readRecordL7_eq`), IP2 the links before the subscription (`offer_links_invariant`, `pr_effects_offered`), IP3 the NZ1 key, IP4 row C11, IP5 the examples of gap D-1, IP6 RR1: the record and the view read from above in the MAY form, without a role (`readRecord_rr1`, `readView_rr1_code`) |

Differences between the model and the production code:

* Not in the model: the loop sites of K8 and of the views (the code calls the same operations as at the call: the
  offer, then `mayInputs`), the read of a tree (the model reads one leaf; RR1 reads the MAY inputs in separate reads,
  §1.3, ASSUMED, check §9.4 C7), the leaf protection (`retainProtection`), the store covers (inputs only),
  the link layer of a target binding, the order of the CURRENT and the PR read, the run sequence (the model is one
  call in one run; the need of PR in late runs, §5, is MEASURED, not PROVED).
* The PJ link key is the leaf after the field cut of C2; the PR selection looks up the leaf of the subscription. They
  are equal: a kept leaf is not changed by the cut, a cut leaf is `[any]` and gets no PJ start, and the subscription
  holds only offered leaves (VERIFIED; IP2 proves the selection from these facts). Exception: in run 2 the static
  completion search gives links only for the pairs that it visits (gap D-1 of the implementation proposal; user, 17 Dec:
  keep this code, §3.1).

## 11. Not measured, and weak verdicts

* The clean landing commit is not built or measured yet (§9.4). The project launches of §7.2 ran with
  `OPENTAINT_PJ_DIAG=false`; the suites of §7.1 ran with `PjDiag` on (its default), the census off.
* One launch per project and arm; the host load was 11-17. The Stirling-PDF stall frequency comes from 6 launches of
  the landing engine code (3 of them with census counters).
* The volumes of §6 are of the PJ + PR arm of 10 Dec (no K8). K8 reads have no counter.
* RR1 is PROVED per leaf and row (IP6), not on a tree: the union of the reads of the leaves of a tree is ASSUMED
  (§1.3). It is checked by §9.4 C7, not by a project launch other than C5. RR1 also changes the order of the reads of a
  saved summary; the engine has order-dependent behavior (KI1), so a single launch cannot tell an RR1 effect from the
  launch noise.
* The 5 WordChunk wall failures of §9.4 C2: the cause (the probe, or the engine at the wall) is not traced.
* The S1 corpus is generated. On the projects, the census finds late PJ-only starts with only D rows (Conductor: 90),
  but no project finding is shown to need a late D-row PR read (ON keeps the project findings).
* S1 family Z: `m(x) { ret = x }`, `root { x1 = m(v); x2 = v }` gives no report in every arm (also in run 1). Not
  investigated; not a change of this spec.
* The claim "the PJ link key equals the offered leaf" (§10) is checked by a code read and IP2, not by a test.
